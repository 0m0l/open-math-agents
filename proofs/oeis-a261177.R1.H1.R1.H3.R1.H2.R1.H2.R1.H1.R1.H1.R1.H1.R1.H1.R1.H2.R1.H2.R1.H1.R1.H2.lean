import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Proof of oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2: closes 7x7 Delacorte subcase via 7 LP certificates. -/

open scoped BigOperators
open Finset

namespace OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2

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
private def U : Fin 49 → ℤ := f49 (f7 169800 182088 0 445650 378198 0 195125) (f7 0 226226 320000 194889 535808 1 340480) (f7 0 1 182089 542464 186946 549120 489216) (f7 340480 199260 926208 0 250355 219303 401920) (f7 169800 655616 169800 296048 241822 215211 325120) (f7 935424 169800 220594 0 628992 169800 944640) (f7 169800 522496 569088 239616 169800 1036800 196543)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 30543 61598 0 0) (f7 0 2284 (-79629) (-104028) (-80811) 0 0) (f7 0 (-78605) (-144712) (-157256) (-144712) (-80811) 0) (f7 32827 (-101822) (-157256) (-169800) (-157256) (-103595) 31239) (f7 0 (-78408) (-144712) (-157256) (-144712) (-80181) 64775) (f7 0 4135 (-78408) (-102807) (-79590) 1221 0) (f7 0 0 0 37579 73085 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 2048 512 0 0) (f7 0 8704 5120 2560 1024 512 0) (f7 0 10240 6656 4096 2560 2048 0) (f7 17408 12800 9216 6656 5120 4608 5120) (f7 0 16384 12800 10240 8704 8192 8704) (f7 0 20992 17408 14848 13312 12800 0) (f7 0 0 0 20480 18944 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 (-16003) 5159 0 0) (f7 0 (-11041) 1418 2087 3190 4726 0) (f7 0 1418 (-118) (-14572) (-118) 2166 0) (f7 (-18288) (-118) (-1654) (-25324) (-14572) 1654 (-16699)) (f7 0 (-236) (-3820) 1418 (-118) 1536 3072) (f7 0 (-12892) (-236) 866 1536 (-9977) 0) (f7 0 0 0 (-23040) (-35249) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 5278 (-25180) 0 0) (f7 0 (-12459) 0 670 748 (-10174) 0) (f7 0 0 (-5238) (-15990) 236 748 0) (f7 (-19705) (-1536) (-15990) (-26742) (-15990) 236 (-18117)) (f7 0 (-1654) (-118) 3190 1654 118 (-28357)) (f7 0 (-3190) (-1654) (-551) 118 (-1418) 0) (f7 0 0 0 (-2087) (-36667) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 1286 (-2461) 0 0) (f7 0 1517 232 (-197) (-429) 0 0) (f7 0 232 (-1054) (-1483) (-1054) (-429) 0) (f7 232 (-1054) (-1483) (-1911) (-1483) (-8967) 429) (f7 0 (-1483) (-18151) (-1483) (-1054) 232 0) (f7 0 (-1054) (-1483) (-1054) (-301) 985 0) (f7 0 0 0 (-625) (-9931) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 2444 2340 0 0) (f7 0 2015 730 301 730 625 0) (f7 0 730 (-21169) (-35934) (-556) 197 0) (f7 1714 301 (-985) (-1413) (-985) 301 1054) (f7 0 0 (-556) (-985) (-16835) 730 1483) (f7 0 (-429) (-985) (-429) 197 1483 0) (f7 0 0 0 0 429 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 (-20375) 1418 0 0) (f7 0 (-3702) (-1142) 6538 3978 1418 0) (f7 0 (-2363) 1418 (-14848) (-4608) (-158) 0) (f7 (-2363) 0 (-2048) 0 (-14848) (-158) (-21071)) (f7 0 (-2560) (-4608) (-2048) (-3348) (-788) (-31823)) (f7 0 (-16752) (-2560) 0 (-788) (-13837) 0) (f7 0 0 0 (-27412) (-40133) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 2560 0 0) (f7 0 788 3348 2048 4608 2560 0) (f7 0 158 0 0 0 0 0) (f7 2718 (-17513) (-1418) (-3978) (-1418) 0 4923) (f7 0 (-1418) (-3978) (-6538) (-3978) 3702 6262) (f7 0 1142 (-1418) (-15819) (-1418) 6262 0) (f7 0 0 0 3702 (-5934) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 100352 102400 0 0) (f7 0 81920 75776 73728 75776 81920 0) (f7 0 59392 53248 51200 53248 59392 0) (f7 51200 40960 34816 32768 34816 40960 51200) (f7 0 26624 20480 18432 20480 26624 36864) (f7 0 16384 10240 8192 10240 16384 0) (f7 0 0 0 2048 4096 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 130521 124436 0 0) (f7 0 136606 110645 66987 81303 112266 0) (f7 0 126464 55513 0 108209 106181 0) (f7 126464 61499 110238 104153 102124 60081 106181) (f7 0 110238 55513 0 100096 72231 108209) (f7 0 108209 102124 100096 102124 108209 0) (f7 0 0 0 102124 104153 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 28396 13515 0 0) (f7 0 34481 (-25049) (-42437) (-28121) 10142 0) (f7 0 (-28278) 14198 (-102124) (-77135) (-29263) 0) (f7 24340 14198 (-95902) 2028 0 2028 4057) (f7 0 (-28475) 2028 0 (-77135) 0 6085) (f7 0 6085 0 (-43658) (-29342) 6085 0) (f7 0 0 0 0 2028 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-26007) 6498 0 0) (f7 0 1392 1221 4884 2402 (-16200) 0) (f7 0 197 4293 (-4096) 4450 2402 0) (f7 (-28291) 4096 8192 (-12288) (-4096) 4450 (-26703)) (f7 0 0 4096 0 4096 1772 (-39503)) (f7 0 (-20336) 0 3663 1182 (-17421) 0) (f7 0 0 0 (-433) 3663 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 433 0 0 0) (f7 0 2324 (-1182) (-3663) 0 4096 0) (f7 0 (-1772) (-4096) 0 (-4096) 0 0) (f7 (-354) (-4450) (-354) (-4096) (-8192) (-4096) 0) (f7 0 (-2402) (-4450) (-31074) (-16738) (-197) 3899) (f7 0 1694 (-2402) (-4884) (-1221) (-1392) 0) (f7 0 0 0 (-2402) 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 (-21648) (-30943) 0 0) (f7 0 (-15150) 1483 5067 2665 (-1943) 0) (f7 0 459 5067 (-7929) 1287 2665 0) (f7 (-23933) 4871 9479 (-17145) 0 6892 2284) (f7 0 263 4871 (-7929) 6052 2284 (-34120)) (f7 0 (-4345) 263 4608 1444 (-2324) 0) (f7 0 0 0 0 (-42430) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 4345 0 0) (f7 0 2324 (-1444) (-4608) (-263) 4345 0) (f7 0 (-2284) (-6052) (-35433) (-20073) (-263) 0) (f7 (-2284) (-6892) (-2284) (-50793) (-35433) (-4871) (-263)) (f7 0 (-2665) (-1287) (-459) (-5067) (-459) 4149) (f7 0 1943 (-2665) (-5067) (-1483) 3125 0) (f7 0 0 0 (-459) 3125 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 (-15531) 0 0 0) (f7 0 (-6223) (-591) 0 2324 (-3308) 0) (f7 0 (-1615) 0 0 7956 2324 0) (f7 (-6157) (-525) 0 0 (-18196) 1063 (-4569)) (f7 0 (-1812) 3820 4411 5593 (-39) 1063) (f7 0 (-7444) (-1812) (-1221) (-39) (-5671) 0) (f7 0 0 0 (-6853) (-1221) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 (-591) 0 0 0) (f7 0 (-1772) (-7404) (-6223) (-9045) 0 0) (f7 0 (-7404) (-35000) (-52408) (-35000) (-9045) 0) (f7 (-2875) (-17986) (-52408) (-69816) (-52408) (-6919) (-1287)) (f7 0 (-9767) (-15399) (-52408) (-35000) (-9675) (-197)) (f7 0 (-4135) (-11448) (-7444) (-6853) (-1221) 0) (f7 0 0 0 (-7627) (-1221) 0 0)
private def a0 : Fin 7 → ℤ := f7 721710 721710 709120 721710 721710 721710 721710
private def a1 : Fin 7 → ℤ := f7 0 (-276) 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 (-3044) 0 (-2414) 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 (-63212) 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 (-3231) 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 0 0 0 (-945) 0 0 0
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 1950 1103 138 0 (-965) (-1103) (-2068)
private def a8 : Fin 7 → ℤ := f7 3456 3269 2304 2166 1201 1063 98
private def a9 : Fin 7 → ℤ := f7 156081 187248 186893 186539 186184 185751 149045
private def a10 : Fin 7 → ℤ := f7 (-474059) (-474414) (-475477) (-475911) (-476265) (-476619) (-477000)
private def a11 : Fin 7 → ℤ := f7 287600 287166 286707 286300 285945 285591 285237
private def a12 : Fin 7 → ℤ := f7 3781 3426 2363 1930 1575 1221 788
private def a13 : Fin 7 → ℤ := f7 354 (-709) (-1142) (-1497) (-1851) (-2206) (-2639)
private def b7 : Fin 7 → ℤ := f7 (-3540) (-876) (-3152) (-4259) (-3152) 0 (-2148)
private def b8 : Fin 7 → ℤ := f7 5532 3256 1107 0 1107 4259 1983
private def b9 : Fin 7 → ℤ := f7 (-512) (-512) 0 0 0 0 0
private def b10 : Fin 7 → ℤ := f7 (-1024) (-1024) (-768) (-512) 0 0 (-3374)
private def b11 : Fin 7 → ℤ := f7 (-1024) (-768) (-512) 0 0 (-8658) 0
private def b12 : Fin 7 → ℤ := f7 (-512) (-512) (-512) (-512) 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 (-512) 0 0 512 512
private def a14 : Fin 7 → ℤ := f7 198216 189361 198216 196661 198216 196661 198216
private def a15 : Fin 7 → ℤ := f7 20 (-1536) 20 (-1536) 20 (-1536) 20
private def a16 : Fin 7 → ℤ := f7 244578 245957 244421 245957 244421 245799 237542
private def a17 : Fin 7 → ℤ := f7 (-244421) (-244933) (-244421) (-244933) (-244421) (-244933) (-244421)
private def b14 : Fin 7 → ℤ := f7 (-7680) (-7857) (-34777) (-3840) (-4254) (-4667) 0
private def b15 : Fin 7 → ℤ := f7 (-3407) (-3584) (-4234) 433 20 (-394) 4273
private def b16 : Fin 7 → ℤ := f7 0 (-433) (-512) 3663 3584 3151 7680
private def b17 : Fin 7 → ℤ := f7 (-10056) 1536 3072 5632 8271 11855 15439
private def a18 : Fin 7 → ℤ := f7 (-12288) (-11264) (-10240) (-9216) (-6144) (-3072) 0
private def a19 : Fin 7 → ℤ := f7 (-12288) (-11264) (-10240) (-9216) (-6144) (-3072) 0
private def a20 : Fin 7 → ℤ := f7 7168 10240 11264 12288 13312 16384 (-22567)
private def b18 : Fin 7 → ℤ := f7 3722 2481 1024 0 (-1457) (-2698) (-3938)
private def b19 : Fin 7 → ℤ := f7 (-172144) (-173384) (-174625) (-175865) (-177323) (-178347) (-179804)
private def b20 : Fin 7 → ℤ := f7 150725 176574 178189 180828 179371 178347 165035
private def a21 : Fin 7 → ℤ := f7 33766 32807 31777 30746 31245 31586 0
private def a22 : Fin 7 → ℤ := f7 (-30523) (-30024) (-31055) (-32085) (-33044) (-31245) (-32276)
private def a23 : Fin 7 → ℤ := f7 0 499 (-9019) (-1562) (-2521) (-722) (-4043)
private def b21 : Fin 7 → ℤ := f7 132267 158116 158195 158261 156987 159888 158615
private def b22 : Fin 7 → ℤ := f7 39 617 683 761 0 2901 1628
private def b23 : Fin 7 → ℤ := f7 239800 238526 238592 238671 237568 240811 240876
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a19 (xIdx s) + b19 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => m1 s
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m3 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 10 => m5 s
  | 12 => a21 (xIdx s) + b21 (yIdx s)
  | 14 => m7 s + a3 (xIdx s) + a11 (xIdx s) + a18 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b18 (yIdx s)
  | 15 => m8 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 22 => m14 s
  | 24 => a20 (xIdx s) + b20 (yIdx s)
  | 25 => a22 (xIdx s) + b22 (yIdx s)
  | 26 => m4 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m9 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m6 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m11 s
  | 37 => m13 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a23 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b23 (yIdx s)
  | 45 => m15 s
  | 48 => m2 s
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 9 && i.val != 11 && i.val != 13 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 34 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 28 && s.val != 35 && s.val != 20 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 44 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 14 && s.val == 44)) && (!(i.val == 32 && s.val == 3))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 64 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 128 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_7_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 384 * ((-2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 107 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -423 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 640 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m7 s0 - 512 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 507 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 106187 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 1024 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 1152 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 1408 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -7443 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 721710 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 24 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 88 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 24 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 4 * s ^ 2), (7, a16, 0, fun s => 256 * s ^ 2), (3, a17, 2, fun s => 128 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 198249 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a18, (-8), fun _ => 0), (4, a19, 8, fun _ => 0), (24, a20, 0, fun s => 256 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a21, 0, fun _ => 0), (25, a22, 0, fun _ => 0), (38, a23, 0, fun s => 768 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 276 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 128 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 4 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 4 * s ^ 2), (7, b16, 2, fun s => 256 * s ^ 2), (3, b17, 8, fun s => 128 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 33 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b18, 0, fun _ => 0), (4, b19, (-8), fun _ => 0), (24, b20, 0, fun s => 256 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b21, 0, fun _ => 0), (25, b22, 0, fun _ => 0), (38, b23, 0, fun s => 768 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 399689 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 15322437 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = -2087081 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 20) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq34 : q 34 = 44) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_14_44 : q 14 ≠ 44) (hne_32_3 : q 32 ≠ 3) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 14 && (q i).val == 44)) = true := by
      by_cases hi : i = 14
      · subst hi; have : ((q 14).val == 44) = false := beq_false_of_ne (fun e => hne_14_44 (Fin.ext e)); simp [this]
      · have : (i.val == 14) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 32 && (q i).val == 3)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 3) = false := beq_false_of_ne (fun e => hne_32_3 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 64 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
      exact ⟨fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 64 * (∑ i : Fin 49, W i * R (q i)) ≤ 13235356 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 64 * W i * R (q i)) = 64 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 128 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_7 : (m1 (q 6) + m2 (q 48)) - 384 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) ≤ 0 := by
    have hne : q 6 ≠ q 48 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_7_ok (q 6) (q 48) hne (hokS 6 (by decide)) (hokS 48 (by decide))
    have heq : (Sx q 7 ^ 2 + Sy q 7 ^ 2) = (-2 + X (q 6) + X (q 48)) ^ 2 + (0 + Y (q 6) + Y (q 48)) ^ 2 := by
      rw [Sx_7, Sy_7, hq13, hq20, hq27, hq34, hq41, Xf_20, Xf_5, Xf_2, Xf_44, Xf_42, Yf_20, Yf_5, Yf_2, Yf_44, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_9 : (m3 (q 8) + m4 (q 26)) - 107 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -423 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : (m5 (q 10) + m6 (q 32)) - 640 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_15 : m7 (q 14) - 512 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 507 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 106187 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m10 (q 16) + m11 (q 33)) - 1024 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m12 (q 18) + m13 (q 37)) - 1152 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m14 (q 22) + m15 (q 45)) - 1408 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ -7443 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (0) ≤ 721710 := by
    convert chainVal_zero_le_dpList xq sx0 721710 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (24 * Sx q 9 ^ 2 + 88 * Sx q 3 ^ 2) ≤ 24 := by
    convert chainVal_zero_le_dpList xq sx1 24 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (4 * Sx q 16 ^ 2 + 256 * Sx q 8 ^ 2 + 128 * Sx q 4 ^ 2) ≤ 198249 := by
    convert chainVal_zero_le_dpList xq sx2 198249 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a18 (xq 14) + a19 (xq 4) + a20 (xq 24)) - (256 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq34, hq39, hq44, Xf_28, Xf_47, Xf_13, Xf_44, Xf_1, Xf_7]; ring
  have hcx_4 : (a21 (xq 12) + a22 (xq 25) + a23 (xq 38)) - (768 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (276 * Sy q 9 ^ 2 + 128 * Sy q 3 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy1 4 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (4 * Sy q 16 ^ 2 + 256 * Sy q 8 ^ 2 + 128 * Sy q 4 ^ 2) ≤ 33 := by
    convert chainVal_zero_le_dpList yq sy2 33 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b18 (yq 14) + b19 (yq 4) + b20 (yq 24)) - (256 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq34, hq39, hq44, Yf_28, Yf_47, Yf_13, Yf_44, Yf_1, Yf_7]; ring
  have hcy_4 : (b21 (yq 12) + b22 (yq 25) + b23 (yq 38)) - (768 * Sy q 13 ^ 2) ≤ 399689 := by
    convert chainVal_zero_le_dpList yq sy4 399689 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 6) + m2 (q 48)) + (m3 (q 8) + m4 (q 26)) + (m5 (q 10) + m6 (q 32)) + (m7 (q 14)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 14) + a19 (xq 4) + a20 (xq 24)) + (a21 (xq 12) + a22 (xq 25) + a23 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 14) + b19 (yq 4) + b20 (yq 24)) + (b21 (yq 12) + b22 (yq 25) + b23 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a19 (xq 4) + b19 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (m1 (q 6)) + (a16 (xq 7) + b16 (yq 7)) + (m3 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + 0 + (m5 (q 10)) + 0 + (a21 (xq 12) + b21 (yq 12)) + 0 + (m7 (q 14) + a3 (xq 14) + a11 (xq 14) + a18 (xq 14) + b3 (yq 14) + b11 (yq 14) + b18 (yq 14)) + (m8 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + 0 + 0 + (m14 (q 22)) + 0 + (a20 (xq 24) + b20 (yq 24)) + (a22 (xq 25) + b22 (yq 25)) + (m4 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m9 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m6 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m11 (q 33)) + 0 + 0 + 0 + (m13 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a23 (xq 38) + b6 (yq 38) + b13 (yq 38) + b23 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m15 (q 45)) + 0 + 0 + (m2 (q 48)) = _; abel
  have hbud : (128 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 384 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 107 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 640 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 512 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 507 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 1024 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 1152 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 1408 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 24 * Sx q 9 ^ 2 + 88 * Sx q 3 ^ 2 + 4 * Sx q 16 ^ 2 + 256 * Sx q 8 ^ 2 + 128 * Sx q 4 ^ 2 + 256 * Sx q 5 ^ 2 + 768 * Sx q 13 ^ 2 + 276 * Sy q 9 ^ 2 + 128 * Sy q 3 ^ 2 + 4 * Sy q 16 ^ 2 + 256 * Sy q 8 ^ 2 + 128 * Sy q 4 ^ 2 + 256 * Sy q 5 ^ 2 + 768 * Sy q 13 ^ 2) + 12288 ≤ 64 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_14, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_7, h2d_9, h2d_11, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 (-11395) (-9859) (-8578) (-3746) (-6701) 0 (-6765)) (f7 0 1 40000 (-8941) 66976 0 42560) (f7 0 1 (-9581) 67808 (-9346) 68640 61152) (f7 42560 (-8578) 115776 (-9463) (-4930) (-9413) 50240) (f7 (-11395) 81952 (-11395) 1 (-1474) (-6018) 36576) (f7 116928 (-11395) (-4973) 0 78624 (-11395) 118080) (f7 (-11395) 65312 71136 (-2648) (-11395) 129600 (-10050))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 36195 40237 0 0) (f7 0 32621 22541 19501 22541 32579 0) (f7 0 22541 14531 12963 14531 22584 0) (f7 0 19672 12963 11395 12963 19981 36472) (f7 0 22776 14531 12963 14531 22819 40483) (f7 0 32813 22819 20013 22819 32813 0) (f7 0 0 40685 36621 40941 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 176 44 0 0) (f7 0 746 439 219 88 44 0) (f7 0 878 571 351 219 176 0) (f7 0 1097 790 571 439 395 439) (f7 0 1404 1097 878 746 702 746) (f7 0 1799 1492 1273 1141 1097 0) (f7 0 0 1975 1755 1624 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 2432 (-4352) 0 0) (f7 0 3008 (-1216) (-1088) (-1216) (-2517) 0) (f7 0 1664 704 (-3285) (-1941) (-640) 0) (f7 0 704 (-256) (-4629) (-3285) (-1216) (-1408)) (f7 0 (-256) (-832) (-1408) (-1600) (-1493) (-1600)) (f7 0 (-1216) (-1408) (-1600) (-1493) (-1984) 0) (f7 0 0 (-4800) (-3029) (-5056) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 6485 6293 0 0) (f7 0 725 2069 4757 2069 4672 0) (f7 0 2069 1344 0 1344 3328 0) (f7 0 3520 0 (-1344) 0 1717 2176) (f7 0 2560 2368 1877 1685 1792 1216) (f7 0 1984 1792 1685 1792 832 0) (f7 0 0 1600 1408 (-1771) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 (-747) 0 0 0) (f7 0 0 (-448) (-1173) 0 0 0) (f7 0 (-320) (-2795) (-4992) 0 0 0) (f7 0 0 0 (-6720) (-4075) 0 0) (f7 0 0 0 (-4437) (-1792) 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 (-4672) (-2517) 0 0) (f7 0 0 0 (-6720) 0 0 0) (f7 0 0 (-2240) 0 0 0 0) (f7 0 0 0 0 (-533) 0 0) (f7 0 0 0 0 0 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-320) 0 0) (f7 0 320 640 960 640 320 0) (f7 0 640 107 0 320 640 0) (f7 0 725 0 (-320) (-1173) 683 (-1899)) (f7 0 405 320 (-1173) 320 363 (-3061)) (f7 0 (-1088) 363 320 363 683 0) (f7 0 0 (-3264) 0 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 (-320) (-363) 0 0) (f7 0 (-363) (-320) 0 (-320) (-405) 0) (f7 0 (-683) (-5461) 320 (-405) (-725) 0) (f7 0 (-2773) (-320) (-10027) (-320) (-3168) (-320)) (f7 0 (-1941) (-5333) (-7659) (-5376) (-320) 0) (f7 0 0 (-320) (-640) (-1984) 0 0) (f7 0 0 640 320 640 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 1029 1493 0 0) (f7 0 3360 2053 1120 560 373 0) (f7 0 2053 1493 560 (-10901) (-5168) 0) (f7 0 (-4949) 560 (-16469) (-13531) (-6763) (-187)) (f7 0 (-3856) (-11157) (-187) 0 (-5403) 0) (f7 0 373 (-5179) (-373) (-4923) (-1131) 0) (f7 0 0 0 (-187) 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 (-144) 1493 0 0) (f7 0 3360 2053 (-4843) (-3376) 373 0) (f7 0 (-5115) (-11157) (-13840) 0 (-5168) 0) (f7 0 1120 (-14075) (-16757) (-13819) (-7051) (-187)) (f7 0 (-5349) (-11157) (-13840) 0 (-187) 0) (f7 0 373 (-187) (-373) (-4923) (-373) 0) (f7 0 0 0 (-187) 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 (-3285) 512 0 0) (f7 0 (-2304) 0 512 0 (-85) 0) (f7 0 0 512 (-789) 469 (-43) 0) (f7 0 277 (-789) 0 0 (-32) (-3563)) (f7 0 (-235) 235 (-789) 235 (-277) (-4981)) (f7 0 (-2496) (-277) 43 (-277) (-2496) 0) (f7 0 0 235 (-277) 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 277 (-619) 0 0) (f7 0 277 277 (-43) 277 320 0) (f7 0 277 (-1792) (-3584) (-1792) 235 0) (f7 0 32 0 (-5376) (-3584) (-523) 235) (f7 0 43 (-1792) (-3584) (-512) 0 512) (f7 0 85 0 (-512) 0 512 0) (f7 0 0 (-1067) 0 (-1323) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 149 (-3691) 0 0) (f7 0 (-64) 405 725 405 (-64) 0) (f7 0 405 256 (-896) 256 363 0) (f7 0 576 (-896) (-2048) (-896) 245 1280) (f7 0 171 576 1152 256 128 (-3936)) (f7 0 (-1707) 128 213 128 (-1707) 0) (f7 0 0 (-4139) (-2795) (-4395) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 171 448 0 0) (f7 0 448 (-128) (-576) (-128) 405 0) (f7 0 (-128) (-576) (-4501) (-2581) (-171) 0) (f7 0 (-747) (-4501) (-6421) 0 (-576) 0) (f7 0 (-363) (-2581) (-4501) (-2581) (-405) 171) (f7 0 64 (-405) (-1088) (-405) 64 0) (f7 0 0 (-832) (-149) 171 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 277 597 0 0) (f7 0 (-235) 917 981 917 213 0) (f7 0 917 0 917 0 917 0) (f7 0 811 (-1408) 0 0 501 2325) (f7 0 683 0 917 1429 640 (-2144)) (f7 0 (-427) 640 555 640 21 0) (f7 0 0 (-64) (-149) (-2603) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 149 64 0 0) (f7 0 (-21) (-1173) (-555) (-1173) 21 0) (f7 0 (-917) (-4395) (-6571) (-4395) (-683) 0) (f7 0 (-1621) (-6571) (-213) (-6571) (-2357) (-107)) (f7 0 (-917) (-213) (-917) (-4395) (-1451) (-213)) (f7 0 (-213) (-1451) (-981) (-917) (-213) 0) (f7 0 0 (-597) (-277) (-213) 0 0)
private def a0 : Fin 7 → ℤ := f7 900 900 900 548 900 900 900
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 (-320) 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 483 302 (-1952) 60 0 (-20) 0
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 (-395) (-3947)
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 (-789) 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 (-3352) (-3992) (-4291) (-4547) (-4845) (-4227) (-4525)
private def a8 : Fin 7 → ℤ := f7 5165 5272 4973 4717 4419 5037 4739
private def a9 : Fin 7 → ℤ := f7 (-427) (-491) (-555) (-619) (-683) (-747) (-811)
private def a10 : Fin 7 → ℤ := f7 0 (-64) (-128) (-192) (-256) (-320) (-384)
private def a11 : Fin 7 → ℤ := f7 512 448 384 320 256 192 128
private def a12 : Fin 7 → ℤ := f7 320 256 192 128 64 0 (-64)
private def a13 : Fin 7 → ℤ := f7 64 0 (-64) (-128) (-192) (-256) (-320)
private def b7 : Fin 7 → ℤ := f7 (-299) (-171) (-341) (-128) 0 (-171) 43
private def b8 : Fin 7 → ℤ := f7 (-149) (-21) (-192) 21 (-149) (-21) 192
private def b9 : Fin 7 → ℤ := f7 (-1579) (-107) (-85) (-64) (-43) (-21) 0
private def b10 : Fin 7 → ℤ := f7 (-5533) (-2525) (-2504) (-2483) (-2461) (-2463) (-2419)
private def b11 : Fin 7 → ℤ := f7 (-589) 2419 (-2189) 2461 2483 2504 2525
private def b12 : Fin 7 → ℤ := f7 (-3712) (-64) (-43) (-21) 0 21 43
private def b13 : Fin 7 → ℤ := f7 (-469) 21 43 64 85 107 128
private def a14 : Fin 7 → ℤ := f7 (-1067) (-1701) (-85) (-528) (-85) (-432) (-277)
private def a15 : Fin 7 → ℤ := f7 539 (-1269) 347 192 347 0 155
private def a16 : Fin 7 → ℤ := f7 (-85) (-640) (-832) (-832) (-1024) (-832) (-469)
private def a17 : Fin 7 → ℤ := f7 576 768 832 661 597 661 (-1088)
private def b14 : Fin 7 → ℤ := f7 5757 4365 5992 5603 5736 5869 6003
private def b15 : Fin 7 → ℤ := f7 5325 5427 5560 5171 5304 5437 5571
private def b16 : Fin 7 → ℤ := f7 (-1453) (-1005) (-1325) (-1261) (-920) (-472) (-685)
private def b17 : Fin 7 → ℤ := f7 (-4939) (-4107) (-4043) (-3851) (-3531) (-3723) (-3787)
private def a18 : Fin 7 → ℤ := f7 12800 9344 6400 3979 2069 672 (-213)
private def a19 : Fin 7 → ℤ := f7 725 597 480 363 245 128 0
private def a20 : Fin 7 → ℤ := f7 469 341 224 107 (-11) (-128) (-1280)
private def b18 : Fin 7 → ℤ := f7 2400 0 1067 1611 1781 (-85) 1067
private def b19 : Fin 7 → ℤ := f7 (-2368) (-2453) (-1653) (-1739) (-2635) (-2763) (-5653)
private def b20 : Fin 7 → ℤ := f7 3712 565 2176 501 640 256 (-2635)
private def a21 : Fin 7 → ℤ := f7 (-8707) (-8621) (-9005) (-8920) (-8863) (-8806) (-8749)
private def a22 : Fin 7 → ℤ := f7 43 128 (-256) (-171) (-114) (-57) 0
private def a23 : Fin 7 → ℤ := f7 299 356 0 57 114 171 256
private def b21 : Fin 7 → ℤ := f7 43 128 (-85) 0 21 43 (-64)
private def b22 : Fin 7 → ℤ := f7 128 213 0 85 107 128 21
private def b23 : Fin 7 → ℤ := f7 (-2819) (-2797) (-2819) (-2925) (-2904) (-2883) (-2797)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a19 (xIdx s) + b19 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => m1 s
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m3 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 10 => m5 s
  | 12 => a21 (xIdx s) + b21 (yIdx s)
  | 14 => a3 (xIdx s) + a11 (xIdx s) + a18 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b18 (yIdx s)
  | 15 => m7 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 22 => m13 s
  | 24 => a20 (xIdx s) + b20 (yIdx s)
  | 25 => a22 (xIdx s) + b22 (yIdx s)
  | 26 => m4 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m8 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m6 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m10 s
  | 37 => m12 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a23 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b23 (yIdx s)
  | 45 => m14 s
  | 48 => m2 s
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 9 && i.val != 11 && i.val != 13 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 34 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 28 && s.val != 35 && s.val != 20 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 21 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 14 && s.val == 44)) && (!(i.val == 32 && s.val == 3))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 10 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 175 := by decide +kernel
private lemma b2_7_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 48 * ((-8 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 0 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 80 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 46 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -320 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 900 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 48 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 16 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 0 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 17 * s ^ 2), (7, a16, 0, fun s => 32 * s ^ 2), (3, a17, 2, fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 13 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a18, (-8), fun s => 64 * s ^ 2), (4, a19, 2, fun _ => 0), (24, a20, 0, fun s => 32 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 1 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a21, 0, fun _ => 0), (25, a22, 0, fun _ => 0), (38, a23, 0, fun s => 96 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -8621 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 5 * s ^ 2), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -17 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 48 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 5 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -167 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 17 * s ^ 2), (7, b16, 2, fun s => 32 * s ^ 2), (3, b17, 8, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 5881 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b18, 0, fun s => 64 * s ^ 2), (4, b19, (-12), fun _ => 0), (24, b20, 0, fun s => 32 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -1110 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b21, 0, fun _ => 0), (25, b22, 0, fun _ => 0), (38, b23, 0, fun s => 96 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -2669 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1053094 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 784438 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 20) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq34 : q 34 = 21) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_14_44 : q 14 ≠ 44) (hne_32_3 : q 32 ≠ 3) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 14 && (q i).val == 44)) = true := by
      by_cases hi : i = 14
      · subst hi; have : ((q 14).val == 44) = false := beq_false_of_ne (fun e => hne_14_44 (Fin.ext e)); simp [this]
      · have : (i.val == 14) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 32 && (q i).val == 3)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 3) = false := beq_false_of_ne (fun e => hne_32_3 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
      exact ⟨fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1837532 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 10 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 175 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_7 : (m1 (q 6) + m2 (q 48)) - 48 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) ≤ 0 := by
    have hne : q 6 ≠ q 48 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_7_ok (q 6) (q 48) hne (hokS 6 (by decide)) (hokS 48 (by decide))
    have heq : (Sx q 7 ^ 2 + Sy q 7 ^ 2) = (-8 + X (q 6) + X (q 48)) ^ 2 + (-4 + Y (q 6) + Y (q 48)) ^ 2 := by
      rw [Sx_7, Sy_7, hq13, hq20, hq27, hq34, hq41, Xf_20, Xf_5, Xf_2, Xf_21, Xf_42, Yf_20, Yf_5, Yf_2, Yf_21, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_9 : (m3 (q 8) + m4 (q 26)) - 0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : (m5 (q 10) + m6 (q 32)) - 80 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 46 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -320 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (0) ≤ 900 := by
    convert chainVal_zero_le_dpList xq sx0 900 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (48 * Sx q 9 ^ 2 + 16 * Sx q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx1 0 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (17 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2) ≤ 13 := by
    convert chainVal_zero_le_dpList xq sx2 13 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a18 (xq 14) + a19 (xq 4) + a20 (xq 24)) - (64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx3 1 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_15, Sx_5, hq9, hq19, hq29, hq34, hq39, hq44, Xf_28, Xf_47, Xf_13, Xf_21, Xf_1, Xf_7]; ring
  have hcx_4 : (a21 (xq 12) + a22 (xq 25) + a23 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ -8621 := by
    convert chainVal_zero_le_dpList xq sx4 (-8621) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (5 * Sy q 6 ^ 2) ≤ -17 := by
    convert chainVal_zero_le_dpList yq sy0 (-17) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (48 * Sy q 9 ^ 2 + 5 * Sy q 3 ^ 2) ≤ -167 := by
    convert chainVal_zero_le_dpList yq sy1 (-167) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (17 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2) ≤ 5881 := by
    convert chainVal_zero_le_dpList yq sy2 5881 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b18 (yq 14) + b19 (yq 4) + b20 (yq 24)) - (64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2) ≤ -1110 := by
    convert chainVal_zero_le_dpList yq sy3 (-1110) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_15, Sy_5, hq9, hq19, hq29, hq34, hq39, hq44, Yf_28, Yf_47, Yf_13, Yf_21, Yf_1, Yf_7]; ring
  have hcy_4 : (b21 (yq 12) + b22 (yq 25) + b23 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ -2669 := by
    convert chainVal_zero_le_dpList yq sy4 (-2669) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 6) + m2 (q 48)) + (m3 (q 8) + m4 (q 26)) + (m5 (q 10) + m6 (q 32)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 14) + a19 (xq 4) + a20 (xq 24)) + (a21 (xq 12) + a22 (xq 25) + a23 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 14) + b19 (yq 4) + b20 (yq 24)) + (b21 (yq 12) + b22 (yq 25) + b23 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a19 (xq 4) + b19 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (m1 (q 6)) + (a16 (xq 7) + b16 (yq 7)) + (m3 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + 0 + (m5 (q 10)) + 0 + (a21 (xq 12) + b21 (yq 12)) + 0 + (a3 (xq 14) + a11 (xq 14) + a18 (xq 14) + b3 (yq 14) + b11 (yq 14) + b18 (yq 14)) + (m7 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + 0 + 0 + (m13 (q 22)) + 0 + (a20 (xq 24) + b20 (yq 24)) + (a22 (xq 25) + b22 (yq 25)) + (m4 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m8 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m6 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m10 (q 33)) + 0 + 0 + 0 + (m12 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a23 (xq 38) + b6 (yq 38) + b13 (yq 38) + b23 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m14 (q 45)) + 0 + 0 + (m2 (q 48)) = _; abel
  have hbud : (10 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 48 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 80 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 46 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 48 * Sx q 9 ^ 2 + 16 * Sx q 3 ^ 2 + 17 * Sx q 16 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2 + 64 * Sx q 15 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 5 * Sy q 6 ^ 2 + 48 * Sy q 9 ^ 2 + 5 * Sy q 3 ^ 2 + 17 * Sy q 16 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2 + 64 * Sy q 15 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 1536 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_14, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sx q 6), sq_nonneg (Sy q 6), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_7, h2d_9, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-22029) (-18957) 0 (-15756) (-34342) 0 0) (f7 69696 1 80000 0 133952 0 85120) (f7 0 1 (-15885) 135616 (-16384) 137280 122304) (f7 85120 (-14976) 231552 0 0 (-7782) 100480) (f7 (-22029) 163904 (-22029) 13101 69696 (-13824) 0) (f7 233856 (-22029) (-11776) 0 157248 (-22029) 236160) (f7 (-22029) 130624 142272 (-6157) (-22029) 259200 (-15897))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 79757 0 0) (f7 0 64653 44493 38784 44352 64512 0) (f7 0 44493 28301 25165 28301 44736 0) (f7 0 38950 25165 22029 25165 38912 72653) (f7 0 45005 28301 25165 28301 44736 82515) (f7 0 65037 44877 38861 44736 64896 0) (f7 0 0 81933 73293 81421 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 128 0 0) (f7 0 2176 1280 640 256 128 0) (f7 0 2560 1664 1024 640 512 0) (f7 0 3200 2304 1664 1280 1152 1280) (f7 0 4096 3200 2560 2176 2048 2176) (f7 0 5248 4352 3712 3328 3200 0) (f7 0 0 5760 5120 4736 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 10752 0 0) (f7 0 10240 8960 (-11565) 7936 8192 0) (f7 0 7936 6656 5888 5632 5888 0) (f7 0 (-12314) 4864 (-28672) 3840 4096 3840) (f7 0 4864 3584 2816 (-16186) 2816 2560) (f7 0 3654 2816 2048 1792 2048 0) (f7 0 0 2118 1350 2560 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 6656 0 0) (f7 0 (-1677) 4864 4096 3840 4096 0) (f7 0 (-3597) 2560 (-16525) 1536 1792 0) (f7 0 2048 768 (-33350) (-26310) (-12346) 186) (f7 0 768 (-22656) (-27904) (-1536) (-9587) (-1094)) (f7 0 0 (-1280) (-2048) (-2304) (-2048) 0) (f7 0 0 (-1536) (-2304) (-1536) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 2262 0 0) (f7 0 2262 1293 970 1293 1488 0) (f7 0 1293 323 0 (-4528) 646 0) (f7 0 970 0 (-13091) (-8550) (-1315) 646) (f7 0 826 (-4502) 0 323 646 323) (f7 0 502 179 (-16) 307 1277 0) (f7 0 0 (-16) (-339) (-16) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 986 0 0) (f7 0 986 16 (-307) 16 339 0) (f7 0 16 (-6310) (-1277) (-954) 16 0) (f7 0 (-307) (-10333) (-14240) (-1277) (-307) (-502)) (f7 0 (-323) (-6298) (-1277) (-954) (-323) (-826)) (f7 0 (-646) (-970) (-646) (-323) 0 0) (f7 0 0 (-1165) (-1488) (-1293) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-11776) 0 0) (f7 0 (-256) (-6016) (-10496) (-13696) (-15616) 0) (f7 0 (-896) (-6656) (-11136) (-14336) (-16256) 0) (f7 0 (-256) (-6016) (-10496) (-13696) (-15616) (-16256)) (f7 0 1664 (-4096) (-8576) (-11776) (-13696) (-14336)) (f7 0 4864 (-896) (-5376) (-8576) (-10496) 0) (f7 0 0 3584 (-896) (-4096) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 25600 0 0) (f7 0 20480 18944 18432 18944 20480 0) (f7 0 14848 13312 12800 13312 14848 0) (f7 0 10240 8704 8192 8704 10240 12800) (f7 0 6656 5120 4608 5120 6656 9216) (f7 0 4096 2560 2048 2560 4096 0) (f7 0 0 1024 512 1024 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-3782) 0 0) (f7 0 9728 6144 3584 2048 (-6061) 0) (f7 0 755 4608 2048 (-10509) 0 0) (f7 0 6656 4096 1536 (-25472) (-12275) 0) (f7 0 (-7482) (-17978) (-23994) 512 0 512) (f7 0 2234 4096 2560 2048 1536 0) (f7 0 0 4608 4096 3584 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-7949) 0 0) (f7 0 6144 (-8717) 0 (-1536) (-2048) 0) (f7 0 4608 (-13837) (-1536) (-3072) (-3584) 0) (f7 0 (-15968) 512 (-2048) (-3584) (-4096) (-4608)) (f7 0 (-11648) 0 (-1536) (-22400) (-3584) (-4096)) (f7 0 1024 (-512) (-1024) (-1536) (-2048) 0) (f7 0 0 0 (-512) 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-12032) 0 0) (f7 0 (-7296) (-2688) (-2048) (-2547) (-3571) 0) (f7 0 (-2688) (-2048) (-4096) (-1907) (-2931) 0) (f7 0 (-2048) (-4096) 2048 (-883) (-1907) (-883)) (f7 0 (-3072) (-2048) (-1024) (-1907) (-2931) (-14790)) (f7 0 (-3072) (-3072) (-2048) (-2931) (-3955) 0) (f7 0 0 (-2048) (-1024) (-1907) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 2048 0 0) (f7 0 3955 2931 2048 3072 3072 0) (f7 0 2931 (-1037) (-4621) (-1037) 3072 0) (f7 0 1907 (-1024) (-8205) (-4621) 2048 3072) (f7 0 2931 (-1037) (-4621) 0 2688 3712) (f7 0 3571 2547 2048 2688 2688 0) (f7 0 0 3571 1011 (-397) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-8973) 0 0) (f7 0 (-2061) (-909) 192 (-768) (-4608) 0) (f7 0 (-909) 243 (-3341) (-1037) (-768) 0) (f7 0 (-141) 1011 2163 (-3341) (-768) (-7309)) (f7 0 (-1293) (-141) 1011 (-1037) (-1152) (-11731)) (f7 0 (-2061) (-1293) (-141) (-1152) (-2304) 0) (f7 0 0 (-11149) (-7949) 0 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1779 0 0) (f7 0 3315 2163 896 2304 3072 0) (f7 0 2163 1152 0 0 2304 0) (f7 0 1779 (-6413) (-10253) (-6413) 1152 2304) (f7 0 1779 (-2573) 0 0 1920 3072) (f7 0 2931 1779 819 1920 3072 0) (f7 0 0 2931 1267 3072 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 896 0 0) (f7 0 (-1165) 243 0 384 (-1024) 0) (f7 0 243 (-1421) (-4237) (-1421) 384 0) (f7 0 (-166) (-4237) 1408 (-4237) (-128) 3200) (f7 0 (-141) (-1408) (-4237) (-1421) 0 (-8019)) (f7 0 (-2445) (-141) 1267 0 (-1408) 0) (f7 0 0 (-1280) (-4749) (-6925) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1280 0 0) (f7 0 1408 0 (-1267) 141 1549 0) (f7 0 (-384) 0 0 1408 141 0) (f7 0 (-1792) 0 0 (-11520) 166 1574) (f7 0 (-384) (-7168) 0 1165 (-1139) 1165) (f7 0 1024 (-1280) 0 (-243) 1165 0) (f7 0 0 (-896) 512 (-384) 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 0 0 (-3008) 0 0
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-20301) (-22298) (-24922) (-26381) (-20557) (-20621) (-20685)
private def b1 : Fin 7 → ℤ := f7 384 320 256 192 128 64 0
private def b2 : Fin 7 → ℤ := f7 320 256 (-454) 128 (-326) 0 (-64)
private def b3 : Fin 7 → ℤ := f7 320 256 192 0 64 0 (-64)
private def b4 : Fin 7 → ℤ := f7 (-128) 64 0 (-64) (-128) (-192) (-256)
private def b5 : Fin 7 → ℤ := f7 (-640) 64 0 64 0 (-64) (-128)
private def a6 : Fin 7 → ℤ := f7 45 99 32 86 19 74 6
private def a7 : Fin 7 → ℤ := f7 13 67 0 54 (-13) 42 (-26)
private def a8 : Fin 7 → ℤ := f7 (-28045) (-18176) (-18061) (-18176) (-18061) (-18189) (-18304)
private def a9 : Fin 7 → ℤ := f7 18048 17933 14093 17811 17805 17690 17805
private def a10 : Fin 7 → ℤ := f7 115 (-13) (-128) (-11635) (-141) (-13) 115
private def a11 : Fin 7 → ℤ := f7 13 (-115) (-243) (-115) (-243) (-115) 0
private def b6 : Fin 7 → ℤ := f7 (-9040) (-9037) (-9155) (-9152) (-9270) (-9267) (-9386)
private def b7 : Fin 7 → ℤ := f7 115 118 0 3 (-115) (-112) (-230)
private def b8 : Fin 7 → ℤ := f7 (-256) (-192) (-128) (-64) 0 (-64) (-7821)
private def b9 : Fin 7 → ℤ := f7 (-192) (-128) (-64) 0 64 0 (-1363)
private def b10 : Fin 7 → ℤ := f7 (-448) (-128) (-64) 0 64 0 64
private def b11 : Fin 7 → ℤ := f7 (-768) (-64) (-128) (-64) (-128) (-64) 0
private def a12 : Fin 7 → ℤ := f7 838 1722 (-10099) 512 698 0 186
private def a13 : Fin 7 → ℤ := f7 (-45) (-7341) (-11565) (-371) (-186) (-1581) (-698)
private def a14 : Fin 7 → ℤ := f7 1024 640 512 (-154) 0 (-512) (-1920)
private def b12 : Fin 7 → ℤ := f7 2675 3315 3955 4595 5235 5875 6515
private def b13 : Fin 7 → ℤ := f7 (-1280) (-640) 0 640 1280 1920 2560
private def b14 : Fin 7 → ℤ := f7 1152 1792 2432 3072 2944 2061 (-870)
private def a15 : Fin 7 → ℤ := f7 0 0 0 0 (-371) 0 0
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b15 : Fin 7 → ℤ := f7 (-15104) (-15104) (-15104) (-15104) (-15104) (-15104) (-15104)
private def b16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a18 : Fin 7 → ℤ := f7 986 (-128) (-141) (-422) (-282) (-512) (-5824)
private def a19 : Fin 7 → ℤ := f7 2342 1498 653 371 141 282 0
private def a20 : Fin 7 → ℤ := f7 (-5760) 794 512 230 0 141 (-704)
private def b18 : Fin 7 → ℤ := f7 (-320) (-128) (-141) 51 0 141 179
private def b19 : Fin 7 → ℤ := f7 (-243) (-51) (-102) 90 77 269 256
private def b20 : Fin 7 → ℤ := f7 (-1331) 13 0 192 141 333 320
private def a21 : Fin 7 → ℤ := f7 77 (-64) 38 (-64) 0 (-102) 0
private def a22 : Fin 7 → ℤ := f7 (-102) 0 (-141) (-38) (-141) (-77) (-179)
private def a23 : Fin 7 → ℤ := f7 (-7846) 358 218 320 218 282 179
private def a24 : Fin 7 → ℤ := f7 (-896) (-1152) (-4531) (-282) (-218) (-320) (-218)
private def b21 : Fin 7 → ℤ := f7 7347 7386 (-2330) 7296 7552 7424 7462
private def b22 : Fin 7 → ℤ := f7 17101 17190 17062 17318 17190 17229 10688
private def b23 : Fin 7 → ℤ := f7 (-17600) (-17510) (-17638) (-17382) (-17510) (-17472) (-17434)
private def b24 : Fin 7 → ℤ := f7 (-1203) 77 (-179) (-13) 0 (-102) 154
private def a25 : Fin 7 → ℤ := f7 (-17549) (-17011) (-17421) (-17958) (-17421) (-17395) (-17805)
private def a26 : Fin 7 → ℤ := f7 (-947) (-410) (-947) (-1357) (-1331) (-794) (-1331)
private def a27 : Fin 7 → ℤ := f7 794 1331 563 384 410 947 410
private def b25 : Fin 7 → ℤ := f7 13 768 0 294 154 909 691
private def b26 : Fin 7 → ℤ := f7 (-9190) (-8435) (-9203) (-8909) (-9050) (-8294) (-8512)
private def b27 : Fin 7 → ℤ := f7 (-9677) (-5837) (-6093) (-6310) (-5555) (-5696) (-5402)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a8 (xIdx s) + b1 (yIdx s) + b8 (yIdx s)
  | 3 => a14 (xIdx s) + b14 (yIdx s)
  | 4 => a22 (xIdx s) + b22 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a9 (xIdx s) + b0 (yIdx s) + b9 (yIdx s)
  | 6 => a15 (xIdx s) + a18 (xIdx s) + b15 (yIdx s) + b18 (yIdx s)
  | 8 => m3 s + a2 (xIdx s) + a6 (xIdx s) + b2 (yIdx s) + b6 (yIdx s)
  | 10 => m5 s
  | 12 => a25 (xIdx s) + b25 (yIdx s)
  | 14 => m6 s + a3 (xIdx s) + a10 (xIdx s) + a21 (xIdx s) + b3 (yIdx s) + b10 (yIdx s) + b21 (yIdx s)
  | 15 => m1 s + m7 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 22 => m13 s
  | 24 => a23 (xIdx s) + b23 (yIdx s)
  | 25 => a26 (xIdx s) + b26 (yIdx s)
  | 26 => m4 s + a4 (xIdx s) + a7 (xIdx s) + b4 (yIdx s) + b7 (yIdx s)
  | 31 => m2 s + m8 s + a13 (xIdx s) + b13 (yIdx s)
  | 33 => m10 s
  | 34 => a16 (xIdx s) + a19 (xIdx s) + a24 (xIdx s) + b16 (yIdx s) + b19 (yIdx s) + b24 (yIdx s)
  | 37 => m12 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a27 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b27 (yIdx s)
  | 45 => m14 s
  | 48 => a17 (xIdx s) + a20 (xIdx s) + b17 (yIdx s) + b20 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 7 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 3 && s.val != 28 && s.val != 35 && s.val != 20 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 21 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 14 && s.val == 44)) && (!(i.val == 34 && s.val == 21)) && (!(i.val == 34 && s.val == 44))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 32 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 64 * ((-12 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 80 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -297 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 160 * ((2 + X s0) ^ 2 + (-6 + Y s0) ^ 2) ≤ -16896 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 128 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 128 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -512 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 1011 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (38, a5, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, (-4), fun _ => 0), (26, a7, 0, fun s => 15 * s ^ 2), (2, a8, 0, fun _ => 0), (5, a9, 0, fun _ => 0), (14, a10, 0, fun _ => 0), (38, a11, 0, fun s => 32 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 3 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun _ => 0), (3, a14, (-4), fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a15, (-8), fun _ => 0), (34, a16, 0, fun _ => 0), (48, a17, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, (-8), fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun s => 70 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 7 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a21, (-8), fun _ => 0), (4, a22, 2, fun _ => 0), (24, a23, 0, fun _ => 0), (34, a24, 0, fun s => 64 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a25, 0, fun _ => 0), (25, a26, 0, fun _ => 0), (38, a27, 0, fun s => 192 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -17421 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-8), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (38, b5, 0, fun s => 16 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -20429 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, (-4), fun _ => 0), (26, b7, 0, fun s => 15 * s ^ 2), (2, b8, (-8), fun _ => 0), (5, b9, 0, fun _ => 0), (14, b10, 0, fun _ => 0), (38, b11, 0, fun s => 16 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -9261 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun _ => 0), (3, b14, 10, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 7795 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b15, 2, fun _ => 0), (34, b16, 0, fun _ => 0), (48, b17, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -15104 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, 2, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun s => 48 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 141 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b21, 0, fun _ => 0), (4, b22, (-6), fun _ => 0), (24, b23, 0, fun _ => 0), (34, b24, 0, fun s => 64 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 7387 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b25, 0, fun _ => 0), (25, b26, 0, fun _ => 0), (38, b27, 0, fun s => 192 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -13836 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2261244 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1479498 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq7 : q 7 = 3) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 20) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 21) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_14_44 : q 14 ≠ 44) (hne_34_21 : q 34 ≠ 21) (hne_34_44 : q 34 ≠ 44) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 14 && (q i).val == 44)) = true := by
      by_cases hi : i = 14
      · subst hi; have : ((q 14).val == 44) = false := beq_false_of_ne (fun e => hne_14_44 (Fin.ext e)); simp [this]
      · have : (i.val == 14) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 34 && (q i).val == 21)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 21) = false := beq_false_of_ne (fun e => hne_34_21 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 34 && (q i).val == 44)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 44) = false := beq_false_of_ne (fun e => hne_34_44 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, Bool.and_true]
  have hlink : ∀ i : Fin 49, 16 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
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
      exact ⟨fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3740742 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_8 : (m1 (q 15) + m2 (q 31)) - 64 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 0 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-12 + X (q 15) + X (q 31)) ^ 2 + (-4 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_3, Xf_48, Xf_1, Xf_0, Yf_3, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m3 (q 8) + m4 (q 26)) - 80 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -297 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m5 (q 10) - 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -16896 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_21, Xf_41, Yf_14, Yf_21, Yf_41]; linarith
  have h2d_15 : m6 (q 14) - 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 128 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -512 := by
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
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 1011 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 14) + a11 (xq 38)) - (15 * Sx q 9 ^ 2 + 32 * Sx q 3 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx1 3 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_21, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 3)) - (32 * Sx q 4 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_3, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a15 (xq 6) + a16 (xq 34) + a17 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a18 (xq 6) + a19 (xq 34) + a20 (xq 48)) - (70 * Sx q 7 ^ 2) ≤ 7 := by
    convert chainVal_zero_le_dpList xq sx4 7 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_20, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a21 (xq 14) + a22 (xq 4) + a23 (xq 24) + a24 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_28, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a25 (xq 12) + a26 (xq 25) + a27 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ -17421 := by
    convert chainVal_zero_le_dpList xq sx6 (-17421) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 38)) - (16 * Sy q 3 ^ 2) ≤ -20429 := by
    convert chainVal_zero_le_dpList yq sy0 (-20429) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_21, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 14) + b11 (yq 38)) - (15 * Sy q 9 ^ 2 + 16 * Sy q 3 ^ 2) ≤ -9261 := by
    convert chainVal_zero_le_dpList yq sy1 (-9261) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_21, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 3)) - (32 * Sy q 4 ^ 2) ≤ 7795 := by
    convert chainVal_zero_le_dpList yq sy2 7795 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_3, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b15 (yq 6) + b16 (yq 34) + b17 (yq 48)) - (0) ≤ -15104 := by
    convert chainVal_zero_le_dpList yq sy3 (-15104) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b18 (yq 6) + b19 (yq 34) + b20 (yq 48)) - (48 * Sy q 7 ^ 2) ≤ 141 := by
    convert chainVal_zero_le_dpList yq sy4 141 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_20, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b21 (yq 14) + b22 (yq 4) + b23 (yq 24) + b24 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ 7387 := by
    convert chainVal_zero_le_dpList yq sy5 7387 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_28, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b25 (yq 12) + b26 (yq 25) + b27 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ -13836 := by
    convert chainVal_zero_le_dpList yq sy6 (-13836) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 15) + m2 (q 31)) + (m3 (q 8) + m4 (q 26)) + (m5 (q 10)) + (m6 (q 14)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 14) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 3)) + (a15 (xq 6) + a16 (xq 34) + a17 (xq 48)) + (a18 (xq 6) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 14) + a22 (xq 4) + a23 (xq 24) + a24 (xq 34)) + (a25 (xq 12) + a26 (xq 25) + a27 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 14) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 3)) + (b15 (yq 6) + b16 (yq 34) + b17 (yq 48)) + (b18 (yq 6) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 14) + b22 (yq 4) + b23 (yq 24) + b24 (yq 34)) + (b25 (yq 12) + b26 (yq 25) + b27 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a8 (xq 2) + b1 (yq 2) + b8 (yq 2)) + (a14 (xq 3) + b14 (yq 3)) + (a22 (xq 4) + b22 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a9 (xq 5) + b0 (yq 5) + b9 (yq 5)) + (a15 (xq 6) + a18 (xq 6) + b15 (yq 6) + b18 (yq 6)) + 0 + (m3 (q 8) + a2 (xq 8) + a6 (xq 8) + b2 (yq 8) + b6 (yq 8)) + 0 + (m5 (q 10)) + 0 + (a25 (xq 12) + b25 (yq 12)) + 0 + (m6 (q 14) + a3 (xq 14) + a10 (xq 14) + a21 (xq 14) + b3 (yq 14) + b10 (yq 14) + b21 (yq 14)) + (m1 (q 15) + m7 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + 0 + 0 + (m13 (q 22)) + 0 + (a23 (xq 24) + b23 (yq 24)) + (a26 (xq 25) + b26 (yq 25)) + (m4 (q 26) + a4 (xq 26) + a7 (xq 26) + b4 (yq 26) + b7 (yq 26)) + 0 + 0 + 0 + 0 + (m2 (q 31) + m8 (q 31) + a13 (xq 31) + b13 (yq 31)) + 0 + (m10 (q 33)) + (a16 (xq 34) + a19 (xq 34) + a24 (xq 34) + b16 (yq 34) + b19 (yq 34) + b24 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a27 (xq 38) + b5 (yq 38) + b11 (yq 38) + b27 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m14 (q 45)) + 0 + 0 + (a17 (xq 48) + a20 (xq 48) + b17 (yq 48) + b20 (yq 48)) = _; abel
  have hbud : (32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 64 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 80 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 128 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 128 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 15 * Sx q 9 ^ 2 + 32 * Sx q 3 ^ 2 + 32 * Sx q 4 ^ 2 + 70 * Sx q 7 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 16 * Sy q 3 ^ 2 + 15 * Sy q 9 ^ 2 + 16 * Sy q 3 ^ 2 + 32 * Sy q 4 ^ 2 + 48 * Sy q 7 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 3072 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_14, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_8, h2d_9, h2d_11, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L2

namespace L3
private def U : Fin 49 → ℤ := f49 (f7 (-12372) (-6228) (-4154) (-256) (-5506) 0 1) (f7 139392 1 160000 0 267904 0 170240) (f7 0 1 (-5203) 271232 (-4718) 274560 244608) (f7 170240 6143 463104 1 13995 1 200960) (f7 (-12372) 327808 (-12372) 1 123904 8275 34033) (f7 467712 (-12372) 13997 23008 314496 (-12372) 472320) (f7 (-12372) 261248 284544 15027 (-12372) 518400 1)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 127227 0 0) (f7 0 0 57044 45588 56814 97275 0) (f7 0 57044 24916 18644 24916 56814 0) (f7 112492 45652 18644 12372 18644 45923 113702) (f7 0 58068 24916 18644 24916 58004 130203) (f7 0 98528 58068 45986 57838 98299 0) (f7 0 0 131917 114935 131143 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 157 0 0) (f7 0 0 1571 786 314 157 0) (f7 0 3143 2043 1257 786 629 0) (f7 5343 3929 2829 2043 1571 1414 1571) (f7 0 5029 3929 3143 2672 2514 2672) (f7 0 6443 5343 4557 4086 3929 0) (f7 0 0 7072 6286 5814 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 15526 0 0) (f7 0 0 11942 10406 9894 10406 0) (f7 0 (-743) 7334 5798 (-18025) 5798 0) (f7 9894 6310 3750 2214 1702 (-26354) (-1291)) (f7 0 (-22922) 1190 (-346) (-39181) (-346) 0) (f7 0 0 (-346) (-23429) (-16679) (-7562) 0) (f7 0 0 (-858) (-2394) 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 18432 0 0) (f7 0 0 14848 13312 (-1949) 13312 0) (f7 0 12800 (-43526) 8704 8192 (-17571) 0) (f7 12800 9216 (-51974) (-62173) (-49843) (-23448) 5466) (f7 0 (-20016) (-38406) (-48605) (-36275) (-15690) 2906) (f7 0 (-3005) (-16134) (-20523) (-13773) (-4656) 0) (f7 0 0 2048 512 2906 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 30887 0 0) (f7 0 0 28371 27790 27419 28563 0) (f7 0 28371 26628 26047 26628 27982 0) (f7 30695 27790 8771 0 26047 27401 27772) (f7 0 25256 26628 26047 26628 27982 26139) (f7 0 26886 26305 26886 27467 28611 0) (f7 0 0 26676 26095 25862 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 2767 0 0) (f7 0 0 599 18 599 791 0) (f7 0 (-2437) (-11351) (-20121) (-11703) 0 0) (f7 2924 18 (-19001) (-2306) (-1725) (-581) 0) (f7 0 (-2516) (-1144) (-19176) (-1144) 0 (-1633)) (f7 0 (-885) (-1466) (-1096) (-515) 840 0) (f7 0 0 (-1096) (-1677) (-3194) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 20716 0 0) (f7 0 0 21996 15596 11756 10476 0) (f7 0 24556 15596 9196 5356 4076 0) (f7 32236 20716 11756 5356 1516 236 1516) (f7 0 19436 10476 4076 236 (-1044) 236) (f7 0 20716 11756 5356 1516 236 0) (f7 0 0 15596 9196 5356 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 51200 0 0) (f7 0 0 37888 36864 37888 40960 0) (f7 0 29696 26624 25600 26624 29696 0) (f7 25600 20480 17408 16384 17408 20480 25600) (f7 0 13312 10240 9216 10240 13312 18432) (f7 0 8192 5120 4096 5120 8192 0) (f7 0 0 2048 1024 2048 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 29514 0 0) (f7 0 0 30538 27466 24394 23370 0) (f7 0 30538 (-2073) (-13808) 21322 20298 0) (f7 34634 (-9191) 22346 (-48019) 18250 19274 18250) (f7 0 26442 (-21181) (-32915) 17226 0 19274) (f7 0 19507 3651 19274 18250 23370 0) (f7 0 0 23370 22346 21322 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 59999 0 0) (f7 0 0 39817 57951 54879 53855 0) (f7 0 24111 55903 (-9597) 51807 50783 0) (f7 65119 57951 52831 49759 48735 49759 48735) (f7 0 56927 51807 48735 47711 48735 49759) (f7 0 55903 52831 49759 48735 53855 0) (f7 0 0 53855 52831 51807 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-18343) 0 0) (f7 0 0 0 1087 229 (-9127) 0) (f7 0 0 2048 3135 2277 229 0) (f7 (-1024) 1024 (-3072) (-7168) 1087 753 (-15186)) (f7 0 (-1024) 1024 3072 1087 (-961) (-21319)) (f7 0 (-883) (-1024) 1024 (-795) (-10151) 0) (f7 0 0 (-3072) (-1024) (-22259) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 4159 0 0) (f7 0 0 1882 63 2111 1971 0) (f7 0 2048 0 (-1985) (-6310) 2111 0) (f7 2383 335 0 0 0 63 2111) (f7 0 858 (-1190) (-2048) (-961) 1087 3135) (f7 0 2906 858 0 1087 3135 0) (f7 0 0 2906 2048 3135 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 2075 2650 2304 0 0) (f7 0 2241 4379 (-3045) 1563 2304 0) (f7 1051 3355 (-3045) 6171 3867 3224 920) (f7 0 1051 3355 (-3045) 1563 1280 3224) (f7 0 (-1253) 1051 3355 1280 3584 0) (f7 0 0 (-1253) (-12297) 3584 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1253 0 0) (f7 0 0 (-1280) (-3777) (-1051) 1253 0) (f7 0 (-1280) (-1563) (-18688) (-3355) (-1051) 0) (f7 (-920) (-3224) (-3867) (-26368) (-18688) (-3355) (-1051)) (f7 0 (-2304) (-11008) (-18688) (-11008) (-2241) 63) (f7 0 0 (-2304) (-2650) (-2075) 63 0) (f7 0 0 0 (-346) (-5619) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-2816) 0 0) (f7 0 0 (-3666) (-2816) (-3437) (-8186) 0) (f7 0 (-3666) (-850) 0 (-621) (-3437) 0) (f7 (-11498) (-3239) 942 (-18514) (-12882) (-4450) (-7266)) (f7 0 (-4690) (-7250) (-12882) 6 (-4627) (-17305)) (f7 0 (-7506) (-4690) (-1874) (-2810) 6 0) (f7 0 0 (-19020) (-4690) (-18246) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 7506 0 0) (f7 0 0 2810 (-711) 4690 7506 0) (f7 0 2810 (-6) (-18694) (-9990) 4690 0) (f7 7266 4450 (-18694) (-27398) (-18694) (-1046) 6055) (f7 0 3437 (-9990) (-18694) (-9990) 1849 4531) (f7 0 6253 3437 2816 3666 6482 0) (f7 0 0 2816 5632 6482 0 0)
private def a0 : Fin 7 → ℤ := f7 27599 27599 21742 27599 27599 27599 27599
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 (-20305) 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 2718 1779 (-7613) (-6319) 148 0 49
private def b1 : Fin 7 → ℤ := f7 49 0 (-49) (-99) (-148) (-198) (-247)
private def b2 : Fin 7 → ℤ := f7 297 247 (-902) 148 (-1186) 49 0
private def b3 : Fin 7 → ℤ := f7 (-8846) 99 49 0 (-49) (-99) (-148)
private def b4 : Fin 7 → ℤ := f7 49 99 49 0 (-49) (-99) (-148)
private def b5 : Fin 7 → ℤ := f7 247 198 148 99 49 0 (-49)
private def a6 : Fin 7 → ℤ := f7 (-14181) (-13648) (-14308) (-14594) (-15254) (-14721) (-15380)
private def a7 : Fin 7 → ℤ := f7 13217 16994 16335 16049 15389 15922 15262
private def a8 : Fin 7 → ℤ := f7 157 99 0 (-99) (-198) (-454) (-17563)
private def a9 : Fin 7 → ℤ := f7 0 (-256) (-874) (-1130) (-1386) (-1485) (-1584)
private def a10 : Fin 7 → ℤ := f7 454 710 454 710 454 355 256
private def a11 : Fin 7 → ℤ := f7 0 (-618) (-874) (-1130) (-1386) (-1485) (-1584)
private def b6 : Fin 7 → ℤ := f7 3156 2723 2290 2074 1641 1425 992
private def b7 : Fin 7 → ℤ := f7 433 0 (-1533) (-649) (-1082) (-1298) (-1731)
private def b8 : Fin 7 → ℤ := f7 123 251 222 193 321 0 (-620)
private def b9 : Fin 7 → ℤ := f7 (-291) (-321) (-905) (-1525) (-251) (-871) (-2399)
private def b10 : Fin 7 → ℤ := f7 210 830 246 245 900 280 (-340)
private def b11 : Fin 7 → ℤ := f7 207 (-413) (-734) (-940) (-970) (-842) (-871)
private def a12 : Fin 7 → ℤ := f7 15298 18412 10872 36380 36124 35356 35100
private def a13 : Fin 7 → ℤ := f7 4054 (-16944) 1792 1024 768 0 (-256)
private def a14 : Fin 7 → ℤ := f7 3328 1322 2304 1536 1280 298 (-7888)
private def b12 : Fin 7 → ℤ := f7 (-5893) (-4911) (-3929) (-2947) (-1964) (-982) 0
private def b13 : Fin 7 → ℤ := f7 (-3929) (-2947) (-1964) (-982) 0 982 1964
private def b14 : Fin 7 → ℤ := f7 2006 2988 3971 4953 4200 6917 (-3238)
private def a15 : Fin 7 → ℤ := f7 1817 1630 1817 1817 1817 1817 1817
private def a16 : Fin 7 → ℤ := f7 (-1817) (-1817) (-1817) (-1817) (-1817) (-1817) (-1817)
private def a17 : Fin 7 → ℤ := f7 0 (-188) 0 0 0 0 0
private def b15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 0 0 (-8314) 0 0 0 0
private def b17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-10149)
private def a18 : Fin 7 → ℤ := f7 1049 0 (-350) (-606) (-956) (-1212) (-2261)
private def a19 : Fin 7 → ℤ := f7 3054 2005 956 606 350 0 (-256)
private def a20 : Fin 7 → ℤ := f7 2867 1817 1468 1212 862 606 (-1843)
private def b18 : Fin 7 → ℤ := f7 (-705) (-271) (-433) 0 (-204) 229 (-10082)
private def b19 : Fin 7 → ℤ := f7 (-229) 204 0 433 271 705 542
private def b20 : Fin 7 → ℤ := f7 (-705) (-271) (-433) 0 (-204) (-42) 67
private def a21 : Fin 7 → ℤ := f7 32413 32194 32205 31995 32015 46162 46183
private def a22 : Fin 7 → ℤ := f7 (-15615) 398 188 199 (-20) 0 (-219)
private def a23 : Fin 7 → ℤ := f7 825 836 626 637 418 438 219
private def a24 : Fin 7 → ℤ := f7 (-418) (-637) (-626) (-836) (-825) (-1035) (-1024)
private def b21 : Fin 7 → ℤ := f7 271 (-75) (-19760) (-210) 0 (-8805) (-136)
private def b22 : Fin 7 → ℤ := f7 (-9264) 3176 2830 3040 2694 2905 2559
private def b23 : Fin 7 → ℤ := f7 (-2979) (-2769) (-3115) (-2905) (-3251) (-3040) (-3386)
private def b24 : Fin 7 → ℤ := f7 (-1400) 136 346 0 210 (-136) 75
private def a25 : Fin 7 → ℤ := f7 (-1736) (-1722) (-2464) (-2478) (-2464) (-2120) (-2106)
private def a26 : Fin 7 → ℤ := f7 (-14) 0 (-769) (-755) (-741) (-398) (-412)
private def a27 : Fin 7 → ℤ := f7 357 131 (-398) (-384) (-370) (-27) (-41)
private def b25 : Fin 7 → ℤ := f7 (-435) 346 0 (-346) (-692) 75 (-13304)
private def b26 : Fin 7 → ℤ := f7 (-163) (-509) (-855) (-1201) (-435) 346 0
private def b27 : Fin 7 → ℤ := f7 346 0 (-346) (-692) 89 855 509
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a8 (xIdx s) + b1 (yIdx s) + b8 (yIdx s)
  | 3 => a14 (xIdx s) + b14 (yIdx s)
  | 4 => a22 (xIdx s) + b22 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a9 (xIdx s) + b0 (yIdx s) + b9 (yIdx s)
  | 6 => a15 (xIdx s) + a18 (xIdx s) + b15 (yIdx s) + b18 (yIdx s)
  | 8 => m3 s + a2 (xIdx s) + a6 (xIdx s) + b2 (yIdx s) + b6 (yIdx s)
  | 10 => m5 s
  | 12 => a25 (xIdx s) + b25 (yIdx s)
  | 14 => m6 s + a3 (xIdx s) + a10 (xIdx s) + a21 (xIdx s) + b3 (yIdx s) + b10 (yIdx s) + b21 (yIdx s)
  | 15 => m1 s + m7 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 22 => m13 s
  | 24 => a23 (xIdx s) + b23 (yIdx s)
  | 25 => a26 (xIdx s) + b26 (yIdx s)
  | 26 => m4 s + a4 (xIdx s) + a7 (xIdx s) + b4 (yIdx s) + b7 (yIdx s)
  | 31 => m2 s + m8 s + a13 (xIdx s) + b13 (yIdx s)
  | 33 => m10 s
  | 34 => a16 (xIdx s) + a19 (xIdx s) + a24 (xIdx s) + b16 (yIdx s) + b19 (yIdx s) + b24 (yIdx s)
  | 37 => m12 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a27 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b27 (yIdx s)
  | 45 => m14 s
  | 48 => a17 (xIdx s) + a20 (xIdx s) + b17 (yIdx s) + b20 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 7 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 3 && s.val != 28 && s.val != 35 && s.val != 20 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 8 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 14 && s.val == 44)) && (!(i.val == 34 && s.val == 21)) && (!(i.val == 34 && s.val == 44))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 32 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 39 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 52 := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 128 * ((-12 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 145 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 26315 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 320 * ((-2 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ -1044 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 256 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 256 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 71081 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 512 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 1088 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 576 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 704 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-14), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (38, a5, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 27599 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, (-4), fun _ => 0), (26, a7, 0, fun s => 46 * s ^ 2), (2, a8, (-4), fun _ => 0), (5, a9, 0, fun _ => 0), (14, a10, 0, fun _ => 0), (38, a11, 0, fun s => 64 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 12 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun _ => 0), (3, a14, (-4), fun s => 64 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 37148 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a15, (-8), fun _ => 0), (34, a16, 0, fun _ => 0), (48, a17, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, (-8), fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun s => 87 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 7 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a21, (-8), fun _ => 0), (4, a22, 2, fun _ => 0), (24, a23, 0, fun _ => 0), (34, a24, 0, fun s => 128 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 46183 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a25, 0, fun _ => 0), (25, a26, 0, fun _ => 0), (38, a27, 0, fun s => 384 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -2504 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 24 * s ^ 2), (2, b1, (-6), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (38, b5, 0, fun s => 12 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 74 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, (-4), fun _ => 0), (26, b7, 0, fun s => 46 * s ^ 2), (2, b8, (-6), fun _ => 0), (5, b9, 0, fun _ => 0), (14, b10, 0, fun _ => 0), (38, b11, 0, fun s => 51 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 817 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun _ => 0), (3, b14, 10, fun s => 64 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 1 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b15, 2, fun _ => 0), (34, b16, 0, fun _ => 0), (48, b17, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, 2, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun s => 108 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 2 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b21, 0, fun _ => 0), (4, b22, (-6), fun _ => 0), (24, b23, 0, fun _ => 0), (34, b24, 0, fun s => 128 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b25, 0, fun _ => 0), (25, b26, 0, fun _ => 0), (38, b27, 0, fun s => 384 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 5134488 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1985176 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq7 : q 7 = 3) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 20) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 8) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_14_44 : q 14 ≠ 44) (hne_34_21 : q 34 ≠ 21) (hne_34_44 : q 34 ≠ 44) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 14 && (q i).val == 44)) = true := by
      by_cases hi : i = 14
      · subst hi; have : ((q 14).val == 44) = false := beq_false_of_ne (fun e => hne_14_44 (Fin.ext e)); simp [this]
      · have : (i.val == 14) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 34 && (q i).val == 21)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 21) = false := beq_false_of_ne (fun e => hne_34_21 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 34 && (q i).val == 44)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 44) = false := beq_false_of_ne (fun e => hne_34_44 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, Bool.and_true]
  have hlink : ∀ i : Fin 49, 32 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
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
      exact ⟨fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 32 * (∑ i : Fin 49, W i * R (q i)) ≤ 7119664 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 32 * W i * R (q i)) = 32 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 39 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 52 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_8 : (m1 (q 15) + m2 (q 31)) - 128 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 0 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-12 + X (q 15) + X (q 31)) ^ 2 + (-4 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_3, Xf_48, Xf_1, Xf_0, Yf_3, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m3 (q 8) + m4 (q 26)) - 145 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 26315 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m5 (q 10) - 320 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -1044 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_8, Xf_41, Yf_14, Yf_8, Yf_41]; linarith
  have h2d_15 : m6 (q 14) - 256 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 256 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 71081 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 512 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 1088 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 38)) - (0) ≤ 27599 := by
    convert chainVal_zero_le_dpList xq sx0 27599 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 14) + a11 (xq 38)) - (46 * Sx q 9 ^ 2 + 64 * Sx q 3 ^ 2) ≤ 12 := by
    convert chainVal_zero_le_dpList xq sx1 12 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_8, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 3)) - (64 * Sx q 4 ^ 2) ≤ 37148 := by
    convert chainVal_zero_le_dpList xq sx2 37148 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_3, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a15 (xq 6) + a16 (xq 34) + a17 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a18 (xq 6) + a19 (xq 34) + a20 (xq 48)) - (87 * Sx q 7 ^ 2) ≤ 7 := by
    convert chainVal_zero_le_dpList xq sx4 7 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_20, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a21 (xq 14) + a22 (xq 4) + a23 (xq 24) + a24 (xq 34)) - (128 * Sx q 5 ^ 2) ≤ 46183 := by
    convert chainVal_zero_le_dpList xq sx5 46183 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_28, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a25 (xq 12) + a26 (xq 25) + a27 (xq 38)) - (384 * Sx q 13 ^ 2) ≤ -2504 := by
    convert chainVal_zero_le_dpList xq sx6 (-2504) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 38)) - (24 * Sy q 6 ^ 2 + 12 * Sy q 3 ^ 2) ≤ 74 := by
    convert chainVal_zero_le_dpList yq sy0 74 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, Sy_3, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_8, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 14) + b11 (yq 38)) - (46 * Sy q 9 ^ 2 + 51 * Sy q 3 ^ 2) ≤ 817 := by
    convert chainVal_zero_le_dpList yq sy1 817 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_8, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 3)) - (64 * Sy q 4 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy2 1 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_3, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b15 (yq 6) + b16 (yq 34) + b17 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b18 (yq 6) + b19 (yq 34) + b20 (yq 48)) - (108 * Sy q 7 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList yq sy4 2 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_20, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b21 (yq 14) + b22 (yq 4) + b23 (yq 24) + b24 (yq 34)) - (128 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy5 1 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_28, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b25 (yq 12) + b26 (yq 25) + b27 (yq 38)) - (384 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 15) + m2 (q 31)) + (m3 (q 8) + m4 (q 26)) + (m5 (q 10)) + (m6 (q 14)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 14) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 3)) + (a15 (xq 6) + a16 (xq 34) + a17 (xq 48)) + (a18 (xq 6) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 14) + a22 (xq 4) + a23 (xq 24) + a24 (xq 34)) + (a25 (xq 12) + a26 (xq 25) + a27 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 14) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 3)) + (b15 (yq 6) + b16 (yq 34) + b17 (yq 48)) + (b18 (yq 6) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 14) + b22 (yq 4) + b23 (yq 24) + b24 (yq 34)) + (b25 (yq 12) + b26 (yq 25) + b27 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a8 (xq 2) + b1 (yq 2) + b8 (yq 2)) + (a14 (xq 3) + b14 (yq 3)) + (a22 (xq 4) + b22 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a9 (xq 5) + b0 (yq 5) + b9 (yq 5)) + (a15 (xq 6) + a18 (xq 6) + b15 (yq 6) + b18 (yq 6)) + 0 + (m3 (q 8) + a2 (xq 8) + a6 (xq 8) + b2 (yq 8) + b6 (yq 8)) + 0 + (m5 (q 10)) + 0 + (a25 (xq 12) + b25 (yq 12)) + 0 + (m6 (q 14) + a3 (xq 14) + a10 (xq 14) + a21 (xq 14) + b3 (yq 14) + b10 (yq 14) + b21 (yq 14)) + (m1 (q 15) + m7 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + 0 + 0 + (m13 (q 22)) + 0 + (a23 (xq 24) + b23 (yq 24)) + (a26 (xq 25) + b26 (yq 25)) + (m4 (q 26) + a4 (xq 26) + a7 (xq 26) + b4 (yq 26) + b7 (yq 26)) + 0 + 0 + 0 + 0 + (m2 (q 31) + m8 (q 31) + a13 (xq 31) + b13 (yq 31)) + 0 + (m10 (q 33)) + (a16 (xq 34) + a19 (xq 34) + a24 (xq 34) + b16 (yq 34) + b19 (yq 34) + b24 (yq 34)) + 0 + 0 + (m12 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a27 (xq 38) + b5 (yq 38) + b11 (yq 38) + b27 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m14 (q 45)) + 0 + 0 + (a17 (xq 48) + a20 (xq 48) + b17 (yq 48) + b20 (yq 48)) = _; abel
  have hbud : (39 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 128 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 145 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 320 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 256 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 256 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 512 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 46 * Sx q 9 ^ 2 + 64 * Sx q 3 ^ 2 + 64 * Sx q 4 ^ 2 + 87 * Sx q 7 ^ 2 + 128 * Sx q 5 ^ 2 + 384 * Sx q 13 ^ 2 + 24 * Sy q 6 ^ 2 + 12 * Sy q 3 ^ 2 + 46 * Sy q 9 ^ 2 + 51 * Sy q 3 ^ 2 + 64 * Sy q 4 ^ 2 + 108 * Sy q 7 ^ 2 + 128 * Sy q 5 ^ 2 + 384 * Sy q 13 ^ 2) + 6144 ≤ 32 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_14, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sx q 6), sq_nonneg (Sy q 6), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_8, h2d_9, h2d_11, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L3

namespace L4
private def U : Fin 49 → ℤ := f49 (f7 (-2937) (-2169) (-1881) (-1486) (-1635) 1 1) (f7 17424 1 20000 (-1881) 33488 0 21280) (f7 1 1 (-2169) 33904 (-3331) 34320 30576) (f7 21280 (-1145) 57888 (-1443) 1487 429 25120) (f7 (-2937) 40976 (-2937) 1 1 (-121) 0) (f7 58464 (-2937) 487 1 39312 (-2937) 59040) (f7 (-2937) 32656 35568 1095 (-2937) 64800 0)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 17625 0 0) (f7 0 13486 8532 7140 8521 13753 0) (f7 0 8542 4505 3721 4505 8521 0) (f7 15401 7097 3721 2937 3721 7097 15710) (f7 0 8670 4505 3721 4505 8628 18094) (f7 0 13604 8649 7097 8638 13582 0) (f7 0 0 17988 15572 17668 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 32 0 0) (f7 0 544 320 160 64 32 0) (f7 0 640 416 256 160 128 0) (f7 1088 800 576 416 320 288 320) (f7 0 1024 800 640 544 512 544) (f7 0 1312 1088 928 832 800 0) (f7 0 0 1440 1280 1184 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 4587 0 0) (f7 0 4459 4139 (-875) 3883 3947 0) (f7 0 3861 (-245) (-1301) 459 3371 0) (f7 3477 3285 3093 2923 2859 0 2955) (f7 0 2709 2645 2581 2539 693 2795) (f7 0 1493 (-288) 2261 427 2411 0) (f7 0 0 1877 1941 2133 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 8882 0 0) (f7 0 5138 8434 8242 8178 6279 0) (f7 0 8156 7858 7666 2055 7666 0) (f7 7772 7580 39 7218 743 4295 7410) (f7 0 7004 6940 423 2183 4988 7090) (f7 0 5788 4007 3719 4722 6706 0) (f7 0 0 6172 6236 6428 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 363 0 0) (f7 0 544 272 181 91 181 0) (f7 0 272 (-1099) (-91) 0 91 0) (f7 613 181 (-91) (-181) (-91) 181 5) (f7 0 251 0 (-91) 0 272 96) (f7 0 341 91 0 91 363 0) (f7 0 0 256 165 75 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 379 0 0) (f7 0 283 181 91 107 16 0) (f7 0 (-96) (-1371) (-181) (-1381) (-75) 0) (f7 448 91 (-181) (-3355) (-181) 16 (-160)) (f7 0 85 (-1061) (-181) (-91) 181 (-69)) (f7 0 176 0 (-91) 0 272 0) (f7 0 0 91 0 91 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 309 469 640 480 320 0) (f7 0 459 320 480 512 672 0) (f7 (-704) 491 0 192 352 512 672) (f7 0 331 224 (-416) 512 672 (-1973)) (f7 0 (-331) 352 512 363 (-309) 0) (f7 0 0 (-1867) 0 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-43) 0 0) (f7 0 (-363) (-203) (-43) 85 (-21) 0) (f7 0 (-203) (-43) 117 (-21) (-181) 0) (f7 (-203) (-1088) (-203) (-171) (-11) (-1099) 11) (f7 0 (-203) (-2379) (-3531) (-2389) 0 160) (f7 0 149 (-11) (-1099) (-11) 160 0) (f7 0 0 469 309 (-53) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 6400 0 0) (f7 0 5120 4736 4608 4736 5120 0) (f7 0 3712 3328 3200 3328 3712 0) (f7 3200 2560 2176 2048 2176 2560 3200) (f7 0 1664 1280 1152 1280 1664 2304) (f7 0 1024 640 512 640 1024 0) (f7 0 0 256 128 256 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1152 0 0) (f7 0 (-1184) (-3029) 896 512 384 0) (f7 0 128 1152 512 128 0 0) (f7 3072 1920 (-6325) (-7851) 0 (-128) (-256)) (f7 0 2048 1152 512 (-4523) 0 (-128)) (f7 0 1920 1536 896 512 384 0) (f7 0 0 1664 1536 1408 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-384) 0 0) (f7 0 896 (-4565) (-5461) (-4619) (-1152) 0) (f7 0 (-4107) (-6891) (-8395) (-1408) (-1536) 0) (f7 (-1045) (-4309) (-512) (-9387) (-1536) (-1664) (-1792)) (f7 0 (-2955) (-5845) (-1024) (-1408) (-1536) (-1664)) (f7 0 384 0 (-640) (-1024) (-1152) 0) (f7 0 0 128 0 (-128) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-128) 0 0) (f7 0 (-139) 117 256 128 0 0) (f7 0 107 363 (-256) 256 128 0) (f7 (-1568) 256 512 1280 512 256 (-1877)) (f7 0 0 256 (-256) 267 21 (-2965)) (f7 0 (-256) 0 256 11 (-1045) 0) (f7 0 0 (-2859) 0 (-2539) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 256 0 0) (f7 0 235 (-11) (-256) 0 256 0) (f7 0 (-21) (-1024) (-1920) (-1024) 0 0) (f7 0 (-256) (-1024) (-2816) (-1920) (-256) 0) (f7 0 (-128) (-1024) (-1920) (-768) (-107) 149) (f7 0 0 (-128) (-256) (-117) 139 0) (f7 0 0 128 0 139 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 1323 0 0) (f7 0 1312 1600 1803 1611 1323 0) (f7 0 1589 1547 2037 1899 1611 0) (f7 171 1749 971 395 971 1675 (-139)) (f7 0 1461 1749 971 1781 1504 (-1163)) (f7 0 608 1483 1771 1493 1216 0) (f7 0 0 (-1056) 0 (-736) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-21) (-299) (-576) (-288) 0 0) (f7 0 (-309) (-1504) (-2464) (-1504) (-267) 0) (f7 (-192) (-608) (-2464) (-3424) (-267) (-555) (-267)) (f7 0 (-416) (-1504) (-2464) (-1504) (-395) (-107)) (f7 0 (-128) (-416) (-608) (-405) (-117) 0) (f7 0 0 (-128) (-320) (-715) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 171 0 0) (f7 0 (-299) 53 (-43) 75 (-277) 0) (f7 0 53 405 0 0 75 0) (f7 (-43) 309 0 0 0 0 (-352)) (f7 0 (-43) (-384) 0 (-384) (-43) (-2069)) (f7 0 (-555) (-43) 0 (-53) (-395) 0) (f7 0 0 (-1963) (-43) (-1643) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 0 395 0 0) (f7 0 395 (-267) (-747) (-256) 395 0) (f7 0 43 (-1856) (-2944) (-1856) 43 0) (f7 352 (-704) (-2944) (-4032) (-2944) (-309) 43) (f7 0 (-75) (-1856) (-2944) (-1856) (-53) 299) (f7 0 277 (-75) (-704) (-53) 299 0) (f7 0 0 (-171) 181 299 0 0)
private def a0 : Fin 7 → ℤ := f7 5 0 (-667) (-299) (-16) (-21) (-27)
private def a1 : Fin 7 → ℤ := f7 5 (-64) (-5) (-11) (-16) (-21) (-2021)
private def a2 : Fin 7 → ℤ := f7 53 48 43 37 (-245) 27 21
private def a3 : Fin 7 → ℤ := f7 32 27 21 16 11 5 0
private def a4 : Fin 7 → ℤ := f7 (-5) (-11) (-16) (-21) (-325) (-32) (-37)
private def a5 : Fin 7 → ℤ := f7 5 0 (-5) (-11) (-16) (-21) (-27)
private def a6 : Fin 7 → ℤ := f7 27 21 16 11 5 0 (-5)
private def b0 : Fin 7 → ℤ := f7 3497 3502 2644 2414 3518 3524 3518
private def b1 : Fin 7 → ℤ := f7 (-21) (-16) (-11) (-5) (-11) (-5) 0
private def b2 : Fin 7 → ℤ := f7 (-5) 0 (-5) 0 5 11 16
private def b3 : Fin 7 → ℤ := f7 (-37) (-32) (-27) (-21) (-16) (-21) (-16)
private def b4 : Fin 7 → ℤ := f7 16 21 16 21 27 32 37
private def b5 : Fin 7 → ℤ := f7 (-69) (-32) (-27) (-21) (-16) (-21) (-27)
private def b6 : Fin 7 → ℤ := f7 0 (-5) 0 5 11 16 11
private def a7 : Fin 7 → ℤ := f7 194 194 194 194 194 204 204
private def a8 : Fin 7 → ℤ := f7 (-11) (-11) (-11) (-11) (-11) 0 0
private def a9 : Fin 7 → ℤ := f7 (-11) (-5) (-11) (-5) 0 (-5) 0
private def a10 : Fin 7 → ℤ := f7 0 5 0 5 (-949) 5 11
private def a11 : Fin 7 → ℤ := f7 (-11) (-5) (-11) (-5) (-11) (-5) 0
private def a12 : Fin 7 → ℤ := f7 0 (-5) 0 (-5) 0 5 0
private def a13 : Fin 7 → ℤ := f7 (-16) 0 (-5) 0 (-5) 0 5
private def b7 : Fin 7 → ℤ := f7 32 32 (-85) 21 21 21 21
private def b8 : Fin 7 → ℤ := f7 11 11 0 0 0 0 0
private def b9 : Fin 7 → ℤ := f7 (-5) 0 (-5) 0 (-5) (-11) (-16)
private def b10 : Fin 7 → ℤ := f7 (-1820) (-1826) (-1820) (-1826) (-1820) (-1826) (-1831)
private def b11 : Fin 7 → ℤ := f7 5 0 5 0 5 (-11) (-5)
private def b12 : Fin 7 → ℤ := f7 1607 1783 1788 1783 1788 1783 1778
private def b13 : Fin 7 → ℤ := f7 11 5 0 5 0 5 0
private def a14 : Fin 7 → ℤ := f7 (-2283) 160 (-2571) 32 0 (-96) (-128)
private def a15 : Fin 7 → ℤ := f7 (-2283) 160 128 32 0 (-96) (-128)
private def a16 : Fin 7 → ℤ := f7 384 107 256 160 128 (-11) (-171)
private def b14 : Fin 7 → ℤ := f7 1479 1639 1799 1959 2119 2279 2439
private def b15 : Fin 7 → ℤ := f7 (-1280) (-1120) (-960) (-800) (-640) (-480) (-320)
private def b16 : Fin 7 → ℤ := f7 288 448 608 768 619 1088 1120
private def a17 : Fin 7 → ℤ := f7 395 107 11 0 0 (-11) (-299)
private def a18 : Fin 7 → ℤ := f7 0 (-11) (-299) (-395) (-405) (-405) (-416)
private def a19 : Fin 7 → ℤ := f7 491 203 107 96 0 85 (-1109)
private def b17 : Fin 7 → ℤ := f7 1454 1454 1454 1454 1454 1454 185
private def b18 : Fin 7 → ℤ := f7 0 0 (-1077) 0 0 0 0
private def b19 : Fin 7 → ℤ := f7 (-1454) (-1454) (-1454) (-1454) (-1454) (-1454) (-1454)
private def a20 : Fin 7 → ℤ := f7 (-2802) (-2802) (-2802) (-2802) (-2802) (-2802) (-2802)
private def a21 : Fin 7 → ℤ := f7 2770 2802 2802 2802 2802 2802 2802
private def a22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b20 : Fin 7 → ℤ := f7 (-21) 75 (-11) 85 0 96 11
private def b21 : Fin 7 → ℤ := f7 (-96) 0 (-85) 11 (-75) 21 (-64)
private def b22 : Fin 7 → ℤ := f7 (-395) 85 0 96 11 107 11
private def a23 : Fin 7 → ℤ := f7 4412 562 (-761) 4519 2162 4562 4626
private def a24 : Fin 7 → ℤ := f7 (-2389) (-85) (-107) (-43) (-21) 0 64
private def a25 : Fin 7 → ℤ := f7 (-299) (-235) (-256) (-192) (-171) (-149) (-85)
private def a26 : Fin 7 → ℤ := f7 0 192 171 235 256 277 341
private def b23 : Fin 7 → ℤ := f7 21 0 (-2549) 0 21 0 21
private def b24 : Fin 7 → ℤ := f7 (-1483) 21 0 21 0 21 0
private def b25 : Fin 7 → ℤ := f7 (-43) (-21) (-43) (-21) (-43) (-21) (-1835)
private def b26 : Fin 7 → ℤ := f7 (-341) (-21) 0 (-21) 0 (-21) 0
private def a27 : Fin 7 → ℤ := f7 (-1774) (-1721) (-1785) (-1785) (-1732) (-1678) (-1678)
private def a28 : Fin 7 → ℤ := f7 (-96) (-43) (-107) (-107) (-53) 0 0
private def a29 : Fin 7 → ℤ := f7 43 107 43 43 96 149 149
private def b27 : Fin 7 → ℤ := f7 (-1376) 267 144 21 0 128 5
private def b28 : Fin 7 → ℤ := f7 (-956) (-978) (-1100) (-1223) (-1244) (-1116) (-1239)
private def b29 : Fin 7 → ℤ := f7 1383 1362 1239 1116 1031 1223 1100
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a16 (xIdx s) + b16 (yIdx s)
  | 4 => a24 (xIdx s) + b24 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a17 (xIdx s) + a20 (xIdx s) + b17 (yIdx s) + b20 (yIdx s)
  | 8 => m3 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 10 => m5 s
  | 12 => a27 (xIdx s) + b27 (yIdx s)
  | 14 => m7 s + a3 (xIdx s) + a11 (xIdx s) + a23 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b23 (yIdx s)
  | 15 => m1 s + m8 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 22 => m14 s
  | 24 => a25 (xIdx s) + b25 (yIdx s)
  | 25 => a28 (xIdx s) + b28 (yIdx s)
  | 26 => m4 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m2 s + m9 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m6 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m11 s
  | 34 => a18 (xIdx s) + a21 (xIdx s) + a26 (xIdx s) + b18 (yIdx s) + b21 (yIdx s) + b26 (yIdx s)
  | 37 => m13 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a29 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b29 (yIdx s)
  | 45 => m15 s
  | 48 => a19 (xIdx s) + a22 (xIdx s) + b19 (yIdx s) + b22 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 7 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 3 && s.val != 28 && s.val != 35 && s.val != 20 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 14 && s.val == 44)) && (!(i.val == 32 && s.val == 3)) && (!(i.val == 32 && s.val == 8)) && (!(i.val == 32 && s.val == 21)) && (!(i.val == 34 && s.val == 21)) && (!(i.val == 34 && s.val == 44))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 8 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 16 * ((-12 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 8711 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 22 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 112 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 40 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 310 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m7 s0 - 32 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 32 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -256 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 1195 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun s => 1 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 3 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 1 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 1 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 197 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun _ => 0), (3, a16, (-4), fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a17, (-8), fun _ => 0), (34, a18, 0, fun _ => 0), (48, a19, 0, fun s => 24 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -320 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a20, (-8), fun _ => 0), (34, a21, 0, fun _ => 0), (48, a22, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a23, (-8), fun _ => 0), (4, a24, 2, fun _ => 0), (24, a25, 0, fun _ => 0), (34, a26, 0, fun s => 16 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 4627 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a27, 0, fun _ => 0), (25, a28, 0, fun _ => 0), (38, a29, 0, fun s => 48 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -1678 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun s => 1 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 3521 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 1 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun s => 1 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 3 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun _ => 0), (3, b16, 10, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 1799 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b17, 2, fun _ => 0), (34, b18, 0, fun _ => 0), (48, b19, 0, fun _ => 0)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b20, 2, fun _ => 0), (34, b21, 0, fun _ => 0), (48, b22, 0, fun s => 24 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 97 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b23, 0, fun _ => 0), (4, b24, (-6), fun _ => 0), (24, b25, 0, fun _ => 0), (34, b26, 0, fun s => 16 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 0 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b27, 0, fun _ => 0), (25, b28, 0, fun _ => 0), (38, b29, 0, fun s => 48 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 267 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 591782 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 305456 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq7 : q 7 = 3) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 20) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_14_44 : q 14 ≠ 44) (hne_32_3 : q 32 ≠ 3) (hne_32_8 : q 32 ≠ 8) (hne_32_21 : q 32 ≠ 21) (hne_34_21 : q 34 ≠ 21) (hne_34_44 : q 34 ≠ 44) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 14 && (q i).val == 44)) = true := by
      by_cases hi : i = 14
      · subst hi; have : ((q 14).val == 44) = false := beq_false_of_ne (fun e => hne_14_44 (Fin.ext e)); simp [this]
      · have : (i.val == 14) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 32 && (q i).val == 3)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 3) = false := beq_false_of_ne (fun e => hne_32_3 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 32 && (q i).val == 8)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 8) = false := beq_false_of_ne (fun e => hne_32_8 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 32 && (q i).val == 21)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 21) = false := beq_false_of_ne (fun e => hne_32_21 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc5 : (!(i.val == 34 && (q i).val == 21)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 21) = false := beq_false_of_ne (fun e => hne_34_21 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc6 : (!(i.val == 34 && (q i).val == 44)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 44) = false := beq_false_of_ne (fun e => hne_34_44 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, hc5, hc6, Bool.and_true]
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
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
      exact ⟨fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 897238 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_8 : (m1 (q 15) + m2 (q 31)) - 16 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 8711 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-12 + X (q 15) + X (q 31)) ^ 2 + (-4 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_3, Xf_48, Xf_1, Xf_0, Yf_3, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m3 (q 8) + m4 (q 26)) - 22 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 112 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : (m5 (q 10) + m6 (q 32)) - 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 310 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_15 : m7 (q 14) - 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 32 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -256 := by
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
  have h2d_19 : (m12 (q 18) + m13 (q 37)) - 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 1195 := by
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
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (1 * Sx q 3 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx0 3 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (1 * Sx q 9 ^ 2 + 1 * Sx q 3 ^ 2) ≤ 197 := by
    convert chainVal_zero_le_dpList xq sx1 197 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) - (8 * Sx q 4 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_3, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a17 (xq 6) + a18 (xq 34) + a19 (xq 48)) - (24 * Sx q 7 ^ 2) ≤ -320 := by
    convert chainVal_zero_le_dpList xq sx3 (-320) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_20, Xf_5, Xf_2, Xf_42]; ring
  have hcx_4 : (a20 (xq 6) + a21 (xq 34) + a22 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a23 (xq 14) + a24 (xq 4) + a25 (xq 24) + a26 (xq 34)) - (16 * Sx q 5 ^ 2) ≤ 4627 := by
    convert chainVal_zero_le_dpList xq sx5 4627 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_28, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a27 (xq 12) + a28 (xq 25) + a29 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ -1678 := by
    convert chainVal_zero_le_dpList xq sx6 (-1678) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (1 * Sy q 3 ^ 2) ≤ 3521 := by
    convert chainVal_zero_le_dpList yq sy0 3521 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (1 * Sy q 9 ^ 2 + 1 * Sy q 3 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList yq sy1 3 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) - (8 * Sy q 4 ^ 2) ≤ 1799 := by
    convert chainVal_zero_le_dpList yq sy2 1799 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_3, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b17 (yq 6) + b18 (yq 34) + b19 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq]; ring
  have hcy_4 : (b20 (yq 6) + b21 (yq 34) + b22 (yq 48)) - (24 * Sy q 7 ^ 2) ≤ 97 := by
    convert chainVal_zero_le_dpList yq sy4 97 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_20, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b23 (yq 14) + b24 (yq 4) + b25 (yq 24) + b26 (yq 34)) - (16 * Sy q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy5 0 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_28, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b27 (yq 12) + b28 (yq 25) + b29 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ 267 := by
    convert chainVal_zero_le_dpList yq sy6 267 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 15) + m2 (q 31)) + (m3 (q 8) + m4 (q 26)) + (m5 (q 10) + m6 (q 32)) + (m7 (q 14)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) + (a17 (xq 6) + a18 (xq 34) + a19 (xq 48)) + (a20 (xq 6) + a21 (xq 34) + a22 (xq 48)) + (a23 (xq 14) + a24 (xq 4) + a25 (xq 24) + a26 (xq 34)) + (a27 (xq 12) + a28 (xq 25) + a29 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) + (b17 (yq 6) + b18 (yq 34) + b19 (yq 48)) + (b20 (yq 6) + b21 (yq 34) + b22 (yq 48)) + (b23 (yq 14) + b24 (yq 4) + b25 (yq 24) + b26 (yq 34)) + (b27 (yq 12) + b28 (yq 25) + b29 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a16 (xq 3) + b16 (yq 3)) + (a24 (xq 4) + b24 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a17 (xq 6) + a20 (xq 6) + b17 (yq 6) + b20 (yq 6)) + 0 + (m3 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + 0 + (m5 (q 10)) + 0 + (a27 (xq 12) + b27 (yq 12)) + 0 + (m7 (q 14) + a3 (xq 14) + a11 (xq 14) + a23 (xq 14) + b3 (yq 14) + b11 (yq 14) + b23 (yq 14)) + (m1 (q 15) + m8 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + 0 + 0 + (m14 (q 22)) + 0 + (a25 (xq 24) + b25 (yq 24)) + (a28 (xq 25) + b28 (yq 25)) + (m4 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m2 (q 31) + m9 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m6 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m11 (q 33)) + (a18 (xq 34) + a21 (xq 34) + a26 (xq 34) + b18 (yq 34) + b21 (yq 34) + b26 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a29 (xq 38) + b6 (yq 38) + b13 (yq 38) + b29 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m15 (q 45)) + 0 + 0 + (a19 (xq 48) + a22 (xq 48) + b19 (yq 48) + b22 (yq 48)) = _; abel
  have hbud : (8 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 16 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 22 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 32 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 1 * Sx q 3 ^ 2 + 1 * Sx q 9 ^ 2 + 1 * Sx q 3 ^ 2 + 8 * Sx q 4 ^ 2 + 24 * Sx q 7 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 1 * Sy q 3 ^ 2 + 1 * Sy q 9 ^ 2 + 1 * Sy q 3 ^ 2 + 8 * Sy q 4 ^ 2 + 24 * Sy q 7 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 768 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_14, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_8, h2d_9, h2d_11, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L4

namespace L5
private def U : Fin 49 → ℤ := f49 (f7 (-5860) (-4324) (-2827) (-1828) (-3383) 0 1) (f7 30976 878 40000 (-2404) 66976 1 42560) (f7 0 1 (-4836) 67808 (-3108) 68640 61152) (f7 42560 (-2046) 115776 0 603 0 50240) (f7 (-5860) 81952 (-5860) 1 3175 334 1) (f7 116928 (-5860) (-114) 2562 78624 (-5860) 118080) (f7 (-5860) 65312 71136 1871 (-5860) 129600 0)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 30841 34905 0 0) (f7 0 0 17106 14180 16978 27195 0) (f7 0 17284 8996 7428 8996 16978 0) (f7 31122 14358 7428 5860 7428 14146 30939) (f7 0 17284 8996 7428 8996 16978 34987) (f7 0 27411 17284 14231 17156 27198 0) (f7 0 0 34899 31120 35155 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 256 64 0 0) (f7 0 0 640 320 128 64 0) (f7 0 1280 832 512 320 256 0) (f7 2176 1600 1152 832 640 576 640) (f7 0 2048 1600 1280 1088 1024 1088) (f7 0 2624 2176 1856 1664 1600 0) (f7 0 0 2880 2560 2368 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 8844 8204 0 0) (f7 0 0 8588 7692 (-757) 6668 0) (f7 0 8844 7692 (-9638) 6156 (-122) 0) (f7 8850 (-3008) (-9510) (-11923) 5516 (-1610) 5004) (f7 0 7058 6418 5772 5132 (-122) 4620) (f7 0 3435 128 0 0 3430 0) (f7 0 0 5394 4724 4882 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 15592 14952 0 0) (f7 0 0 4250 14440 13800 13416 0) (f7 0 15592 (-478) 13544 668 12520 0) (f7 9222 14701 13800 12904 (-2084) 11880 11752) (f7 0 6069 924 12520 1136 6625 11368) (f7 0 10183 6876 5481 6748 10178 0) (f7 0 0 12141 11472 11629 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 507 340 0 0) (f7 0 0 507 (-1093) (-161) 0 0) (f7 0 (-473) 6 (-161) (-328) (-167) 0) (f7 957 340 (-161) (-328) (-4754) (-328) 51) (f7 0 289 6 (-161) (-328) (-161) 218) (f7 0 122 (-133) 6 173 340 0) (f7 0 0 122 173 6 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 501 334 0 0) (f7 0 0 (-826) 0 (-167) (-334) 0) (f7 0 167 (-334) (-501) (-334) (-501) 0) (f7 (-615) (-1537) (-501) (-668) (-501) (-334) (-283)) (f7 0 (-380) (-547) (-5053) (-2994) (-167) (-450)) (f7 0 (-213) (-667) (-213) 167 0 0) (f7 0 0 (-213) (-161) 0 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1102) (-782) 0 0) (f7 0 0 (-462) (-142) (-334) (-654) 0) (f7 0 (-640) (-142) 818 (-896) (-334) 0) (f7 (-640) (-320) (-462) (-142) 178 (-14) (-334)) (f7 0 (-640) (-782) (-462) 498 306 626) (f7 0 (-2223) (-640) (-320) 640 1138 0) (f7 0 0 (-320) 0 960 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 (-320) 640 0 0) (f7 0 0 (-498) (-178) 782 640 0) (f7 0 14 (-178) (-6646) (-4342) 320 0) (f7 654 334 (-6628) (-818) (-6628) 462 960) (f7 0 654 (-178) (-498) (-178) 782 1280) (f7 0 974 654 (-1730) 782 1102 0) (f7 0 0 1102 1422 1742 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 12544 12800 0 0) (f7 0 0 9472 9216 9472 10240 0) (f7 0 7424 6656 6400 6656 7424 0) (f7 6400 5120 4352 4096 4352 5120 6400) (f7 0 3328 2560 2304 2560 3328 4608) (f7 0 2048 1280 1024 1280 2048 0) (f7 0 0 512 256 512 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 (-4509) (-3507) 0 0) (f7 0 0 2571 (-9375) 701 467 0) (f7 0 2571 1402 701 0 (-234) 0) (f7 2571 1402 701 0 (-234) (-467) (-234)) (f7 0 701 0 (-234) (-11212) (-234) 0) (f7 0 467 (-234) (-467) (-234) 0 0) (f7 0 0 0 (-234) 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 (-4509) 1870 0 0) (f7 0 0 2571 1402 701 (-3235) 0) (f7 0 2571 1402 701 0 (-234) 0) (f7 2571 1402 (-15862) (-18079) (-234) (-7210) (-234)) (f7 0 701 0 (-14710) (-467) (-234) 0) (f7 0 467 (-234) (-467) (-234) 0 0) (f7 0 0 0 (-234) 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 512 306 0 0) (f7 0 0 690 1024 818 (-1623) 0) (f7 0 512 1024 1637 1330 818 0) (f7 (-2958) 846 1358 1870 1637 1252 (-2775)) (f7 0 512 1024 0 1125 818 1330) (f7 0 (-1839) 512 973 640 (-1626) 0) (f7 0 0 (-4143) (-2956) (-4399) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-461) 0 0 0) (f7 0 0 (-640) (-973) (-512) 0 0) (f7 0 (-818) (-1125) (-4402) (-1024) (-512) 0) (f7 (-818) (-1252) (-4402) (-1125) (-1358) (-846) (-334)) (f7 0 (-818) (-1330) (-4402) (-1125) (-512) 0) (f7 0 (-306) (-818) (-1125) (-690) (-178) 0) (f7 0 0 (-306) (-512) (-1888) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 (-576) (-846) 0 0) (f7 0 0 (-398) 0 (-270) (-846) 0) (f7 0 (-576) 0 (-1600) 306 (-270) 0) (f7 (-3534) 0 0 2304 (-1600) 0 (-576)) (f7 0 (-576) 0 576 128 (-270) 0) (f7 0 (-823) (-576) (-89) (-448) (-2330) 0) (f7 0 0 (-1152) (-665) (-89) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 665 1152 0 0) (f7 0 0 448 0 576 823 0) (f7 0 270 (-1152) (-3826) (-1152) 576 0) (f7 576 (-292) (-3826) (-5746) (-3826) 0 576) (f7 0 270 (-1152) (-3826) (-1906) 576 7) (f7 0 846 270 0 398 974 0) (f7 0 0 846 576 974 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2011) (-671) 0 0) (f7 0 0 (-180) (-230) 33 (-671) 0) (f7 0 (-180) 524 (-2406) (-998) 33 0) (f7 (-886) (-408) (-180) (-3814) (-52) 0 (-704)) (f7 0 (-358) 346 (-2406) (-756) (-52) (-3181)) (f7 0 (-886) (-182) (-281) (-52) 652 0) (f7 0 0 (-3093) (-985) (-3349) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 985 886 0 0) (f7 0 0 52 (-1074) 182 886 0) (f7 0 52 756 (-5554) (-3378) 358 0) (f7 704 0 (-5554) (-7730) 180 408 886) (f7 0 (-33) (-3378) (-5554) (-3378) (-128) 582) (f7 0 671 (-33) 230 180 884 0) (f7 0 0 671 705 884 0 0)
private def a0 : Fin 7 → ℤ := f7 4094 4094 4094 4094 4094 4094 4094
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 (-163) 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 (-2447) 0
private def a4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b1 : Fin 7 → ℤ := f7 0 (-213) 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 (-94) 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 (-332) 168 59 0 (-109) (-168) (-278)
private def a8 : Fin 7 → ℤ := f7 (-324) 505 396 337 228 168 59
private def a9 : Fin 7 → ℤ := f7 103 (-34) 34 0 (-34) (-85) (-119)
private def a10 : Fin 7 → ℤ := f7 (-343) (-377) (-428) (-462) (-496) (-531) (-565)
private def a11 : Fin 7 → ℤ := f7 532 498 464 429 411 377 343
private def a12 : Fin 7 → ℤ := f7 0 (-34) (-85) (-103) (-154) (-188) (-222)
private def a13 : Fin 7 → ℤ := f7 222 103 52 103 52 34 0
private def b7 : Fin 7 → ℤ := f7 250 175 (-100) 75 0 175 100
private def b8 : Fin 7 → ℤ := f7 1125 1050 975 950 875 1050 975
private def b9 : Fin 7 → ℤ := f7 (-950) (-950) (-950) (-950) (-950) (-950) (-950)
private def b10 : Fin 7 → ℤ := f7 0 0 (-2102) 0 0 0 (-363)
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 6584 6063 6149 6063 6149 6063 6149
private def a15 : Fin 7 → ℤ := f7 457 (-64) 22 (-64) 22 (-64) 22
private def a16 : Fin 7 → ℤ := f7 (-1333) 178 64 (-114) 64 0 (-1612)
private def b14 : Fin 7 → ℤ := f7 (-470) (-256) (-42) 0 214 429 643
private def b15 : Fin 7 → ℤ := f7 (-1091) (-877) (-662) (-621) (-406) (-192) 22
private def b16 : Fin 7 → ℤ := f7 (-320) 0 64 256 192 306 370
private def a17 : Fin 7 → ℤ := f7 (-2215) 0 0 0 0 0 (-2138)
private def a18 : Fin 7 → ℤ := f7 2724 2724 433 2724 2724 2724 2724
private def a19 : Fin 7 → ℤ := f7 (-2724) (-2724) (-2724) (-2724) (-2724) (-2724) (-2724)
private def b17 : Fin 7 → ℤ := f7 (-178) 14 0 141 128 320 306
private def b18 : Fin 7 → ℤ := f7 (-178) 14 0 192 94 320 306
private def b19 : Fin 7 → ℤ := f7 (-562) 14 0 141 128 320 128
private def a20 : Fin 7 → ℤ := f7 165 178 (-14) 0 (-14) 0 (-192)
private def a21 : Fin 7 → ℤ := f7 159 0 14 (-178) (-165) (-178) (-165)
private def a22 : Fin 7 → ℤ := f7 (-2050) 178 (-14) 0 (-14) 0 (-1344)
private def b20 : Fin 7 → ℤ := f7 (-2724) (-2724) (-2724) (-2724) (-2724) (-2724) (-2724)
private def b21 : Fin 7 → ℤ := f7 2724 2724 2724 2724 2724 2724 2724
private def b22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a23 : Fin 7 → ℤ := f7 (-64) (-81) (-99) (-97) (-115) (-112) 0
private def a24 : Fin 7 → ℤ := f7 (-3028) 33 (-95) 18 0 (-18) (-35)
private def a25 : Fin 7 → ℤ := f7 (-27) 86 (-42) 70 53 35 18
private def a26 : Fin 7 → ℤ := f7 (-35) (-472) (-70) (-88) (-86) (-104) 9
private def b23 : Fin 7 → ℤ := f7 9011 8820 6179 8983 9111 9032 9160
private def b24 : Fin 7 → ℤ := f7 (-3276) 0 (-78) 50 (-28) 100 21
private def b25 : Fin 7 → ℤ := f7 (-3564) (-3436) (-3514) (-3386) (-3464) (-3336) (-4385)
private def b26 : Fin 7 → ℤ := f7 (-718) (-78) (-156) (-28) 100 21 149
private def a27 : Fin 7 → ℤ := f7 (-7) 0 (-123) (-117) (-178) (-51) (-3340)
private def a28 : Fin 7 → ℤ := f7 (-7) 0 (-123) (-117) (-130) (-3) (-126)
private def a29 : Fin 7 → ℤ := f7 181 51 126 3 (-267) 117 123
private def b27 : Fin 7 → ℤ := f7 (-3471) (-3362) (-3365) (-3300) (-3378) (-3149) (-3227)
private def b28 : Fin 7 → ℤ := f7 (-216) (-106) (-109) (-45) (-123) 106 28
private def b29 : Fin 7 → ℤ := f7 (-93) (-171) (-106) (-109) 0 42 106
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a16 (xIdx s) + b16 (yIdx s)
  | 4 => a24 (xIdx s) + b24 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a17 (xIdx s) + a20 (xIdx s) + b17 (yIdx s) + b20 (yIdx s)
  | 8 => m3 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 10 => m5 s
  | 12 => a27 (xIdx s) + b27 (yIdx s)
  | 14 => m7 s + a3 (xIdx s) + a11 (xIdx s) + a23 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b23 (yIdx s)
  | 15 => m1 s + m8 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m10 s
  | 18 => m12 s
  | 22 => m14 s
  | 24 => a25 (xIdx s) + b25 (yIdx s)
  | 25 => a28 (xIdx s) + b28 (yIdx s)
  | 26 => m4 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m2 s + m9 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m6 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m11 s
  | 34 => a18 (xIdx s) + a21 (xIdx s) + a26 (xIdx s) + b18 (yIdx s) + b21 (yIdx s) + b26 (yIdx s)
  | 37 => m13 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a29 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b29 (yIdx s)
  | 45 => m15 s
  | 48 => a19 (xIdx s) + a22 (xIdx s) + b19 (yIdx s) + b22 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 7 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 8 && s.val != 28 && s.val != 35 && s.val != 20 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 14 && s.val == 44)) && (!(i.val == 32 && s.val == 3)) && (!(i.val == 34 && s.val == 21)) && (!(i.val == 34 && s.val == 44))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 16 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 32 * ((-10 + X s0 + X s1) ^ 2 + (-8 + Y s0 + Y s1) ^ 2) ≤ 16122 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 41 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -313 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 80 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m7 s0 - 64 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 58 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -445 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 4094 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 6 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 12 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 173 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 5 * s ^ 2), (3, a16, (-2), fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 6170 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a17, (-8), fun _ => 0), (34, a18, 0, fun _ => 0), (48, a19, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a20, (-8), fun _ => 0), (34, a21, 0, fun _ => 0), (48, a22, 0, fun s => 48 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -178 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a23, (-8), fun _ => 0), (4, a24, 2, fun _ => 0), (24, a25, 0, fun _ => 0), (34, a26, 0, fun s => 32 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a27, 0, fun _ => 0), (25, a28, 0, fun _ => 0), (38, a29, 0, fun s => 96 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 6 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 179 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 5 * s ^ 2), (3, b16, 6, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -39 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b17, 2, fun _ => 0), (34, b18, 0, fun _ => 0), (48, b19, 0, fun s => 48 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 334 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b20, 2, fun _ => 0), (34, b21, 0, fun _ => 0), (48, b22, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b23, 0, fun _ => 0), (4, b24, (-6), fun _ => 0), (24, b25, 0, fun _ => 0), (34, b26, 0, fun s => 32 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 5797 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b27, 0, fun _ => 0), (25, b28, 0, fun _ => 0), (38, b29, 0, fun s => 96 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -3364 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1191858 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 611291 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq7 : q 7 = 8) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 20) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_14_44 : q 14 ≠ 44) (hne_32_3 : q 32 ≠ 3) (hne_34_21 : q 34 ≠ 21) (hne_34_44 : q 34 ≠ 44) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 14 && (q i).val == 44)) = true := by
      by_cases hi : i = 14
      · subst hi; have : ((q 14).val == 44) = false := beq_false_of_ne (fun e => hne_14_44 (Fin.ext e)); simp [this]
      · have : (i.val == 14) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 32 && (q i).val == 3)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 3) = false := beq_false_of_ne (fun e => hne_32_3 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 34 && (q i).val == 21)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 21) = false := beq_false_of_ne (fun e => hne_34_21 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 34 && (q i).val == 44)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 44) = false := beq_false_of_ne (fun e => hne_34_44 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, Bool.and_true]
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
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
      exact ⟨fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1803149 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_8 : (m1 (q 15) + m2 (q 31)) - 32 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 16122 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-10 + X (q 15) + X (q 31)) ^ 2 + (-8 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_8, Xf_48, Xf_1, Xf_0, Yf_8, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m3 (q 8) + m4 (q 26)) - 41 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -313 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : (m5 (q 10) + m6 (q 32)) - 80 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_15 : m7 (q 14) - 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m8 (q 15) + m9 (q 31)) - 58 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -445 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m10 (q 16) + m11 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m12 (q 18) + m13 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m14 (q 22) + m15 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (0) ≤ 4094 := by
    convert chainVal_zero_le_dpList xq sx0 4094 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (6 * Sx q 9 ^ 2 + 12 * Sx q 3 ^ 2) ≤ 173 := by
    convert chainVal_zero_le_dpList xq sx1 173 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) - (5 * Sx q 16 ^ 2 + 16 * Sx q 4 ^ 2) ≤ 6170 := by
    convert chainVal_zero_le_dpList xq sx2 6170 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_8, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a17 (xq 6) + a18 (xq 34) + a19 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a20 (xq 6) + a21 (xq 34) + a22 (xq 48)) - (48 * Sx q 7 ^ 2) ≤ -178 := by
    convert chainVal_zero_le_dpList xq sx4 (-178) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_20, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a23 (xq 14) + a24 (xq 4) + a25 (xq 24) + a26 (xq 34)) - (32 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_28, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a27 (xq 12) + a28 (xq 25) + a29 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (6 * Sy q 9 ^ 2) ≤ 179 := by
    convert chainVal_zero_le_dpList yq sy1 179 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_43, Yf_6, Yf_7]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) - (5 * Sy q 16 ^ 2 + 16 * Sy q 4 ^ 2) ≤ -39 := by
    convert chainVal_zero_le_dpList yq sy2 (-39) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_8, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b17 (yq 6) + b18 (yq 34) + b19 (yq 48)) - (48 * Sy q 7 ^ 2) ≤ 334 := by
    convert chainVal_zero_le_dpList yq sy3 334 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_20, Yf_5, Yf_2, Yf_42]; ring
  have hcy_4 : (b20 (yq 6) + b21 (yq 34) + b22 (yq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b23 (yq 14) + b24 (yq 4) + b25 (yq 24) + b26 (yq 34)) - (32 * Sy q 5 ^ 2) ≤ 5797 := by
    convert chainVal_zero_le_dpList yq sy5 5797 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_28, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b27 (yq 12) + b28 (yq 25) + b29 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ -3364 := by
    convert chainVal_zero_le_dpList yq sy6 (-3364) dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 15) + m2 (q 31)) + (m3 (q 8) + m4 (q 26)) + (m5 (q 10) + m6 (q 32)) + (m7 (q 14)) + (m8 (q 15) + m9 (q 31)) + (m10 (q 16) + m11 (q 33)) + (m12 (q 18) + m13 (q 37)) + (m14 (q 22) + m15 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 3)) + (a17 (xq 6) + a18 (xq 34) + a19 (xq 48)) + (a20 (xq 6) + a21 (xq 34) + a22 (xq 48)) + (a23 (xq 14) + a24 (xq 4) + a25 (xq 24) + a26 (xq 34)) + (a27 (xq 12) + a28 (xq 25) + a29 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 3)) + (b17 (yq 6) + b18 (yq 34) + b19 (yq 48)) + (b20 (yq 6) + b21 (yq 34) + b22 (yq 48)) + (b23 (yq 14) + b24 (yq 4) + b25 (yq 24) + b26 (yq 34)) + (b27 (yq 12) + b28 (yq 25) + b29 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a16 (xq 3) + b16 (yq 3)) + (a24 (xq 4) + b24 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a17 (xq 6) + a20 (xq 6) + b17 (yq 6) + b20 (yq 6)) + 0 + (m3 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + 0 + (m5 (q 10)) + 0 + (a27 (xq 12) + b27 (yq 12)) + 0 + (m7 (q 14) + a3 (xq 14) + a11 (xq 14) + a23 (xq 14) + b3 (yq 14) + b11 (yq 14) + b23 (yq 14)) + (m1 (q 15) + m8 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m10 (q 16)) + 0 + (m12 (q 18)) + 0 + 0 + 0 + (m14 (q 22)) + 0 + (a25 (xq 24) + b25 (yq 24)) + (a28 (xq 25) + b28 (yq 25)) + (m4 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m2 (q 31) + m9 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m6 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m11 (q 33)) + (a18 (xq 34) + a21 (xq 34) + a26 (xq 34) + b18 (yq 34) + b21 (yq 34) + b26 (yq 34)) + 0 + 0 + (m13 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a29 (xq 38) + b6 (yq 38) + b13 (yq 38) + b29 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m15 (q 45)) + 0 + 0 + (a19 (xq 48) + a22 (xq 48) + b19 (yq 48) + b22 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 32 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 41 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 80 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 64 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 58 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 6 * Sx q 9 ^ 2 + 12 * Sx q 3 ^ 2 + 5 * Sx q 16 ^ 2 + 16 * Sx q 4 ^ 2 + 48 * Sx q 7 ^ 2 + 32 * Sx q 5 ^ 2 + 96 * Sx q 13 ^ 2 + 6 * Sy q 9 ^ 2 + 5 * Sy q 16 ^ 2 + 16 * Sy q 4 ^ 2 + 48 * Sy q 7 ^ 2 + 32 * Sy q 5 ^ 2 + 96 * Sy q 13 ^ 2) + 1536 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_14, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_8, h2d_9, h2d_11, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L5

namespace L6
private def U : Fin 49 → ℤ := f49 (f7 (-3852) (-3084) 0 (-1701) 0 0 0) (f7 1006 1 20000 (-2309) 33488 0 21280) (f7 0 1 (-2949) 33904 (-1899) 34320 30576) (f7 21280 (-1992) 57888 1 (-520) 1 25120) (f7 (-3852) 40976 (-3852) 4393 926 (-1109) 1) (f7 58464 (-3852) (-1518) 0 39312 (-3852) 59040) (f7 (-3852) 32656 35568 146 (-3852) 64800 (-2104))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 16220 18207 0 0) (f7 0 14402 9429 7964 9375 14357 0) (f7 0 9429 5420 4636 5420 9384 0) (f7 16364 8005 4636 3852 4636 7999 16351) (f7 0 9554 5420 4636 5420 9509 18389) (f7 0 14597 9564 8076 9509 14482 0) (f7 0 0 18280 16578 18728 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 278 341 0 0) (f7 0 75 182 91 67 158 0) (f7 0 182 (-91) (-182) (-91) 0 0) (f7 547 91 (-182) (-274) (-182) (-91) 0) (f7 0 61 (-1240) (-182) (-984) 0 91) (f7 0 (-30) (-122) (-30) 61 152 0) (f7 0 0 (-98) (-189) (-98) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 530 438 0 0) (f7 0 554 (-168) 189 165 256 0) (f7 0 280 (-1290) (-85) 6 98 0) (f7 18 67 (-85) (-176) (-85) 6 98) (f7 0 (-24) (-1414) (-85) 6 98 (-138)) (f7 0 67 (-24) 67 158 250 0) (f7 0 0 0 (-91) 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 (-266) (-1658) 0 0) (f7 0 (-160) 54 214 54 (-106) 0) (f7 0 0 160 640 (-262) 45 0) (f7 (-1238) 35 (-902) (-1542) (-902) 80 (-1226)) (f7 0 (-125) (-160) (-902) (-160) (-80) 80) (f7 0 26 (-134) 26 0 (-781) 0) (f7 0 0 26 (-1453) 480 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 (-160) 134 0 0) (f7 0 80 160 0 160 125 0) (f7 0 (-80) (-320) 160 (-320) (-35) 0) (f7 115 (-1206) (-3645) (-640) (-480) 0 160) (f7 0 106 (-2461) (-3613) (-320) 106 320) (f7 0 266 106 (-1222) 106 266 0) (f7 0 0 586 426 (-246) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 6272 6400 0 0) (f7 0 5120 4736 4608 4736 5120 0) (f7 0 3712 3328 3200 3328 3712 0) (f7 3200 2560 2176 2048 2176 2560 3200) (f7 0 1664 1280 1152 1280 1664 2304) (f7 0 1024 640 512 640 1024 0) (f7 0 0 256 128 256 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 670 552 0 0) (f7 0 16 355 (-2344) (-1565) 315 0) (f7 0 197 (-3149) 39 79 197 0) (f7 197 (-3272) (-6959) (-7917) (-6511) 0 197) (f7 0 (-2685) (-237) (-276) (-5160) (-118) 237) (f7 0 (-158) (-2550) (-315) (-276) (-158) 0) (f7 0 0 (-237) (-276) (-237) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 473 355 0 0) (f7 0 (-258) 158 (-2652) 158 118 0) (f7 0 (-299) (-118) (-158) (-2898) 0 0) (f7 (-131) (-197) (-7157) (-355) (-6709) (-197) 0) (f7 0 (-315) (-434) (-6796) (-434) (-315) 39) (f7 0 (-355) (-2748) (-513) (-2245) (-355) 0) (f7 0 0 (-434) (-473) (-434) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1606) (-2298) 0 0) (f7 0 (-1085) 0 246 54 (-202) 0) (f7 0 0 256 502 301 45 0) (f7 (-1750) 131 0 0 (-390) 134 134) (f7 0 (-125) 122 (-80) 176 (-80) (-2480)) (f7 0 (-1280) (-134) 122 (-80) (-147) 0) (f7 0 0 (-390) (-134) 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 134 390 0 0) (f7 0 147 80 (-122) 134 381 0) (f7 0 80 (-950) 80 (-122) 125 0) (f7 (-134) (-176) (-1846) (-2742) 0 (-131) (-122)) (f7 0 (-45) (-950) (-1846) (-950) 0 (-480)) (f7 0 202 (-54) (-246) 0 256 0) (f7 0 0 202 (-349) (-819) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 (-864) (-2707) 0 0) (f7 0 (-1622) (-730) (-576) (-675) (-1578) 0) (f7 0 (-730) (-442) (-1376) (-800) (-685) 0) (f7 (-864) (-576) (-1376) 576 (-1376) (-576) (-864)) (f7 0 (-854) (-576) (-1376) (-522) (-810) (-2890)) (f7 0 (-1114) (-864) (-736) (-810) (-1702) 0) (f7 0 0 (-2781) (-2438) (-3229) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 1024 1152 0 0) (f7 0 1098 810 576 864 1114 0) (f7 0 810 0 (-288) 0 854 0) (f7 864 576 (-288) (-2333) (-288) 576 864) (f7 0 685 0 (-288) 0 730 1018) (f7 0 963 675 576 730 1018 0) (f7 0 0 963 864 230 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-125) (-1334) 0 0) (f7 0 (-506) 3 227 58 (-294) 0) (f7 0 3 355 (-1155) (-451) 58 0) (f7 (-352) 0 352 (-1859) 58 13 (-966)) (f7 0 (-122) 230 582 (-451) (-77) (-1517)) (f7 0 (-474) (-122) (-131) (-77) (-586) 0) (f7 0 0 (-474) (-483) (-131) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 483 474 0 0) (f7 0 429 77 (-230) 122 474 0) (f7 0 (-214) (-1821) (-2909) (-1821) (-170) 0) (f7 339 (-662) (-2909) (-3997) (-2909) 0 352) (f7 0 (-339) 294 (-2909) (-1821) (-3) 186) (f7 0 294 (-349) (-733) (-3) 349 0) (f7 0 0 294 125 349 0 0)
private def a0 : Fin 7 → ℤ := f7 1099 1131 942 1102 1326 1614 1966
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 (-394) (-394) (-394) (-394) (-644) (-394) (-394)
private def a3 : Fin 7 → ℤ := f7 886 886 886 886 886 (-145) 886
private def a4 : Fin 7 → ℤ := f7 (-492) (-492) (-661) (-492) (-492) (-492) (-492)
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 800 512 288 128 32 0 32
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 (-22) 0 (-259) 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 (-154) 72 (-125) 27 0 (-18) (-45)
private def a8 : Fin 7 → ℤ := f7 99 72 45 27 0 (-18) (-45)
private def a9 : Fin 7 → ℤ := f7 (-2786) (-2799) (-2821) (-2834) (-2847) (-2879) (-4933)
private def a10 : Fin 7 → ℤ := f7 22 0 (-646) (-61) (-93) (-106) (-138)
private def a11 : Fin 7 → ℤ := f7 2706 2802 2794 2786 2778 2770 2757
private def a12 : Fin 7 → ℤ := f7 93 80 40 19 (-13) (-35) (-48)
private def a13 : Fin 7 → ℤ := f7 93 61 29 0 (-22) (-35) (-48)
private def b7 : Fin 7 → ℤ := f7 67 53 38 34 19 14 0
private def b8 : Fin 7 → ℤ := f7 67 53 38 34 (-240) 14 0
private def b9 : Fin 7 → ℤ := f7 19 19 19 19 19 19 0
private def b10 : Fin 7 → ℤ := f7 0 0 0 (-45) 0 0 0
private def b11 : Fin 7 → ℤ := f7 (-67) (-67) (-67) (-67) (-67) (-67) (-77)
private def b12 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 (-267) (-918) (-2787) (-512) (-328) (-569) 0
private def a15 : Fin 7 → ℤ := f7 149 (-424) (-2370) (-96) 89 (-153) 416
private def a16 : Fin 7 → ℤ := f7 349 64 (-32) 64 160 384 616
private def a17 : Fin 7 → ℤ := f7 (-160) 0 32 (-61) (-93) (-61) (-973)
private def b14 : Fin 7 → ℤ := f7 4962 5059 5156 4578 4708 4805 4902
private def b15 : Fin 7 → ℤ := f7 351 448 545 0 97 194 291
private def b16 : Fin 7 → ℤ := f7 (-9) (-297) (-457) (-564) (-201) 61 424
private def b17 : Fin 7 → ℤ := f7 (-160) 0 32 64 160 192 (-32)
private def a18 : Fin 7 → ℤ := f7 746 352 374 342 250 218 (-61)
private def a19 : Fin 7 → ℤ := f7 38 278 0 (-93) (-125) (-218) (-250)
private def a20 : Fin 7 → ℤ := f7 403 125 32 0 (-93) (-125) (-403)
private def b18 : Fin 7 → ℤ := f7 (-86) (-54) (-32) 0 22 54 77
private def b19 : Fin 7 → ℤ := f7 (-32) 0 22 54 77 109 131
private def b20 : Fin 7 → ℤ := f7 (-109) (-77) (-54) (-22) 0 (-32) (-1142)
private def b21 : Fin 7 → ℤ := f7 (-2469) (-2469) (-2469) (-2469) (-2469) (-2469) (-2469)
private def b22 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b23 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a21 : Fin 7 → ℤ := f7 115 51 77 (-2845) (-1723) (-26) 0
private def a22 : Fin 7 → ℤ := f7 (-2368) (-2342) (-2406) (-2381) (-2445) (-2419) (-4157)
private def a23 : Fin 7 → ℤ := f7 77 102 38 64 0 26 (-1712)
private def a24 : Fin 7 → ℤ := f7 2419 2355 2381 2317 2342 2278 2304
private def b24 : Fin 7 → ℤ := f7 (-6) 3 (-1456) 22 0 10 3
private def b25 : Fin 7 → ℤ := f7 (-194) (-184) (-207) (-181) (-204) (-178) (-200)
private def b26 : Fin 7 → ℤ := f7 (-2639) (-2629) (-2652) (-2626) (-2648) (-2623) (-2645)
private def b27 : Fin 7 → ℤ := f7 (-412) (-402) (-1487) (-399) (-421) (-396) (-418)
private def a25 : Fin 7 → ℤ := f7 (-2527) (-2546) (-2661) (-2680) (-2700) (-2658) (-2690)
private def a26 : Fin 7 → ℤ := f7 134 115 0 (-19) (-51) (-10) (-29)
private def a27 : Fin 7 → ℤ := f7 115 0 (-192) (-51) (-70) (-29) (-48)
private def b28 : Fin 7 → ℤ := f7 (-1443) 115 0 22 0 160 45
private def b29 : Fin 7 → ℤ := f7 (-128) (-45) (-160) (-138) (-160) 0 (-115)
private def b30 : Fin 7 → ℤ := f7 536 513 536 420 366 558 580
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a9 (xIdx s) + b1 (yIdx s) + b9 (yIdx s)
  | 3 => a17 (xIdx s) + b17 (yIdx s)
  | 4 => a22 (xIdx s) + b25 (yIdx s)
  | 5 => a0 (xIdx s) + a10 (xIdx s) + b0 (yIdx s) + b10 (yIdx s)
  | 6 => a18 (xIdx s) + b18 (yIdx s) + b21 (yIdx s)
  | 7 => a16 (xIdx s) + b16 (yIdx s)
  | 8 => m0 s + a2 (xIdx s) + a7 (xIdx s) + b2 (yIdx s) + b7 (yIdx s)
  | 10 => m2 s
  | 12 => a25 (xIdx s) + b28 (yIdx s)
  | 14 => m4 s + a3 (xIdx s) + a11 (xIdx s) + a21 (xIdx s) + b3 (yIdx s) + b11 (yIdx s) + b24 (yIdx s)
  | 15 => m5 s + a14 (xIdx s) + b14 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 22 => m11 s
  | 24 => a23 (xIdx s) + b26 (yIdx s)
  | 25 => a26 (xIdx s) + b29 (yIdx s)
  | 26 => m1 s + a4 (xIdx s) + a8 (xIdx s) + b4 (yIdx s) + b8 (yIdx s)
  | 31 => m6 s + a15 (xIdx s) + b15 (yIdx s)
  | 32 => m3 s + a5 (xIdx s) + a12 (xIdx s) + b5 (yIdx s) + b12 (yIdx s)
  | 33 => m8 s
  | 34 => a19 (xIdx s) + a24 (xIdx s) + b19 (yIdx s) + b22 (yIdx s) + b27 (yIdx s)
  | 37 => m10 s
  | 38 => a6 (xIdx s) + a13 (xIdx s) + a27 (xIdx s) + b6 (yIdx s) + b13 (yIdx s) + b30 (yIdx s)
  | 45 => m12 s
  | 48 => a20 (xIdx s) + b20 (yIdx s) + b23 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 9 && i.val != 11 && i.val != 13 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 28 && s.val != 35 && s.val != 20 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 7 && s.val == 3)) && (!(i.val == 7 && s.val == 8)) && (!(i.val == 14 && s.val == 44)) && (!(i.val == 32 && s.val == 3)) && (!(i.val == 34 && s.val == 21)) && (!(i.val == 34 && s.val == 44))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 22 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 5 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 40 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_15_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 32 * ((-8 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 9 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -190 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun s => 8 * s ^ 2), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (14, a3, 0, fun _ => 0), (26, a4, 0, fun _ => 0), (32, a5, 0, fun _ => 0), (38, a6, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 1099 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a7, (-4), fun _ => 0), (26, a8, 0, fun s => 1 * s ^ 2), (2, a9, 0, fun _ => 0), (5, a10, 0, fun _ => 0), (14, a11, 0, fun _ => 0), (32, a12, 0, fun _ => 0), (38, a13, 0, fun s => 8 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 2 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a14, (-6), fun _ => 0), (31, a15, 0, fun s => 22 * s ^ 2), (7, a16, 0, fun s => 16 * s ^ 2), (3, a17, 2, fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 5 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a18, (-8), fun _ => 0), (34, a19, 0, fun _ => 0), (48, a20, 0, fun s => 23 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 3 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, a21, (-8), fun _ => 0), (4, a22, 2, fun _ => 0), (24, a23, 0, fun _ => 0), (34, a24, 0, fun s => 16 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 1 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a25, 0, fun _ => 0), (25, a26, 0, fun _ => 0), (38, a27, 0, fun s => 48 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -2594 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 8 * s ^ 2), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (14, b3, 0, fun _ => 0), (26, b4, 0, fun _ => 0), (32, b5, 0, fun _ => 0), (38, b6, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b7, (-4), fun _ => 0), (26, b8, 0, fun s => 1 * s ^ 2), (2, b9, (-2), fun _ => 0), (5, b10, 0, fun _ => 0), (14, b11, 0, fun _ => 0), (32, b12, 0, fun _ => 0), (38, b13, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 4 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b14, (-6), fun _ => 0), (31, b15, 0, fun s => 22 * s ^ 2), (7, b16, 2, fun s => 16 * s ^ 2), (3, b17, 8, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 4806 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b18, 2, fun _ => 0), (34, b19, 0, fun _ => 0), (48, b20, 0, fun s => 8 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b21, 2, fun _ => 0), (34, b22, 0, fun _ => 0), (48, b23, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ -2469 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(14, b24, 0, fun _ => 0), (4, b25, (-6), fun _ => 0), (24, b26, 0, fun _ => 0), (34, b27, 0, fun s => 16 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -3203 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b28, 0, fun _ => 0), (25, b29, 0, fun _ => 0), (38, b30, 0, fun s => 48 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 536 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 568999 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 348828 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 20) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_7_3 : q 7 ≠ 3) (hne_7_8 : q 7 ≠ 8) (hne_14_44 : q 14 ≠ 44) (hne_32_3 : q 32 ≠ 3) (hne_34_21 : q 34 ≠ 21) (hne_34_44 : q 34 ≠ 44) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 7 && (q i).val == 3)) = true := by
      by_cases hi : i = 7
      · subst hi; have : ((q 7).val == 3) = false := beq_false_of_ne (fun e => hne_7_3 (Fin.ext e)); simp [this]
      · have : (i.val == 7) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 7 && (q i).val == 8)) = true := by
      by_cases hi : i = 7
      · subst hi; have : ((q 7).val == 8) = false := beq_false_of_ne (fun e => hne_7_8 (Fin.ext e)); simp [this]
      · have : (i.val == 7) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 14 && (q i).val == 44)) = true := by
      by_cases hi : i = 14
      · subst hi; have : ((q 14).val == 44) = false := beq_false_of_ne (fun e => hne_14_44 (Fin.ext e)); simp [this]
      · have : (i.val == 14) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 32 && (q i).val == 3)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 3) = false := beq_false_of_ne (fun e => hne_32_3 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc5 : (!(i.val == 34 && (q i).val == 21)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 21) = false := beq_false_of_ne (fun e => hne_34_21 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc6 : (!(i.val == 34 && (q i).val == 44)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 44) = false := beq_false_of_ne (fun e => hne_34_44 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, hc5, hc6, Bool.and_true]
  have hlink : ∀ i : Fin 49, 4 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
      exact ⟨fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 917827 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 22 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 5 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : (m2 (q 10) + m3 (q 32)) - 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_15 : m4 (q 14) - 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) ≤ 0 := by
    have hb := b2_15_ok (q 14) (hokS 14 (by decide))
    rw [Sx_15, Sy_15, hq29, hq44, Xf_13, Xf_7, Yf_13, Yf_7]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 9 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -190 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m7 (q 16) + m8 (q 33)) - 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m9 (q 18) + m10 (q 37)) - 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m11 (q 22) + m12 (q 45)) - 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) - (8 * Sx q 6 ^ 2) ≤ 1099 := by
    convert chainVal_zero_le_dpList xq sx0 1099 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0]; ring
  have hcx_1 : (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) - (1 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx1 2 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) - (22 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList xq sx2 5 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a18 (xq 6) + a19 (xq 34) + a20 (xq 48)) - (23 * Sx q 7 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx3 3 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_20, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a21 (xq 14) + a22 (xq 4) + a23 (xq 24) + a24 (xq 34)) - (16 * Sx q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx5 1 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq19, hq29, hq39, hq44, Xf_28, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a25 (xq 12) + a26 (xq 25) + a27 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ -2594 := by
    convert chainVal_zero_le_dpList xq sx6 (-2594) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) - (8 * Sy q 6 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) - (1 * Sy q 9 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy1 4 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_43, Yf_6, Yf_7]; ring
  have hcy_2 : (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) - (22 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2) ≤ 4806 := by
    convert chainVal_zero_le_dpList yq sy2 4806 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b18 (yq 6) + b19 (yq 34) + b20 (yq 48)) - (8 * Sy q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_20, Yf_5, Yf_2, Yf_42]; ring
  have hcy_4 : (b21 (yq 6) + b22 (yq 34) + b23 (yq 48)) - (0) ≤ -2469 := by
    convert chainVal_zero_le_dpList yq sy4 (-2469) dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq]; ring
  have hcy_5 : (b24 (yq 14) + b25 (yq 4) + b26 (yq 24) + b27 (yq 34)) - (16 * Sy q 5 ^ 2) ≤ -3203 := by
    convert chainVal_zero_le_dpList yq sy5 (-3203) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq19, hq29, hq39, hq44, Yf_28, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b28 (yq 12) + b29 (yq 25) + b30 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ 536 := by
    convert chainVal_zero_le_dpList yq sy6 536 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 10) + m3 (q 32)) + (m4 (q 14)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 14) + a4 (xq 26) + a5 (xq 32) + a6 (xq 38)) + (a7 (xq 8) + a8 (xq 26) + a9 (xq 2) + a10 (xq 5) + a11 (xq 14) + a12 (xq 32) + a13 (xq 38)) + (a14 (xq 15) + a15 (xq 31) + a16 (xq 7) + a17 (xq 3)) + (a18 (xq 6) + a19 (xq 34) + a20 (xq 48)) + (a21 (xq 14) + a22 (xq 4) + a23 (xq 24) + a24 (xq 34)) + (a25 (xq 12) + a26 (xq 25) + a27 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 14) + b4 (yq 26) + b5 (yq 32) + b6 (yq 38)) + (b7 (yq 8) + b8 (yq 26) + b9 (yq 2) + b10 (yq 5) + b11 (yq 14) + b12 (yq 32) + b13 (yq 38)) + (b14 (yq 15) + b15 (yq 31) + b16 (yq 7) + b17 (yq 3)) + (b18 (yq 6) + b19 (yq 34) + b20 (yq 48)) + (b21 (yq 6) + b22 (yq 34) + b23 (yq 48)) + (b24 (yq 14) + b25 (yq 4) + b26 (yq 24) + b27 (yq 34)) + (b28 (yq 12) + b29 (yq 25) + b30 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a9 (xq 2) + b1 (yq 2) + b9 (yq 2)) + (a17 (xq 3) + b17 (yq 3)) + (a22 (xq 4) + b25 (yq 4)) + (a0 (xq 5) + a10 (xq 5) + b0 (yq 5) + b10 (yq 5)) + (a18 (xq 6) + b18 (yq 6) + b21 (yq 6)) + (a16 (xq 7) + b16 (yq 7)) + (m0 (q 8) + a2 (xq 8) + a7 (xq 8) + b2 (yq 8) + b7 (yq 8)) + 0 + (m2 (q 10)) + 0 + (a25 (xq 12) + b28 (yq 12)) + 0 + (m4 (q 14) + a3 (xq 14) + a11 (xq 14) + a21 (xq 14) + b3 (yq 14) + b11 (yq 14) + b24 (yq 14)) + (m5 (q 15) + a14 (xq 15) + b14 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + 0 + (m11 (q 22)) + 0 + (a23 (xq 24) + b26 (yq 24)) + (a26 (xq 25) + b29 (yq 25)) + (m1 (q 26) + a4 (xq 26) + a8 (xq 26) + b4 (yq 26) + b8 (yq 26)) + 0 + 0 + 0 + 0 + (m6 (q 31) + a15 (xq 31) + b15 (yq 31)) + (m3 (q 32) + a5 (xq 32) + a12 (xq 32) + b5 (yq 32) + b12 (yq 32)) + (m8 (q 33)) + (a19 (xq 34) + a24 (xq 34) + b19 (yq 34) + b22 (yq 34) + b27 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a6 (xq 38) + a13 (xq 38) + a27 (xq 38) + b6 (yq 38) + b13 (yq 38) + b30 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m12 (q 45)) + 0 + 0 + (a20 (xq 48) + b20 (yq 48) + b23 (yq 48)) = _; abel
  have hbud : (22 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 32 * (Sx q 15 ^ 2 + Sy q 15 ^ 2) + 9 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * Sx q 6 ^ 2 + 1 * Sx q 9 ^ 2 + 8 * Sx q 3 ^ 2 + 22 * Sx q 16 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2 + 23 * Sx q 7 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 8 * Sy q 6 ^ 2 + 1 * Sy q 9 ^ 2 + 22 * Sy q 16 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2 + 8 * Sy q 7 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 768 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_14, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_11, h2d_15, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L6


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

private theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 he_13_20 he_9_28 hn_32_3 hn_13_34 hn_14_44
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
  have hq_13_20 : q 13 = 20 := Fin.ext (by simp [hq, he_13_20])
  have hq_9_28 : q 9 = 28 := Fin.ext (by simp [hq, he_9_28])
  have hne_32_3 : q 32 ≠ 3 := fun e => hn_32_3 (by
    have hv : 7 * (g 32).1.val + (g 32).2.val = 3 := congrArg Fin.val e
    have hlt := (g 32).2.isLt; ext <;> (try simp) <;> omega)
  have hne_13_34 : q 13 ≠ 34 := fun e => hn_13_34 (by
    have hv : 7 * (g 13).1.val + (g 13).2.val = 34 := congrArg Fin.val e
    have hlt := (g 13).2.isLt; ext <;> (try simp) <;> omega)
  have hne_14_44 : q 14 ≠ 44 := fun e => hn_14_44 (by
    have hv : 7 * (g 14).1.val + (g 14).2.val = 44 := congrArg Fin.val e
    have hlt := (g 14).2.isLt; ext <;> (try simp) <;> omega)
  by_cases heq_34_44 : q 34 = 44
  · exact L0.bound q hq_9_28 hq11 hq_13_20 hq17 hq19 hq20 hq21 hq23 hq27 hq29 heq_34_44 hq35 hq39 hq41 hq43 hq44 hq47 hne_14_44 hne_32_3
  ·
    by_cases heq_34_21 : q 34 = 21
    · exact L1.bound q hq_9_28 hq11 hq_13_20 hq17 hq19 hq20 hq21 hq23 hq27 hq29 heq_34_21 hq35 hq39 hq41 hq43 hq44 hq47 hne_14_44 hne_32_3
    · by_cases heq_7_3 : q 7 = 3
      · by_cases heq_32_21 : q 32 = 21
        · exact L2.bound q heq_7_3 hq_9_28 hq11 hq_13_20 hq17 hq19 hq20 hq21 hq23 hq27 hq29 heq_32_21 hq35 hq39 hq41 hq43 hq44 hq47 hne_14_44 heq_34_21 heq_34_44
        ·
          by_cases heq_32_8 : q 32 = 8
          · exact L3.bound q heq_7_3 hq_9_28 hq11 hq_13_20 hq17 hq19 hq20 hq21 hq23 hq27 hq29 heq_32_8 hq35 hq39 hq41 hq43 hq44 hq47 hne_14_44 heq_34_21 heq_34_44
          · exact L4.bound q heq_7_3 hq_9_28 hq11 hq_13_20 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47 hne_14_44 hne_32_3 heq_32_8 heq_32_21 heq_34_21 heq_34_44
      ·
        by_cases heq_7_8 : q 7 = 8
        · exact L5.bound q heq_7_8 hq_9_28 hq11 hq_13_20 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47 hne_14_44 hne_32_3 heq_34_21 heq_34_44
        · exact L6.bound q hq_9_28 hq11 hq_13_20 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47 heq_7_3 heq_7_8 hne_14_44 hne_32_3 heq_34_21 heq_34_44

end OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2.solve
