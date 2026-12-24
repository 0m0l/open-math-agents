import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! Proof of oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2: closes 7x7 Delacorte subcase via 8 LP certificates. -/

open scoped BigOperators
open Finset

namespace OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2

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
private def U : Fin 49 → ℤ := f49 (f7 (-935) (-551) 0 3880 (-316) 9680 (-103)) (f7 7744 0 10000 0 16744 0 9576) (f7 11280 (-823) (-679) 16952 (-247) 17160 15288) (f7 10640 0 28944 (-327) 7848 0 12560) (f7 (-935) 20488 (-935) 2708 8712 612 10160) (f7 29232 (-935) 569 7488 19656 (-935) 29520) (f7 (-935) 16328 17784 7488 (-935) 32400 (-295))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 3716 3004 3716 6284 0) (f7 0 0 1719 1327 1719 3716 8668) (f7 0 3111 1327 935 1327 3015 0) (f7 0 3791 1719 1327 1719 3791 0) (f7 0 0 3791 3159 3791 0 0) (f7 0 0 0 7332 8412 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 16 0 (-16) 0 0) (f7 0 0 (-3291) (-3515) (-64) (-16) 64) (f7 0 (-64) (-112) (-3867) (-3195) (-32) 0) (f7 0 (-2235) (-2587) (-144) (-2331) (-699) 0) (f7 0 0 (-144) (-1899) (-112) 0 0) (f7 0 0 0 (-112) (-64) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 176 (-1744) 112 128 0) (f7 0 0 128 144 128 144 192) (f7 0 (-2939) 48 (-4123) (-3003) 192 0) (f7 0 16 0 (-3515) 64 112 0) (f7 0 0 (-16) 0 48 0 0) (f7 0 0 0 16 64 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 32 64 32 0) (f7 0 0 (-32) 0 0 0 (-32)) (f7 0 (-75) (-64) (-43) (-11) 21 0) (f7 0 (-75) (-43) (-331) (-43) (-75) 0) (f7 0 0 (-75) (-123) (-11) 0 0) (f7 0 0 0 (-896) 0 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 11 43 75 (-517) 0) (f7 0 0 (-32) (-320) (-32) 64 (-1541)) (f7 0 32 (-320) (-608) 0 32 0) (f7 0 (-64) (-32) (-320) (-32) (-64) 0) (f7 0 0 (-64) (-112) 0 0 0) (f7 0 0 0 (-885) (-1285) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 240 480 27 (-357) 0) (f7 0 0 96 240 0 816 0) (f7 0 (-96) (-48) (-832) 0 0 0) (f7 0 (-48) (-160) 48 0 624 0) (f7 0 0 (-48) (-144) 0 0 0) (f7 0 0 0 (-677) (-1029) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 219 203 219 (-165) 0) (f7 0 0 32 (-304) 672 219 (-1093)) (f7 0 96 144 (-640) (-304) 864 0) (f7 0 144 96 (-304) 32 144 0) (f7 0 0 144 48 144 0 0) (f7 0 0 0 (-485) (-837) 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 1867 3627 3467 3371 0) (f7 0 0 3883 3659 1168 2667 3371) (f7 0 4267 0 3755 3595 3499 0) (f7 0 4171 4011 416 3755 3531 0) (f7 0 0 3979 3883 3851 0 0) (f7 0 0 0 3915 3883 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-1632) 160 0 (-96) 0) (f7 0 0 (-2875) 192 32 (-832) (-96)) (f7 0 736 448 224 64 (-1275) 0) (f7 0 704 544 320 160 0 0) (f7 0 0 512 416 (-811) 0 0) (f7 0 0 0 448 416 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 (-581) 0 0) (f7 0 (-208) (-1088) (-1584) (-992) 0 0) (f7 0 0 0 0 (-496) 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 880 976 880 976 0) (f7 0 0 976 (-197) 299 976 976) (f7 0 880 0 976 0 976 0) (f7 0 976 384 976 384 976 0) (f7 0 0 976 624 880 0 0) (f7 0 0 0 976 976 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 1049 969 1049 1289 0) (f7 0 0 489 409 489 729 1129) (f7 0 329 89 9 89 329 0) (f7 0 89 (-151) (-231) (-151) 89 0) (f7 0 0 (-231) (-311) (-231) 0 0) (f7 0 0 0 (-231) (-151) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 68 (-220) (-316) (-220) 0) (f7 0 0 164 (-124) (-220) (-124) 164) (f7 0 932 452 164 68 164 0) (f7 0 1412 932 644 548 644 0) (f7 0 0 1604 1316 1220 0 0) (f7 0 0 0 2180 2084 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 1024 (-1168) 0 448 0) (f7 0 0 832 512 320 256 320) (f7 0 (-1851) 768 0 256 192 0) (f7 0 896 0 384 0 0 0) (f7 0 0 (-1003) 320 128 0 0) (f7 0 0 0 128 192 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 832 512 (-736) 256 0) (f7 0 0 640 320 128 64 128) (f7 0 1024 (-3371) 256 64 0 0) (f7 0 (-1419) (-2651) 320 128 (-64) 0) (f7 0 0 192 128 64 0 0) (f7 0 0 0 (-64) 0 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 203 331 203 (-421) 0) (f7 0 0 256 0 256 203 0) (f7 0 160 0 0 0 256 0) (f7 0 128 256 0 256 128 0) (f7 0 0 128 112 128 0 0) (f7 0 0 0 (-821) 0 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-128) (-256) (-128) (-176) 0) (f7 0 0 (-651) (-128) (-651) (-128) (-880)) (f7 0 (-363) (-1099) (-1547) (-1099) (-267) 0) (f7 0 (-203) (-651) (-1099) (-651) (-203) 0) (f7 0 0 (-203) (-411) (-203) 0 0) (f7 0 0 0 (-203) (-624) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-69) (-37) (-69) (-597) 0) (f7 0 0 0 219 0 (-69) 75) (f7 0 (-144) (-400) 0 (-400) (-48) 0) (f7 0 (-144) 0 (-400) (-112) (-144) 0) (f7 0 0 (-144) 0 (-144) 0 0) (f7 0 0 0 0 0 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 75 (-69) 75 219 0) (f7 0 0 43 (-1024) (-544) 75 (-517)) (f7 0 (-21) (-1024) (-1504) 0 75 0) (f7 0 0 (-544) (-1024) (-144) 0 0) (f7 0 0 0 (-144) 0 0 0) (f7 0 0 0 (-53) (-261) 0 0)
private def m18 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 4153 3273 2745 2569 0) (f7 0 0 2921 2041 1513 1337 1513) (f7 0 3273 2041 1161 633 457 0) (f7 0 2745 1513 633 105 (-71) 0) (f7 0 0 1337 457 (-71) 0 0) (f7 0 0 0 633 105 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 (-85) 0 0 (-112) 0
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 16 16 16 0 16 16 16
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 (-96) 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 905 820 734 649 649 745 660
private def a4 : Fin 7 → ℤ := f7 368 283 197 0 112 208 123
private def a5 : Fin 7 → ℤ := f7 (-729) (-745) (-793) (-841) (-878) (-894) (-942)
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 (-439) (-439) (-439) (-439) (-439) (-439) (-439)
private def b5 : Fin 7 → ℤ := f7 439 439 439 439 439 439 439
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a5 (xIdx s) + b0 (yIdx s) + b5 (yIdx s)
  | 4 => m2 s
  | 6 => m4 s
  | 8 => m8 s + a1 (xIdx s) + a3 (xIdx s) + b1 (yIdx s) + b3 (yIdx s)
  | 10 => m10 s
  | 12 => m11 s
  | 15 => m0 s + m6 s + m12 s
  | 16 => m14 s
  | 18 => m16 s
  | 22 => m18 s
  | 24 => m3 s
  | 26 => m9 s + a2 (xIdx s) + a4 (xIdx s) + b2 (yIdx s) + b4 (yIdx s)
  | 31 => m1 s + m7 s + m13 s
  | 33 => m15 s
  | 37 => m17 s
  | 48 => m5 s
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 3 && i.val != 5 && i.val != 7 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 25 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 34 && i.val != 35 && i.val != 38 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 45 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 15 && s.val != 4 && s.val != 36 && s.val != 28 && s.val != 35 && s.val != 27 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 21 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 34 && s.val != 6 && s.val != 40 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 8 && s.val != 0
private def okP (_ _ : Fin 49) : Bool := true
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_4_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 4 * ((-2 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 48 := by decide +kernel
private lemma b2_5_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 8 * ((2 + X s0 + X s1) ^ 2 + (-2 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_7_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 12 * ((-4 + X s0 + X s1) ^ 2 + (8 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 8 * ((-2 + X s0 + X s1) ^ 2 + (-8 + Y s0 + Y s1) ^ 2) ≤ 3755 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 0 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 976 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m10 s0 - 20 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -311 := by decide +kernel
private lemma b2_13_ok : ∀ s0 : Fin 49, okS s0 = true → m11 s0 - 24 * ((4 + X s0) ^ 2 + (-2 + Y s0) ^ 2) ≤ -316 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 16 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 192 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m16 s0 + m17 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -69 := by decide +kernel
private lemma b2_23_ok : ∀ s0 : Fin 49, okS s0 = true → m18 s0 - 44 * ((-4 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ -247 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-6), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a3, (-4), fun _ => 0), (26, a4, 0, fun s => 12 * s ^ 2), (2, a5, (-2), fun s => 4 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 1 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-2), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 16 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b3, (-4), fun _ => 0), (26, b4, 0, fun _ => 0), (2, b5, 2, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 371555 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 82416 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq3 : q 3 = 15) (hq5 : q 5 = 4) (hq7 : q 7 = 36) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 27) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq25 : q 25 = 21) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq34 : q 34 = 34) (hq35 : q 35 = 6) (hq38 : q 38 = 40) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq45 : q 45 = 8) (hq47 : q 47 = 0) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq3.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq25.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq38.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq45.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := fun _ => rfl
  have hlink : ∀ i : Fin 49, 2 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
    by_cases hk3 : i = 3
    · subst hk3; rw [hq3]; decide +kernel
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
    by_cases hk25 : i = 25
    · subst hk25; rw [hq25]; decide +kernel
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
    by_cases hk38 : i = 38
    · subst hk38; rw [hq38]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk43 : i = 43
    · subst hk43; rw [hq43]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk45 : i = 45
    · subst hk45; rw [hq45]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk3 (Fin.ext e), fun e => hk5 (Fin.ext e), fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk25 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk38 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk45 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 453971 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_4 : (m0 (q 15) + m1 (q 31)) - 4 * (Sx q 4 ^ 2 + Sy q 4 ^ 2) ≤ 48 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_4_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 4 ^ 2 + Sy q 4 ^ 2) = (-2 + X (q 15) + X (q 31)) ^ 2 + (-4 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_4, Sy_4, hq3, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_15, Xf_36, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0, Yf_15, Yf_36, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_5 : (m2 (q 4) + m3 (q 24)) - 8 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) ≤ 0 := by
    have hne : q 4 ≠ q 24 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_5_ok (q 4) (q 24) hne (hokS 4 (by decide)) (hokS 24 (by decide))
    have heq : (Sx q 5 ^ 2 + Sy q 5 ^ 2) = (2 + X (q 4) + X (q 24)) ^ 2 + (-2 + Y (q 4) + Y (q 24)) ^ 2 := by
      rw [Sx_5, Sy_5, hq9, hq14, hq19, hq29, hq34, hq39, hq44, Xf_28, Xf_44, Xf_47, Xf_13, Xf_34, Xf_1, Xf_7, Yf_28, Yf_44, Yf_47, Yf_13, Yf_34, Yf_1, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_7 : (m4 (q 6) + m5 (q 48)) - 12 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) ≤ 0 := by
    have hne : q 6 ≠ q 48 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_7_ok (q 6) (q 48) hne (hokS 6 (by decide)) (hokS 48 (by decide))
    have heq : (Sx q 7 ^ 2 + Sy q 7 ^ 2) = (-4 + X (q 6) + X (q 48)) ^ 2 + (8 + Y (q 6) + Y (q 48)) ^ 2 := by
      rw [Sx_7, Sy_7, hq13, hq20, hq27, hq34, hq41, Xf_27, Xf_5, Xf_2, Xf_34, Xf_42, Yf_27, Yf_5, Yf_2, Yf_34, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_8 : (m6 (q 15) + m7 (q 31)) - 8 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 3755 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-2 + X (q 15) + X (q 31)) ^ 2 + (-8 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_36, Xf_48, Xf_1, Xf_0, Yf_36, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m8 (q 8) + m9 (q 26)) - 0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 976 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m10 (q 10) - 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -311 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_13 : m11 (q 12) - 24 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) ≤ -316 := by
    have hb := b2_13_ok (q 12) (hokS 12 (by decide))
    rw [Sx_13, Sy_13, hq25, hq38, Xf_21, Xf_40, Yf_21, Yf_40]; linarith
  have h2d_16 : (m12 (q 15) + m13 (q 31)) - 16 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 192 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m14 (q 16) + m15 (q 33)) - 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m16 (q 18) + m17 (q 37)) - 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ -69 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : m18 (q 22) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ -247 := by
    have hb := b2_23_ok (q 22) (hokS 22 (by decide))
    rw [Sx_23, Sy_23, hq45, Xf_8, Yf_8]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a3 (xq 8) + a4 (xq 26) + a5 (xq 2)) - (12 * Sx q 9 ^ 2 + 4 * Sx q 3 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList xq sx1 1 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq38, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_40, Xf_42, Xf_7, Xf_0]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26)) - (0) ≤ 16 := by
    convert chainVal_zero_le_dpList yq sy0 16 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b3 (yq 8) + b4 (yq 26) + b5 (yq 2)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 24 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_27, Xf_2, Xf_42, Yf_27, Yf_2, Yf_42]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 15) + m1 (q 31)) + (m2 (q 4) + m3 (q 24)) + (m4 (q 6) + m5 (q 48)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 8) + m9 (q 26)) + (m10 (q 10)) + (m11 (q 12)) + (m12 (q 15) + m13 (q 31)) + (m14 (q 16) + m15 (q 33)) + (m16 (q 18) + m17 (q 37)) + (m18 (q 22)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26)) + (a3 (xq 8) + a4 (xq 26) + a5 (xq 2)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26)) + (b3 (yq 8) + b4 (yq 26) + b5 (yq 2)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a5 (xq 2) + b0 (yq 2) + b5 (yq 2)) + 0 + (m2 (q 4)) + 0 + (m4 (q 6)) + 0 + (m8 (q 8) + a1 (xq 8) + a3 (xq 8) + b1 (yq 8) + b3 (yq 8)) + 0 + (m10 (q 10)) + 0 + (m11 (q 12)) + 0 + 0 + (m0 (q 15) + m6 (q 15) + m12 (q 15)) + (m14 (q 16)) + 0 + (m16 (q 18)) + 0 + 0 + 0 + (m18 (q 22)) + 0 + (m3 (q 24)) + 0 + (m9 (q 26) + a2 (xq 26) + a4 (xq 26) + b2 (yq 26) + b4 (yq 26)) + 0 + 0 + 0 + 0 + (m1 (q 31) + m7 (q 31) + m13 (q 31)) + 0 + (m15 (q 33)) + 0 + 0 + 0 + (m17 (q 37)) + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + (m5 (q 48)) = _; abel
  have hbud : (4 * (Sx q 4 ^ 2 + Sy q 4 ^ 2) + 8 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) + 12 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 8 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 24 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) + 16 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 12 * Sx q 9 ^ 2 + 4 * Sx q 3 ^ 2) + 480 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_4, h2d_5, h2d_7, h2d_8, h2d_9, h2d_11, h2d_13, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcy_0, hcy_1]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 1396 1588 0 2668 1700 4840 1820) (f7 3872 2220 5000 0 8372 0 4788) (f7 5640 7064 1676 8476 1668 8580 7644) (f7 5320 0 14472 1700 3924 0 6280) (f7 1396 10244 1396 0 4356 2036 5080) (f7 14616 1396 2204 3744 9828 1396 14760) (f7 1396 8164 8892 3744 1396 16200 1772)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 8 (-356) 32 1284 0) (f7 0 8 (-1004) (-1200) (-1004) (-16) 2180) (f7 0 (-340) (-1200) (-1396) (-1200) (-356) 0) (f7 0 24 (-1004) (-1200) (-1004) 0 0) (f7 0 0 0 (-324) 0 0 0) (f7 0 0 0 1744 2228 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 16 (-32) 16 0) (f7 0 0 (-16) (-160) 48 16 0) (f7 0 0 (-160) (-16) 0 16 0) (f7 0 (-24) (-16) (-32) (-16) 0 0) (f7 0 0 0 (-16) 0 0 0) (f7 0 0 0 0 0 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-8) 16 32 (-264) 0) (f7 0 (-8) (-16) (-160) (-16) 16 (-480)) (f7 0 0 (-160) (-48) (-160) 16 0) (f7 0 0 (-16) (-160) (-16) 0 0) (f7 0 0 0 (-16) 0 0 0) (f7 0 0 0 (-384) 48 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 144 (-8) (-32) 0 0) (f7 0 0 (-88) 168 (-88) 16 (-360)) (f7 0 (-24) 24 (-424) (-256) (-8) 0) (f7 0 0 0 0 (-88) 0 0) (f7 0 0 0 (-40) 192 0 0) (f7 0 0 0 (-288) (-408) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 192 40 16 (-144) 0) (f7 0 40 (-40) 192 (-40) 480 696) (f7 0 24 48 (-376) (-208) 40 0) (f7 0 24 24 96 (-40) 48 0) (f7 0 0 48 8 240 0 0) (f7 0 0 0 (-240) 216 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-552) (-664) 80 32 0) (f7 0 208 (-1456) 80 (-1312) (-584) 32) (f7 0 128 48 (-1296) (-872) 0 0) (f7 0 80 0 (-48) (-1144) (-432) 0) (f7 0 0 (-96) (-64) (-80) 0 0) (f7 0 0 0 (-72) (-64) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-472) 240 (-352) 112 0) (f7 0 288 208 160 112 96 112) (f7 0 208 (-936) (-1216) (-792) 80 0) (f7 0 (-168) 80 (-1488) (-1064) 32 0) (f7 0 0 (-16) 16 0 0 0) (f7 0 0 0 8 16 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 96 (-112) 0 24 0) (f7 0 192 (-336) 0 (-328) 0 24) (f7 0 168 48 (-24) (-568) (-96) 0) (f7 0 144 72 0 (-312) 0 0) (f7 0 0 48 (-80) 96 0 0) (f7 0 0 0 48 24 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 168 (-88) 72 48 0) (f7 0 168 (-320) (-568) (-320) 24 48) (f7 0 80 (-560) 0 (-560) 0 0) (f7 0 168 96 (-552) 0 24 0) (f7 0 0 72 96 120 0 0) (f7 0 0 0 72 96 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 2428 2388 2428 2548 0) (f7 0 2268 2148 2108 2148 2268 2468) (f7 0 2068 1948 1908 1948 2068 0) (f7 0 1948 1828 1788 1828 1948 0) (f7 0 0 1788 1748 1788 0 0) (f7 0 0 0 1788 1828 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 1860 1716 1668 1716 0) (f7 0 2148 1908 1764 1716 1764 1908) (f7 0 2292 2052 1908 1860 1908 0) (f7 0 2532 2292 2148 2100 2148 0) (f7 0 0 2628 2484 2436 0 0) (f7 0 0 0 2916 2868 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-3348) (-3508) (-3604) (-3636) 0) (f7 0 (-3220) (-3444) (-5420) (-3700) (-3732) (-3700)) (f7 0 (-3252) (-4540) (-3636) (-3732) (-3764) 0) (f7 0 (-4044) (-4732) (-5124) (-3700) (-3732) 0) (f7 0 0 (-3476) (-3820) (-3604) 0 0) (f7 0 0 0 (-3604) (-3572) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 3988 3828 3732 3700 0) (f7 0 3444 2308 1916 2292 3004 3636) (f7 0 4084 3860 3700 3604 3572 0) (f7 0 4052 3892 3732 3636 3220 0) (f7 0 0 3860 3516 3732 0 0) (f7 0 0 0 3732 3764 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-64) 0 (-88) 0 0) (f7 0 (-64) (-24) (-152) (-24) (-40) (-616)) (f7 0 (-40) (-152) (-280) (-152) 8 0) (f7 0 (-80) (-16) (-152) (-24) (-56) 0) (f7 0 0 (-56) (-56) (-56) 0 0) (f7 0 0 0 (-504) (-664) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 56 0 32 120 0) (f7 0 56 (-192) (-416) (-192) 80 (-16)) (f7 0 (-16) (-416) (-640) (-416) 0 0) (f7 0 40 24 (-416) (-192) 64 0) (f7 0 0 64 0 64 0 0) (f7 0 0 0 0 128 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 24 96 0 (-232) 0) (f7 0 24 96 (-128) 96 48 (-448)) (f7 0 80 152 224 176 48 0) (f7 0 8 16 (-128) 104 32 0) (f7 0 0 32 104 32 0 0) (f7 0 0 0 (-352) 104 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-32) (-104) (-32) 0 0) (f7 0 (-32) (-328) (-568) (-328) (-8) 0) (f7 0 (-120) (-568) (-808) (-152) (-80) 0) (f7 0 (-48) (-328) (-568) (-328) (-24) 0) (f7 0 0 (-24) (-96) (-24) 0 0) (f7 0 0 0 (-24) 48 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 3972 3532 3268 3180 0) (f7 0 3972 3356 2916 2652 2564 2652) (f7 0 3532 2916 2476 2212 2124 0) (f7 0 3268 2652 2212 1948 1860 0) (f7 0 0 2564 2124 1860 0 0) (f7 0 0 0 2212 1948 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-440)
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 (-32) 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 (-40) 0
private def b0 : Fin 7 → ℤ := f7 (-8) (-8) 0 (-24) 0 (-8) 0
private def b1 : Fin 7 → ℤ := f7 0 8 0 8 (-8) 8 8
private def b2 : Fin 7 → ℤ := f7 (-8) (-8) (-8) (-8) (-8) (-8) (-8)
private def a3 : Fin 7 → ℤ := f7 24 16 8 0 (-8) (-16) (-24)
private def a4 : Fin 7 → ℤ := f7 32 24 16 8 0 (-8) (-16)
private def a5 : Fin 7 → ℤ := f7 24 16 8 0 (-8) (-16) (-24)
private def b3 : Fin 7 → ℤ := f7 (-168) 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 2036 2036 2204 2204 2204 2204 2204
private def b5 : Fin 7 → ℤ := f7 1660 1660 1660 1660 1660 1660 1660
private def a6 : Fin 7 → ℤ := f7 (-544) (-272) 0 (-792) (-168) (-592) 32
private def a7 : Fin 7 → ℤ := f7 (-576) (-304) (-32) (-824) (-200) (-624) 0
private def a8 : Fin 7 → ℤ := f7 (-784) (-792) (-784) (-760) (-752) (-760) (-1016)
private def b6 : Fin 7 → ℤ := f7 (-544) (-56) 0 56 112 168 224
private def b7 : Fin 7 → ℤ := f7 (-864) (-808) (-320) (-264) (-208) (-152) (-96)
private def b8 : Fin 7 → ℤ := f7 (-56) 0 56 96 32 72 168
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a5 (xIdx s) + b0 (yIdx s) + b5 (yIdx s)
  | 3 => a8 (xIdx s) + b8 (yIdx s)
  | 4 => m0 s
  | 6 => m2 s
  | 8 => m6 s + a1 (xIdx s) + a3 (xIdx s) + b1 (yIdx s) + b3 (yIdx s)
  | 10 => m8 s
  | 12 => m9 s
  | 15 => m4 s + m10 s + a6 (xIdx s) + b6 (yIdx s)
  | 16 => m12 s
  | 18 => m14 s
  | 22 => m16 s
  | 24 => m1 s
  | 26 => m7 s + a2 (xIdx s) + a4 (xIdx s) + b2 (yIdx s) + b4 (yIdx s)
  | 31 => m5 s + m11 s + a7 (xIdx s) + b7 (yIdx s)
  | 33 => m13 s
  | 37 => m15 s
  | 48 => m3 s
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 7 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 25 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 34 && i.val != 35 && i.val != 38 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 45 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 36 && s.val != 28 && s.val != 35 && s.val != 27 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 21 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 34 && s.val != 6 && s.val != 40 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 8 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 3 && s.val == 15))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_5_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 4 * ((2 + X s0 + X s1) ^ 2 + (-2 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_7_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 6 * ((-4 + X s0 + X s1) ^ 2 + (8 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 4 * ((-2 + X s0 + X s1) ^ 2 + (-8 + Y s0 + Y s1) ^ 2) ≤ 32 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 6 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 72 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m8 s0 - 10 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 1748 := by decide +kernel
private lemma b2_13_ok : ∀ s0 : Fin 49, okS s0 = true → m9 s0 - 12 * ((4 + X s0) ^ 2 + (-2 + Y s0) ^ 2) ≤ 1668 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 8 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m14 s0 + m15 s1 - 18 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 : Fin 49, okS s0 = true → m16 s0 - 22 * ((-4 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 1772 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-6), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a3, (-4), fun _ => 0), (26, a4, 0, fun _ => 0), (2, a5, (-2), fun s => 2 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -16 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a6, (-6), fun _ => 0), (31, a7, 0, fun _ => 0), (3, a8, 6, fun s => 2 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -792 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-2), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b3, (-4), fun _ => 0), (26, b4, 0, fun _ => 0), (2, b5, 2, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 3864 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b6, (-6), fun _ => 0), (31, b7, 0, fun _ => 0), (3, b8, 6, fun s => 2 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 224724 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = -4096 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq7 : q 7 = 36) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 27) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq25 : q 25 = 21) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq34 : q 34 = 34) (hq35 : q 35 = 6) (hq38 : q 38 = 40) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq45 : q 45 = 8) (hq47 : q 47 = 0) (hne_3_15 : q 3 ≠ 15) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq25.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq38.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq45.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 3 && (q i).val == 15)) = true := by
      by_cases hi : i = 3
      · subst hi; have : ((q 3).val == 15) = false := beq_false_of_ne (fun e => hne_3_15 (Fin.ext e)); simp [this]
      · have : (i.val == 3) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; exact hc1
  have hlink : ∀ i : Fin 49, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
    by_cases hk25 : i = 25
    · subst hk25; rw [hq25]; decide +kernel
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
    by_cases hk38 : i = 38
    · subst hk38; rw [hq38]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk43 : i = 43
    · subst hk43; rw [hq43]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk45 : i = 45
    · subst hk45; rw [hq45]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk25 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk38 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk45 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 49, W i * R (q i)) ≤ 220628 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 1 * W i * R (q i)) = 1 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_5 : (m0 (q 4) + m1 (q 24)) - 4 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) ≤ 0 := by
    have hne : q 4 ≠ q 24 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_5_ok (q 4) (q 24) hne (hokS 4 (by decide)) (hokS 24 (by decide))
    have heq : (Sx q 5 ^ 2 + Sy q 5 ^ 2) = (2 + X (q 4) + X (q 24)) ^ 2 + (-2 + Y (q 4) + Y (q 24)) ^ 2 := by
      rw [Sx_5, Sy_5, hq9, hq14, hq19, hq29, hq34, hq39, hq44, Xf_28, Xf_44, Xf_47, Xf_13, Xf_34, Xf_1, Xf_7, Yf_28, Yf_44, Yf_47, Yf_13, Yf_34, Yf_1, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_7 : (m2 (q 6) + m3 (q 48)) - 6 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) ≤ 0 := by
    have hne : q 6 ≠ q 48 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_7_ok (q 6) (q 48) hne (hokS 6 (by decide)) (hokS 48 (by decide))
    have heq : (Sx q 7 ^ 2 + Sy q 7 ^ 2) = (-4 + X (q 6) + X (q 48)) ^ 2 + (8 + Y (q 6) + Y (q 48)) ^ 2 := by
      rw [Sx_7, Sy_7, hq13, hq20, hq27, hq34, hq41, Xf_27, Xf_5, Xf_2, Xf_34, Xf_42, Yf_27, Yf_5, Yf_2, Yf_34, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_8 : (m4 (q 15) + m5 (q 31)) - 4 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 32 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-2 + X (q 15) + X (q 31)) ^ 2 + (-8 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_36, Xf_48, Xf_1, Xf_0, Yf_36, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m6 (q 8) + m7 (q 26)) - 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 72 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m8 (q 10) - 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 1748 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_13 : m9 (q 12) - 12 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) ≤ 1668 := by
    have hb := b2_13_ok (q 12) (hokS 12 (by decide))
    rw [Sx_13, Sy_13, hq25, hq38, Xf_21, Xf_40, Yf_21, Yf_40]; linarith
  have h2d_16 : (m10 (q 15) + m11 (q 31)) - 8 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 0 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m12 (q 16) + m13 (q 33)) - 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m14 (q 18) + m15 (q 37)) - 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : m16 (q 22) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 1772 := by
    have hb := b2_23_ok (q 22) (hokS 22 (by decide))
    rw [Sx_23, Sy_23, hq45, Xf_8, Yf_8]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a3 (xq 8) + a4 (xq 26) + a5 (xq 2)) - (2 * Sx q 3 ^ 2) ≤ -16 := by
    convert chainVal_zero_le_dpList xq sx1 (-16) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq38, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_40, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a6 (xq 15) + a7 (xq 31) + a8 (xq 3)) - (2 * Sx q 4 ^ 2) ≤ -792 := by
    convert chainVal_zero_le_dpList xq sx2 (-792) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_36, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b3 (yq 8) + b4 (yq 26) + b5 (yq 2)) - (0) ≤ 3864 := by
    convert chainVal_zero_le_dpList yq sy1 3864 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq]; ring
  have hcy_2 : (b6 (yq 15) + b7 (yq 31) + b8 (yq 3)) - (2 * Sy q 4 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_36, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 24 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_27, Xf_2, Xf_42, Yf_27, Yf_2, Yf_42]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 4) + m1 (q 24)) + (m2 (q 6) + m3 (q 48)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 8) + m7 (q 26)) + (m8 (q 10)) + (m9 (q 12)) + (m10 (q 15) + m11 (q 31)) + (m12 (q 16) + m13 (q 33)) + (m14 (q 18) + m15 (q 37)) + (m16 (q 22)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26)) + (a3 (xq 8) + a4 (xq 26) + a5 (xq 2)) + (a6 (xq 15) + a7 (xq 31) + a8 (xq 3)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26)) + (b3 (yq 8) + b4 (yq 26) + b5 (yq 2)) + (b6 (yq 15) + b7 (yq 31) + b8 (yq 3)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a5 (xq 2) + b0 (yq 2) + b5 (yq 2)) + (a8 (xq 3) + b8 (yq 3)) + (m0 (q 4)) + 0 + (m2 (q 6)) + 0 + (m6 (q 8) + a1 (xq 8) + a3 (xq 8) + b1 (yq 8) + b3 (yq 8)) + 0 + (m8 (q 10)) + 0 + (m9 (q 12)) + 0 + 0 + (m4 (q 15) + m10 (q 15) + a6 (xq 15) + b6 (yq 15)) + (m12 (q 16)) + 0 + (m14 (q 18)) + 0 + 0 + 0 + (m16 (q 22)) + 0 + (m1 (q 24)) + 0 + (m7 (q 26) + a2 (xq 26) + a4 (xq 26) + b2 (yq 26) + b4 (yq 26)) + 0 + 0 + 0 + 0 + (m5 (q 31) + m11 (q 31) + a7 (xq 31) + b7 (yq 31)) + 0 + (m13 (q 33)) + 0 + 0 + 0 + (m15 (q 37)) + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + (m3 (q 48)) = _; abel
  have hbud : (4 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) + 6 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 4 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 12 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) + 8 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 2 * Sx q 3 ^ 2 + 2 * Sx q 4 ^ 2 + 2 * Sy q 4 ^ 2) + 240 ≤ 1 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_5, h2d_7, h2d_8, h2d_9, h2d_11, h2d_13, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcy_0, hcy_1, hcy_2]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-272) (-80) 0 302 80 4840 136) (f7 3872 0 5000 0 8372 16 4788) (f7 5640 1 (-32) 8476 74 8580 7644) (f7 5320 0 14472 16 512 654 6280) (f7 (-272) 10244 (-272) 1 4356 448 5080) (f7 14616 (-272) 488 3744 9828 (-272) 14760) (f7 (-272) 8164 8892 3744 (-272) 16200 784)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 1652 1296 1620 2883 0) (f7 0 1684 664 468 664 1620 3956) (f7 3306 1344 468 272 468 1304 0) (f7 0 1684 664 468 664 1652 0) (f7 0 0 1684 1328 1652 0 0) (f7 0 0 0 3314 3745 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-32) (-16) 0 (-243) 0) (f7 0 (-32) (-64) (-208) 16 0 (-636)) (f7 (-326) (-48) (-208) (-48) (-208) (-16) 0) (f7 0 (-64) (-64) (-64) (-64) (-32) 0) (f7 0 0 (-48) (-48) (-32) 0 0) (f7 0 0 0 (-334) 16 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 32 48 64 64 0) (f7 0 0 16 (-144) 48 64 (-572)) (f7 (-262) 0 0 (-288) 0 48 0) (f7 0 0 0 0 16 32 0) (f7 0 0 0 16 32 0 0) (f7 0 0 0 0 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 144 24 64 552 0) (f7 0 0 72 144 0 64 0) (f7 (-96) (-24) 0 72 192 16 0) (f7 0 0 (-24) 48 120 32 0) (f7 0 0 0 (-8) 96 0 0) (f7 0 0 0 48 120 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-616) (-384) (-584) (-755) 0) (f7 0 (-648) (-720) (-888) (-720) (-584) 0) (f7 (-696) (-672) (-888) (-1056) (-456) (-632) 0) (f7 0 (-648) (-720) (-600) (-720) (-616) 0) (f7 0 0 (-648) (-576) (-616) 0 0) (f7 0 0 0 (-600) (-889) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-4) (-116) (-196) (-244) 0) (f7 0 (-60) (-1652) (-100) (-180) (-735) (-244)) (f7 (-415) 204 (-2012) (-52) (-1865) (-975) 0) (f7 0 220 140 (-1886) (-1457) (-719) 0) (f7 0 0 0 (-931) (-747) 0 0) (f7 0 0 0 0 76 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 2090 1055 1898 1818 0) (f7 0 2250 2106 1994 1914 1358 1850) (f7 2474 2298 2154 595 1023 1914 0) (f7 0 2314 2234 324 694 1490 0) (f7 0 0 2218 1162 1404 0 0) (f7 0 0 0 2093 2170 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-76) (-164) 12 25 0) (f7 0 87 50 12 (-401) 12 0) (f7 62 25 12 0 (-652) 0 0) (f7 0 (-69) (-381) (-37) (-25) (-37) 0) (f7 0 0 (-169) (-74) (-137) 0 0) (f7 0 0 0 (-112) (-99) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 106 (-120) 0 69 0) (f7 0 81 44 32 (-344) 32 44) (f7 106 44 (-608) (-856) (-18) (-112) 0) (f7 0 7 (-387) (-43) (-387) (-43) 0) (f7 0 0 (-43) (-55) (-43) 0 0) (f7 0 0 0 (-68) (-55) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 776 736 776 896 0) (f7 0 616 496 456 496 616 816) (f7 616 416 296 256 296 416 0) (f7 0 296 176 136 176 296 0) (f7 0 0 136 96 136 0 0) (f7 0 0 0 136 176 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 112 64 112 (-179) 0) (f7 0 48 0 16 64 208 (-572)) (f7 (-48) 0 (-144) 0 (-144) 40 0) (f7 0 0 0 (-144) 0 32 0) (f7 0 0 0 16 32 0 0) (f7 0 0 0 (-270) (-361) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 48 (-64) 48 96 0) (f7 0 (-16) (-304) (-544) (-304) 144 (-108)) (f7 (-112) (-64) (-112) (-784) (-544) (-72) 0) (f7 0 (-16) (-304) (-16) 128 16 0) (f7 0 0 (-16) (-96) 16 0 0) (f7 0 0 0 98 103 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-390) 378 291 262 0) (f7 0 640 436 (-1543) 204 175 204) (f7 698 130 407 (-1980) 175 145 0) (f7 0 349 (-1367) 233 145 116 0) (f7 0 0 (-577) 87 116 0 0) (f7 0 0 0 0 29 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 349 204 (-426) 87 0) (f7 0 (-183) (-585) 116 (-1297) 0 29) (f7 465 262 116 29 (-58) (-87) 0) (f7 0 (-257) (-724) (-58) (-87) (-175) 0) (f7 0 0 (-58) (-87) (-116) 0 0) (f7 0 0 0 (-175) (-145) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 46 32 (-259) 0) (f7 0 0 64 (-112) 16 32 0) (f7 (-358) (-16) (-112) 0 160 24 0) (f7 0 (-32) 32 96 16 0 0) (f7 0 0 (-32) 0 0 0 0) (f7 0 0 0 0 64 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 (-64) 32 96 0) (f7 0 (-32) (-272) (-96) (-272) 32 (-204)) (f7 26 (-96) (-160) (-720) 0 16 0) (f7 0 (-32) (-272) (-496) (-272) 0 0) (f7 0 0 (-32) (-96) 0 0 0) (f7 0 0 0 18 7 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 (-15) (-10) 32 (-237) 0) (f7 0 0 (-58) (-202) 104 32 (-630)) (f7 (-320) 14 112 (-346) (-202) (-18) 0) (f7 0 (-58) 14 86 46 (-26) 0) (f7 0 0 (-58) (-42) (-26) 0 0) (f7 0 0 0 (-328) 72 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 40 (-40) 98 170 0) (f7 0 66 (-280) (-520) (-280) 72 170) (f7 130 (-88) (-520) (-760) (-520) 0 0) (f7 0 8 (-280) (-520) 0 40 0) (f7 0 0 8 (-72) 40 0 0) (f7 0 0 0 122 127 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 2320 1880 1616 1528 0) (f7 0 2320 1704 1264 1000 912 1000) (f7 2672 1880 1264 824 560 472 0) (f7 0 1616 1000 560 296 208 0) (f7 0 0 912 472 208 0 0) (f7 0 0 0 560 296 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 (-50) 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-382) (-40) 0 (-8) 0 0 0
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 (-70) 20 0 4 30 80 169
private def a4 : Fin 7 → ℤ := f7 (-143) (-54) (-85) (-70) (-43) (-43) 96
private def a5 : Fin 7 → ℤ := f7 0 8 0 (-8) (-16) (-24) (-48)
private def b3 : Fin 7 → ℤ := f7 625 625 625 625 625 625 625
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 1614 1684 1755 1760 1765 1836 1906
private def a7 : Fin 7 → ℤ := f7 (-222) (-151) (-81) (-813) (-71) 0 71
private def a8 : Fin 7 → ℤ := f7 (-56) 0 8 32 72 128 120
private def b6 : Fin 7 → ℤ := f7 (-129) (-1119) (-43) 0 43 86 129
private def b7 : Fin 7 → ℤ := f7 (-212) (-770) (-943) (-83) (-40) 3 46
private def b8 : Fin 7 → ℤ := f7 (-88) (-54) (-14) (-46) 18 10 (-386)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a5 (xIdx s) + b0 (yIdx s) + b5 (yIdx s)
  | 3 => a8 (xIdx s) + b8 (yIdx s)
  | 4 => m0 s
  | 6 => m2 s
  | 8 => m6 s + a1 (xIdx s) + a3 (xIdx s) + b1 (yIdx s) + b3 (yIdx s)
  | 10 => m8 s
  | 12 => m9 s
  | 15 => m4 s + m11 s + a6 (xIdx s) + b6 (yIdx s)
  | 16 => m13 s
  | 18 => m15 s
  | 22 => m17 s
  | 24 => m1 s
  | 25 => m10 s
  | 26 => m7 s + a2 (xIdx s) + a4 (xIdx s) + b2 (yIdx s) + b4 (yIdx s)
  | 31 => m5 s + m12 s + a7 (xIdx s) + b7 (yIdx s)
  | 33 => m14 s
  | 37 => m16 s
  | 48 => m3 s
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 7 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 34 && i.val != 35 && i.val != 38 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 45 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 36 && s.val != 28 && s.val != 35 && s.val != 27 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 34 && s.val != 6 && s.val != 40 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 8 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 25 && s.val == 21))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_5_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 4 * ((2 + X s0 + X s1) ^ 2 + (-2 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_7_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 6 * ((-4 + X s0 + X s1) ^ 2 + (8 + Y s0 + Y s1) ^ 2) ≤ -696 := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 4 * ((-2 + X s0 + X s1) ^ 2 + (-8 + Y s0 + Y s1) ^ 2) ≤ 1910 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 3 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -50 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m8 s0 - 10 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 96 := by decide +kernel
private lemma b2_13_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 12 * ((4 + X s0 + X s1) ^ 2 + (4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 7 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 27 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 18 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 40 := by decide +kernel
private lemma b2_23_ok : ∀ s0 : Fin 49, okS s0 = true → m17 s0 - 22 * ((-4 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 120 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-6), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a3, (-4), fun _ => 0), (26, a4, 0, fun s => 2 * s ^ 2), (2, a5, (-2), fun s => 2 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 137 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a6, (-6), fun _ => 0), (31, a7, 0, fun _ => 0), (3, a8, 6, fun s => 2 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 1849 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-2), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b3, (-4), fun _ => 0), (26, b4, 0, fun _ => 0), (2, b5, 2, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 625 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b6, (-6), fun _ => 0), (31, b7, 0, fun _ => 0), (3, b8, 6, fun s => 2 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 15 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 184408 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 40524 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq7 : q 7 = 36) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 27) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq34 : q 34 = 34) (hq35 : q 35 = 6) (hq38 : q 38 = 40) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq45 : q 45 = 8) (hq47 : q 47 = 0) (hne_25_21 : q 25 ≠ 21) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq38.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq45.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 25 && (q i).val == 21)) = true := by
      by_cases hi : i = 25
      · subst hi; have : ((q 25).val == 21) = false := beq_false_of_ne (fun e => hne_25_21 (Fin.ext e)); simp [this]
      · have : (i.val == 25) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; exact hc1
  have hlink : ∀ i : Fin 49, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
    by_cases hk38 : i = 38
    · subst hk38; rw [hq38]; decide +kernel
    by_cases hk39 : i = 39
    · subst hk39; rw [hq39]; decide +kernel
    by_cases hk41 : i = 41
    · subst hk41; rw [hq41]; decide +kernel
    by_cases hk43 : i = 43
    · subst hk43; rw [hq43]; decide +kernel
    by_cases hk44 : i = 44
    · subst hk44; rw [hq44]; decide +kernel
    by_cases hk45 : i = 45
    · subst hk45; rw [hq45]; decide +kernel
    by_cases hk47 : i = 47
    · subst hk47; rw [hq47]; decide +kernel
    have hokI : okI i = true := by
      unfold okI; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk38 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk45 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 49, W i * R (q i)) ≤ 224932 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 1 * W i * R (q i)) = 1 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_5 : (m0 (q 4) + m1 (q 24)) - 4 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) ≤ 0 := by
    have hne : q 4 ≠ q 24 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_5_ok (q 4) (q 24) hne (hokS 4 (by decide)) (hokS 24 (by decide))
    have heq : (Sx q 5 ^ 2 + Sy q 5 ^ 2) = (2 + X (q 4) + X (q 24)) ^ 2 + (-2 + Y (q 4) + Y (q 24)) ^ 2 := by
      rw [Sx_5, Sy_5, hq9, hq14, hq19, hq29, hq34, hq39, hq44, Xf_28, Xf_44, Xf_47, Xf_13, Xf_34, Xf_1, Xf_7, Yf_28, Yf_44, Yf_47, Yf_13, Yf_34, Yf_1, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_7 : (m2 (q 6) + m3 (q 48)) - 6 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) ≤ -696 := by
    have hne : q 6 ≠ q 48 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_7_ok (q 6) (q 48) hne (hokS 6 (by decide)) (hokS 48 (by decide))
    have heq : (Sx q 7 ^ 2 + Sy q 7 ^ 2) = (-4 + X (q 6) + X (q 48)) ^ 2 + (8 + Y (q 6) + Y (q 48)) ^ 2 := by
      rw [Sx_7, Sy_7, hq13, hq20, hq27, hq34, hq41, Xf_27, Xf_5, Xf_2, Xf_34, Xf_42, Yf_27, Yf_5, Yf_2, Yf_34, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_8 : (m4 (q 15) + m5 (q 31)) - 4 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 1910 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-2 + X (q 15) + X (q 31)) ^ 2 + (-8 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_36, Xf_48, Xf_1, Xf_0, Yf_36, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m6 (q 8) + m7 (q 26)) - 3 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -50 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m8 (q 10) - 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 96 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_13 : (m9 (q 12) + m10 (q 25)) - 12 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) ≤ 0 := by
    have hne : q 12 ≠ q 25 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_13_ok (q 12) (q 25) hne (hokS 12 (by decide)) (hokS 25 (by decide))
    have heq : (Sx q 13 ^ 2 + Sy q 13 ^ 2) = (4 + X (q 12) + X (q 25)) ^ 2 + (4 + Y (q 12) + Y (q 25)) ^ 2 := by
      rw [Sx_13, Sy_13, hq38, Xf_40, Yf_40]; try ring
    rw [heq]; linarith
  have h2d_16 : (m11 (q 15) + m12 (q 31)) - 7 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 27 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m13 (q 16) + m14 (q 33)) - 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m15 (q 18) + m16 (q 37)) - 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 40 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : m17 (q 22) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 120 := by
    have hb := b2_23_ok (q 22) (hokS 22 (by decide))
    rw [Sx_23, Sy_23, hq45, Xf_8, Yf_8]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a3 (xq 8) + a4 (xq 26) + a5 (xq 2)) - (2 * Sx q 9 ^ 2 + 2 * Sx q 3 ^ 2) ≤ 137 := by
    convert chainVal_zero_le_dpList xq sx1 137 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq38, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_40, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a6 (xq 15) + a7 (xq 31) + a8 (xq 3)) - (2 * Sx q 4 ^ 2) ≤ 1849 := by
    convert chainVal_zero_le_dpList xq sx2 1849 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_36, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b3 (yq 8) + b4 (yq 26) + b5 (yq 2)) - (0) ≤ 625 := by
    convert chainVal_zero_le_dpList yq sy1 625 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq]; ring
  have hcy_2 : (b6 (yq 15) + b7 (yq 31) + b8 (yq 3)) - (2 * Sy q 4 ^ 2) ≤ 15 := by
    convert chainVal_zero_le_dpList yq sy2 15 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_36, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 24 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_27, Xf_2, Xf_42, Yf_27, Yf_2, Yf_42]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 4) + m1 (q 24)) + (m2 (q 6) + m3 (q 48)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 8) + m7 (q 26)) + (m8 (q 10)) + (m9 (q 12) + m10 (q 25)) + (m11 (q 15) + m12 (q 31)) + (m13 (q 16) + m14 (q 33)) + (m15 (q 18) + m16 (q 37)) + (m17 (q 22)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26)) + (a3 (xq 8) + a4 (xq 26) + a5 (xq 2)) + (a6 (xq 15) + a7 (xq 31) + a8 (xq 3)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26)) + (b3 (yq 8) + b4 (yq 26) + b5 (yq 2)) + (b6 (yq 15) + b7 (yq 31) + b8 (yq 3)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a5 (xq 2) + b0 (yq 2) + b5 (yq 2)) + (a8 (xq 3) + b8 (yq 3)) + (m0 (q 4)) + 0 + (m2 (q 6)) + 0 + (m6 (q 8) + a1 (xq 8) + a3 (xq 8) + b1 (yq 8) + b3 (yq 8)) + 0 + (m8 (q 10)) + 0 + (m9 (q 12)) + 0 + 0 + (m4 (q 15) + m11 (q 15) + a6 (xq 15) + b6 (yq 15)) + (m13 (q 16)) + 0 + (m15 (q 18)) + 0 + 0 + 0 + (m17 (q 22)) + 0 + (m1 (q 24)) + (m10 (q 25)) + (m7 (q 26) + a2 (xq 26) + a4 (xq 26) + b2 (yq 26) + b4 (yq 26)) + 0 + 0 + 0 + 0 + (m5 (q 31) + m12 (q 31) + a7 (xq 31) + b7 (yq 31)) + 0 + (m14 (q 33)) + 0 + 0 + 0 + (m16 (q 37)) + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + (m3 (q 48)) = _; abel
  have hbud : (4 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) + 6 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 4 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 3 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 12 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) + 7 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 2 * Sx q 9 ^ 2 + 2 * Sx q 3 ^ 2 + 2 * Sx q 4 ^ 2 + 2 * Sy q 4 ^ 2) + 240 ≤ 1 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_5, h2d_7, h2d_8, h2d_9, h2d_11, h2d_13, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcy_0, hcy_1, hcy_2]
end L2

namespace L3
private def U : Fin 49 → ℤ := f49 (f7 3743 3935 0 4182 4332 4840 3943) (f7 3872 1 5000 0 8372 4015 4788) (f7 5640 1 3962 8476 4020 8580 7644) (f7 5320 4148 14472 3778 3983 1 6280) (f7 3743 10244 3743 1 4356 4447 5080) (f7 14616 3743 4548 3744 9828 3743 14760) (f7 3743 8164 8892 4740 3743 16200 4284)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-1103) (-2339) (-2711) (-2373) (-1057) 0) (f7 0 (-2320) (-3351) (-3547) (-3351) (-2373) 0) (f7 (-565) (-2660) (-3547) (-3743) (-3547) (-2711) 0) (f7 0 (-2315) (-3351) (-3547) (-3351) (-2349) 0) (f7 0 0 (-2315) (-2665) (-2349) 0 0) (f7 0 0 0 (-565) (-97) 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-509) (-277) (-261) (-245) (-555) 0) (f7 0 (-312) (-293) (-445) (-229) (-259) (-932)) (f7 (-707) (-312) (-296) (-589) (-445) (-261) 0) (f7 0 (-317) (-301) (-296) (-301) (-277) 0) (f7 0 0 (-317) (-307) (-283) 0 0) (f7 0 0 0 (-707) (-835) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 45 277 293 296 0 0) (f7 0 243 253 109 253 296 312) (f7 323 275 245 (-35) 109 293 0) (f7 0 237 253 109 253 277 0) (f7 0 0 237 248 277 0 0) (f7 0 0 0 (-152) 325 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 72 216 461 251 27 0) (f7 0 197 136 (-32) 461 251 (-303)) (f7 149 173 197 (-200) (-32) 224 0) (f7 0 192 136 (-32) 136 227 0) (f7 0 0 192 264 227 0 0) (f7 0 0 0 (-101) (-205) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-72) 0 (-117) (-91) (-315) 0) (f7 0 (-144) (-205) (-373) 120 283 451) (f7 (-443) (-168) (-373) (-541) 0 (-117) 0) (f7 0 (-149) (-168) (-373) (-205) 91 0) (f7 0 0 (-149) (-163) (-53) 0 0) (f7 0 0 0 (-101) (-547) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 112 (-589) (-144) (-224) (-327) 0) (f7 0 128 (-16) (-1749) (-1431) (-733) (-272)) (f7 123 144 (-1667) (-80) (-160) (-208) 0) (f7 0 96 (-1265) (-1715) (-112) (-723) 0) (f7 0 0 0 (-295) (-96) 0 0) (f7 0 0 0 (-95) (-48) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 28 16 (-815) (-176) (-224) 0) (f7 0 176 32 (-80) (-160) (-685) (-224)) (f7 304 192 80 (-1935) (-1616) (-777) 0) (f7 0 144 64 (-1740) (-1421) (-748) 0) (f7 0 0 (-12) 0 (-665) 0 0) (f7 0 0 0 (-47) 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 4647 4585 4479 4609 4601 0) (f7 0 4540 4617 4593 4585 4593 4601) (f7 4657 4444 4033 4585 3999 4585 0) (f7 0 4609 4585 4015 4585 4593 0) (f7 0 0 4593 4585 4593 0 0) (f7 0 0 0 4593 4585 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 4665 4625 4463 4593 4585 0) (f7 0 4559 4223 3975 4585 4577 4585) (f7 4657 4463 4593 3735 3983 4585 0) (f7 0 4569 4585 4577 4239 4593 0) (f7 0 0 4577 4585 4593 0 0) (f7 0 0 0 4577 4569 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 4889 4769 4729 4769 4889 0) (f7 0 4609 4489 4449 4489 4609 4809) (f7 4609 4409 4289 4249 4289 4409 0) (f7 0 4289 4169 4129 4169 4289 0) (f7 0 0 4129 4089 4129 0 0) (f7 0 0 0 4129 4169 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-120) 24 56 59 0 0) (f7 0 5 53 5 16 59 0) (f7 (-187) 5 (-128) (-43) 0 56 0) (f7 0 0 16 0 16 35 0) (f7 0 0 0 11 35 0 0) (f7 0 0 0 0 (-517) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 608 560 472 571 563 0) (f7 0 557 589 560 240 571 992) (f7 507 421 0 (-240) 0 472 0) (f7 0 512 240 0 240 925 0) (f7 0 0 512 427 925 0 0) (f7 0 0 0 507 475 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 751 751 32 751 751 0) (f7 0 97 751 751 751 751 751) (f7 751 751 751 (-1285) (-887) 0 0) (f7 0 159 751 751 751 751 0) (f7 0 0 751 751 751 0 0) (f7 0 0 0 751 751 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 (-653) 0 0 0 0 0) (f7 0 (-759) (-1008) 0 0 0 0) (f7 0 (-665) (-797) 0 0 0 0) (f7 0 0 0 (-864) 0 0 0) (f7 0 0 0 0 0 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 45 (-3) 45 32 0 0) (f7 0 (-21) 45 (-19) 37 32 0) (f7 (-480) 37 (-91) 0 0 91 0) (f7 0 (-27) 37 (-91) 37 27 0) (f7 0 0 (-27) 0 8 0 0) (f7 0 0 0 0 (-624) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 16 (-8) (-56) 27 (-29) 0) (f7 0 (-27) (-256) (-480) (-256) 27 (-247)) (f7 (-101) (-107) (-480) (-704) (-480) (-56) 0) (f7 0 (-32) (-256) 19 (-256) 19 0) (f7 0 0 (-32) (-101) 3 0 0) (f7 0 0 0 (-101) (-149) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 19 51 53 (-243) 0) (f7 0 0 91 (-133) 11 53 (-620)) (f7 (-395) 67 (-133) 355 192 51 0) (f7 0 (-5) 67 139 11 29 0) (f7 0 0 (-5) 67 29 0 0) (f7 0 0 0 0 (-523) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 43 (-29) (-93) 5 77 0) (f7 0 (-48) (-325) (-565) (-325) 5 (-188)) (f7 21 (-144) (-565) (-120) (-565) (-67) 0) (f7 0 (-53) (-325) (-565) (-325) (-19) 0) (f7 0 0 (-53) (-139) (-19) 0 0) (f7 0 0 0 (-59) (-91) 0 0)
private def m17 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 139 51 51 85 (-115) 0) (f7 0 32 (-53) (-229) (-53) 85 (-428)) (f7 (-235) 0 (-229) (-405) (-229) 51 0) (f7 0 27 (-53) (-229) (-53) 61 0) (f7 0 0 27 5 61 0 0) (f7 0 0 0 (-235) (-331) 0 0)
private def m18 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 27 (-61) (-5) (-27) 61 0) (f7 0 (-61) 27 83 53 (-27) 61) (f7 37 (-51) 0 0 0 0 0) (f7 0 (-85) 3 0 0 (-51) 0) (f7 0 0 (-85) (-51) (-51) 0 0) (f7 0 0 0 37 37 0 0)
private def a0 : Fin 7 → ℤ := f7 (-16) (-16) 0 0 0 0 0
private def a1 : Fin 7 → ℤ := f7 (-16) 0 0 0 (-8) 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 4007 4007 4007 4007 4007 4007 4007
private def b1 : Fin 7 → ℤ := f7 0 0 (-35) 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 16 8 0 (-8) (-16) (-24) (-32)
private def a4 : Fin 7 → ℤ := f7 32 24 16 8 0 (-8) (-16)
private def a5 : Fin 7 → ℤ := f7 24 16 8 0 (-8) (-16) (-24)
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-161)
private def b4 : Fin 7 → ℤ := f7 0 (-35) 0 0 0 0 (-161)
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 35 17 0 (-17) (-35) (-596) 4
private def a7 : Fin 7 → ℤ := f7 13 (-4) (-21) (-172) 17 0 (-17)
private def a8 : Fin 7 → ℤ := f7 (-8) 32 47 71 111 8 (-229)
private def b6 : Fin 7 → ℤ := f7 4929 4995 5060 5125 5191 5256 5321
private def b7 : Fin 7 → ℤ := f7 5653 5719 5227 5849 5915 5980 6045
private def b8 : Fin 7 → ℤ := f7 8 32 65 105 161 233 (-348)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a5 (xIdx s) + b0 (yIdx s) + b5 (yIdx s)
  | 3 => a8 (xIdx s) + b8 (yIdx s)
  | 4 => m0 s
  | 6 => m2 s
  | 8 => m6 s + a1 (xIdx s) + a3 (xIdx s) + b1 (yIdx s) + b3 (yIdx s)
  | 10 => m8 s
  | 12 => m9 s
  | 15 => m4 s + m11 s + a6 (xIdx s) + b6 (yIdx s)
  | 16 => m13 s
  | 18 => m15 s
  | 22 => m17 s
  | 24 => m1 s
  | 25 => m10 s
  | 26 => m7 s + a2 (xIdx s) + a4 (xIdx s) + b2 (yIdx s) + b4 (yIdx s)
  | 31 => m5 s + m12 s + a7 (xIdx s) + b7 (yIdx s)
  | 33 => m14 s
  | 37 => m16 s
  | 45 => m18 s
  | 48 => m3 s
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 7 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 34 && i.val != 35 && i.val != 38 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 36 && s.val != 28 && s.val != 35 && s.val != 27 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 34 && s.val != 6 && s.val != 40 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 45 && s.val == 8))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_5_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 4 * ((2 + X s0 + X s1) ^ 2 + (-2 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_7_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 6 * ((-4 + X s0 + X s1) ^ 2 + (8 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 4 * ((-2 + X s0 + X s1) ^ 2 + (-8 + Y s0 + Y s1) ^ 2) ≤ -288 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 2 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 9170 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m8 s0 - 10 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 4089 := by decide +kernel
private lemma b2_13_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 12 * ((4 + X s0 + X s1) ^ 2 + (4 + Y s0 + Y s1) ^ 2) ≤ 566 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 0 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 751 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 18 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m17 s0 + m18 s1 - 22 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-6), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a3, (-4), fun _ => 0), (26, a4, 0, fun _ => 0), (2, a5, (-2), fun s => 2 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -24 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a6, (-6), fun _ => 0), (31, a7, 0, fun s => 8 * s ^ 2), (3, a8, 6, fun s => 2 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ -10 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-2), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 4007 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b3, (-4), fun _ => 0), (26, b4, 0, fun _ => 0), (2, b5, 2, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b6, (-6), fun _ => 0), (31, b7, 0, fun s => 8 * s ^ 2), (3, b8, 6, fun s => 2 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 11204 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 263690 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = -64202 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq7 : q 7 = 36) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 27) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq34 : q 34 = 34) (hq35 : q 35 = 6) (hq38 : q 38 = 40) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_45_8 : q 45 ≠ 8) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq38.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 45 && (q i).val == 8)) = true := by
      by_cases hi : i = 45
      · subst hi; have : ((q 45).val == 8) = false := beq_false_of_ne (fun e => hne_45_8 (Fin.ext e)); simp [this]
      · have : (i.val == 45) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; exact hc1
  have hlink : ∀ i : Fin 49, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
    by_cases hk38 : i = 38
    · subst hk38; rw [hq38]; decide +kernel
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk38 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 49, W i * R (q i)) ≤ 199488 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 1 * W i * R (q i)) = 1 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_5 : (m0 (q 4) + m1 (q 24)) - 4 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) ≤ 0 := by
    have hne : q 4 ≠ q 24 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_5_ok (q 4) (q 24) hne (hokS 4 (by decide)) (hokS 24 (by decide))
    have heq : (Sx q 5 ^ 2 + Sy q 5 ^ 2) = (2 + X (q 4) + X (q 24)) ^ 2 + (-2 + Y (q 4) + Y (q 24)) ^ 2 := by
      rw [Sx_5, Sy_5, hq9, hq14, hq19, hq29, hq34, hq39, hq44, Xf_28, Xf_44, Xf_47, Xf_13, Xf_34, Xf_1, Xf_7, Yf_28, Yf_44, Yf_47, Yf_13, Yf_34, Yf_1, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_7 : (m2 (q 6) + m3 (q 48)) - 6 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) ≤ 0 := by
    have hne : q 6 ≠ q 48 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_7_ok (q 6) (q 48) hne (hokS 6 (by decide)) (hokS 48 (by decide))
    have heq : (Sx q 7 ^ 2 + Sy q 7 ^ 2) = (-4 + X (q 6) + X (q 48)) ^ 2 + (8 + Y (q 6) + Y (q 48)) ^ 2 := by
      rw [Sx_7, Sy_7, hq13, hq20, hq27, hq34, hq41, Xf_27, Xf_5, Xf_2, Xf_34, Xf_42, Yf_27, Yf_5, Yf_2, Yf_34, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_8 : (m4 (q 15) + m5 (q 31)) - 4 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ -288 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-2 + X (q 15) + X (q 31)) ^ 2 + (-8 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_36, Xf_48, Xf_1, Xf_0, Yf_36, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m6 (q 8) + m7 (q 26)) - 2 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 9170 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m8 (q 10) - 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 4089 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_13 : (m9 (q 12) + m10 (q 25)) - 12 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) ≤ 566 := by
    have hne : q 12 ≠ q 25 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_13_ok (q 12) (q 25) hne (hokS 12 (by decide)) (hokS 25 (by decide))
    have heq : (Sx q 13 ^ 2 + Sy q 13 ^ 2) = (4 + X (q 12) + X (q 25)) ^ 2 + (4 + Y (q 12) + Y (q 25)) ^ 2 := by
      rw [Sx_13, Sy_13, hq38, Xf_40, Yf_40]; try ring
    rw [heq]; linarith
  have h2d_16 : (m11 (q 15) + m12 (q 31)) - 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 751 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m13 (q 16) + m14 (q 33)) - 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m15 (q 18) + m16 (q 37)) - 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m17 (q 22) + m18 (q 45)) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a3 (xq 8) + a4 (xq 26) + a5 (xq 2)) - (2 * Sx q 3 ^ 2) ≤ -24 := by
    convert chainVal_zero_le_dpList xq sx1 (-24) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq38, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_40, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a6 (xq 15) + a7 (xq 31) + a8 (xq 3)) - (8 * Sx q 16 ^ 2 + 2 * Sx q 4 ^ 2) ≤ -10 := by
    convert chainVal_zero_le_dpList xq sx2 (-10) dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_36, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26)) - (0) ≤ 4007 := by
    convert chainVal_zero_le_dpList yq sy0 4007 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b3 (yq 8) + b4 (yq 26) + b5 (yq 2)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq]; ring
  have hcy_2 : (b6 (yq 15) + b7 (yq 31) + b8 (yq 3)) - (8 * Sy q 16 ^ 2 + 2 * Sy q 4 ^ 2) ≤ 11204 := by
    convert chainVal_zero_le_dpList yq sy2 11204 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_36, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 24 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_27, Xf_2, Xf_42, Yf_27, Yf_2, Yf_42]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 4) + m1 (q 24)) + (m2 (q 6) + m3 (q 48)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 8) + m7 (q 26)) + (m8 (q 10)) + (m9 (q 12) + m10 (q 25)) + (m11 (q 15) + m12 (q 31)) + (m13 (q 16) + m14 (q 33)) + (m15 (q 18) + m16 (q 37)) + (m17 (q 22) + m18 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26)) + (a3 (xq 8) + a4 (xq 26) + a5 (xq 2)) + (a6 (xq 15) + a7 (xq 31) + a8 (xq 3)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26)) + (b3 (yq 8) + b4 (yq 26) + b5 (yq 2)) + (b6 (yq 15) + b7 (yq 31) + b8 (yq 3)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a5 (xq 2) + b0 (yq 2) + b5 (yq 2)) + (a8 (xq 3) + b8 (yq 3)) + (m0 (q 4)) + 0 + (m2 (q 6)) + 0 + (m6 (q 8) + a1 (xq 8) + a3 (xq 8) + b1 (yq 8) + b3 (yq 8)) + 0 + (m8 (q 10)) + 0 + (m9 (q 12)) + 0 + 0 + (m4 (q 15) + m11 (q 15) + a6 (xq 15) + b6 (yq 15)) + (m13 (q 16)) + 0 + (m15 (q 18)) + 0 + 0 + 0 + (m17 (q 22)) + 0 + (m1 (q 24)) + (m10 (q 25)) + (m7 (q 26) + a2 (xq 26) + a4 (xq 26) + b2 (yq 26) + b4 (yq 26)) + 0 + 0 + 0 + 0 + (m5 (q 31) + m12 (q 31) + a7 (xq 31) + b7 (yq 31)) + 0 + (m14 (q 33)) + 0 + 0 + 0 + (m16 (q 37)) + 0 + 0 + 0 + 0 + 0 + 0 + 0 + (m18 (q 45)) + 0 + 0 + (m3 (q 48)) = _; abel
  have hbud : (4 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) + 6 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 4 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 2 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 12 * (Sx q 13 ^ 2 + Sy q 13 ^ 2) + 0 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 2 * Sx q 3 ^ 2 + 8 * Sx q 16 ^ 2 + 2 * Sx q 4 ^ 2 + 8 * Sy q 16 ^ 2 + 2 * Sy q 4 ^ 2) + 240 ≤ 1 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_5, h2d_7, h2d_8, h2d_9, h2d_11, h2d_13, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcy_0, hcy_1, hcy_2]
end L3

namespace L4
private def U : Fin 49 → ℤ := f49 (f7 (-1300) (-1108) 0 (-660) (-948) 4840 (-908)) (f7 3872 1 5000 0 8372 0 4788) (f7 5640 1 (-804) 8476 (-972) 8580 7644) (f7 5320 (-860) 14472 (-1004) (-664) (-506) 6280) (f7 (-1300) 10244 (-1300) 0 4356 (-852) 5080) (f7 14616 (-1300) (-524) 1 9828 (-1300) 14760) (f7 (-1300) 8164 8892 (-236) (-1300) 16200 (-908))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 3908 2648 2284 2648 3884 0) (f7 0 2680 1692 1496 1692 2648 4996) (f7 4360 2340 1496 1300 1496 2348 0) (f7 0 2728 1692 1496 1700 2704 0) (f7 0 0 2728 2412 2728 3964 0) (f7 0 0 0 4549 5063 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-240) 8 24 0 (-216) 0) (f7 0 (-16) (-64) (-208) (-64) 0 (-648)) (f7 (-352) (-32) (-208) (-40) (-208) (-40) 0) (f7 0 (-80) (-32) (-208) (-72) (-56) 0) (f7 0 0 (-16) (-104) (-80) (-296) 0) (f7 0 0 0 (-541) (-715) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 80 56 80 56 (-160) 0) (f7 0 24 (-8) (-152) (-8) 56 40) (f7 (-296) 24 8 0 0 16 0) (f7 0 0 24 0 (-16) 0 0) (f7 0 0 0 0 (-24) 0 0) (f7 0 0 0 0 0 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 80 312 80 (-64) 0) (f7 0 48 0 0 0 80 0) (f7 (-176) 24 (-224) 0 0 16 0) (f7 0 0 24 0 0 24 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 120 80 80 80 (-64) 0) (f7 0 48 (-56) (-224) 312 80 (-448)) (f7 (-176) 24 (-224) (-392) 240 16 0) (f7 0 0 (-56) (-224) 216 24 0) (f7 0 0 0 (-48) 0 (-144) 0) (f7 0 0 0 (-365) (-515) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-905) (-1265) (-593) (-673) (-721) 0) (f7 0 (-321) (-465) (-577) (-657) (-1137) (-721)) (f7 (-705) (-388) (-481) (-593) (-2129) (-1313) 0) (f7 0 (-436) (-1769) (-577) (-580) (-1065) 0) (f7 0 0 (-532) (-580) (-1041) (-801) 0) (f7 0 0 0 (-575) (-580) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 980 836 724 644 596 0) (f7 0 996 852 740 660 116 596) (f7 1041 929 836 (-759) (-383) 433 0) (f7 0 881 (-516) 740 737 188 0) (f7 0 0 164 (-44) 212 452 0) (f7 0 0 0 743 737 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 95 45 28 0 95 0) (f7 0 45 (-345) (-24) (-7) 45 87) (f7 115 28 (-499) (-41) (-483) 28 0) (f7 0 45 (-7) (-24) (-7) 45 0) (f7 0 0 45 28 45 121 0) (f7 0 0 0 3 20 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 77 (-36) (-117) 25 75 0) (f7 0 25 (-27) (-44) (-27) 25 32) (f7 95 8 (-44) (-824) (-44) 8 0) (f7 0 (-31) (-27) (-44) (-27) 25 0) (f7 0 0 (-9) 8 25 101 0) (f7 0 0 0 (-17) 0 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-188) (-308) (-348) (-308) (-188) 0) (f7 0 (-468) (-588) (-628) (-588) (-468) (-268)) (f7 (-468) (-668) (-788) (-828) (-788) (-668) 0) (f7 0 (-788) (-908) (-948) (-908) (-788) 0) (f7 0 0 (-948) (-988) (-948) (-828) 0) (f7 0 0 0 (-948) (-908) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1725 1565 637 893 1469 0) (f7 0 1565 1405 (-339) 85 1309 1405) (f7 1693 456 (-387) (-699) 1181 1213 0) (f7 0 1437 1277 (-339) 0 1181 0) (f7 0 0 752 496 1181 1405 0) (f7 0 0 0 1245 1277 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-120) (-496) (-640) (-384) 192 0) (f7 0 (-656) (-1304) 96 64 96 128) (f7 480 (-328) 96 0 (-32) 0 0) (f7 0 (-589) 64 (-1616) (-1277) (-32) 0) (f7 0 0 96 0 (-32) 192 0) (f7 0 0 0 (-32) 0 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-512) (-224) (-184) (-224) (-160) 0) (f7 0 (-256) (-240) (-368) (-160) (-224) (-952)) (f7 (-176) (-240) (-176) (-160) (-368) (-248) 0) (f7 0 (-304) (-240) (-368) (-248) (-280) 0) (f7 0 0 (-304) (-312) (-304) (-568) 0) (f7 0 0 0 (-829) (-1019) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 304 304 312 304 328 0) (f7 0 272 0 0 0 304 240) (f7 312 248 (-224) (-448) (-224) 240 0) (f7 0 224 0 224 0 248 0) (f7 0 0 224 120 224 288 0) (f7 0 0 0 83 288 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-48) 24 96 24 (-192) 0) (f7 0 (-8) 72 88 16 24 (-16)) (f7 (-56) 16 0 16 (-56) (-16) 0) (f7 0 (-56) (-40) 0 16 (-32) 0) (f7 0 0 (-56) 16 (-56) (-104) 0) (f7 0 0 0 0 16 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 104 56 (-16) 56 128 0) (f7 0 24 (-296) (-536) (-296) 56 128) (f7 88 16 56 (-776) 0 (-16) 0) (f7 0 (-24) (-296) (-536) (-304) 0 0) (f7 0 0 (-24) (-144) (-24) 48 0) (f7 0 0 0 (-101) (-179) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-16) 72 64 72 (-48) 0) (f7 0 40 160 (-264) (-88) 72 0) (f7 168 8 0 (-440) 0 0 0) (f7 0 (-8) (-88) (-264) (-96) 16 0) (f7 0 0 (-8) (-64) (-8) (-72) 0) (f7 0 0 0 0 104 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 72 (-72) (-176) (-72) 96 0) (f7 0 (-104) 72 (-792) (-520) 8 (-80)) (f7 88 (-232) (-792) (-1064) (-792) (-240) 0) (f7 0 (-152) (-520) (-792) (-528) (-128) 0) (f7 0 0 (-152) (-304) (-152) 16 0) (f7 0 0 0 24 16 0 0)
private def a0 : Fin 7 → ℤ := f7 (-983) (-983) (-983) (-983) (-983) (-983) (-983)
private def a1 : Fin 7 → ℤ := f7 0 0 0 (-56) 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-467) 0 (-21) (-16) 0 0 0
private def b1 : Fin 7 → ℤ := f7 0 (-93) 0 0 0 0 (-152)
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 141 103 56 17 0 (-4) (-43)
private def a5 : Fin 7 → ℤ := f7 85 47 0 (-39) (-56) (-60) (-99)
private def a6 : Fin 7 → ℤ := f7 67 32 3 (-21) (-40) (-80) (-104)
private def a7 : Fin 7 → ℤ := f7 112 120 96 72 32 8 (-11)
private def b4 : Fin 7 → ℤ := f7 (-416) (-460) (-515) (-513) (-531) (-529) (-547)
private def b5 : Fin 7 → ℤ := f7 140 85 68 69 52 53 (-1)
private def b6 : Fin 7 → ℤ := f7 27 (-40) 0 (-21) (-29) (-48) (-72)
private def b7 : Fin 7 → ℤ := f7 80 56 37 29 8 0 (-19)
private def a8 : Fin 7 → ℤ := f7 (-16) (-8) 0 (-8) 0 (-8) 0
private def a9 : Fin 7 → ℤ := f7 (-16) (-8) 0 (-501) 0 (-8) 0
private def a10 : Fin 7 → ℤ := f7 8 0 8 (-40) (-40) 0 (-389)
private def b8 : Fin 7 → ℤ := f7 (-120) (-80) (-40) 0 40 80 120
private def b9 : Fin 7 → ℤ := f7 (-160) (-120) (-80) (-40) 0 40 80
private def b10 : Fin 7 → ℤ := f7 (-128) (-88) (-48) (-8) 32 72 96
private def a11 : Fin 7 → ℤ := f7 40 32 0 (-8) (-28) (-48) (-533)
private def a12 : Fin 7 → ℤ := f7 68 60 (-12) 20 0 (-20) (-40)
private def a13 : Fin 7 → ℤ := f7 (-108) (-60) (-80) (-100) (-120) (-172) (-148)
private def b11 : Fin 7 → ℤ := f7 (-1292) (-972) (-924) (-956) (-980) (-948) (-972)
private def b12 : Fin 7 → ℤ := f7 208 184 136 184 160 208 184
private def b13 : Fin 7 → ℤ := f7 (-200) (-248) (-256) (-208) (-232) (-200) (-232)
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a6 (xIdx s) + b0 (yIdx s) + b6 (yIdx s)
  | 3 => a10 (xIdx s) + b10 (yIdx s)
  | 4 => m0 s
  | 6 => m2 s
  | 8 => m6 s + a1 (xIdx s) + a4 (xIdx s) + b1 (yIdx s) + b4 (yIdx s)
  | 10 => m8 s
  | 12 => a11 (xIdx s) + b11 (yIdx s)
  | 15 => m4 s + m9 s + a8 (xIdx s) + b8 (yIdx s)
  | 16 => m11 s
  | 18 => m13 s
  | 22 => m15 s
  | 24 => m1 s
  | 25 => a12 (xIdx s) + b12 (yIdx s)
  | 26 => m7 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 31 => m5 s + m10 s + a9 (xIdx s) + b9 (yIdx s)
  | 33 => m12 s
  | 37 => m14 s
  | 38 => a3 (xIdx s) + a7 (xIdx s) + a13 (xIdx s) + b3 (yIdx s) + b7 (yIdx s) + b13 (yIdx s)
  | 45 => m16 s
  | 48 => m3 s
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 7 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 34 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 36 && s.val != 28 && s.val != 35 && s.val != 27 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 34 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 38 && s.val == 40))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_5_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 4 * ((2 + X s0 + X s1) ^ 2 + (-2 + Y s0 + Y s1) ^ 2) ≤ 8 := by decide +kernel
private lemma b2_7_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 6 * ((-4 + X s0 + X s1) ^ 2 + (8 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_8_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 4 * ((-2 + X s0 + X s1) ^ 2 + (-8 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 4 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 72 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m8 s0 - 10 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -988 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 8 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 1341 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 18 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 22 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-10), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0), (38, a3, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -983 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-4), fun _ => 0), (26, a5, 0, fun s => 1 * s ^ 2), (2, a6, (-6), fun _ => 0), (38, a7, 0, fun s => 2 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -32 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a8, (-6), fun _ => 0), (31, a9, 0, fun _ => 0), (3, a10, 6, fun s => 2 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a11, 0, fun _ => 0), (25, a12, 0, fun _ => 0), (38, a13, 0, fun s => 12 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -88 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-6), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0), (38, b3, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, (-4), fun _ => 0), (26, b5, 0, fun s => 1 * s ^ 2), (2, b6, (-2), fun _ => 0), (38, b7, 0, fun s => 2 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -436 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b8, (-6), fun _ => 0), (31, b9, 0, fun _ => 0), (3, b10, 6, fun s => 2 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b11, 0, fun _ => 0), (25, b12, 0, fun _ => 0), (38, b13, 0, fun s => 12 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -972 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 155373 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 75680 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq7 : q 7 = 36) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 27) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq34 : q 34 = 34) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_38_40 : q 38 ≠ 40) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq7.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 38 && (q i).val == 40)) = true := by
      by_cases hi : i = 38
      · subst hi; have : ((q 38).val == 40) = false := beq_false_of_ne (fun e => hne_38_40 (Fin.ext e)); simp [this]
      · have : (i.val == 38) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; exact hc1
  have hlink : ∀ i : Fin 49, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk7 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 49, W i * R (q i)) ≤ 231053 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 1 * W i * R (q i)) = 1 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_5 : (m0 (q 4) + m1 (q 24)) - 4 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) ≤ 8 := by
    have hne : q 4 ≠ q 24 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_5_ok (q 4) (q 24) hne (hokS 4 (by decide)) (hokS 24 (by decide))
    have heq : (Sx q 5 ^ 2 + Sy q 5 ^ 2) = (2 + X (q 4) + X (q 24)) ^ 2 + (-2 + Y (q 4) + Y (q 24)) ^ 2 := by
      rw [Sx_5, Sy_5, hq9, hq14, hq19, hq29, hq34, hq39, hq44, Xf_28, Xf_44, Xf_47, Xf_13, Xf_34, Xf_1, Xf_7, Yf_28, Yf_44, Yf_47, Yf_13, Yf_34, Yf_1, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_7 : (m2 (q 6) + m3 (q 48)) - 6 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) ≤ 0 := by
    have hne : q 6 ≠ q 48 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_7_ok (q 6) (q 48) hne (hokS 6 (by decide)) (hokS 48 (by decide))
    have heq : (Sx q 7 ^ 2 + Sy q 7 ^ 2) = (-4 + X (q 6) + X (q 48)) ^ 2 + (8 + Y (q 6) + Y (q 48)) ^ 2 := by
      rw [Sx_7, Sy_7, hq13, hq20, hq27, hq34, hq41, Xf_27, Xf_5, Xf_2, Xf_34, Xf_42, Yf_27, Yf_5, Yf_2, Yf_34, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_8 : (m4 (q 15) + m5 (q 31)) - 4 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) ≤ 0 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_8_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 8 ^ 2 + Sy q 8 ^ 2) = (-2 + X (q 15) + X (q 31)) ^ 2 + (-8 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_8, Sy_8, hq7, hq23, hq39, hq47, Xf_36, Xf_48, Xf_1, Xf_0, Yf_36, Yf_48, Yf_1, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_9 : (m6 (q 8) + m7 (q 26)) - 4 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 72 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m8 (q 10) - 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -988 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_16 : (m9 (q 15) + m10 (q 31)) - 8 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 1341 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m11 (q 16) + m12 (q 33)) - 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m13 (q 18) + m14 (q 37)) - 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) - (0) ≤ -983 := by
    convert chainVal_zero_le_dpList xq sx0 (-983) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) - (1 * Sx q 9 ^ 2 + 2 * Sx q 3 ^ 2) ≤ -32 := by
    convert chainVal_zero_le_dpList xq sx1 (-32) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a8 (xq 15) + a9 (xq 31) + a10 (xq 3)) - (2 * Sx q 4 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_36, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a11 (xq 12) + a12 (xq 25) + a13 (xq 38)) - (12 * Sx q 13 ^ 2) ≤ -88 := by
    convert chainVal_zero_le_dpList xq sx3 (-88) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) - (1 * Sy q 9 ^ 2 + 2 * Sy q 3 ^ 2) ≤ -436 := by
    convert chainVal_zero_le_dpList yq sy1 (-436) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b8 (yq 15) + b9 (yq 31) + b10 (yq 3)) - (2 * Sy q 4 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_4, hq7, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_36, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b11 (yq 12) + b12 (yq 25) + b13 (yq 38)) - (12 * Sy q 13 ^ 2) ≤ -972 := by
    convert chainVal_zero_le_dpList yq sy3 (-972) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 24 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_27, Xf_2, Xf_42, Yf_27, Yf_2, Yf_42]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 4) + m1 (q 24)) + (m2 (q 6) + m3 (q 48)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 8) + m7 (q 26)) + (m8 (q 10)) + (m9 (q 15) + m10 (q 31)) + (m11 (q 16) + m12 (q 33)) + (m13 (q 18) + m14 (q 37)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) + (a8 (xq 15) + a9 (xq 31) + a10 (xq 3)) + (a11 (xq 12) + a12 (xq 25) + a13 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) + (b8 (yq 15) + b9 (yq 31) + b10 (yq 3)) + (b11 (yq 12) + b12 (yq 25) + b13 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a6 (xq 2) + b0 (yq 2) + b6 (yq 2)) + (a10 (xq 3) + b10 (yq 3)) + (m0 (q 4)) + 0 + (m2 (q 6)) + 0 + (m6 (q 8) + a1 (xq 8) + a4 (xq 8) + b1 (yq 8) + b4 (yq 8)) + 0 + (m8 (q 10)) + 0 + (a11 (xq 12) + b11 (yq 12)) + 0 + 0 + (m4 (q 15) + m9 (q 15) + a8 (xq 15) + b8 (yq 15)) + (m11 (q 16)) + 0 + (m13 (q 18)) + 0 + 0 + 0 + (m15 (q 22)) + 0 + (m1 (q 24)) + (a12 (xq 25) + b12 (yq 25)) + (m7 (q 26) + a2 (xq 26) + a5 (xq 26) + b2 (yq 26) + b5 (yq 26)) + 0 + 0 + 0 + 0 + (m5 (q 31) + m10 (q 31) + a9 (xq 31) + b9 (yq 31)) + 0 + (m12 (q 33)) + 0 + 0 + 0 + (m14 (q 37)) + (a3 (xq 38) + a7 (xq 38) + a13 (xq 38) + b3 (yq 38) + b7 (yq 38) + b13 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m16 (q 45)) + 0 + 0 + (m3 (q 48)) = _; abel
  have hbud : (4 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) + 6 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 4 * (Sx q 8 ^ 2 + Sy q 8 ^ 2) + 4 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 8 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 1 * Sx q 9 ^ 2 + 2 * Sx q 3 ^ 2 + 2 * Sx q 4 ^ 2 + 12 * Sx q 13 ^ 2 + 1 * Sy q 9 ^ 2 + 2 * Sy q 3 ^ 2 + 2 * Sy q 4 ^ 2 + 12 * Sy q 13 ^ 2) + 240 ≤ 1 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_5, h2d_7, h2d_8, h2d_9, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcy_0, hcy_1, hcy_2, hcy_3]
end L4

namespace L5
private def U : Fin 49 → ℤ := f49 (f7 (-883) (-691) 0 (-295) (-395) 4840 (-283)) (f7 437 0 5000 0 8372 0 4788) (f7 5640 0 (-171) 8476 (-558) 8580 7644) (f7 5320 (-451) 14472 (-739) (-64) 0 6280) (f7 (-883) 10244 (-883) 1014 4356 (-659) 5080) (f7 14616 (-883) (-112) 226 9828 (-883) 14760) (f7 (-883) 8164 8892 181 (-883) 16200 (-715))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 3515 2279 1907 2239 3475 0) (f7 0 2279 1275 1079 1275 2239 4460) (f7 3996 1939 1079 883 1079 1915 0) (f7 0 2311 1275 1079 1275 2271 0) (f7 0 3547 2311 1955 2271 3507 0) (f7 0 0 0 4036 4497 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-152) (-168) (-152) (-144) (-144) 0) (f7 0 (-168) (-184) (-344) (-160) (-144) (-665)) (f7 (-541) (-184) (-344) (-488) (-344) (-160) 0) (f7 0 (-216) (-200) (-200) (-192) (-176) 0) (f7 0 (-432) (-216) (-200) (-176) (-392) 0) (f7 0 0 0 (-581) (-702) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 192 176 192 200 (-16) 0) (f7 0 160 144 176 216 200 (-321)) (f7 (-197) 160 0 (-144) 168 184 0) (f7 0 128 144 0 144 168 0) (f7 0 (-88) 128 160 168 184 0) (f7 0 0 0 (-237) (-358) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-320) (-32) (-168) (-136) 328 0) (f7 0 (-176) (-104) (-432) (-264) (-136) (-537)) (f7 (-437) (-200) (-432) (-600) (-432) (-176) 0) (f7 0 (-208) (-264) (-432) (-264) (-168) 0) (f7 0 (-352) (-208) (-184) (-168) (-312) 0) (f7 0 0 0 (-477) (-574) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 112 400 520 296 152 0) (f7 0 256 328 0 168 296 0) (f7 208 232 0 (-168) 0 256 0) (f7 0 224 232 0 168 264 0) (f7 0 152 224 296 264 120 0) (f7 0 0 0 272 0 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 472 472 472 472 472 0) (f7 0 472 472 472 472 472 472) (f7 472 472 0 472 472 472 0) (f7 0 472 472 (-91) 472 472 0) (f7 0 472 472 472 472 472 0) (f7 0 0 0 472 472 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 0 0 0 0 0) (f7 0 0 (-335) (-595) 0 0 0) (f7 0 0 0 (-203) (-80) 0 0) (f7 0 0 0 0 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 269 149 109 149 269 0) (f7 0 (-11) (-131) (-171) (-131) (-11) 189) (f7 (-11) (-211) (-331) (-371) (-331) (-211) 0) (f7 0 (-331) (-451) (-491) (-451) (-331) 0) (f7 0 (-371) (-491) (-531) (-491) (-371) 0) (f7 0 0 0 (-491) (-451) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 208 239 90 (-480) (-30) 0) (f7 0 (-442) 149 0 (-90) (-120) (-90)) (f7 548 (-492) (-887) (-1891) (-1596) (-149) 0) (f7 0 309 149 0 (-90) (-499) 0) (f7 0 208 189 0 0 (-30) 0) (f7 0 0 0 129 159 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 246 227 239 149 120 0) (f7 0 508 (-543) (-1547) (-1252) 0 60) (f7 545 (-343) (-737) (-1741) 30 0 0) (f7 0 (-112) 299 (-1335) 60 (-350) 0) (f7 0 488 339 (-505) 149 120 0) (f7 0 0 0 279 309 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-552) (-488) (-440) (-448) (-712) 0) (f7 0 (-488) (-424) (-584) (-456) (-448) (-1049)) (f7 (-520) (-472) (-584) (-712) (-424) (-416) 0) (f7 0 (-520) (-456) (-424) (-456) (-480) 0) (f7 0 (-544) (-520) (-488) (-480) (-544) 0) (f7 0 0 0 (-424) (-1086) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 544 480 488 520 544 0) (f7 0 480 224 0 224 520 584) (f7 480 400 0 488 0 472 0) (f7 0 448 224 0 224 488 0) (f7 0 472 448 384 488 552 0) (f7 0 0 0 403 362 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-237) (-21) 11 19 (-197) 0) (f7 0 (-21) (-37) 35 (-37) 19 (-502)) (f7 (-53) 19 91 (-325) (-181) 3 0) (f7 0 (-53) (-37) (-181) 59 (-13) 0) (f7 0 (-269) (-53) 19 (-13) (-229) 0) (f7 0 0 0 91 59 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 85 13 (-51) 53 125 0) (f7 0 13 (-291) (-531) (-291) 53 125) (f7 69 (-83) (-531) (-771) (-531) (-59) 0) (f7 0 (-19) 37 (-35) (-291) 21 0) (f7 0 53 (-19) (-11) 21 93 0) (f7 0 0 0 0 (-25) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-56) 32 93 72 (-48) 0) (f7 0 32 (-56) (-256) 160 72 (-289)) (f7 49 0 32 (-432) (-256) 24 0) (f7 0 0 (-80) 0 (-80) 40 0) (f7 0 (-120) 0 (-16) 40 (-48) 0) (f7 0 0 0 (-237) 128 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 48 (-120) (-216) 0 88 0) (f7 0 (-120) 48 (-792) (-520) (-80) 39) (f7 64 (-248) (-792) 16 (-792) 0 0) (f7 0 (-72) (-520) (-72) 56 (-32) 0) (f7 0 16 (-152) (-93) (-112) 56 0) (f7 0 0 0 (-5) 2 0 0)
private def a0 : Fin 7 → ℤ := f7 (-643) (-655) (-659) (-655) (-659) (-679) (-683)
private def a1 : Fin 7 → ℤ := f7 56 52 40 28 (-16) 12 0
private def a2 : Fin 7 → ℤ := f7 20 40 28 16 4 0 (-12)
private def a3 : Fin 7 → ℤ := f7 28 32 20 16 4 (-8) (-20)
private def b0 : Fin 7 → ℤ := f7 24 0 24 24 24 24 24
private def b1 : Fin 7 → ℤ := f7 (-24) (-64) (-127) (-24) (-46) (-24) (-24)
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 (-68) 0 (-52) (-80) (-60) 8 (-44)
private def a5 : Fin 7 → ℤ := f7 (-64) 4 (-48) (-76) (-56) 12 (-40)
private def a6 : Fin 7 → ℤ := f7 24 20 16 12 8 4 0
private def a7 : Fin 7 → ℤ := f7 20 16 12 8 4 0 (-4)
private def b4 : Fin 7 → ℤ := f7 (-396) (-423) (-456) (-444) (-439) (-423) (-456)
private def b5 : Fin 7 → ℤ := f7 60 33 0 12 17 33 0
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a8 : Fin 7 → ℤ := f7 77 0 146 (-44) (-67) (-32) 3
private def a9 : Fin 7 → ℤ := f7 109 143 178 (-12) (-35) 0 35
private def a10 : Fin 7 → ℤ := f7 64 88 0 (-120) (-96) (-72) (-92)
private def a11 : Fin 7 → ℤ := f7 (-180) (-140) (-116) (-140) (-148) (-156) (-148)
private def b8 : Fin 7 → ℤ := f7 872 917 432 1052 1141 1195 1284
private def b9 : Fin 7 → ℤ := f7 (-323) (-278) (-763) (-143) (-54) 0 89
private def b10 : Fin 7 → ℤ := f7 (-1060) (-168) (-112) (-25) 31 0 (-57)
private def b11 : Fin 7 → ℤ := f7 32 72 104 80 136 176 136
private def a12 : Fin 7 → ℤ := f7 38 42 0 4 52 10 13
private def a13 : Fin 7 → ℤ := f7 (-20) 28 (-13) (-10) (-76) (-4) 0
private def a14 : Fin 7 → ℤ := f7 (-92) 52 10 13 (-164) 20 23
private def b12 : Fin 7 → ℤ := f7 (-586) (-579) (-595) (-588) (-581) (-539) (-532)
private def b13 : Fin 7 → ℤ := f7 2 9 (-63) (-48) 7 49 56
private def b14 : Fin 7 → ℤ := f7 (-47) (-40) (-208) (-49) (-42) 0 7
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a6 (xIdx s) + b0 (yIdx s) + b6 (yIdx s)
  | 3 => a11 (xIdx s) + b11 (yIdx s)
  | 4 => m0 s
  | 6 => m2 s
  | 7 => a10 (xIdx s) + b10 (yIdx s)
  | 8 => m4 s + a1 (xIdx s) + a4 (xIdx s) + b1 (yIdx s) + b4 (yIdx s)
  | 10 => m6 s
  | 12 => a12 (xIdx s) + b12 (yIdx s)
  | 15 => m7 s + a8 (xIdx s) + b8 (yIdx s)
  | 16 => m9 s
  | 18 => m11 s
  | 22 => m13 s
  | 24 => m1 s
  | 25 => a13 (xIdx s) + b13 (yIdx s)
  | 26 => m5 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 31 => m8 s + a9 (xIdx s) + b9 (yIdx s)
  | 33 => m10 s
  | 37 => m12 s
  | 38 => a3 (xIdx s) + a7 (xIdx s) + a14 (xIdx s) + b3 (yIdx s) + b7 (yIdx s) + b14 (yIdx s)
  | 45 => m14 s
  | 48 => m3 s
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 9 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 34 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 28 && s.val != 35 && s.val != 27 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 34 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 7 && s.val == 21)) && (!(i.val == 7 && s.val == 36))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 1 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_5_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 4 * ((2 + X s0 + X s1) ^ 2 + (-2 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_7_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 6 * ((-4 + X s0 + X s1) ^ 2 + (8 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 0 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 472 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m6 s0 - 10 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -531 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 7 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 192 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 16 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 18 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 22 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-10), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0), (38, a3, 0, fun s => 1 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -631 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-4), fun _ => 0), (26, a5, 0, fun s => 6 * s ^ 2), (2, a6, (-6), fun _ => 0), (38, a7, 0, fun s => 1 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -60 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a8, (-6), fun _ => 0), (31, a9, 0, fun _ => 0), (7, a10, 0, fun s => 4 * s ^ 2), (3, a11, 2, fun s => 2 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 20 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a12, 0, fun _ => 0), (25, a13, 0, fun _ => 0), (38, a14, 0, fun s => 12 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 52 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-6), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0), (38, b3, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, (-4), fun _ => 0), (26, b5, 0, fun s => 1 * s ^ 2), (2, b6, (-2), fun _ => 0), (38, b7, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ -399 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b8, (-6), fun _ => 0), (31, b9, 0, fun _ => 0), (7, b10, 2, fun s => 4 * s ^ 2), (3, b11, 8, fun s => 2 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 1102 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b12, 0, fun _ => 0), (25, b13, 0, fun _ => 0), (38, b14, 0, fun s => 12 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -579 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 162096 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 67248 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 27) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq34 : q 34 = 34) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_7_21 : q 7 ≠ 21) (hne_7_36 : q 7 ≠ 36) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
  have hlink : ∀ i : Fin 49, 1 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 1 * (∑ i : Fin 49, W i * R (q i)) ≤ 229344 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 1 * W i * R (q i)) = 1 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_5 : (m0 (q 4) + m1 (q 24)) - 4 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) ≤ 0 := by
    have hne : q 4 ≠ q 24 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_5_ok (q 4) (q 24) hne (hokS 4 (by decide)) (hokS 24 (by decide))
    have heq : (Sx q 5 ^ 2 + Sy q 5 ^ 2) = (2 + X (q 4) + X (q 24)) ^ 2 + (-2 + Y (q 4) + Y (q 24)) ^ 2 := by
      rw [Sx_5, Sy_5, hq9, hq14, hq19, hq29, hq34, hq39, hq44, Xf_28, Xf_44, Xf_47, Xf_13, Xf_34, Xf_1, Xf_7, Yf_28, Yf_44, Yf_47, Yf_13, Yf_34, Yf_1, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_7 : (m2 (q 6) + m3 (q 48)) - 6 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) ≤ 0 := by
    have hne : q 6 ≠ q 48 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_7_ok (q 6) (q 48) hne (hokS 6 (by decide)) (hokS 48 (by decide))
    have heq : (Sx q 7 ^ 2 + Sy q 7 ^ 2) = (-4 + X (q 6) + X (q 48)) ^ 2 + (8 + Y (q 6) + Y (q 48)) ^ 2 := by
      rw [Sx_7, Sy_7, hq13, hq20, hq27, hq34, hq41, Xf_27, Xf_5, Xf_2, Xf_34, Xf_42, Yf_27, Yf_5, Yf_2, Yf_34, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_9 : (m4 (q 8) + m5 (q 26)) - 0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 472 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m6 (q 10) - 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -531 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_16 : (m7 (q 15) + m8 (q 31)) - 7 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 192 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m9 (q 16) + m10 (q 33)) - 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m11 (q 18) + m12 (q 37)) - 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m13 (q 22) + m14 (q 45)) - 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) - (1 * Sx q 3 ^ 2) ≤ -631 := by
    convert chainVal_zero_le_dpList xq sx0 (-631) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) - (6 * Sx q 9 ^ 2 + 1 * Sx q 3 ^ 2) ≤ -60 := by
    convert chainVal_zero_le_dpList xq sx1 (-60) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) - (4 * Sx q 8 ^ 2 + 2 * Sx q 4 ^ 2) ≤ 20 := by
    convert chainVal_zero_le_dpList xq sx2 20 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a12 (xq 12) + a13 (xq 25) + a14 (xq 38)) - (12 * Sx q 13 ^ 2) ≤ 52 := by
    convert chainVal_zero_le_dpList xq sx3 52 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) - (1 * Sy q 9 ^ 2) ≤ -399 := by
    convert chainVal_zero_le_dpList yq sy1 (-399) dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, hq17, hq35, hq44, Yf_43, Yf_6, Yf_7]; ring
  have hcy_2 : (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) - (4 * Sy q 8 ^ 2 + 2 * Sy q 4 ^ 2) ≤ 1102 := by
    convert chainVal_zero_le_dpList yq sy2 1102 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b12 (yq 12) + b13 (yq 25) + b14 (yq 38)) - (12 * Sy q 13 ^ 2) ≤ -579 := by
    convert chainVal_zero_le_dpList yq sy3 (-579) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 24 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_27, Xf_2, Xf_42, Yf_27, Yf_2, Yf_42]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 4) + m1 (q 24)) + (m2 (q 6) + m3 (q 48)) + (m4 (q 8) + m5 (q 26)) + (m6 (q 10)) + (m7 (q 15) + m8 (q 31)) + (m9 (q 16) + m10 (q 33)) + (m11 (q 18) + m12 (q 37)) + (m13 (q 22) + m14 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) + (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) + (a12 (xq 12) + a13 (xq 25) + a14 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) + (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) + (b12 (yq 12) + b13 (yq 25) + b14 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a6 (xq 2) + b0 (yq 2) + b6 (yq 2)) + (a11 (xq 3) + b11 (yq 3)) + (m0 (q 4)) + 0 + (m2 (q 6)) + (a10 (xq 7) + b10 (yq 7)) + (m4 (q 8) + a1 (xq 8) + a4 (xq 8) + b1 (yq 8) + b4 (yq 8)) + 0 + (m6 (q 10)) + 0 + (a12 (xq 12) + b12 (yq 12)) + 0 + 0 + (m7 (q 15) + a8 (xq 15) + b8 (yq 15)) + (m9 (q 16)) + 0 + (m11 (q 18)) + 0 + 0 + 0 + (m13 (q 22)) + 0 + (m1 (q 24)) + (a13 (xq 25) + b13 (yq 25)) + (m5 (q 26) + a2 (xq 26) + a5 (xq 26) + b2 (yq 26) + b5 (yq 26)) + 0 + 0 + 0 + 0 + (m8 (q 31) + a9 (xq 31) + b9 (yq 31)) + 0 + (m10 (q 33)) + 0 + 0 + 0 + (m12 (q 37)) + (a3 (xq 38) + a7 (xq 38) + a14 (xq 38) + b3 (yq 38) + b7 (yq 38) + b14 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m14 (q 45)) + 0 + 0 + (m3 (q 48)) = _; abel
  have hbud : (4 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) + 6 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 0 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 10 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 7 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 16 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 18 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 22 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 1 * Sx q 3 ^ 2 + 6 * Sx q 9 ^ 2 + 1 * Sx q 3 ^ 2 + 4 * Sx q 8 ^ 2 + 2 * Sx q 4 ^ 2 + 12 * Sx q 13 ^ 2 + 1 * Sy q 9 ^ 2 + 4 * Sy q 8 ^ 2 + 2 * Sy q 4 ^ 2 + 12 * Sy q 13 ^ 2) + 240 ≤ 1 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_10, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_5, h2d_7, h2d_9, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcy_0, hcy_1, hcy_2, hcy_3]
end L5

namespace L6
private def U : Fin 49 → ℤ := f49 (f7 (-708) 60 0 4252 0 19360 (-292)) (f7 4444 0 (-1) 0 33488 0 19152) (f7 22560 0 572 33904 668 34320 30576) (f7 21280 1339 57888 0 2803 0 25120) (f7 (-708) 40976 (-708) 1 17424 1760 20320) (f7 58464 (-708) 2331 3321 39312 (-708) 59040) (f7 (-708) 32656 35568 3260 (-708) 64800 1820)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 11356 6292 4806 6102 11166 0) (f7 0 6420 2276 1492 2276 6102 15942) (f7 13234 5060 1492 708 1492 4680 0) (f7 15108 6420 2276 1492 2276 6109 0) (f7 0 11364 6420 4934 6230 11174 0) (f7 0 0 0 13360 15302 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 584 1728 2016 1470 774 0) (f7 0 1152 928 256 928 2304 (-1090)) (f7 960 1056 256 (-416) 256 1436 0) (f7 864 1152 928 256 928 1920 0) (f7 0 864 1152 1182 1342 2016 0) (f7 0 0 0 1344 1632 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-864) (-384) (-802) 384 (-1338) 0) (f7 0 (-960) (-672) (-1856) (-96) (-642) (-3202)) (f7 (-1152) (-1056) (-960) (-672) (-384) 0 0) (f7 (-1056) (-960) (-1056) (-768) (-1184) 0 0) (f7 0 (-1248) (-960) (-864) (-576) (-96) 0) (f7 0 0 0 (-768) (-2562) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 246 0 (-82) 0 (-3) 0) (f7 0 0 (-246) (-328) (-246) (-85) (-63)) (f7 328 (-82) (-2522) (-3557) (-2526) (-82) 0) (f7 409 0 (-246) (-328) (-246) 0 0) (f7 0 135 0 (-82) 0 317 0) (f7 0 0 0 49 131 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 387 141 59 0 82 0) (f7 0 141 (-104) (-186) (-104) 0 78) (f7 8 59 (-2381) (-268) (-2360) 59 0) (f7 (-8) (-162) (-104) (-186) (-104) 141 0) (f7 0 276 (-70) 59 141 458 0) (f7 0 0 0 134 31 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 6295 6487 6807 7255 7831 0) (f7 0 5847 6039 6359 6807 7383 8087) (f7 5463 5527 5719 6039 6487 7063 0) (f7 5271 5335 5527 5847 6295 6871 0) (f7 0 5271 5463 5783 6231 6807 0) (f7 0 0 0 5847 6295 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 3962 3482 3322 3482 3962 0) (f7 0 2842 2362 2202 2362 2842 3642) (f7 2842 2042 1562 1402 1562 2042 0) (f7 2362 1562 1082 922 1082 1562 0) (f7 0 1402 922 762 922 1402 0) (f7 0 0 0 922 1082 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1922 2744 2496 120 1984 0) (f7 0 (-190) (-288) 2112 1728 0 1728) (f7 2468 3264 2624 (-5982) 0 0 0) (f7 4032 (-62) 2496 0 0 1600 0) (f7 0 1922 2624 2240 0 1984 0) (f7 0 0 0 2368 2496 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-247) (-2174) (-3040) 0 (-128) 0) (f7 0 (-2302) (-5150) (-6718) (-5214) (-2112) (-384)) (f7 356 (-3102) 512 (-8094) (-6590) (-640) 0) (f7 1920 1024 (-5022) 0 (-384) (-512) 0) (f7 0 1152 512 0 (-2112) (-128) 0) (f7 0 0 0 256 384 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-1560) (-384) (-194) (-194) (-1370) 0) (f7 0 (-512) (-256) (-512) (-256) (-194) (-3554)) (f7 0 (-256) (-768) (-1280) (-768) 62 0) (f7 (-2720) (-512) (-256) (-512) (-256) (-194) 0) (f7 0 (-1568) (-512) (-256) (-322) (-1378) 0) (f7 0 0 0 0 (-2914) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 476 348 154 538 794 0) (f7 0 220 282 538 282 538 282) (f7 220 (-36) 220 794 538 282 0) (f7 476 220 (-676) 476 282 538 0) (f7 0 476 220 26 410 666 0) (f7 0 0 0 0 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-448) (-160) (-34) 30 (-954) 0) (f7 0 (-280) (-224) (-800) (-224) 30 (-3010)) (f7 (-1662) (-288) (-800) (-1376) (-800) 92 0) (f7 (-2176) (-288) 0 (-800) (-224) 23 0) (f7 0 (-1152) (-288) 0 (-98) (-962) 0) (f7 0 0 0 (-1788) (-2370) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 265 98 (-160) 288 456 0) (f7 0 (-30) 224 (-2078) (-1118) 288 (-832)) (f7 132 (-414) (-2078) (-3038) (-2078) (-34) 0) (f7 258 (-30) (-1118) (-2078) (-1118) 280 0) (f7 0 258 (-30) (-288) 160 448 0) (f7 0 0 0 322 (-192) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-791) (-190) (-192) 0 (-352) 0) (f7 0 (-190) (-638) 160 0 0 (-2400)) (f7 (-1180) (-446) (-1342) (-2046) (-8) (-2) 0) (f7 154 (-318) 154 (-1342) (-638) (-8) 0) (f7 0 (-798) (-318) 344 (-8) (-608) 0) (f7 0 0 0 (-1306) (-1760) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 360 (-192) (-344) (-2) 550 0) (f7 0 8 360 (-2880) (-1792) (-2) (-482)) (f7 354 (-832) (-2880) (-3968) (-2880) (-452) 0) (f7 352 (-320) (-1792) (-2880) (-1792) (-9) 0) (f7 0 352 (-320) 192 190 542 0) (f7 0 0 0 228 542 0 0)
private def a0 : Fin 7 → ℤ := f7 3296 3200 3362 3266 3170 3074 2978
private def a1 : Fin 7 → ℤ := f7 2865 3027 2859 2835 2739 2643 2547
private def a2 : Fin 7 → ℤ := f7 (-66) 96 0 (-96) (-192) (-288) (-384)
private def a3 : Fin 7 → ℤ := f7 96 128 96 128 32 (-64) (-160)
private def b0 : Fin 7 → ℤ := f7 0 (-288) 0 0 0 0 0
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 (-24) 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a4 : Fin 7 → ℤ := f7 56 14 0 14 28 71 28
private def a5 : Fin 7 → ℤ := f7 85 42 (-43) (-14) 0 42 56
private def a6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b4 : Fin 7 → ℤ := f7 35 (-4) (-42) 0 (-39) 4 (-35)
private def b5 : Fin 7 → ℤ := f7 2853 2814 2776 2818 2779 2822 2783
private def b6 : Fin 7 → ℤ := f7 (-2801) (-2822) (-2854) (-2822) (-2793) (-2761) (-2814)
private def b7 : Fin 7 → ℤ := f7 (-8) (-28) (-60) (-28) 0 32 (-64)
private def a8 : Fin 7 → ℤ := f7 9877 9852 9941 9781 9813 9845 9877
private def a9 : Fin 7 → ℤ := f7 32 64 96 (-64) (-32) 0 32
private def a10 : Fin 7 → ℤ := f7 64 96 128 (-32) 0 (-32) 64
private def a11 : Fin 7 → ℤ := f7 (-320) (-96) (-128) (-96) 0 (-32) (-64)
private def b8 : Fin 7 → ℤ := f7 (-4602) (-4570) (-7288) (-4506) (-4474) (-4442) (-4410)
private def b9 : Fin 7 → ℤ := f7 7354 7386 7418 7450 7482 7514 7546
private def b10 : Fin 7 → ℤ := f7 (-192) (-160) (-1152) (-96) (-64) (-32) 0
private def b11 : Fin 7 → ℤ := f7 (-2880) (-2784) (-2688) (-2528) (-2304) (-2080) (-4546)
private def a12 : Fin 7 → ℤ := f7 0 64 0 0 0 (-64) 0
private def a13 : Fin 7 → ℤ := f7 0 0 (-64) 0 (-1184) (-64) (-64)
private def a14 : Fin 7 → ℤ := f7 (-320) 0 (-64) (-64) (-64) (-128) (-64)
private def b12 : Fin 7 → ℤ := f7 254 380 444 570 634 760 824
private def b13 : Fin 7 → ℤ := f7 (-696) (-570) (-506) (-380) (-316) (-190) (-126)
private def b14 : Fin 7 → ℤ := f7 (-930) 444 508 634 698 824 0
private def a15 : Fin 7 → ℤ := f7 (-24) 168 0 38 (-8) 160 352
private def a16 : Fin 7 → ℤ := f7 (-376) (-184) (-352) (-314) (-360) (-192) 0
private def a17 : Fin 7 → ℤ := f7 (-792) 168 0 192 360 314 352
private def b15 : Fin 7 → ℤ := f7 504 533 536 467 531 723 (-2342)
private def b16 : Fin 7 → ℤ := f7 (-26) (-23) (-32) (-88) 0 168 (-952)
private def b17 : Fin 7 → ℤ := f7 (-19) 70 0 4 8 200 8
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a6 (xIdx s) + b0 (yIdx s) + b6 (yIdx s)
  | 3 => a11 (xIdx s) + b11 (yIdx s)
  | 4 => a12 (xIdx s) + b12 (yIdx s)
  | 6 => m0 s
  | 7 => a10 (xIdx s) + b10 (yIdx s)
  | 8 => m2 s + a1 (xIdx s) + a4 (xIdx s) + b1 (yIdx s) + b4 (yIdx s)
  | 9 => m4 s + a13 (xIdx s) + b13 (yIdx s)
  | 10 => m5 s
  | 12 => a15 (xIdx s) + b15 (yIdx s)
  | 15 => m6 s + a8 (xIdx s) + b8 (yIdx s)
  | 16 => m8 s
  | 18 => m10 s
  | 22 => m12 s
  | 24 => a14 (xIdx s) + b14 (yIdx s)
  | 25 => a16 (xIdx s) + b16 (yIdx s)
  | 26 => m3 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 31 => m7 s + a9 (xIdx s) + b9 (yIdx s)
  | 33 => m9 s
  | 37 => m11 s
  | 38 => a3 (xIdx s) + a7 (xIdx s) + a17 (xIdx s) + b3 (yIdx s) + b7 (yIdx s) + b17 (yIdx s)
  | 45 => m13 s
  | 48 => m1 s
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 34 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 35 && s.val != 27 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 34 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 7 && s.val == 21)) && (!(i.val == 9 && s.val == 28))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 4 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_7_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 24 * ((-4 + X s0 + X s1) ^ 2 + (8 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m2 s0 + m3 s1 - 20 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 67 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m4 s0 - 16 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 5207 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m5 s0 - 40 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ 762 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 32 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 1856 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 64 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 26 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 72 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m12 s0 + m13 s1 - 88 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-10), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0), (38, a3, 0, fun s => 8 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 5717 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-4), fun _ => 0), (26, a5, 0, fun s => 3 * s ^ 2), (2, a6, (-6), fun _ => 0), (38, a7, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 65 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a8, (-6), fun _ => 0), (31, a9, 0, fun _ => 0), (7, a10, 0, fun s => 16 * s ^ 2), (3, a11, 2, fun s => 8 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 9845 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a12, 0, fun _ => 0), (9, a13, 0, fun _ => 0), (24, a14, 0, fun s => 16 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -64 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a15, 0, fun _ => 0), (25, a16, 0, fun _ => 0), (38, a17, 0, fun s => 48 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 168 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-6), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0), (38, b3, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 0 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, (-4), fun _ => 0), (26, b5, 0, fun s => 3 * s ^ 2), (2, b6, (-2), fun _ => 0), (38, b7, 0, fun s => 8 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 20 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b8, (-6), fun _ => 0), (31, b9, 0, fun _ => 0), (7, b10, 2, fun s => 16 * s ^ 2), (3, b11, 8, fun s => 8 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 0 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b12, 4, fun _ => 0), (9, b13, 0, fun _ => 0), (24, b14, 0, fun s => 16 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 634 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b15, 0, fun _ => 0), (25, b16, 0, fun _ => 0), (38, b17, 0, fun s => 48 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 705 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 687590 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 203361 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq11 : q 11 = 35) (hq13 : q 13 = 27) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq34 : q 34 = 34) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_7_21 : q 7 ≠ 21) (hne_9_28 : q 9 ≠ 28) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq5.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 7 && (q i).val == 21)) = true := by
      by_cases hi : i = 7
      · subst hi; have : ((q 7).val == 21) = false := beq_false_of_ne (fun e => hne_7_21 (Fin.ext e)); simp [this]
      · have : (i.val == 7) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 9 && (q i).val == 28)) = true := by
      by_cases hi : i = 9
      · subst hi; have : ((q 9).val == 28) = false := beq_false_of_ne (fun e => hne_9_28 (Fin.ext e)); simp [this]
      · have : (i.val == 9) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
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
      exact ⟨fun e => hk5 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 4 * (∑ i : Fin 49, W i * R (q i)) ≤ 890951 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 4 * W i * R (q i)) = 4 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_7 : (m0 (q 6) + m1 (q 48)) - 24 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) ≤ 0 := by
    have hne : q 6 ≠ q 48 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_7_ok (q 6) (q 48) hne (hokS 6 (by decide)) (hokS 48 (by decide))
    have heq : (Sx q 7 ^ 2 + Sy q 7 ^ 2) = (-4 + X (q 6) + X (q 48)) ^ 2 + (8 + Y (q 6) + Y (q 48)) ^ 2 := by
      rw [Sx_7, Sy_7, hq13, hq20, hq27, hq34, hq41, Xf_27, Xf_5, Xf_2, Xf_34, Xf_42, Yf_27, Yf_5, Yf_2, Yf_34, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_9 : (m2 (q 8) + m3 (q 26)) - 20 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 67 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m4 (q 9) - 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 5207 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m5 (q 10) - 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 762 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_16 : (m6 (q 15) + m7 (q 31)) - 32 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 1856 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m8 (q 16) + m9 (q 33)) - 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 26 := by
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
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) - (8 * Sx q 3 ^ 2) ≤ 5717 := by
    convert chainVal_zero_le_dpList xq sx0 5717 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) - (3 * Sx q 9 ^ 2) ≤ 65 := by
    convert chainVal_zero_le_dpList xq sx1 65 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7]; ring
  have hcx_2 : (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) - (16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2) ≤ 9845 := by
    convert chainVal_zero_le_dpList xq sx2 9845 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a12 (xq 4) + a13 (xq 9) + a14 (xq 24)) - (16 * Sx q 5 ^ 2) ≤ -64 := by
    convert chainVal_zero_le_dpList xq sx3 (-64) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq14, hq19, hq29, hq34, hq39, hq44, Xf_44, Xf_47, Xf_13, Xf_34, Xf_1, Xf_7]; ring
  have hcx_4 : (a15 (xq 12) + a16 (xq 25) + a17 (xq 38)) - (48 * Sx q 13 ^ 2) ≤ 168 := by
    convert chainVal_zero_le_dpList xq sx4 168 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy0 0 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) - (3 * Sy q 9 ^ 2 + 8 * Sy q 3 ^ 2) ≤ 20 := by
    convert chainVal_zero_le_dpList yq sy1 20 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) - (16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy2 0 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b12 (yq 4) + b13 (yq 9) + b14 (yq 24)) - (16 * Sy q 5 ^ 2) ≤ 634 := by
    convert chainVal_zero_le_dpList yq sy3 634 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq14, hq19, hq29, hq34, hq39, hq44, Yf_44, Yf_47, Yf_13, Yf_34, Yf_1, Yf_7]; ring
  have hcy_4 : (b15 (yq 12) + b16 (yq 25) + b17 (yq 38)) - (48 * Sy q 13 ^ 2) ≤ 705 := by
    convert chainVal_zero_le_dpList yq sy4 705 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_6 : 2 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) = 8 := by
    rw [Sx_6, Sy_6, hq5, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_4, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_4, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; decide +kernel
  have hz_12 : 4 * (Sx q 12 ^ 2 + Sy q 12 ^ 2) = 16 := by
    rw [Sx_12, Sy_12, hq11, hq23, hq35, hq47, Xf_35, Xf_48, Xf_6, Xf_0, Yf_35, Yf_48, Yf_6, Yf_0]; decide +kernel
  have hz_14 : 6 * (Sx q 14 ^ 2 + Sy q 14 ^ 2) = 24 := by
    rw [Sx_14, Sy_14, hq13, hq27, hq41, Xf_27, Xf_2, Xf_42, Yf_27, Yf_2, Yf_42]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 6) + m1 (q 48)) + (m2 (q 8) + m3 (q 26)) + (m4 (q 9)) + (m5 (q 10)) + (m6 (q 15) + m7 (q 31)) + (m8 (q 16) + m9 (q 33)) + (m10 (q 18) + m11 (q 37)) + (m12 (q 22) + m13 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) + (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) + (a12 (xq 4) + a13 (xq 9) + a14 (xq 24)) + (a15 (xq 12) + a16 (xq 25) + a17 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) + (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) + (b12 (yq 4) + b13 (yq 9) + b14 (yq 24)) + (b15 (yq 12) + b16 (yq 25) + b17 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a6 (xq 2) + b0 (yq 2) + b6 (yq 2)) + (a11 (xq 3) + b11 (yq 3)) + (a12 (xq 4) + b12 (yq 4)) + 0 + (m0 (q 6)) + (a10 (xq 7) + b10 (yq 7)) + (m2 (q 8) + a1 (xq 8) + a4 (xq 8) + b1 (yq 8) + b4 (yq 8)) + (m4 (q 9) + a13 (xq 9) + b13 (yq 9)) + (m5 (q 10)) + 0 + (a15 (xq 12) + b15 (yq 12)) + 0 + 0 + (m6 (q 15) + a8 (xq 15) + b8 (yq 15)) + (m8 (q 16)) + 0 + (m10 (q 18)) + 0 + 0 + 0 + (m12 (q 22)) + 0 + (a14 (xq 24) + b14 (yq 24)) + (a16 (xq 25) + b16 (yq 25)) + (m3 (q 26) + a2 (xq 26) + a5 (xq 26) + b2 (yq 26) + b5 (yq 26)) + 0 + 0 + 0 + 0 + (m7 (q 31) + a9 (xq 31) + b9 (yq 31)) + 0 + (m9 (q 33)) + 0 + 0 + 0 + (m11 (q 37)) + (a3 (xq 38) + a7 (xq 38) + a17 (xq 38) + b3 (yq 38) + b7 (yq 38) + b17 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m13 (q 45)) + 0 + 0 + (m1 (q 48)) = _; abel
  have hbud : (24 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 20 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 16 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 40 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 32 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 64 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 72 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 88 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 8 * Sx q 3 ^ 2 + 3 * Sx q 9 ^ 2 + 16 * Sx q 8 ^ 2 + 8 * Sx q 4 ^ 2 + 16 * Sx q 5 ^ 2 + 48 * Sx q 13 ^ 2 + 3 * Sy q 9 ^ 2 + 8 * Sy q 3 ^ 2 + 16 * Sy q 8 ^ 2 + 8 * Sy q 4 ^ 2 + 16 * Sy q 5 ^ 2 + 48 * Sy q 13 ^ 2) + 896 ≤ 4 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_7, h2d_9, h2d_10, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4]
end L6

namespace L7
private def U : Fin 49 → ℤ := f49 (f7 (-2668) (-2284) 1 (-1979) 1 9680 0) (f7 0 1 0 0 16744 1 0) (f7 11280 1 0 16952 (-2260) 17160 15288) (f7 10640 (-1857) 28944 (-3006) (-960) 1 12560) (f7 (-2668) 20488 (-2668) 1 8712 (-1112) 10160) (f7 29232 (-2668) (-856) (-451) 19656 (-2668) 29520) (f7 (-2668) 16328 17784 (-459) (-2668) 32400 0)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 7942 5438 4662 5313 7833 0) (f7 0 5470 3452 3060 3452 5313 10135) (f7 8913 4788 3060 2668 3060 4657 8965) (f7 10038 5564 3492 3060 3452 5407 0) (f7 0 8036 5564 4807 5439 7911 0) (f7 0 0 0 9061 10141 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1116 995 1152 1179 1222 0) (f7 0 1179 417 (-107) 428 1179 1222) (f7 1264 1152 0 1048 10 1152 1196) (f7 1292 1024 1100 (-13) 522 1179 0) (f7 0 1187 1161 1152 1179 1309 0) (f7 0 0 0 1161 1187 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-45) 17 (-9) 17 61 0) (f7 0 (-137) (-61) (-87) (-733) 17 61) (f7 122 (-9) (-1161) (-113) (-1151) (-9) 35) (f7 131 (-148) (-61) (-87) (-651) 17 0) (f7 0 26 (-127) (-9) 17 148 0) (f7 0 0 0 0 26 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 544 640 800 1024 1312 0) (f7 0 320 416 576 800 1088 1440) (f7 128 160 256 416 640 928 1280) (f7 32 64 160 320 544 832 0) (f7 0 32 128 288 512 800 0) (f7 0 0 0 320 544 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-359) (-599) (-679) (-599) (-359) 0) (f7 0 (-919) (-1159) (-1239) (-1159) (-919) (-519)) (f7 (-919) (-1319) (-1559) (-1639) (-1559) (-1319) (-919)) (f7 (-1159) (-1559) (-1799) (-1879) (-1799) (-1559) 0) (f7 0 (-1639) (-1879) (-1959) (-1879) (-1639) 0) (f7 0 0 0 (-1879) (-1799) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 3130 2863 2704 2544 2473 0) (f7 0 1321 2597 2437 (-190) 1523 2384) (f7 3076 779 2437 (-1763) (-1022) 2278 2331) (f7 3023 1416 1133 (-741) 0 1618 0) (f7 0 2321 2437 2278 1389 2491 0) (f7 0 0 0 2331 2384 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 1301 298 (-81) 1525 1472 0) (f7 0 302 1578 (-1950) (-1209) 504 1365) (f7 1431 1685 (-2018) 1259 (-2040) 1259 1312) (f7 1720 398 (-1037) 1206 (-1019) 1206 0) (f7 0 1578 1419 1259 1206 1472 0) (f7 0 0 0 1312 1365 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-2758) (-2198) (-2070) (-2073) (-2121) 0) (f7 0 (-2230) (-2156) (-2412) (-1945) (-2073) (-3655)) (f7 (-2196) (-2196) (-2412) (-2668) (-2412) (-2065) (-2084)) (f7 (-2324) (-2324) (-2196) (-2412) (-2156) (-2167) 0) (f7 0 (-2324) (-2324) (-2215) (-2199) (-2727) 0) (f7 0 0 0 (-3229) (-3661) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-29) (-125) (-109) 0 0 0) (f7 0 (-157) (-659) (-41) (-128) 0 0) (f7 (-240) (-259) (-1107) (-124) (-1107) (-128) (-292)) (f7 (-124) (-252) (-380) (-1107) (-169) (-95) 0) (f7 0 (-204) (-252) (-255) (-127) 1 0) (f7 0 0 0 (-127) 1 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 79 223 367 348 (-132) 0) (f7 0 191 335 511 367 348 323) (f7 96 240 (-119) 367 511 323 (-584)) (f7 (-977) 96 240 (-119) 169 253 0) (f7 0 0 96 173 221 109 0) (f7 0 0 0 (-681) (-1081) 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-109) (-221) (-317) (-96) 0 0) (f7 0 (-253) (-851) (-1331) (-240) (-96) (-559)) (f7 (-179) (-367) (-1331) (-1811) (-223) (-313) (-96)) (f7 (-323) (-348) (-367) (-1331) (-367) (-191) 0) (f7 0 (-204) (-348) (-367) (-223) (-79) 0) (f7 0 0 0 (-223) (-79) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 (-36) 140 176 265 89 0) (f7 0 108 (-106) 0 (-106) 265 (-838)) (f7 81 45 140 176 352 176 0) (f7 189 13 176 (-458) (-106) 170 0) (f7 0 (-227) 13 26 170 (-6) 0) (f7 0 0 0 365 346 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 0 0 0) (f7 0 6 (-170) (-458) (-13) 163 0) (f7 0 (-170) (-1120) 0 (-176) (-13) (-316)) (f7 0 (-176) (-1664) (-2208) (-1664) (-454) (-81)) (f7 (-89) (-425) (-176) 0 36 (-268) 0) (f7 0 (-89) (-265) (-176) (-300) 36 0) (f7 0 0 0 0 (-321) 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 (-42) 0 0 0 0
private def a1 : Fin 7 → ℤ := f7 (-2103) (-2103) (-2103) (-2112) (-2115) (-2103) (-2103)
private def a2 : Fin 7 → ℤ := f7 (-1015) (-1015) (-1015) (-1024) (-1015) (-1015) (-1015)
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 (-2116) (-2116) (-2116) (-2116) (-2116) (-2116) (-2116)
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-139)
private def a4 : Fin 7 → ℤ := f7 201 100 0 (-70) (-83) (-65) (-166)
private def a5 : Fin 7 → ℤ := f7 284 183 83 13 0 17 (-83)
private def a6 : Fin 7 → ℤ := f7 166 131 83 48 0 (-35) (-83)
private def a7 : Fin 7 → ℤ := f7 166 182 134 99 51 16 (-32)
private def b4 : Fin 7 → ℤ := f7 (-3) 49 10 39 0 52 13
private def b5 : Fin 7 → ℤ := f7 (-32) 39 0 29 (-10) 42 3
private def b6 : Fin 7 → ℤ := f7 (-17) (-65) (-81) (-65) (-17) 2 (-46)
private def b7 : Fin 7 → ℤ := f7 (-19) (-67) (-83) (-67) (-189) 0 (-48)
private def a8 : Fin 7 → ℤ := f7 209 199 190 254 0 103 206
private def a9 : Fin 7 → ℤ := f7 2 (-7) (-17) 47 (-206) (-103) 0
private def a10 : Fin 7 → ℤ := f7 (-224) 490 346 298 346 396 317
private def a11 : Fin 7 → ℤ := f7 (-490) (-378) (-362) (-457) (-426) (-410) (-490)
private def b8 : Fin 7 → ℤ := f7 (-1176) (-1181) (-2305) (-1158) (-1132) (-1225) (-1109)
private def b9 : Fin 7 → ℤ := f7 49 44 71 67 93 0 116
private def b10 : Fin 7 → ℤ := f7 (-704) (-688) (-682) (-666) (-607) (-557) (-551)
private def b11 : Fin 7 → ℤ := f7 576 752 800 877 925 909 456
private def a12 : Fin 7 → ℤ := f7 (-2711) (-2711) (-2711) (-2711) (-2711) (-2711) (-2711)
private def a13 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a14 : Fin 7 → ℤ := f7 (-1703) (-1703) (-1703) (-1703) (-1703) (-1703) (-1703)
private def b12 : Fin 7 → ℤ := f7 (-77) 0 48 96 173 221 298
private def b13 : Fin 7 → ℤ := f7 (-173) (-125) (-77) 0 48 125 173
private def b14 : Fin 7 → ℤ := f7 (-250) (-173) (-125) (-77) 0 48 0
private def a15 : Fin 7 → ℤ := f7 480 79 0 (-1002) (-96) 0 192
private def a16 : Fin 7 → ℤ := f7 144 96 48 0 (-48) (-96) (-144)
private def a17 : Fin 7 → ℤ := f7 (-17) 31 47 0 (-48) (-96) (-729)
private def b15 : Fin 7 → ℤ := f7 2636 2012 1484 1052 716 476 332
private def b16 : Fin 7 → ℤ := f7 835 835 835 835 835 835 0
private def b17 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a18 : Fin 7 → ℤ := f7 (-1945) (-1974) (-2006) (-2035) (-2067) (-2103) (-2128)
private def a19 : Fin 7 → ℤ := f7 (-356) (-388) (-660) 90 61 29 0
private def a20 : Fin 7 → ℤ := f7 839 999 967 938 868 870 0
private def b18 : Fin 7 → ℤ := f7 (-65) (-33) (-1) 32 64 97 (-810)
private def b19 : Fin 7 → ℤ := f7 (-131) (-97) (-65) (-33) 0 (-740) 65
private def b20 : Fin 7 → ℤ := f7 (-288) 0 32 65 97 131 (-776)
private def a21 : Fin 7 → ℤ := f7 0 96 0 (-25) (-79) 17 (-7)
private def a22 : Fin 7 → ℤ := f7 7 103 7 (-17) (-87) 25 0
private def a23 : Fin 7 → ℤ := f7 (-263) 25 (-365) (-96) 0 (-54) (-79)
private def b21 : Fin 7 → ℤ := f7 (-2014) (-2022) (-2030) (-2038) (-2009) (-1913) (-1935)
private def b22 : Fin 7 → ℤ := f7 (-87) (-109) (-117) (-125) (-96) 0 (-8)
private def b23 : Fin 7 → ℤ := f7 (-21) 8 (-312) (-8) (-30) 66 95
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a0 (xIdx s) + a6 (xIdx s) + b0 (yIdx s) + b6 (yIdx s)
  | 3 => a11 (xIdx s) + b11 (yIdx s)
  | 4 => a18 (xIdx s) + b18 (yIdx s)
  | 6 => a12 (xIdx s) + a16 (xIdx s) + b12 (yIdx s) + b16 (yIdx s)
  | 7 => a10 (xIdx s) + b10 (yIdx s)
  | 8 => m0 s + a1 (xIdx s) + a4 (xIdx s) + b1 (yIdx s) + b4 (yIdx s)
  | 9 => m2 s + a19 (xIdx s) + b19 (yIdx s)
  | 10 => m3 s
  | 12 => a21 (xIdx s) + b21 (yIdx s)
  | 13 => a13 (xIdx s) + a15 (xIdx s) + b13 (yIdx s) + b15 (yIdx s)
  | 15 => m4 s + a8 (xIdx s) + b8 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 22 => m10 s
  | 24 => a20 (xIdx s) + b20 (yIdx s)
  | 25 => a22 (xIdx s) + b22 (yIdx s)
  | 26 => m1 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 31 => m5 s + a9 (xIdx s) + b9 (yIdx s)
  | 33 => m7 s
  | 37 => m9 s
  | 38 => a3 (xIdx s) + a7 (xIdx s) + a23 (xIdx s) + b3 (yIdx s) + b7 (yIdx s) + b23 (yIdx s)
  | 45 => m11 s
  | 48 => a14 (xIdx s) + a17 (xIdx s) + b14 (yIdx s) + b17 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 5 && i.val != 11 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 34 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 4 && s.val != 35 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 3 && s.val != 34 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 7 && s.val == 21)) && (!(i.val == 13 && s.val == 27))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 2 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 6 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 1215 := by decide +kernel
private lemma b2_10_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 8 * ((-4 + X s0) ^ 2 + (6 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 20 * ((-4 + X s0) ^ 2 + (0 + Y s0) ^ 2) ≤ -1959 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 13 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 3666 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 32 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -2324 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 36 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 44 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, a0, (-10), fun _ => 0), (8, a1, 0, fun _ => 0), (26, a2, 0, fun _ => 0), (38, a3, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ -3118 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a4, (-4), fun _ => 0), (26, a5, 0, fun s => 5 * s ^ 2), (2, a6, (-6), fun _ => 0), (38, a7, 0, fun s => 4 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 3 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a8, (-6), fun _ => 0), (31, a9, 0, fun s => 2 * s ^ 2), (7, a10, 0, fun s => 8 * s ^ 2), (3, a11, 2, fun s => 4 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 215 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a12, (-4), fun _ => 0), (13, a13, 0, fun _ => 0), (48, a14, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ -4414 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, a15, 0, fun s => 12 * s ^ 2), (6, a16, (-4), fun _ => 0), (48, a17, 0, fun s => 12 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -192 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a18, 0, fun _ => 0), (9, a19, 0, fun _ => 0), (24, a20, 0, fun s => 8 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ -1007 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a21, 0, fun _ => 0), (25, a22, 0, fun _ => 0), (38, a23, 0, fun s => 24 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 25 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(2, b0, (-6), fun _ => 0), (8, b1, 0, fun _ => 0), (26, b2, 0, fun _ => 0), (38, b3, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -2116 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b4, (-4), fun _ => 0), (26, b5, 0, fun s => 4 * s ^ 2), (2, b6, (-2), fun _ => 0), (38, b7, 0, fun s => 4 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 13 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b8, (-6), fun _ => 0), (31, b9, 0, fun s => 2 * s ^ 2), (7, b10, 2, fun s => 8 * s ^ 2), (3, b11, 8, fun s => 4 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ -1001 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b12, 2, fun _ => 0), (13, b13, 0, fun _ => 0), (48, b14, 0, fun s => 12 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 0 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(13, b15, (-8), fun s => 12 * s ^ 2), (6, b16, 10, fun _ => 0), (48, b17, 0, fun _ => 0)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 1119 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b18, 4, fun _ => 0), (9, b19, 0, fun _ => 0), (24, b20, 0, fun s => 8 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ 1 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b21, 0, fun _ => 0), (25, b22, 0, fun _ => 0), (38, b23, 0, fun s => 24 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ -2030 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 289635 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 180153 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq5 : q 5 = 4) (hq11 : q 11 = 35) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 3) (hq34 : q 34 = 34) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_7_21 : q 7 ≠ 21) (hne_13_27 : q 13 ≠ 27) : obj q ≤ 228768 := by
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
    have hc2 : (!(i.val == 13 && (q i).val == 27)) = true := by
      by_cases hi : i = 13
      · subst hi; have : ((q 13).val == 27) = false := beq_false_of_ne (fun e => hne_13_27 (Fin.ext e)); simp [this]
      · have : (i.val == 13) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, Bool.and_true]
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
  have hsum_link : 2 * (∑ i : Fin 49, W i * R (q i)) ≤ 469788 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 2 * W i * R (q i)) = 2 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_9 : (m0 (q 8) + m1 (q 26)) - 6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 1215 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_10 : m2 (q 9) - 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) ≤ 0 := by
    have hb := b2_10_ok (q 9) (hokS 9 (by decide))
    rw [Sx_10, Sy_10, hq19, hq29, hq39, Xf_47, Xf_13, Xf_1, Yf_47, Yf_13, Yf_1]; linarith
  have h2d_11 : m3 (q 10) - 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -1959 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_3, Xf_41, Yf_14, Yf_3, Yf_41]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 13 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 3666 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m6 (q 16) + m7 (q 33)) - 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ -2324 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m8 (q 18) + m9 (q 37)) - 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m10 (q 22) + m11 (q 45)) - 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) - (0) ≤ -3118 := by
    convert chainVal_zero_le_dpList xq sx0 (-3118) dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) - (5 * Sx q 9 ^ 2 + 4 * Sx q 3 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx1 3 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_4, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_3, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) - (2 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2) ≤ 215 := by
    convert chainVal_zero_le_dpList xq sx2 215 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a12 (xq 6) + a13 (xq 13) + a14 (xq 48)) - (0) ≤ -4414 := by
    convert chainVal_zero_le_dpList xq sx3 (-4414) dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a15 (xq 13) + a16 (xq 6) + a17 (xq 48)) - (12 * Sx q 14 ^ 2 + 12 * Sx q 7 ^ 2) ≤ -192 := by
    convert chainVal_zero_le_dpList xq sx4 (-192) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_14, Sx_7, hq20, hq27, hq34, hq41, Xf_5, Xf_2, Xf_34, Xf_42]; ring
  have hcx_5 : (a18 (xq 4) + a19 (xq 9) + a20 (xq 24)) - (8 * Sx q 5 ^ 2) ≤ -1007 := by
    convert chainVal_zero_le_dpList xq sx5 (-1007) dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq14, hq19, hq29, hq34, hq39, hq44, Xf_44, Xf_47, Xf_13, Xf_34, Xf_1, Xf_7]; ring
  have hcx_6 : (a21 (xq 12) + a22 (xq 25) + a23 (xq 38)) - (24 * Sx q 13 ^ 2) ≤ 25 := by
    convert chainVal_zero_le_dpList xq sx6 25 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) - (0) ≤ -2116 := by
    convert chainVal_zero_le_dpList yq sy0 (-2116) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq]; ring
  have hcy_1 : (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) - (4 * Sy q 9 ^ 2 + 4 * Sy q 3 ^ 2) ≤ 13 := by
    convert chainVal_zero_le_dpList yq sy1 13 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq5, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_4, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_3, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) - (2 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2) ≤ -1001 := by
    convert chainVal_zero_le_dpList yq sy2 (-1001) dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b12 (yq 6) + b13 (yq 13) + b14 (yq 48)) - (12 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy3 0 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq20, hq27, hq34, hq41, Yf_5, Yf_2, Yf_34, Yf_42]; ring
  have hcy_4 : (b15 (yq 13) + b16 (yq 6) + b17 (yq 48)) - (12 * Sy q 14 ^ 2) ≤ 1119 := by
    convert chainVal_zero_le_dpList yq sy4 1119 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_14, hq27, hq41, Yf_2, Yf_42]; ring
  have hcy_5 : (b18 (yq 4) + b19 (yq 9) + b20 (yq 24)) - (8 * Sy q 5 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy5 1 dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq14, hq19, hq29, hq34, hq39, hq44, Yf_44, Yf_47, Yf_13, Yf_34, Yf_1, Yf_7]; ring
  have hcy_6 : (b21 (yq 12) + b22 (yq 25) + b23 (yq 38)) - (24 * Sy q 13 ^ 2) ≤ -2030 := by
    convert chainVal_zero_le_dpList yq sy6 (-2030) dpY_6_ok using 1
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 8) + m1 (q 26)) + (m2 (q 9)) + (m3 (q 10)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 22) + m11 (q 45)) + (a0 (xq 2) + a1 (xq 8) + a2 (xq 26) + a3 (xq 38)) + (a4 (xq 8) + a5 (xq 26) + a6 (xq 2) + a7 (xq 38)) + (a8 (xq 15) + a9 (xq 31) + a10 (xq 7) + a11 (xq 3)) + (a12 (xq 6) + a13 (xq 13) + a14 (xq 48)) + (a15 (xq 13) + a16 (xq 6) + a17 (xq 48)) + (a18 (xq 4) + a19 (xq 9) + a20 (xq 24)) + (a21 (xq 12) + a22 (xq 25) + a23 (xq 38)) + (b0 (yq 2) + b1 (yq 8) + b2 (yq 26) + b3 (yq 38)) + (b4 (yq 8) + b5 (yq 26) + b6 (yq 2) + b7 (yq 38)) + (b8 (yq 15) + b9 (yq 31) + b10 (yq 7) + b11 (yq 3)) + (b12 (yq 6) + b13 (yq 13) + b14 (yq 48)) + (b15 (yq 13) + b16 (yq 6) + b17 (yq 48)) + (b18 (yq 4) + b19 (yq 9) + b20 (yq 24)) + (b21 (yq 12) + b22 (yq 25) + b23 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a0 (xq 2) + a6 (xq 2) + b0 (yq 2) + b6 (yq 2)) + (a11 (xq 3) + b11 (yq 3)) + (a18 (xq 4) + b18 (yq 4)) + 0 + (a12 (xq 6) + a16 (xq 6) + b12 (yq 6) + b16 (yq 6)) + (a10 (xq 7) + b10 (yq 7)) + (m0 (q 8) + a1 (xq 8) + a4 (xq 8) + b1 (yq 8) + b4 (yq 8)) + (m2 (q 9) + a19 (xq 9) + b19 (yq 9)) + (m3 (q 10)) + 0 + (a21 (xq 12) + b21 (yq 12)) + (a13 (xq 13) + a15 (xq 13) + b13 (yq 13) + b15 (yq 13)) + 0 + (m4 (q 15) + a8 (xq 15) + b8 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + 0 + 0 + 0 + (m10 (q 22)) + 0 + (a20 (xq 24) + b20 (yq 24)) + (a22 (xq 25) + b22 (yq 25)) + (m1 (q 26) + a2 (xq 26) + a5 (xq 26) + b2 (yq 26) + b5 (yq 26)) + 0 + 0 + 0 + 0 + (m5 (q 31) + a9 (xq 31) + b9 (yq 31)) + 0 + (m7 (q 33)) + 0 + 0 + 0 + (m9 (q 37)) + (a3 (xq 38) + a7 (xq 38) + a23 (xq 38) + b3 (yq 38) + b7 (yq 38) + b23 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m11 (q 45)) + 0 + 0 + (a14 (xq 48) + a17 (xq 48) + b14 (yq 48) + b17 (yq 48)) = _; abel
  have hbud : (6 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 8 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) + 20 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 13 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 32 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 36 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 44 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 5 * Sx q 9 ^ 2 + 4 * Sx q 3 ^ 2 + 2 * Sx q 16 ^ 2 + 8 * Sx q 8 ^ 2 + 4 * Sx q 4 ^ 2 + 12 * Sx q 14 ^ 2 + 12 * Sx q 7 ^ 2 + 8 * Sx q 5 ^ 2 + 24 * Sx q 13 ^ 2 + 4 * Sy q 9 ^ 2 + 4 * Sy q 3 ^ 2 + 2 * Sy q 16 ^ 2 + 8 * Sy q 8 ^ 2 + 4 * Sy q 4 ^ 2 + 12 * Sy q 7 ^ 2 + 12 * Sy q 14 ^ 2 + 8 * Sy q 5 ^ 2 + 24 * Sy q 13 ^ 2) + 400 ≤ 2 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_6, hz_12, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_9, h2d_10, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L7


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

private theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 he_32_3 he_5_4 he_14_44 he_34_34 hn_7_21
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
  have hq_34_34 : q 34 = 34 := Fin.ext (by simp [hq, he_34_34])
  have hne_7_21 : q 7 ≠ 21 := fun e => hn_7_21 (by
    have hv : 7 * (g 7).1.val + (g 7).2.val = 21 := congrArg Fin.val e
    have hlt := (g 7).2.isLt; ext <;> (try simp) <;> omega)
  by_cases heq_13_27 : q 13 = 27
  · by_cases heq_9_28 : q 9 = 28
    · by_cases heq_7_36 : q 7 = 36
      · by_cases heq_38_40 : q 38 = 40
        · by_cases heq_45_8 : q 45 = 8
          · by_cases heq_25_21 : q 25 = 21
            · by_cases heq_3_15 : q 3 = 15
              · exact L0.bound q heq_3_15 hq_5_4 heq_7_36 heq_9_28 hq11 heq_13_27 hq_14_44 hq17 hq19 hq20 hq21 hq23 heq_25_21 hq27 hq29 hq_32_3 hq_34_34 hq35 heq_38_40 hq39 hq41 hq43 hq44 heq_45_8 hq47
              · exact L1.bound q hq_5_4 heq_7_36 heq_9_28 hq11 heq_13_27 hq_14_44 hq17 hq19 hq20 hq21 hq23 heq_25_21 hq27 hq29 hq_32_3 hq_34_34 hq35 heq_38_40 hq39 hq41 hq43 hq44 heq_45_8 hq47 heq_3_15
            · exact L2.bound q hq_5_4 heq_7_36 heq_9_28 hq11 heq_13_27 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq_34_34 hq35 heq_38_40 hq39 hq41 hq43 hq44 heq_45_8 hq47 heq_25_21
          · exact L3.bound q hq_5_4 heq_7_36 heq_9_28 hq11 heq_13_27 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq_34_34 hq35 heq_38_40 hq39 hq41 hq43 hq44 hq47 heq_45_8
        · exact L4.bound q hq_5_4 heq_7_36 heq_9_28 hq11 heq_13_27 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq_34_34 hq35 hq39 hq41 hq43 hq44 hq47 heq_38_40
      · exact L5.bound q hq_5_4 heq_9_28 hq11 heq_13_27 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq_34_34 hq35 hq39 hq41 hq43 hq44 hq47 hne_7_21 heq_7_36
    · exact L6.bound q hq_5_4 hq11 heq_13_27 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq_34_34 hq35 hq39 hq41 hq43 hq44 hq47 hne_7_21 heq_9_28
  · exact L7.bound q hq_5_4 hq11 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq_32_3 hq_34_34 hq35 hq39 hq41 hq43 hq44 hq47 hne_7_21 heq_13_27

end OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2.solve
