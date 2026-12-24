import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Proof of oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3: closes 7x7 Delacorte subcase via 5 LP certificates. -/

open scoped BigOperators
open Finset

namespace OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3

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
private def U : Fin 49 → ℤ := f49 (f7 (-6009) (-4473) 0 (-1739) (-4819) 0 (-2515)) (f7 3536 0 40000 (-2891) 66976 0 42560) (f7 45120 20233 (-542) 67808 (-4356) 68640 61152) (f7 42560 (-2379) 115776 (-2379) 5806 1 50240) (f7 (-6009) 81952 (-6009) 0 3698 (-4216) 36576) (f7 116928 (-6009) 877 1 78624 (-6009) 118080) (f7 (-6009) 65312 71136 1752 (-6009) 129600 (-3012))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 31120 35067 0 0) (f7 0 27560 17260 14163 17139 27376 0) (f7 0 17388 9145 7577 9145 17132 0) (f7 31496 14348 7577 6009 7577 14284 31445) (f7 0 17388 9145 7577 9145 17196 35175) (f7 0 27701 17380 14404 17260 27496 0) (f7 0 0 0 0 36192 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 1024 (-3048) 0 0) (f7 0 (-981) 1160 1664 1280 (-797) 0) (f7 0 1032 1114 (-38) 1114 1288 0) (f7 (-2197) 3712 2816 (-1190) 1792 1416 776) (f7 0 1032 3456 (-38) 1114 1800 1416) (f7 0 (-1122) 1039 1295 2824 2440 0) (f7 0 0 0 0 (-4173) 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 (-4260) (-5488) 0 0) (f7 0 248 (-392) (-776) (-1160) (-1792) 0) (f7 0 888 (-1325) (-2477) (-1032) (-1152) 0) (f7 2424 1272 (-2477) (-264) (-648) (-1024) (-1408)) (f7 0 (-1408) 1016 (-2477) (-256) (-640) (-5596)) (f7 0 (-3561) 1912 (-1144) (-1280) 0 0) (f7 0 0 0 0 (-6612) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 256 64 0 0) (f7 0 1088 640 320 128 64 0) (f7 0 1280 832 512 320 256 0) (f7 2176 1600 1152 832 640 576 640) (f7 0 2048 1600 1280 1088 1024 1088) (f7 0 2624 2176 1856 1664 1600 0) (f7 0 0 0 0 2368 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2397) (-3432) 0 0) (f7 0 (-120) (-184) 0 192 (-1565) 0) (f7 0 (-312) (-376) (-192) (-806) 72 0) (f7 (-568) (-184) (-184) (-3494) (-2150) (-120) (-2722)) (f7 0 (-184) 72 (-120) (-806) (-120) (-3540)) (f7 0 (-248) (-305) (-241) (-184) 8 0) (f7 0 0 0 0 (-4557) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1900) (-2935) 0 0) (f7 0 376 312 497 433 (-1068) 0) (f7 0 184 241 (-1653) 248 440 0) (f7 120 312 120 (-2997) (-1653) 376 952) (f7 0 312 312 120 (-309) 376 0) (f7 0 0 192 376 312 504 0) (f7 0 0 0 0 120 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 1446 1254 0 0) (f7 0 1344 768 222 678 870 0) (f7 0 768 192 0 192 678 0) (f7 1152 576 0 (-192) 0 486 294) (f7 0 384 192 0 192 678 192) (f7 0 576 384 192 384 960 0) (f7 0 0 0 0 192 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 1344 1152 0 0) (f7 0 1152 576 384 576 768 0) (f7 0 576 (-2432) (-192) 0 576 0) (f7 1344 384 (-192) (-384) (-192) 384 192) (f7 0 576 0 (-192) 0 576 384) (f7 0 474 282 90 282 768 0) (f7 0 0 0 0 90 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 (-248) (-3696) 0 0) (f7 0 (-1885) (-128) 712 (-8) (-328) 0) (f7 0 (-128) 192 1032 712 0 0) (f7 (-128) 64 384 (-3117) 392 72 0) (f7 0 (-256) 64 392 256 (-64) 256) (f7 0 64 (-248) 72 576 256 0) (f7 0 0 0 0 1352 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 (-960) 0 0 0) (f7 0 (-184) (-504) (-2268) (-1379) 8 0) (f7 0 (-320) (-640) (-320) (-640) (-312) 0) (f7 72 (-640) (-960) (-9496) (-960) (-120) 200) (f7 0 (-320) (-640) (-960) (-4843) 200 520) (f7 0 399 (-320) (-640) (-1289) 520 0) (f7 0 0 0 0 640 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 3072 2304 0 0) (f7 0 397 3072 1792 1024 768 0) (f7 0 (-3543) (-9825) (-13337) 256 0 0) (f7 2560 1280 (-12705) (-16217) 0 (-256) 0) (f7 0 512 (-256) (-512) (-256) 0 256) (f7 0 256 (-3948) (-6052) (-512) (-256) 0) (f7 0 0 0 0 (-256) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 3072 2304 0 0) (f7 0 1757 (-2467) (-4451) 1024 768 0) (f7 0 (-3543) (-9825) 1024 256 0 0) (f7 624 1280 (-12705) (-16217) 0 (-6060) 0) (f7 0 (-3543) (-256) (-512) (-10329) 0 256) (f7 0 256 (-3948) (-6052) (-512) (-256) 0) (f7 0 0 0 0 (-256) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-3757) (-3125) 0 0) (f7 0 (-3600) (-3757) (-3253) (-3637) (-4141) 0) (f7 0 (-3885) (-3373) (-4442) (-3253) (-3629) 0) (f7 (-3885) (-3373) (-2861) (-3253) (-2906) (-3373) (-7575)) (f7 0 (-3885) (-3373) (-2982) (-3418) (-3693) (-3181)) (f7 0 (-4390) (-3878) (-3494) (-3757) (-4205) 0) (f7 0 0 0 0 (-9729) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 3337 4390 0 0) (f7 0 4205 3757 3494 3878 4390 0) (f7 0 3693 3418 0 3373 3885 0) (f7 3693 3373 0 0 0 3373 3885) (f7 0 3629 3253 3765 1792 3885 4397) (f7 0 4141 3637 3253 3757 3600 0) (f7 0 0 0 0 4269 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2284) 1393 0 0) (f7 0 (-1444) 696 1272 817 (-1260) 0) (f7 0 568 1088 (-501) 651 824 0) (f7 568 1144 1664 2240 (-501) 952 824) (f7 0 568 1144 1664 1088 824 1400) (f7 0 0 576 1088 696 248 0) (f7 0 0 0 0 (-4636) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 (-605) 0 0 0) (f7 0 (-248) (-696) (-1088) (-576) 0 0) (f7 0 (-824) (-1088) (-1664) (-3046) (-568) 0) (f7 (-824) (-952) (-1664) (-1088) (-4966) (-1144) (-568)) (f7 0 (-824) (-1088) (-1664) (-1088) (-568) 8) (f7 0 (-248) (-817) (-1272) (-696) (-120) 0) (f7 0 0 0 0 (-120) 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 0 (-2928) 0 0) (f7 0 (-704) 0 120 128 (-1188) 0) (f7 0 0 704 (-2221) (-813) 128 0) (f7 (-499) 205 0 0 (-2221) 0 (-2281)) (f7 0 (-120) 584 1288 768 64 (-3036)) (f7 0 (-1513) (-120) (-120) 64 (-640) 0) (f7 0 0 0 0 (-4052) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 824 824 0 0) (f7 0 640 (-291) (-584) 120 824 0) (f7 0 (-64) (-3408) (-5584) (-3408) (-163) 0) (f7 704 0 (-5584) (-7760) (-5584) (-205) 499) (f7 0 (-128) (-3408) (-5584) (-3408) 0 513) (f7 0 576 (-128) (-1180) 0 704 0) (f7 0 0 0 0 704 0 0)
private def a0 : Fin 7 → ℤ := f7 0 0 0 0 (-253) 0 0
private def a1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a2 : Fin 7 → ℤ := f7 0 0 0 0 (-24) 0 0
private def a3 : Fin 7 → ℤ := f7 0 0 0 0 (-216) 0 0
private def a4 : Fin 7 → ℤ := f7 0 0 (-999) 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b0 : Fin 7 → ℤ := f7 3547 3540 3536 3528 3536 3536 2868
private def b1 : Fin 7 → ℤ := f7 (-3528) (-3536) (-3536) (-3528) (-3536) (-3544) (-3551)
private def b2 : Fin 7 → ℤ := f7 131 139 131 (-388) 116 (-40) 124
private def b3 : Fin 7 → ℤ := f7 (-139) (-131) (-139) (-147) (-154) (-221) (-147)
private def b4 : Fin 7 → ℤ := f7 11 8 0 0 8 0 (-8)
private def b5 : Fin 7 → ℤ := f7 15 8 0 (-8) (-8) 0 (-8)
private def a6 : Fin 7 → ℤ := f7 264 211 158 105 53 0 (-53)
private def a7 : Fin 7 → ℤ := f7 (-349) 583 530 477 425 372 319
private def a8 : Fin 7 → ℤ := f7 (-214) (-267) (-319) (-372) (-425) (-477) (-530)
private def a9 : Fin 7 → ℤ := f7 53 0 (-53) (-105) (-158) (-211) (-264)
private def a10 : Fin 7 → ℤ := f7 (-53) (-105) (-158) (-211) (-264) (-316) (-369)
private def a11 : Fin 7 → ℤ := f7 211 158 105 53 0 (-53) (-105)
private def b6 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b7 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-4194)
private def b9 : Fin 7 → ℤ := f7 0 0 (-2076) (-109) 0 0 0
private def b10 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b11 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a12 : Fin 7 → ℤ := f7 (-9768) (-9960) (-9768) (-9960) (-9768) (-9960) (-9768)
private def a13 : Fin 7 → ℤ := f7 9960 8408 9960 9768 9960 9768 9960
private def a14 : Fin 7 → ℤ := f7 320 512 320 512 320 512 320
private def a15 : Fin 7 → ℤ := f7 (-2013) (-576) (-512) (-576) (-512) (-320) (-4500)
private def b12 : Fin 7 → ℤ := f7 (-632) (-1109) (-504) (-64) 0 64 504
private def b13 : Fin 7 → ℤ := f7 (-128) (-605) 0 440 504 568 1009
private def b14 : Fin 7 → ℤ := f7 (-696) (-632) (-568) (-128) (-64) 0 440
private def b15 : Fin 7 → ℤ := f7 72 384 576 568 1088 1536 2112
private def a16 : Fin 7 → ℤ := f7 0 3357 3192 3027 2953 3116 3162
private def a17 : Fin 7 → ℤ := f7 (-5204) (-5278) (-5443) (-5743) (-5561) (-5398) (-5472)
private def a18 : Fin 7 → ℤ := f7 2445 2280 1896 2041 2088 2251 1637
private def b16 : Fin 7 → ℤ := f7 (-6597) (-6494) (-6567) (-6640) (-6658) (-6430) (-9992)
private def b17 : Fin 7 → ℤ := f7 (-167) (-184) (-257) (-330) (-227) 0 (-73)
private def b18 : Fin 7 → ℤ := f7 90 73 (-858) (-73) (-276) 257 184
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a8 (xIdx s) + b1 (yIdx s) + b8 (yIdx s)
  | 3 => a15 (xIdx s) + b15 (yIdx s)
  | 4 => m0 s
  | 5 => m2 s + a0 (xIdx s) + a9 (xIdx s) + b0 (yIdx s) + b9 (yIdx s)
  | 6 => m3 s
  | 7 => a14 (xIdx s) + b14 (yIdx s)
  | 8 => m5 s + a2 (xIdx s) + a6 (xIdx s) + b2 (yIdx s) + b6 (yIdx s)
  | 10 => m7 s
  | 12 => a16 (xIdx s) + b16 (yIdx s)
  | 15 => m9 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m11 s
  | 18 => m13 s
  | 22 => m15 s
  | 24 => m1 s
  | 25 => a17 (xIdx s) + b17 (yIdx s)
  | 26 => m6 s + a3 (xIdx s) + a7 (xIdx s) + b3 (yIdx s) + b7 (yIdx s)
  | 31 => m10 s + a13 (xIdx s) + b13 (yIdx s)
  | 32 => m8 s + a4 (xIdx s) + a10 (xIdx s) + b4 (yIdx s) + b10 (yIdx s)
  | 33 => m12 s
  | 37 => m14 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a18 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b18 (yIdx s)
  | 45 => m16 s
  | 48 => m4 s
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 9 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 34 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 28 && s.val != 35 && s.val != 20 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 45 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 32 && s.val == 3))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 8 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_5_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 32 * ((6 + X s0 + X s1) ^ 2 + (-8 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 16 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_7_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 48 * ((-2 + X s0 + X s1) ^ 2 + (2 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 48 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 576 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 80 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ -248 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 64 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ -512 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 128 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 144 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 176 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-4), fun _ => 0), (8, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (32, a4, 0, fun _ => 0), (38, a5, 0, fun _ => 0)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, (-4), fun _ => 0), (26, a7, 0, fun _ => 0), (2, a8, 6, fun _ => 0), (5, a9, 0, fun _ => 0), (32, a10, 0, fun _ => 0), (38, a11, 0, fun s => 13 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 3 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun _ => 0), (7, a14, 0, fun s => 32 * s ^ 2), (3, a15, 2, fun s => 16 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 0 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a16, 0, fun _ => 0), (25, a17, 0, fun _ => 0), (38, a18, 0, fun s => 96 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-4), fun _ => 0), (8, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (32, b4, 0, fun _ => 0), (38, b5, 0, fun s => 1 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 5 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, (-4), fun _ => 0), (26, b7, 0, fun _ => 0), (2, b8, (-4), fun _ => 0), (5, b9, 0, fun _ => 0), (32, b10, 0, fun _ => 0), (38, b11, 0, fun _ => 0)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun _ => 0), (7, b14, 2, fun s => 32 * s ^ 2), (3, b15, 8, fun s => 16 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 505 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b16, 0, fun _ => 0), (25, b17, 0, fun _ => 0), (38, b18, 0, fun s => 96 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ -6567 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 1259560 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 578867 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 20) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq34 : q 34 = 45) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_32_3 : q 32 ≠ 3) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 32 && (q i).val == 3)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 3) = false := beq_false_of_ne (fun e => hne_32_3 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; exact hc1
  have hlink : ∀ i : Fin 49, 8 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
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
      exact ⟨fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 8 * (∑ i : Fin 49, W i * R (q i)) ≤ 1838427 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 8 * W i * R (q i)) = 8 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_5 : (m0 (q 4) + m1 (q 24)) - 32 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) ≤ 0 := by
    have hne : q 4 ≠ q 24 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_5_ok (q 4) (q 24) hne (hokS 4 (by decide)) (hokS 24 (by decide))
    have heq : (Sx q 5 ^ 2 + Sy q 5 ^ 2) = (6 + X (q 4) + X (q 24)) ^ 2 + (-8 + Y (q 4) + Y (q 24)) ^ 2 := by
      rw [Sx_5, Sy_5, hq9, hq14, hq19, hq29, hq34, hq39, hq44, Xf_28, Xf_44, Xf_47, Xf_13, Xf_45, Xf_1, Xf_7, Yf_28, Yf_44, Yf_47, Yf_13, Yf_45, Yf_1, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_6 : m2 (q 5) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_7 : (m3 (q 6) + m4 (q 48)) - 48 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) ≤ 0 := by
    have hne : q 6 ≠ q 48 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_7_ok (q 6) (q 48) hne (hokS 6 (by decide)) (hokS 48 (by decide))
    have heq : (Sx q 7 ^ 2 + Sy q 7 ^ 2) = (-2 + X (q 6) + X (q 48)) ^ 2 + (2 + Y (q 6) + Y (q 48)) ^ 2 := by
      rw [Sx_7, Sy_7, hq13, hq20, hq27, hq34, hq41, Xf_20, Xf_5, Xf_2, Xf_45, Xf_42, Yf_20, Yf_5, Yf_2, Yf_45, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_9 : (m5 (q 8) + m6 (q 26)) - 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 576 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : (m7 (q 10) + m8 (q 32)) - 80 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -248 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m9 (q 15) + m10 (q 31)) - 64 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ -512 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m11 (q 16) + m12 (q 33)) - 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m13 (q 18) + m14 (q 37)) - 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) - (13 * Sx q 3 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx1 3 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3)) - (32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx2 0 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a16 (xq 12) + a17 (xq 25) + a18 (xq 38)) - (96 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) - (1 * Sy q 3 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList yq sy0 5 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3)) - (32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2) ≤ 505 := by
    convert chainVal_zero_le_dpList yq sy2 505 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b16 (yq 12) + b17 (yq 25) + b18 (yq 38)) - (96 * Sy q 13 ^ 2) ≤ -6567 := by
    convert chainVal_zero_le_dpList yq sy3 (-6567) dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 4) + m1 (q 24)) + (m2 (q 5)) + (m3 (q 6) + m4 (q 48)) + (m5 (q 8) + m6 (q 26)) + (m7 (q 10) + m8 (q 32)) + (m9 (q 15) + m10 (q 31)) + (m11 (q 16) + m12 (q 33)) + (m13 (q 18) + m14 (q 37)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3)) + (a16 (xq 12) + a17 (xq 25) + a18 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3)) + (b16 (yq 12) + b17 (yq 25) + b18 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a8 (xq 2) + b1 (yq 2) + b8 (yq 2)) + (a15 (xq 3) + b15 (yq 3)) + (m0 (q 4)) + (m2 (q 5) + a0 (xq 5) + a9 (xq 5) + b0 (yq 5) + b9 (yq 5)) + (m3 (q 6)) + (a14 (xq 7) + b14 (yq 7)) + (m5 (q 8) + a2 (xq 8) + a6 (xq 8) + b2 (yq 8) + b6 (yq 8)) + 0 + (m7 (q 10)) + 0 + (a16 (xq 12) + b16 (yq 12)) + 0 + 0 + (m9 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m11 (q 16)) + 0 + (m13 (q 18)) + 0 + 0 + 0 + (m15 (q 22)) + 0 + (m1 (q 24)) + (a17 (xq 25) + b17 (yq 25)) + (m6 (q 26) + a3 (xq 26) + a7 (xq 26) + b3 (yq 26) + b7 (yq 26)) + 0 + 0 + 0 + 0 + (m10 (q 31) + a13 (xq 31) + b13 (yq 31)) + (m8 (q 32) + a4 (xq 32) + a10 (xq 32) + b4 (yq 32) + b10 (yq 32)) + (m12 (q 33)) + 0 + 0 + 0 + (m14 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a18 (xq 38) + b5 (yq 38) + b11 (yq 38) + b18 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m16 (q 45)) + 0 + 0 + (m4 (q 48)) = _; abel
  have hbud : (32 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) + 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 48 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 48 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 80 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 64 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 128 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 144 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 176 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 13 * Sx q 3 ^ 2 + 32 * Sx q 8 ^ 2 + 16 * Sx q 4 ^ 2 + 96 * Sx q 13 ^ 2 + 1 * Sy q 3 ^ 2 + 32 * Sy q 8 ^ 2 + 16 * Sy q 4 ^ 2 + 96 * Sy q 13 ^ 2) + 2048 ≤ 8 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sy q 3)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_5, h2d_6, h2d_7, h2d_9, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcy_0, hcy_1, hcy_2, hcy_3]
end L0

namespace L1
private def U : Fin 49 → ℤ := f49 (f7 12544 18688 102503 30888 22682 1 35380) (f7 57092 1 160000 24884 267904 23399 170240) (f7 180480 77726 18996 271232 21556 274560 244608) (f7 170240 25498 463104 22989 38862 1 200960) (f7 12544 327808 12544 1 51098 33946 130048) (f7 467712 12544 38554 1 314496 12544 472320) (f7 12544 261248 284544 46644 12544 518400 14234)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 86605 102451 0 0) (f7 0 73165 32845 20531 30899 71885 0) (f7 0 33357 0 (-6272) 0 31206 0) (f7 88397 21965 (-6272) (-12544) (-6272) 20838 85786) (f7 0 32845 0 (-6272) 0 31206 102357) (f7 0 73472 33254 20838 31206 0 0) (f7 0 0 0 87270 104033 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 (-205) (-16333) 0 0) (f7 0 2355 819 307 819 (-7526) 0) (f7 0 (-1638) 307 (-5530) 0 512 0) (f7 (-13158) 2355 (-5530) (-10138) (-512) 0 (-10547)) (f7 0 2867 (-922) (-5530) (-922) 512 (-1024)) (f7 0 (-9114) (-1536) 0 512 0 0) (f7 0 0 0 4608 4096 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1536) (-16640) 0 0) (f7 0 2048 512 0 512 (-307) 0) (f7 0 (-1946) 0 (-5837) (-1229) 205 0) (f7 (-13466) (-1434) (-5837) (-10445) (-819) (-307) (-10854)) (f7 0 (-1434) (-1229) (-5837) (-1229) 205 (-16545)) (f7 0 (-9421) 3277 (-307) 205 0 0) (f7 0 0 0 (-12339) (-18222) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 819 205 0 0) (f7 0 3482 2048 1024 410 205 0) (f7 0 4096 2662 1638 1024 819 0) (f7 6963 5120 3686 2662 2048 1843 2048) (f7 0 6554 5120 4096 3482 3277 3482) (f7 0 8397 6963 5939 5325 0 0) (f7 0 0 0 8192 7578 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 (-17152) 0 0 0) (f7 0 (-7680) (-9984) (-9318) (-8038) (-14080) 0) (f7 0 (-9984) (-9216) (-17459) (-12083) (-8346) 0) (f7 (-12032) (-10752) (-17459) (-9626) (-17459) (-9626) (-16333)) (f7 0 (-9984) (-11162) (-10394) (-12083) (-4250) (-21256)) (f7 0 (-12698) (-10394) (-9626) (-7322) 0 0) (f7 0 0 0 (-10394) (-22932) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 20378 (-205) 0 0) (f7 0 5786 11162 16538 13107 7066 0) (f7 0 11162 11930 3686 16128 19968 0) (f7 8090 10394 3686 (-1690) 13824 11520 4813) (f7 0 11162 9062 3686 9062 12800 (-110)) (f7 0 9984 10752 11520 12800 0 0) (f7 0 0 0 3328 (-1787) 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 3520 2816 0 0) (f7 0 7040 (-1984) (-5325) 704 410 0) (f7 0 3520 2816 704 0 (-294) 0) (f7 3520 1408 704 0 (-704) (-5171) 1114) (f7 0 (-704) (-10309) (-19691) 0 704 0) (f7 0 (-1408) (-2112) (-1408) 704 0 0) (f7 0 0 0 (-704) 0 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 3520 154 0 0) (f7 0 (-384) 3520 1408 704 1408 0) (f7 0 3520 (-11034) (-18906) 0 704 0) (f7 (-1267) 1408 704 (-27878) (-704) 0 2112) (f7 0 294 (-410) (-19691) 0 704 0) (f7 0 (-410) (-2624) (-410) 704 0 0) (f7 0 0 0 294 0 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 (-1382) (-102) 0 0) (f7 0 (-2560) 1280 2458 1178 (-5632) 0) (f7 0 (-1280) (-2099) 1280 (-2099) 870 0) (f7 (-10752) 0 (-7219) (-12339) (-7219) (-154) (-8141)) (f7 0 (-768) (-2048) (-7219) (-2099) 870 (-13320)) (f7 0 102 (-1178) 102 3430 0 0) (f7 0 0 0 1382 (-14996) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2150) 1178 0 0) (f7 0 (-870) (-2150) (-9830) 2048 768 0) (f7 0 154 1280 2662 1280 0 0) (f7 410 (-870) (-24781) (-1280) 0 1280 2560) (f7 0 102 (-15462) (-2458) (-19968) 0 3840) (f7 0 0 102 (-1178) (-4608) 0 0) (f7 0 0 0 2662 3840 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 (-869) 53 0 0) (f7 0 89 (-16276) 41 (-17913) 18 0) (f7 0 (-13694) 30 (-51102) (-40605) (-17923) 0) (f7 47 (-20809) (-49257) (-63336) 0 (-6) 0) (f7 0 0 (-38952) (-53031) (-18) 0 6) (f7 0 (-6) (-16473) (-30) (-18008) 0 0) (f7 0 0 0 (-24) (-18) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 70812 71734 0 0) (f7 0 71459 60432 71722 58795 71698 0) (f7 0 71728 34658 71704 31076 71681 0) (f7 67067 45534 71681 8344 71681 71675 71681) (f7 0 71681 32729 71657 71663 71681 71687) (f7 0 66337 71657 71651 71657 0 0) (f7 0 0 0 71657 71663 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 0 2048 0 0) (f7 0 (-9216) 0 2048 1946 (-102) 0) (f7 0 0 2048 4096 3686 1638 0) (f7 0 2048 (-2355) 3686 1638 1638 (-11469)) (f7 0 0 1741 (-2355) 3686 2150 (-17672)) (f7 0 (-9523) (-307) 1638 1638 0 0) (f7 0 0 0 (-12954) 3686 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 410 4403 0 0) (f7 0 410 410 410 2355 1690 0) (f7 0 (-102) (-7066) (-14234) (-7066) 2048 0) (f7 (-1382) 410 410 (-21402) (-14234) (-1024) 1229) (f7 0 410 (-7066) (-14234) 0 2048 4096) (f7 0 2150 102 0 2048 0 0) (f7 0 0 0 2048 (-3579) 0 0)
private def m13 : Fin 49 → ℤ := f49 (f7 0 0 0 (-870) (-15206) 0 0) (f7 0 2304 0 1434 1946 (-6400) 0) (f7 0 0 2304 (-4403) 205 1638 0) (f7 (-1229) 1075 (-4403) (-9011) 5990 3686 (-9421)) (f7 0 0 1894 4198 205 1638 (-15112)) (f7 0 (-7987) (-410) 1894 1638 0 0) (f7 0 0 0 (-410) (-16788) 0 0)
private def m14 : Fin 49 → ℤ := f49 (f7 0 0 0 410 (-1485) 0 0) (f7 0 666 (-1638) (-1894) 410 2304 0) (f7 0 (-1638) (-3686) (-18330) (-10650) 0 0) (f7 (-1382) (-3686) (-5990) (-26010) (-18330) (-1075) 1229) (f7 0 (-1638) (-10650) (-1382) (-10650) 0 (-1390)) (f7 0 358 (-1946) (-1434) 0 0 0) (f7 0 0 0 870 2304 0 0)
private def m15 : Fin 49 → ℤ := f49 (f7 0 0 0 (-4966) (-8909) 0 0) (f7 0 3994 1178 1587 3123 307 0) (f7 0 2056 (-760) (-7322) 1280 2816 0) (f7 (-6758) 154 (-7322) (-12954) (-7322) 1280 (-4147)) (f7 0 1536 (-1690) (-7322) (-1690) 2816 (-8814)) (f7 0 (-1280) 1536 1280 2816 0 0) (f7 0 0 0 (-1536) (-10491) 0 0)
private def m16 : Fin 49 → ℤ := f49 (f7 0 0 0 1536 666 0 0) (f7 0 0 (-4608) (-7270) (-1536) 1280 0) (f7 0 (-5120) 0 (-25395) (-16691) (-2970) 0) (f7 1536 (-8704) 1536 (-34099) (-25395) (-154) 2662) (f7 0 (-2816) (-1280) (-25395) 760 (-2056) 760) (f7 0 (-307) (-3123) (-7578) (-1178) 0 0) (f7 0 0 0 1229 1638 0 0)
private def a0 : Fin 7 → ℤ := f7 52275 52224 45875 52122 52070 52019 51968
private def a1 : Fin 7 → ℤ := f7 51 0 (-51) (-102) (-154) (-205) (-256)
private def a2 : Fin 7 → ℤ := f7 (-40986) (-41037) (-42163) (-41139) (-42401) (-41242) (-41293)
private def a3 : Fin 7 → ℤ := f7 41446 41395 41344 41293 41242 41190 41139
private def a4 : Fin 7 → ℤ := f7 154 102 (-4864) 0 (-51) (-102) (-154)
private def a5 : Fin 7 → ℤ := f7 102 51 0 51 0 (-51) (-102)
private def b0 : Fin 7 → ℤ := f7 1792 1203 717 333 51 (-128) (-205)
private def b1 : Fin 7 → ℤ := f7 (-81152) (-82509) (-81408) (-81536) (-81664) (-81792) (-81920)
private def b2 : Fin 7 → ℤ := f7 82944 82816 81178 82560 80435 82304 82176
private def b3 : Fin 7 → ℤ := f7 (-384) (-512) (-640) (-768) (-1894) (-1024) (-1152)
private def b4 : Fin 7 → ℤ := f7 128 0 (-384) (-256) (-384) (-512) (-640)
private def b5 : Fin 7 → ℤ := f7 768 640 512 384 256 128 0
private def a6 : Fin 7 → ℤ := f7 (-2573) 102 (-13) 0 13 26 38
private def a7 : Fin 7 → ℤ := f7 (-13) 0 (-1190) (-102) (-302) (-77) (-64)
private def a8 : Fin 7 → ℤ := f7 51 102 (-51) 0 51 0 (-307)
private def a9 : Fin 7 → ℤ := f7 (-102) (-154) (-205) (-256) (-2721) (-998) (-1306)
private def a10 : Fin 7 → ℤ := f7 358 410 358 307 256 205 154
private def a11 : Fin 7 → ℤ := f7 (-102) (-205) (-256) (-205) (-256) (-307) (-256)
private def b6 : Fin 7 → ℤ := f7 (-64) 0 (-64) 0 (-64) 0 (-64)
private def b7 : Fin 7 → ℤ := f7 (-64) 0 (-64) 0 (-64) 0 (-64)
private def b8 : Fin 7 → ℤ := f7 (-256) (-384) (-256) (-128) 0 26 (-102)
private def b9 : Fin 7 → ℤ := f7 (-819) (-384) (-461) (-538) 0 (-128) (-102)
private def b10 : Fin 7 → ℤ := f7 (-128) 0 (-4480) (-102) 26 154 282
private def b11 : Fin 7 → ℤ := f7 (-282) (-154) (-4531) 102 (-26) 0 128
private def a12 : Fin 7 → ℤ := f7 5371 2089 0 (-53) 1930 1877 3860
private def a13 : Fin 7 → ℤ := f7 6814 (-1495) 1443 1390 3373 3320 5303
private def a14 : Fin 7 → ℤ := f7 (-4049) (-4049) (-4502) (-3537) (-2572) (-1607) (-4714)
private def a15 : Fin 7 → ℤ := f7 (-7542) (-2166) (-1910) (-1654) (-1398) (-1142) (-374)
private def b12 : Fin 7 → ℤ := f7 5585 (-4588) (-3583) (-1791) 0 1791 3583
private def b13 : Fin 7 → ℤ := f7 10186 5351 1018 2809 4601 6392 8183
private def b14 : Fin 7 → ℤ := f7 (-2560) (-2304) (-2048) (-256) 0 (-1024) 2048
private def b15 : Fin 7 → ℤ := f7 (-1535) (-255) 513 1793 3585 5377 7681
private def a16 : Fin 7 → ℤ := f7 51 102 0 (-358) 0 (-205) (-410)
private def a17 : Fin 7 → ℤ := f7 205 0 (-1178) (-51) (-256) (-307) (-461)
private def a18 : Fin 7 → ℤ := f7 307 256 51 205 (-1288) (-205) 0
private def b16 : Fin 7 → ℤ := f7 (-2662) (-1485) (-1638) (-512) 0 (-205) 973
private def b17 : Fin 7 → ℤ := f7 (-1587) (-410) (-614) (-102) 0 870 1382
private def b18 : Fin 7 → ℤ := f7 45901 46413 46208 47386 46771 47693 48819
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a8 (xIdx s) + b1 (yIdx s) + b8 (yIdx s)
  | 3 => a15 (xIdx s) + b15 (yIdx s)
  | 4 => m0 s
  | 5 => m2 s + a0 (xIdx s) + a9 (xIdx s) + b0 (yIdx s) + b9 (yIdx s)
  | 6 => m3 s
  | 7 => a14 (xIdx s) + b14 (yIdx s)
  | 8 => m5 s + a2 (xIdx s) + a6 (xIdx s) + b2 (yIdx s) + b6 (yIdx s)
  | 10 => m7 s
  | 12 => a16 (xIdx s) + b16 (yIdx s)
  | 15 => m9 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m11 s
  | 18 => m13 s
  | 22 => m15 s
  | 24 => m1 s
  | 25 => a17 (xIdx s) + b17 (yIdx s)
  | 26 => m6 s + a3 (xIdx s) + a7 (xIdx s) + b3 (yIdx s) + b7 (yIdx s)
  | 31 => m10 s + a13 (xIdx s) + b13 (yIdx s)
  | 32 => m8 s + a4 (xIdx s) + a10 (xIdx s) + b4 (yIdx s) + b10 (yIdx s)
  | 33 => m12 s
  | 37 => m14 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a18 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b18 (yIdx s)
  | 45 => m16 s
  | 48 => m4 s
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 9 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 34 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 28 && s.val != 35 && s.val != 20 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 40 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 32 && s.val == 3))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 32 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_5_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m0 s0 + m1 s1 - 128 * ((4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m2 s0 - 51 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 33 := by decide +kernel
private lemma b2_7_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 192 * ((-4 + X s0 + X s1) ^ 2 + (6 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 176 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 320 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 1 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 71696 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 512 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 2048 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m13 s0 + m14 s1 - 576 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m15 s0 + m16 s1 - 704 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-4), fun _ => 0), (8, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (32, a4, 0, fun _ => 0), (38, a5, 0, fun s => 12 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 52280 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, (-4), fun _ => 0), (26, a7, 0, fun s => 16 * s ^ 2), (2, a8, 6, fun _ => 0), (5, a9, 0, fun _ => 0), (32, a10, 0, fun _ => 0), (38, a11, 0, fun s => 12 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 30 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun s => 254 * s ^ 2), (7, a14, 0, fun s => 128 * s ^ 2), (3, a15, 2, fun s => 64 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 2 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a16, 0, fun _ => 0), (25, a17, 0, fun _ => 0), (38, a18, 0, fun s => 384 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 12 * s ^ 2), (2, b1, (-4), fun _ => 0), (8, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (32, b4, 0, fun _ => 0), (38, b5, 0, fun s => 32 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 80 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, (-4), fun _ => 0), (26, b7, 0, fun s => 16 * s ^ 2), (2, b8, (-4), fun _ => 0), (5, b9, 0, fun _ => 0), (32, b10, 0, fun _ => 0), (38, b11, 0, fun s => 32 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 0 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun s => 254 * s ^ 2), (7, b14, 2, fun s => 128 * s ^ 2), (3, b15, 8, fun s => 64 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 3602 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b16, 0, fun _ => 0), (25, b17, 0, fun _ => 0), (38, b18, 0, fun s => 384 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 46772 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 5973336 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 1178779 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 20) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq34 : q 34 = 40) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_32_3 : q 32 ≠ 3) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq34.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 32 && (q i).val == 3)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 3) = false := beq_false_of_ne (fun e => hne_32_3 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; exact hc1
  have hlink : ∀ i : Fin 49, 32 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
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
      exact ⟨fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk34 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 32 * (∑ i : Fin 49, W i * R (q i)) ≤ 7152115 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 32 * W i * R (q i)) = 32 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_5 : (m0 (q 4) + m1 (q 24)) - 128 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) ≤ 0 := by
    have hne : q 4 ≠ q 24 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_5_ok (q 4) (q 24) hne (hokS 4 (by decide)) (hokS 24 (by decide))
    have heq : (Sx q 5 ^ 2 + Sy q 5 ^ 2) = (4 + X (q 4) + X (q 24)) ^ 2 + (-4 + Y (q 4) + Y (q 24)) ^ 2 := by
      rw [Sx_5, Sy_5, hq9, hq14, hq19, hq29, hq34, hq39, hq44, Xf_28, Xf_44, Xf_47, Xf_13, Xf_40, Xf_1, Xf_7, Yf_28, Yf_44, Yf_47, Yf_13, Yf_40, Yf_1, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_6 : m2 (q 5) - 51 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 33 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_7 : (m3 (q 6) + m4 (q 48)) - 192 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) ≤ 0 := by
    have hne : q 6 ≠ q 48 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_7_ok (q 6) (q 48) hne (hokS 6 (by decide)) (hokS 48 (by decide))
    have heq : (Sx q 7 ^ 2 + Sy q 7 ^ 2) = (-4 + X (q 6) + X (q 48)) ^ 2 + (6 + Y (q 6) + Y (q 48)) ^ 2 := by
      rw [Sx_7, Sy_7, hq13, hq20, hq27, hq34, hq41, Xf_20, Xf_5, Xf_2, Xf_40, Xf_42, Yf_20, Yf_5, Yf_2, Yf_40, Yf_42]; try ring
    rw [heq]; linarith
  have h2d_9 : (m5 (q 8) + m6 (q 26)) - 176 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 0 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : (m7 (q 10) + m8 (q 32)) - 320 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m9 (q 15) + m10 (q 31)) - 1 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 71696 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m11 (q 16) + m12 (q 33)) - 512 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 2048 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m13 (q 18) + m14 (q 37)) - 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m15 (q 22) + m16 (q 45)) - 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) - (12 * Sx q 3 ^ 2) ≤ 52280 := by
    convert chainVal_zero_le_dpList xq sx0 52280 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) - (16 * Sx q 9 ^ 2 + 12 * Sx q 3 ^ 2) ≤ 30 := by
    convert chainVal_zero_le_dpList xq sx1 30 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3)) - (254 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2 + 64 * Sx q 4 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx2 2 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a16 (xq 12) + a17 (xq 25) + a18 (xq 38)) - (384 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) - (12 * Sy q 6 ^ 2 + 32 * Sy q 3 ^ 2) ≤ 80 := by
    convert chainVal_zero_le_dpList yq sy0 80 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, Sy_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) - (16 * Sy q 9 ^ 2 + 32 * Sy q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy1 0 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3)) - (254 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2 + 64 * Sy q 4 ^ 2) ≤ 3602 := by
    convert chainVal_zero_le_dpList yq sy2 3602 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b16 (yq 12) + b17 (yq 25) + b18 (yq 38)) - (384 * Sy q 13 ^ 2) ≤ 46772 := by
    convert chainVal_zero_le_dpList yq sy3 46772 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 4) + m1 (q 24)) + (m2 (q 5)) + (m3 (q 6) + m4 (q 48)) + (m5 (q 8) + m6 (q 26)) + (m7 (q 10) + m8 (q 32)) + (m9 (q 15) + m10 (q 31)) + (m11 (q 16) + m12 (q 33)) + (m13 (q 18) + m14 (q 37)) + (m15 (q 22) + m16 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3)) + (a16 (xq 12) + a17 (xq 25) + a18 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3)) + (b16 (yq 12) + b17 (yq 25) + b18 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a8 (xq 2) + b1 (yq 2) + b8 (yq 2)) + (a15 (xq 3) + b15 (yq 3)) + (m0 (q 4)) + (m2 (q 5) + a0 (xq 5) + a9 (xq 5) + b0 (yq 5) + b9 (yq 5)) + (m3 (q 6)) + (a14 (xq 7) + b14 (yq 7)) + (m5 (q 8) + a2 (xq 8) + a6 (xq 8) + b2 (yq 8) + b6 (yq 8)) + 0 + (m7 (q 10)) + 0 + (a16 (xq 12) + b16 (yq 12)) + 0 + 0 + (m9 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m11 (q 16)) + 0 + (m13 (q 18)) + 0 + 0 + 0 + (m15 (q 22)) + 0 + (m1 (q 24)) + (a17 (xq 25) + b17 (yq 25)) + (m6 (q 26) + a3 (xq 26) + a7 (xq 26) + b3 (yq 26) + b7 (yq 26)) + 0 + 0 + 0 + 0 + (m10 (q 31) + a13 (xq 31) + b13 (yq 31)) + (m8 (q 32) + a4 (xq 32) + a10 (xq 32) + b4 (yq 32) + b10 (yq 32)) + (m12 (q 33)) + 0 + 0 + 0 + (m14 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a18 (xq 38) + b5 (yq 38) + b11 (yq 38) + b18 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m16 (q 45)) + 0 + 0 + (m4 (q 48)) = _; abel
  have hbud : (128 * (Sx q 5 ^ 2 + Sy q 5 ^ 2) + 51 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 192 * (Sx q 7 ^ 2 + Sy q 7 ^ 2) + 176 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 320 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 1 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 512 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 12 * Sx q 3 ^ 2 + 16 * Sx q 9 ^ 2 + 12 * Sx q 3 ^ 2 + 254 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2 + 64 * Sx q 4 ^ 2 + 384 * Sx q 13 ^ 2 + 12 * Sy q 6 ^ 2 + 32 * Sy q 3 ^ 2 + 16 * Sy q 9 ^ 2 + 32 * Sy q 3 ^ 2 + 254 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2 + 64 * Sy q 4 ^ 2 + 384 * Sy q 13 ^ 2) + 8192 ≤ 32 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sx q 6), sq_nonneg (Sy q 6), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_5, h2d_6, h2d_7, h2d_9, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcy_0, hcy_1, hcy_2, hcy_3]
end L1

namespace L2
private def U : Fin 49 → ℤ := f49 (f7 (-58307) (-46019) 1 (-3564) 0 1 1) (f7 1 1 320000 0 535808 (-27867) 340480) (f7 360960 68235 (-43739) 542464 (-39180) 549120 489216) (f7 340480 (-22418) 926208 (-36900) (-3192) (-5015) 401920) (f7 (-58307) 655616 (-58307) 41977 247808 (-13580) 0) (f7 935424 (-58307) (-7899) 1 628992 (-58307) 944640) (f7 (-58307) 522496 569088 939 (-58307) 1036800 (-34450))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 254476 284708 0 0) (f7 0 0 146444 122819 145700 226424 0) (f7 0 147444 83395 70851 83395 145700 0) (f7 260900 125660 70851 58307 70851 124964 259327) (f7 0 149699 83395 70851 83395 147980 292863) (f7 0 228803 149699 126172 148956 228060 0) (f7 0 0 0 261949 298581 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 503 126 0 0) (f7 0 0 1258 629 252 126 0) (f7 0 2515 1635 1006 629 503 0) (f7 4276 3144 2264 1635 1258 1132 1258) (f7 0 4024 3144 2515 2138 2012 2138) (f7 0 5156 4276 3647 3270 3144 0) (f7 0 0 0 5030 4653 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 (-3164) (-4339) 0 0) (f7 0 0 (-7575) (-8750) (-7863) (-6688) 0) (f7 0 (-7575) (-11100) (-12275) (-28187) (-7863) 0) (f7 (-15454) (-8750) (-12275) (-13449) (-45102) (-9038) (-7693)) (f7 0 (-9925) (-11100) (-12275) (-11100) (-7863) (-6519)) (f7 0 (-8920) (-10094) (-9038) (-7863) (-4339) 0) (f7 0 0 0 (-9925) (-8750) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 9111 7936 0 0) (f7 0 0 4700 3525 4411 5586 0) (f7 0 4700 1175 0 (-15624) 4411 0) (f7 6880 3355 0 (-1175) 0 (-4312) 4581) (f7 0 2180 (-18626) (-33463) 1175 4700 5586) (f7 0 3355 2180 3355 4700 7936 0) (f7 0 0 0 2350 3525 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 17140 9460 0 0) (f7 0 0 12020 (-780) (-8460) (-11020) 0) (f7 0 17140 (-780) (-13580) (-21260) (-23820) 0) (f7 32500 9460 (-8460) (-21260) (-28940) (-31500) (-28940)) (f7 0 6900 (-11020) (-23820) (-31500) (-34060) (-31500)) (f7 0 9460 (-8460) (-21260) (-28940) (-31500) 0) (f7 0 0 0 (-13580) (-21260) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 14234 11129 0 0) (f7 0 0 (-27377) (-43647) (-28861) 4921 0) (f7 0 2575 (-42237) 3886 2851 1816 0) (f7 11383 (-44840) 3104 781 (-101120) (-46647) 1816) (f7 0 (-34309) (-76866) (-1035) (-1288) (-35092) 2851) (f7 0 2070 (-1035) (-2070) (-29171) 2070 0) (f7 0 0 0 (-1035) 0 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 45195 42090 0 0) (f7 0 0 43125 (-12685) 2101 29963 0) (f7 0 42344 (-43224) (-70574) 33812 830 0) (f7 39254 37170 34066 31743 (-70159) (-15686) 32777) (f7 0 (-3348) 30961 (-73255) 29673 30708 33812) (f7 0 33031 0 28892 29926 33031 0) (f7 0 0 0 29926 30961 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 6449 5815 0 0) (f7 0 0 975 5071 1719 (-16796) 0) (f7 0 0 4096 (-6376) 5815 1719 0) (f7 0 1816 0 (-14568) (-6376) 1719 (-536)) (f7 0 (-2280) 1816 5815 1816 (-561) 3560) (f7 0 (-19176) (-2280) 1719 (-1536) 2560 0) (f7 0 0 0 (-2377) (-47481) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 2377 (-2328) 0 0) (f7 0 0 1536 (-1719) 2280 2196 0) (f7 0 536 (-1816) (-30391) (-16055) 2280 0) (f7 536 (-1719) (-30391) (-44727) 0 (-3864) (-3827)) (f7 0 (-1719) (-5815) (-30391) (-4096) 0 4096) (f7 0 (-183) (-1719) (-5071) (-975) 3121 0) (f7 0 0 0 (-6449) (-16201) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 (-19456) 6888 0 0) (f7 0 0 1536 3401 2280 (-13164) 0) (f7 0 561 3633 (-975) 3633 2280 0) (f7 (-25880) 2889 (-9911) (-19127) (-9911) 1256 (-24307)) (f7 0 (-1719) (-695) (-975) 3633 0 (-36083)) (f7 0 (-15543) (-1719) 49 (-975) (-14799) 0) (f7 0 0 0 (-4559) 49 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 4559 2231 0 0) (f7 0 0 975 (-49) 1719 6327 0) (f7 0 0 (-19688) 0 695 1719 0) (f7 3352 (-6144) 975 5583 975 (-5449) (-291)) (f7 0 (-2280) (-3633) 975 (-3633) (-561) 4047) (f7 0 2328 (-2280) (-3401) (-1536) 3072 0) (f7 0 0 0 (-2280) 0 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-6680) (-1048) 0 0) (f7 0 0 (-4985) (-5169) (-4242) (-13541) 0) (f7 0 (-5985) (-13361) 463 1390 (-4242) 0) (f7 (-24210) (-8009) 5632 (-35889) (-24625) (-7314) (-12946)) (f7 0 (-6621) (-13361) (-24625) (-13361) (-6521) (-32364)) (f7 0 (-12253) (-8241) (-8521) (-7497) (-1865) 0) (f7 0 0 0 (-14153) (-38082) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 14153 13873 0 0) (f7 0 0 7497 0 3121 12253 0) (f7 0 1377 0 0 (-24430) 3121 0) (f7 12946 7314 0 0 (-5632) 0 9302) (f7 0 (-878) (-1390) (-463) 0 841 5718) (f7 0 9874 4242 5169 4985 10617 0) (f7 0 0 0 6680 0 0 0)
private def a0 : Fin 7 → ℤ := f7 36644 36473 36302 36131 35960 35789 35618
private def a1 : Fin 7 → ℤ := f7 (-36302) (-36473) (-36644) (-36815) (-36987) (-37158) (-37329)
private def a2 : Fin 7 → ℤ := f7 2053 1882 (-124) 1540 1369 1198 1027
private def a3 : Fin 7 → ℤ := f7 (-342) (-513) (-2520) (-856) (-1027) (-1198) (-1369)
private def a4 : Fin 7 → ℤ := f7 684 513 342 171 0 (-171) (-342)
private def b0 : Fin 7 → ℤ := f7 (-4153) (-7629) (-29634) (-14371) (-13423) (-13940) (-13423)
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 0 0 0 0 (-3072) 0 0
private def b3 : Fin 7 → ℤ := f7 0 0 0 0 (-3360) 0 0
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a5 : Fin 7 → ℤ := f7 3308 1964 621 0 (-1343) (-1337) (-2680)
private def a6 : Fin 7 → ℤ := f7 6028 4685 3341 2720 (-719) 1384 40
private def a7 : Fin 7 → ℤ := f7 (-1525) (-1866) (-2207) (-2467) (-2727) (-4431) (-5454)
private def a8 : Fin 7 → ℤ := f7 1704 0 (-1023) (-1698) (-2039) (-2299) (-2639)
private def a9 : Fin 7 → ℤ := f7 2039 1364 (-341) (-1364) (-1704) (-1964) (-2225)
private def b5 : Fin 7 → ℤ := f7 8758 7583 6408 5373 4198 3746 2571
private def b6 : Fin 7 → ℤ := f7 1175 0 (-1175) (-2210) (-3385) (-3837) (-5012)
private def b7 : Fin 7 → ℤ := f7 1347 (-189) (-862) (-1536) (-2210) (-2738) (-4274)
private def b8 : Fin 7 → ℤ := f7 3412 1876 340 (-172) 0 (-1275) (-2811)
private def b9 : Fin 7 → ℤ := f7 6060 4524 2988 1714 1040 512 (-162)
private def a10 : Fin 7 → ℤ := f7 3889 (-2714) (-36165) (-4085) (-1536) (-5659) 1145
private def a11 : Fin 7 → ℤ := f7 7974 1372 (-132) 0 2549 1700 5230
private def a12 : Fin 7 → ℤ := f7 (-4745) (-8634) (-10170) (-8634) (-7489) (-5953) (-7489)
private def a13 : Fin 7 → ℤ := f7 5441 6977 7489 6672 6160 6672 6160
private def b10 : Fin 7 → ℤ := f7 738 3513 1013 3787 3240 6015 8789
private def b11 : Fin 7 → ℤ := f7 (-8051) (-5276) (-7776) (-5001) (-5548) (-2774) 0
private def b12 : Fin 7 → ℤ := f7 26518 24957 25469 29053 29797 30018 34125
private def b13 : Fin 7 → ℤ := f7 (-29769) (-27209) (-25697) (-24161) (-24953) (-25465) (-13409)
private def a14 : Fin 7 → ℤ := f7 0 (-1207) 0 0 0 0 (-11617)
private def a15 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a16 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b14 : Fin 7 → ℤ := f7 (-1463) (-975) (-488) 0 256 744 1231
private def b15 : Fin 7 → ℤ := f7 (-1719) (-1231) (-975) (-488) 0 488 975
private def b16 : Fin 7 → ℤ := f7 256 744 1231 1719 1975 2463 (-16187)
private def a17 : Fin 7 → ℤ := f7 (-23820) (-28428) (-29964) (-31500) (-32244) (-32988) (-40668)
private def a18 : Fin 7 → ℤ := f7 46812 39132 17213 32988 32244 31500 29964
private def a19 : Fin 7 → ℤ := f7 9167 4559 3023 1487 744 0 (-7680)
private def b17 : Fin 7 → ℤ := f7 (-256) 0 256 0 256 0 256
private def b18 : Fin 7 → ℤ := f7 (-256) 0 (-256) 0 (-256) 0 256
private def b19 : Fin 7 → ℤ := f7 (-1024) (-256) 0 (-256) 0 (-256) (-512)
private def a20 : Fin 7 → ℤ := f7 1304 1024 0 (-1024) (-2048) (-2328) (-3352)
private def a21 : Fin 7 → ℤ := f7 1304 1024 0 (-1024) (-2048) (-2328) (-3352)
private def a22 : Fin 7 → ℤ := f7 4376 3352 2328 1304 1024 0 (-1024)
private def b20 : Fin 7 → ℤ := f7 (-35682) (-36706) (-37730) (-36803) (-37827) (-36900) (-39972)
private def b21 : Fin 7 → ℤ := f7 1218 194 (-830) 97 (-927) 0 (-3072)
private def b22 : Fin 7 → ℤ := f7 4096 1024 (-2048) (-3072) (-2145) (-3169) (-2242)
private def a23 : Fin 7 → ℤ := f7 (-6605) (-6788) (-7324) (-7300) (-9580) (-6508) (-6691)
private def a24 : Fin 7 → ℤ := f7 2280 0 24 (-512) (-2231) 2377 97
private def a25 : Fin 7 → ℤ := f7 7203 4923 1851 4411 4228 7300 5020
private def b23 : Fin 7 → ℤ := f7 (-4756) (-3452) (-2428) (-1124) 0 (-1708) (-28319)
private def b24 : Fin 7 → ℤ := f7 (-6060) (-4756) (-3732) (-2428) (-1124) 0 (-4487)
private def b25 : Fin 7 → ℤ := f7 0 1124 (-6473) 3452 3845 5880 7184
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a7 (xIdx s) + b1 (yIdx s) + b7 (yIdx s)
  | 3 => a13 (xIdx s) + b13 (yIdx s)
  | 4 => a20 (xIdx s) + b20 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a8 (xIdx s) + b0 (yIdx s) + b8 (yIdx s)
  | 6 => a14 (xIdx s) + a17 (xIdx s) + b14 (yIdx s) + b17 (yIdx s)
  | 7 => a12 (xIdx s) + b12 (yIdx s)
  | 8 => m1 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 10 => m3 s
  | 12 => a23 (xIdx s) + b23 (yIdx s)
  | 15 => m4 s + a10 (xIdx s) + b10 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 22 => m10 s
  | 24 => a21 (xIdx s) + b21 (yIdx s)
  | 25 => a24 (xIdx s) + b24 (yIdx s)
  | 26 => m2 s + a3 (xIdx s) + a6 (xIdx s) + b3 (yIdx s) + b6 (yIdx s)
  | 31 => m5 s + a11 (xIdx s) + b11 (yIdx s)
  | 33 => m7 s
  | 34 => a15 (xIdx s) + a18 (xIdx s) + a22 (xIdx s) + b15 (yIdx s) + b18 (yIdx s) + b22 (yIdx s)
  | 37 => m9 s
  | 38 => a4 (xIdx s) + a9 (xIdx s) + a25 (xIdx s) + b4 (yIdx s) + b9 (yIdx s) + b25 (yIdx s)
  | 45 => m11 s
  | 48 => a16 (xIdx s) + a19 (xIdx s) + b16 (yIdx s) + b19 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 9 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 28 && s.val != 35 && s.val != 20 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 8 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 34 && s.val == 40)) && (!(i.val == 34 && s.val == 45))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 64 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 31 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 72 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 293 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ -5499 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 640 * ((-2 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ -34060 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 258 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 31779 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 1024 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 1152 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 1408 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-8), fun _ => 0), (8, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (38, a4, 0, fun s => 42 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 4 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a5, (-4), fun _ => 0), (26, a6, 0, fun s => 90 * s ^ 2), (2, a7, 2, fun _ => 0), (5, a8, 0, fun _ => 0), (38, a9, 0, fun s => 85 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ -1335 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a10, (-6), fun _ => 0), (31, a11, 0, fun s => 253 * s ^ 2), (7, a12, 0, fun s => 256 * s ^ 2), (3, a13, 2, fun s => 128 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 11 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a14, (-8), fun _ => 0), (34, a15, 0, fun _ => 0), (48, a16, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a17, (-8), fun _ => 0), (34, a18, 0, fun _ => 0), (48, a19, 0, fun s => 384 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 0 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a20, 0, fun _ => 0), (24, a21, 0, fun _ => 0), (34, a22, 0, fun s => 256 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a23, 0, fun _ => 0), (25, a24, 0, fun _ => 0), (38, a25, 0, fun s => 768 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 96 * s ^ 2), (2, b1, (-8), fun _ => 0), (8, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (38, b4, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ -13753 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b5, (-4), fun _ => 0), (26, b6, 0, fun s => 90 * s ^ 2), (2, b7, (-8), fun _ => 0), (5, b8, 0, fun _ => 0), (38, b9, 0, fun s => 128 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 4 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b10, (-6), fun _ => 0), (31, b11, 0, fun s => 253 * s ^ 2), (7, b12, 2, fun s => 256 * s ^ 2), (3, b13, 8, fun s => 128 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 5 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b14, 2, fun _ => 0), (34, b15, 0, fun _ => 0), (48, b16, 0, fun s => 121 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 748 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b17, 2, fun _ => 0), (34, b18, 0, fun _ => 0), (48, b19, 0, fun s => 64 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 0 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b20, (-8), fun _ => 0), (24, b21, 0, fun _ => 0), (34, b22, 0, fun s => 256 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -39972 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b23, 0, fun _ => 0), (25, b24, 0, fun _ => 0), (38, b25, 0, fun s => 768 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 0 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 9766705 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 4952619 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 20) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 8) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_34_40 : q 34 ≠ 40) (hne_34_45 : q 34 ≠ 45) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
  have hlink : ∀ i : Fin 49, 64 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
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
      exact ⟨fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 64 * (∑ i : Fin 49, W i * R (q i)) ≤ 14719324 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 64 * W i * R (q i)) = 64 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 31 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 72 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 293 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ -5499 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m3 (q 10) - 640 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -34060 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_8, Xf_41, Yf_14, Yf_8, Yf_41]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 258 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 31779 := by
    have hne : q 15 ≠ q 31 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_16_ok (q 15) (q 31) hne (hokS 15 (by decide)) (hokS 31 (by decide))
    have heq : (Sx q 16 ^ 2 + Sy q 16 ^ 2) = (-6 + X (q 15) + X (q 31)) ^ 2 + (-6 + Y (q 15) + Y (q 31)) ^ 2 := by
      rw [Sx_16, Sy_16, hq47, Xf_0, Yf_0]; try ring
    rw [heq]; linarith
  have h2d_17 : (m6 (q 16) + m7 (q 33)) - 1024 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) ≤ 0 := by
    have hne : q 16 ≠ q 33 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_17_ok (q 16) (q 33) hne (hokS 16 (by decide)) (hokS 33 (by decide))
    have heq : (Sx q 17 ^ 2 + Sy q 17 ^ 2) = (0 + X (q 16) + X (q 33)) ^ 2 + (0 + Y (q 16) + Y (q 33)) ^ 2 := by
      rw [Sx_17, Sy_17]; try ring
    rw [heq]; linarith
  have h2d_19 : (m8 (q 18) + m9 (q 37)) - 1152 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) ≤ 0 := by
    have hne : q 18 ≠ q 37 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_19_ok (q 18) (q 37) hne (hokS 18 (by decide)) (hokS 37 (by decide))
    have heq : (Sx q 19 ^ 2 + Sy q 19 ^ 2) = (0 + X (q 18) + X (q 37)) ^ 2 + (0 + Y (q 18) + Y (q 37)) ^ 2 := by
      rw [Sx_19, Sy_19]; try ring
    rw [heq]; linarith
  have h2d_23 : (m10 (q 22) + m11 (q 45)) - 1408 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) ≤ 0 := by
    have hne : q 22 ≠ q 45 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_23_ok (q 22) (q 45) hne (hokS 22 (by decide)) (hokS 45 (by decide))
    have heq : (Sx q 23 ^ 2 + Sy q 23 ^ 2) = (0 + X (q 22) + X (q 45)) ^ 2 + (0 + Y (q 22) + Y (q 45)) ^ 2 := by
      rw [Sx_23, Sy_23]; try ring
    rw [heq]; linarith
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 38)) - (42 * Sx q 3 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList xq sx0 4 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_8, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 5) + a9 (xq 38)) - (90 * Sx q 9 ^ 2 + 85 * Sx q 3 ^ 2) ≤ -1335 := by
    convert chainVal_zero_le_dpList xq sx1 (-1335) dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_8, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a10 (xq 15) + a11 (xq 31) + a12 (xq 7) + a13 (xq 3)) - (253 * Sx q 16 ^ 2 + 256 * Sx q 8 ^ 2 + 128 * Sx q 4 ^ 2) ≤ 11 := by
    convert chainVal_zero_le_dpList xq sx2 11 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a14 (xq 6) + a15 (xq 34) + a16 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a17 (xq 6) + a18 (xq 34) + a19 (xq 48)) - (384 * Sx q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx4 0 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_20, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a20 (xq 4) + a21 (xq 24) + a22 (xq 34)) - (256 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq14, hq19, hq29, hq39, hq44, Xf_28, Xf_44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) - (768 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 38)) - (96 * Sy q 6 ^ 2) ≤ -13753 := by
    convert chainVal_zero_le_dpList yq sy0 (-13753) dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 5) + b9 (yq 38)) - (90 * Sy q 9 ^ 2 + 128 * Sy q 3 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy1 4 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_8, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b10 (yq 15) + b11 (yq 31) + b12 (yq 7) + b13 (yq 3)) - (253 * Sy q 16 ^ 2 + 256 * Sy q 8 ^ 2 + 128 * Sy q 4 ^ 2) ≤ 5 := by
    convert chainVal_zero_le_dpList yq sy2 5 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b14 (yq 6) + b15 (yq 34) + b16 (yq 48)) - (121 * Sy q 7 ^ 2) ≤ 748 := by
    convert chainVal_zero_le_dpList yq sy3 748 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_20, Yf_5, Yf_2, Yf_42]; ring
  have hcy_4 : (b17 (yq 6) + b18 (yq 34) + b19 (yq 48)) - (64 * Sy q 7 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy4 0 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_20, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b20 (yq 4) + b21 (yq 24) + b22 (yq 34)) - (256 * Sy q 5 ^ 2) ≤ -39972 := by
    convert chainVal_zero_le_dpList yq sy5 (-39972) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq14, hq19, hq29, hq39, hq44, Yf_28, Yf_44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) - (768 * Sy q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList yq sy6 0 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 10)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 22) + m11 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 38)) + (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 5) + a9 (xq 38)) + (a10 (xq 15) + a11 (xq 31) + a12 (xq 7) + a13 (xq 3)) + (a14 (xq 6) + a15 (xq 34) + a16 (xq 48)) + (a17 (xq 6) + a18 (xq 34) + a19 (xq 48)) + (a20 (xq 4) + a21 (xq 24) + a22 (xq 34)) + (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 38)) + (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 5) + b9 (yq 38)) + (b10 (yq 15) + b11 (yq 31) + b12 (yq 7) + b13 (yq 3)) + (b14 (yq 6) + b15 (yq 34) + b16 (yq 48)) + (b17 (yq 6) + b18 (yq 34) + b19 (yq 48)) + (b20 (yq 4) + b21 (yq 24) + b22 (yq 34)) + (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a7 (xq 2) + b1 (yq 2) + b7 (yq 2)) + (a13 (xq 3) + b13 (yq 3)) + (a20 (xq 4) + b20 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a8 (xq 5) + b0 (yq 5) + b8 (yq 5)) + (a14 (xq 6) + a17 (xq 6) + b14 (yq 6) + b17 (yq 6)) + (a12 (xq 7) + b12 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a5 (xq 8) + b2 (yq 8) + b5 (yq 8)) + 0 + (m3 (q 10)) + 0 + (a23 (xq 12) + b23 (yq 12)) + 0 + 0 + (m4 (q 15) + a10 (xq 15) + b10 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + 0 + 0 + 0 + (m10 (q 22)) + 0 + (a21 (xq 24) + b21 (yq 24)) + (a24 (xq 25) + b24 (yq 25)) + (m2 (q 26) + a3 (xq 26) + a6 (xq 26) + b3 (yq 26) + b6 (yq 26)) + 0 + 0 + 0 + 0 + (m5 (q 31) + a11 (xq 31) + b11 (yq 31)) + 0 + (m7 (q 33)) + (a15 (xq 34) + a18 (xq 34) + a22 (xq 34) + b15 (yq 34) + b18 (yq 34) + b22 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a4 (xq 38) + a9 (xq 38) + a25 (xq 38) + b4 (yq 38) + b9 (yq 38) + b25 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m11 (q 45)) + 0 + 0 + (a16 (xq 48) + a19 (xq 48) + b16 (yq 48) + b19 (yq 48)) = _; abel
  have hbud : (31 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 293 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 640 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 258 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 1024 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 1152 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 1408 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 42 * Sx q 3 ^ 2 + 90 * Sx q 9 ^ 2 + 85 * Sx q 3 ^ 2 + 253 * Sx q 16 ^ 2 + 256 * Sx q 8 ^ 2 + 128 * Sx q 4 ^ 2 + 384 * Sx q 7 ^ 2 + 256 * Sx q 5 ^ 2 + 768 * Sx q 13 ^ 2 + 96 * Sy q 6 ^ 2 + 90 * Sy q 9 ^ 2 + 128 * Sy q 3 ^ 2 + 253 * Sy q 16 ^ 2 + 256 * Sy q 8 ^ 2 + 128 * Sy q 4 ^ 2 + 121 * Sy q 7 ^ 2 + 64 * Sy q 7 ^ 2 + 256 * Sy q 5 ^ 2 + 768 * Sy q 13 ^ 2) + 16384 ≤ 64 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sx q 6), sq_nonneg (Sy q 6), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L2

namespace L3
private def U : Fin 49 → ℤ := f49 (f7 (-6933) (-3861) 3130 3271 (-1424) 1 (-2313)) (f7 10828 1 80000 0 133952 (-1661) 85120) (f7 90240 25541 (-1424) 135616 (-6932) 137280 122304) (f7 85120 368 231552 (-2740) 16880 7165 100480) (f7 (-6933) 163904 (-6933) 14699 77440 2303 1) (f7 233856 (-6933) 10371 0 157248 (-6933) 236160) (f7 (-6933) 130624 142272 9317 (-6933) 259200 0)
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 56411 0 0 0) (f7 0 49578 29393 23185 28861 49154 0) (f7 0 29649 13205 10069 13205 28861 0) (f7 57175 23756 10069 6933 10069 23415 56912) (f7 0 29781 13205 10069 13205 28993 65296) (f7 0 49710 30033 23697 29249 49179 0) (f7 0 0 0 57337 66253 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 512 0 0 0) (f7 0 2176 1280 640 256 128 0) (f7 0 2560 1664 1024 640 512 0) (f7 4352 3200 2304 1664 1280 1152 1280) (f7 0 4096 3200 2560 2176 2048 2176) (f7 0 5248 4352 3712 3328 3200 0) (f7 0 0 0 5120 4736 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 2433 0 0 0) (f7 0 2297 1149 766 901 519 0) (f7 0 (-1115) (-4732) (-383) 0 136 0) (f7 1673 (-2197) (-8571) (-766) (-383) 489 106) (f7 0 142 (-241) (-8598) 0 872 489) (f7 0 525 142 525 908 1291 0) (f7 0 0 0 112 (-241) 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 2680 0 0 0) (f7 0 2297 1149 766 1149 795 0) (f7 0 1149 0 (-9695) 0 383 0) (f7 1950 766 (-9548) (-13534) (-9576) 0 383) (f7 0 419 0 (-9087) 0 383 766) (f7 0 802 419 36 419 1291 0) (f7 0 0 0 389 6 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 15087 0 0 0) (f7 0 9327 8687 9327 11247 14447 0) (f7 0 4847 4207 4847 6767 9967 0) (f7 3567 1647 1007 1647 3567 6767 11247) (f7 0 (-273) (-913) (-273) 1647 4847 9327) (f7 0 (-913) (-1553) (-913) 1007 4207 0) (f7 0 0 0 (-273) 1647 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 5737 0 0 0) (f7 0 9084 (-7690) (-11830) (-8113) 1434 0) (f7 0 (-6762) (-19760) (-26972) (-20714) 0 0) (f7 5737 (-9732) (-25486) 1434 (-26440) (-478) 0) (f7 0 (-6894) 478 (-26972) 478 (-8551) 478) (f7 0 1434 (-8330) (-478) 0 (-479) 0) (f7 0 0 0 0 478 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 12761 0 0 0) (f7 0 11620 12474 5 3722 13269 0) (f7 0 3292 16138 (-15137) (-8879) 3416 0) (f7 17572 322 13747 (-20863) (-14605) 0 11835) (f7 0 3160 12313 (-15137) 12313 11835 12313) (f7 0 13269 11835 (-506) 3335 11357 0) (f7 0 0 0 11835 12313 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 (-8331) 0 0 0) (f7 0 (-6682) (-2048) (-1024) (-1517) (-6257) 0) (f7 0 (-2304) (-1280) 0 (-493) (-1517) 0) (f7 (-9094) (-1596) (-388) (-5508) (-3460) (-1254) (-8832)) (f7 0 (-2436) (-1412) (-3460) (-881) (-1649) (-12032)) (f7 0 (-6814) (-2436) (-1412) (-1905) (-6283) 0) (f7 0 0 0 (-2436) (-1412) 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 2436 0 0 0) (f7 0 1879 1905 1412 2436 3460 0) (f7 0 1649 (-2067) (-5651) (-2067) 2436 0) (f7 1003 1254 (-5651) (-9235) (-5651) 1412 2620) (f7 0 1517 493 0 (-2067) 2304 3328) (f7 0 1747 1265 1024 2048 3072 0) (f7 0 0 0 840 3072 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 4740 0 0 0) (f7 0 3588 4740 5892 5271 4119 0) (f7 0 4484 5504 2304 6423 5271 0) (f7 (-1282) 5504 6656 0 2304 5914 (-1020)) (f7 0 4352 5504 2304 6035 5139 (-3964)) (f7 0 3200 4352 4996 4883 1273 0) (f7 0 0 0 (-1444) 4996 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 (-3844) 0 0 0) (f7 0 (-4141) (-4883) (-4996) (-4352) (-3200) 0) (f7 0 (-5139) (-6035) (-4883) (-5504) (-4352) 0) (f7 (-4762) (-6223) (-13463) (-17303) (-13463) (-5882) (-4499)) (f7 0 (-5271) (-6423) (-13463) (-5504) (-4484) (-5907)) (f7 0 (-4119) (-5271) (-5892) (-4740) (-3588) 0) (f7 0 0 0 (-4740) (-6863) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 (-738) 0 0 0) (f7 0 (-1408) 0 256 531 (-877) 0) (f7 0 0 (-1668) 399 1807 531 0) (f7 (-1163) 245 399 (-7300) (-4484) 26 (-3712)) (f7 0 (-26) (-1668) (-4484) 1807 399 (-6144)) (f7 0 (-2462) (-26) (-256) 143 (-1009) 0) (f7 0 0 0 (-4136) (-256) 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 1664 0 0 0) (f7 0 1009 (-399) (-2549) (-738) 1434 0) (f7 0 (-1525) (-7545) (-11897) (-7545) 26 0) (f7 1382 (-3121) (-399) 1009 (-11897) (-2780) 1163) (f7 0 (-1657) (-7545) (-11897) (-7545) 0 267) (f7 0 877 (-531) (-256) 0 1408 0) (f7 0 0 0 738 (-690) 0 0)
private def a0 : Fin 7 → ℤ := f7 128 0 (-128) (-1171) (-2707) (-2835) (-2963)
private def a1 : Fin 7 → ℤ := f7 (-5492) (-5620) (-6004) (-5876) (-6004) (-6132) (-13848)
private def a2 : Fin 7 → ℤ := f7 7284 7156 7028 6900 5658 6644 6516
private def a3 : Fin 7 → ℤ := f7 (-2274) (-256) (-384) (-512) (-640) (-768) (-896)
private def a4 : Fin 7 → ℤ := f7 384 256 128 0 (-128) (-256) (-384)
private def b0 : Fin 7 → ℤ := f7 12598 12611 8043 12636 12649 12662 12674
private def b1 : Fin 7 → ℤ := f7 13 26 38 51 51 77 (-7492)
private def b2 : Fin 7 → ℤ := f7 (-51) (-38) (-1280) (-13) (-1267) 13 26
private def b3 : Fin 7 → ℤ := f7 (-89) (-77) (-64) (-51) (-38) (-26) (-13)
private def b4 : Fin 7 → ℤ := f7 (-51) (-38) (-26) (-13) 0 13 0
private def a5 : Fin 7 → ℤ := f7 23 22 19 17 14 13 10
private def a6 : Fin 7 → ℤ := f7 1 0 (-3) (-4) (-355) (-9) (-12)
private def a7 : Fin 7 → ℤ := f7 (-7443) (-9) (-9) (-9) (-9) (-9) (-13)
private def a8 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a9 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 (-27) (-22) (-32) (-26) (-27) (-31) (-25)
private def b6 : Fin 7 → ℤ := f7 3 9 (-1) 4 1 0 5
private def b7 : Fin 7 → ℤ := f7 9 0 9 0 (-4) 0 (-9)
private def b8 : Fin 7 → ℤ := f7 4 (-4) 4 9 0 9 0
private def b9 : Fin 7 → ℤ := f7 17 9 4 9 0 9 0
private def a10 : Fin 7 → ℤ := f7 418 0 418 0 418 0 418
private def a11 : Fin 7 → ℤ := f7 (-384) (-802) (-384) (-802) (-384) (-803) (-384)
private def a12 : Fin 7 → ℤ := f7 0 113 (-271) 113 (-271) 113 (-271)
private def a13 : Fin 7 → ℤ := f7 (-2664) 143 271 143 271 143 15
private def b10 : Fin 7 → ℤ := f7 (-552) (-2445) (-843) 225 111 0 1068
private def b11 : Fin 7 → ℤ := f7 (-743) (-854) (-9363) 34 (-80) (-191) 877
private def b12 : Fin 7 → ℤ := f7 1580 1433 1561 2457 630 2098 1843
private def b13 : Fin 7 → ℤ := f7 (-3046) (-2150) (-1766) (-1146) (-1235) 390 1542
private def a14 : Fin 7 → ℤ := f7 (-2393) 2003 1802 1602 1402 1202 601
private def a15 : Fin 7 → ℤ := f7 601 0 (-4970) (-801) (-1001) (-1202) (-1402)
private def a16 : Fin 7 → ℤ := f7 1001 401 200 0 (-200) (-401) (-1001)
private def b14 : Fin 7 → ℤ := f7 (-21) 0 (-21) (-41) (-21) (-41) (-62)
private def b15 : Fin 7 → ℤ := f7 0 21 0 (-21) 0 (-21) (-41)
private def b16 : Fin 7 → ℤ := f7 21 41 21 0 21 0 (-5248)
private def a17 : Fin 7 → ℤ := f7 0 (-289) 0 0 0 0 0
private def a18 : Fin 7 → ℤ := f7 17559 17559 17559 17559 17559 17559 17559
private def a19 : Fin 7 → ℤ := f7 0 0 0 0 0 0 (-3920)
private def b17 : Fin 7 → ℤ := f7 0 251 501 752 1003 1254 1504
private def b18 : Fin 7 → ℤ := f7 (-1254) (-1003) (-752) (-501) (-251) 0 251
private def b19 : Fin 7 → ℤ := f7 (-1254) (-501) (-251) 0 251 501 752
private def a20 : Fin 7 → ℤ := f7 (-6027) 0 (-200) (-194) (-332) (-388) (-6952)
private def a21 : Fin 7 → ℤ := f7 (-6027) 0 (-200) (-194) (-332) (-388) (-526)
private def a22 : Fin 7 → ℤ := f7 720 (-352) 526 388 332 194 200
private def b20 : Fin 7 → ℤ := f7 273 36 (-200) 0 (-237) (-36) (-1316)
private def b21 : Fin 7 → ℤ := f7 1590 1353 1116 1316 1080 1280 (-5017)
private def b22 : Fin 7 → ℤ := f7 1024 (-256) (-5192) (-1280) (-1080) (-1316) (-1116)
private def a23 : Fin 7 → ℤ := f7 (-6027) 0 (-636) (-546) (-663) (-26) (-6952)
private def a24 : Fin 7 → ℤ := f7 663 546 (-90) 0 (-117) 520 403
private def a25 : Fin 7 → ℤ := f7 143 (-435) (-2530) (-520) (-638) 0 (-117)
private def b23 : Fin 7 → ℤ := f7 170 211 196 237 0 636 (-5745)
private def b24 : Fin 7 → ℤ := f7 (-11237) (-11196) (-11938) (-11170) (-11407) (-10771) (-11008)
private def b25 : Fin 7 → ℤ := f7 10771 10535 10575 10560 9129 10959 11000
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a7 (xIdx s) + b1 (yIdx s) + b7 (yIdx s)
  | 3 => a13 (xIdx s) + b13 (yIdx s)
  | 4 => a20 (xIdx s) + b20 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a8 (xIdx s) + b0 (yIdx s) + b8 (yIdx s)
  | 6 => a14 (xIdx s) + a17 (xIdx s) + b14 (yIdx s) + b17 (yIdx s)
  | 7 => a12 (xIdx s) + b12 (yIdx s)
  | 8 => m1 s + a2 (xIdx s) + a5 (xIdx s) + b2 (yIdx s) + b5 (yIdx s)
  | 10 => m3 s
  | 12 => a23 (xIdx s) + b23 (yIdx s)
  | 15 => m4 s + a10 (xIdx s) + b10 (yIdx s)
  | 16 => m6 s
  | 18 => m8 s
  | 22 => m10 s
  | 24 => a21 (xIdx s) + b21 (yIdx s)
  | 25 => a24 (xIdx s) + b24 (yIdx s)
  | 26 => m2 s + a3 (xIdx s) + a6 (xIdx s) + b3 (yIdx s) + b6 (yIdx s)
  | 31 => m5 s + a11 (xIdx s) + b11 (yIdx s)
  | 33 => m7 s
  | 34 => a15 (xIdx s) + a18 (xIdx s) + a22 (xIdx s) + b15 (yIdx s) + b18 (yIdx s) + b22 (yIdx s)
  | 37 => m9 s
  | 38 => a4 (xIdx s) + a9 (xIdx s) + a25 (xIdx s) + b4 (yIdx s) + b9 (yIdx s) + b25 (yIdx s)
  | 45 => m11 s
  | 48 => a16 (xIdx s) + a19 (xIdx s) + b16 (yIdx s) + b19 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 9 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 32 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 28 && s.val != 35 && s.val != 20 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 4 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 34 && s.val == 40)) && (!(i.val == 34 && s.val == 45))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 16 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 32 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 95 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 551 := by decide +kernel
private lemma b2_11_ok : ∀ s0 : Fin 49, okS s0 = true → m3 s0 - 160 * ((-4 + X s0) ^ 2 + (2 + Y s0) ^ 2) ≤ -1553 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m4 s0 + m5 s1 - 119 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 11877 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m6 s0 + m7 s1 - 256 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m8 s0 + m9 s1 - 288 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m10 s0 + m11 s1 - 352 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-10), fun _ => 0), (8, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (38, a4, 0, fun s => 32 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 0 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a5, (-4), fun _ => 0), (26, a6, 0, fun _ => 0), (2, a7, 0, fun _ => 0), (5, a8, 0, fun _ => 0), (38, a9, 0, fun _ => 0)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 15 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a10, (-6), fun _ => 0), (31, a11, 0, fun s => 8 * s ^ 2), (7, a12, 0, fun s => 64 * s ^ 2), (3, a13, 2, fun s => 32 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 17 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a14, (-8), fun _ => 0), (34, a15, 0, fun _ => 0), (48, a16, 0, fun s => 50 * s ^ 2)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 2 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a17, (-8), fun _ => 0), (34, a18, 0, fun _ => 0), (48, a19, 0, fun _ => 0)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ 17559 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a20, 0, fun _ => 0), (24, a21, 0, fun _ => 0), (34, a22, 0, fun s => 64 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a23, 0, fun _ => 0), (25, a24, 0, fun _ => 0), (38, a25, 0, fun s => 192 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ 0 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun _ => 0), (2, b1, (-2), fun _ => 0), (8, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (38, b4, 0, fun s => 3 * s ^ 2)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 12651 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b5, (-4), fun _ => 0), (26, b6, 0, fun _ => 0), (2, b7, (-2), fun _ => 0), (5, b8, 0, fun _ => 0), (38, b9, 0, fun s => 2 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 10 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b10, (-6), fun _ => 0), (31, b11, 0, fun s => 8 * s ^ 2), (7, b12, 2, fun s => 64 * s ^ 2), (3, b13, 8, fun s => 32 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 9 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b14, 2, fun _ => 0), (34, b15, 0, fun _ => 0), (48, b16, 0, fun s => 5 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 1 := by decide +kernel
private def sy4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b17, 2, fun _ => 0), (34, b18, 0, fun _ => 0), (48, b19, 0, fun s => 62 * s ^ 2)]
private lemma dpY_4_ok : getL (dpList sy4 0 1) 0 ≤ 4 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b20, (-8), fun _ => 0), (24, b21, 0, fun _ => 0), (34, b22, 0, fun s => 64 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -36 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b23, 0, fun _ => 0), (25, b24, 0, fun _ => 0), (38, b25, 0, fun s => 192 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 2637358 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 985907 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 20) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq32 : q 32 = 4) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_34_40 : q 34 ≠ 40) (hne_34_45 : q 34 ≠ 45) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq32.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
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
      exact ⟨fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk32 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 16 * (∑ i : Fin 49, W i * R (q i)) ≤ 3623265 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 16 * W i * R (q i)) = 16 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 0 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 95 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 551 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : m3 (q 10) - 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ -1553 := by
    have hb := b2_11_ok (q 10) (hokS 10 (by decide))
    rw [Sx_11, Sy_11, hq21, hq32, hq43, Xf_14, Xf_4, Xf_41, Yf_14, Yf_4, Yf_41]; linarith
  have h2d_16 : (m4 (q 15) + m5 (q 31)) - 119 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 11877 := by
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
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 38)) - (32 * Sx q 3 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx0 0 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_4, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 5) + a9 (xq 38)) - (0) ≤ 15 := by
    convert chainVal_zero_le_dpList xq sx1 15 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq]; ring
  have hcx_2 : (a10 (xq 15) + a11 (xq 31) + a12 (xq 7) + a13 (xq 3)) - (8 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2) ≤ 17 := by
    convert chainVal_zero_le_dpList xq sx2 17 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a14 (xq 6) + a15 (xq 34) + a16 (xq 48)) - (50 * Sx q 7 ^ 2) ≤ 2 := by
    convert chainVal_zero_le_dpList xq sx3 2 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_20, Xf_5, Xf_2, Xf_42]; ring
  have hcx_4 : (a17 (xq 6) + a18 (xq 34) + a19 (xq 48)) - (0) ≤ 17559 := by
    convert chainVal_zero_le_dpList xq sx4 17559 dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq]; ring
  have hcx_5 : (a20 (xq 4) + a21 (xq 24) + a22 (xq 34)) - (64 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq14, hq19, hq29, hq39, hq44, Xf_28, Xf_44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) - (192 * Sx q 13 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx6 0 dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 38)) - (3 * Sy q 3 ^ 2) ≤ 12651 := by
    convert chainVal_zero_le_dpList yq sy0 12651 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_4, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_1 : (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 5) + b9 (yq 38)) - (2 * Sy q 3 ^ 2) ≤ 10 := by
    convert chainVal_zero_le_dpList yq sy1 10 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_3, hq11, hq14, hq17, hq20, hq23, hq29, hq32, hq35, hq41, hq44, hq47, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_4, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b10 (yq 15) + b11 (yq 31) + b12 (yq 7) + b13 (yq 3)) - (8 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2) ≤ 9 := by
    convert chainVal_zero_le_dpList yq sy2 9 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b14 (yq 6) + b15 (yq 34) + b16 (yq 48)) - (5 * Sy q 7 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy3 1 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_20, Yf_5, Yf_2, Yf_42]; ring
  have hcy_4 : (b17 (yq 6) + b18 (yq 34) + b19 (yq 48)) - (62 * Sy q 7 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy4 4 dpY_4_ok using 1
    simp only [sy4, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_20, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b20 (yq 4) + b21 (yq 24) + b22 (yq 34)) - (64 * Sy q 5 ^ 2) ≤ -36 := by
    convert chainVal_zero_le_dpList yq sy5 (-36) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq14, hq19, hq29, hq39, hq44, Yf_28, Yf_44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) - (192 * Sy q 13 ^ 2) ≤ 1 := by
    convert chainVal_zero_le_dpList yq sy6 1 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 10)) + (m4 (q 15) + m5 (q 31)) + (m6 (q 16) + m7 (q 33)) + (m8 (q 18) + m9 (q 37)) + (m10 (q 22) + m11 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 38)) + (a5 (xq 8) + a6 (xq 26) + a7 (xq 2) + a8 (xq 5) + a9 (xq 38)) + (a10 (xq 15) + a11 (xq 31) + a12 (xq 7) + a13 (xq 3)) + (a14 (xq 6) + a15 (xq 34) + a16 (xq 48)) + (a17 (xq 6) + a18 (xq 34) + a19 (xq 48)) + (a20 (xq 4) + a21 (xq 24) + a22 (xq 34)) + (a23 (xq 12) + a24 (xq 25) + a25 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 38)) + (b5 (yq 8) + b6 (yq 26) + b7 (yq 2) + b8 (yq 5) + b9 (yq 38)) + (b10 (yq 15) + b11 (yq 31) + b12 (yq 7) + b13 (yq 3)) + (b14 (yq 6) + b15 (yq 34) + b16 (yq 48)) + (b17 (yq 6) + b18 (yq 34) + b19 (yq 48)) + (b20 (yq 4) + b21 (yq 24) + b22 (yq 34)) + (b23 (yq 12) + b24 (yq 25) + b25 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a7 (xq 2) + b1 (yq 2) + b7 (yq 2)) + (a13 (xq 3) + b13 (yq 3)) + (a20 (xq 4) + b20 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a8 (xq 5) + b0 (yq 5) + b8 (yq 5)) + (a14 (xq 6) + a17 (xq 6) + b14 (yq 6) + b17 (yq 6)) + (a12 (xq 7) + b12 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a5 (xq 8) + b2 (yq 8) + b5 (yq 8)) + 0 + (m3 (q 10)) + 0 + (a23 (xq 12) + b23 (yq 12)) + 0 + 0 + (m4 (q 15) + a10 (xq 15) + b10 (yq 15)) + (m6 (q 16)) + 0 + (m8 (q 18)) + 0 + 0 + 0 + (m10 (q 22)) + 0 + (a21 (xq 24) + b21 (yq 24)) + (a24 (xq 25) + b24 (yq 25)) + (m2 (q 26) + a3 (xq 26) + a6 (xq 26) + b3 (yq 26) + b6 (yq 26)) + 0 + 0 + 0 + 0 + (m5 (q 31) + a11 (xq 31) + b11 (yq 31)) + 0 + (m7 (q 33)) + (a15 (xq 34) + a18 (xq 34) + a22 (xq 34) + b15 (yq 34) + b18 (yq 34) + b22 (yq 34)) + 0 + 0 + (m9 (q 37)) + (a4 (xq 38) + a9 (xq 38) + a25 (xq 38) + b4 (yq 38) + b9 (yq 38) + b25 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m11 (q 45)) + 0 + 0 + (a16 (xq 48) + a19 (xq 48) + b16 (yq 48) + b19 (yq 48)) = _; abel
  have hbud : (32 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 95 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 160 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 119 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 256 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 288 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 352 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 32 * Sx q 3 ^ 2 + 8 * Sx q 16 ^ 2 + 64 * Sx q 8 ^ 2 + 32 * Sx q 4 ^ 2 + 50 * Sx q 7 ^ 2 + 64 * Sx q 5 ^ 2 + 192 * Sx q 13 ^ 2 + 3 * Sy q 3 ^ 2 + 2 * Sy q 3 ^ 2 + 8 * Sy q 16 ^ 2 + 64 * Sy q 8 ^ 2 + 32 * Sy q 4 ^ 2 + 5 * Sy q 7 ^ 2 + 62 * Sy q 7 ^ 2 + 64 * Sy q 5 ^ 2 + 192 * Sy q 13 ^ 2) + 4096 ≤ 16 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sy q 3), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_4, hcy_5, hcy_6]
end L3

namespace L4
private def U : Fin 49 → ℤ := f49 (f7 (-24245) (-18101) 1 (-9286) (-13679) 0 (-9865)) (f7 14812 1 160000 (-10351) 267904 1 170240) (f7 180480 1 (-15996) 271232 (-15338) 274560 244608) (f7 170240 (-9909) 463104 (-27161) 1959 1 200960) (f7 (-24245) 327808 (-24245) 44920 1 (-3496) 31101) (f7 467712 (-24245) 967 11254 314496 (-24245) 472320) (f7 (-24245) 261248 284544 8337 (-24245) 518400 (-10714))
private def V : Fin 49 → ℤ := f49 (f7 0 0 0 123249 138554 0 0) (f7 0 109493 69429 57199 68591 109376 0) (f7 0 69941 36789 30517 36789 68591 0) (f7 125237 58381 30517 24245 30517 57468 124839) (f7 0 70178 36789 30517 36789 68591 141607) (f7 0 109569 69941 57907 69103 108655 0) (f7 0 0 0 125032 142312 0 0)
private def m0 : Fin 49 → ℤ := f49 (f7 0 0 0 269 67 0 0) (f7 0 1144 673 336 135 67 0) (f7 0 1346 875 538 336 269 0) (f7 2288 1682 1211 875 673 606 673) (f7 0 2153 1682 1346 1144 1077 1144) (f7 0 2759 2288 1951 1750 1682 0) (f7 0 0 0 2692 2490 0 0)
private def m1 : Fin 49 → ℤ := f49 (f7 0 0 0 5234 4580 0 0) (f7 0 4580 2617 1963 2617 1963 0) (f7 0 2617 654 0 654 1308 0) (f7 3925 1963 0 (-25995) (-17974) (-2449) 1305) (f7 0 1308 (-7563) 0 654 1308 651) (f7 0 1963 1308 1960 2614 3268 0) (f7 0 0 0 1305 651 0 0)
private def m2 : Fin 49 → ℤ := f49 (f7 0 0 0 3928 3274 0 0) (f7 0 3274 1312 657 1312 657 0) (f7 0 1312 (-651) (-1305) (-651) 3 0) (f7 3928 657 (-1305) (-27300) (-1305) (-651) 0) (f7 0 1312 (-651) (-18691) (-651) 3 654) (f7 0 657 3 654 1308 1963 0) (f7 0 0 0 0 (-654) 0 0)
private def m3 : Fin 49 → ℤ := f49 (f7 0 0 0 (-5120) (-14282) 0 0) (f7 0 (-3910) (-2118) (-1280) (-1280) (-7889) 0) (f7 0 (-2630) (-3654) 0 0 (-1280) 0) (f7 (-2630) (-1587) (-8774) (-13894) (-8774) 0 (-11959)) (f7 0 (-2867) (-1587) (-8774) (-3654) (-1280) (-17335)) (f7 0 (-1587) (-307) 3533 (-1792) 5120 0) (f7 0 0 0 7373 (-18040) 0 0)
private def m4 : Fin 49 → ℤ := f49 (f7 0 0 0 (-6093) (-4813) 0 0) (f7 0 (-3840) (-2560) (-2253) (-973) 2867 0) (f7 0 0 0 (-26377) 2560 (-2557) 0) (f7 2560 1280 (-26169) (-35524) 0 0 3910) (f7 0 2560 (-16697) 1280 2118 3398 5190) (f7 0 3840 2560 2560 3398 4678 0) (f7 0 0 0 6400 7238 0 0)
private def m5 : Fin 49 → ℤ := f49 (f7 0 0 0 12994 10091 0 0) (f7 0 2929 12578 8156 5254 4286 0) (f7 0 (-12375) 7740 (-49414) 2351 1384 0) (f7 14513 (-20200) 4838 (-62526) 968 416 1384) (f7 0 6773 (-36864) (-51063) 0 968 2351) (f7 0 5805 (-10560) (-18997) 968 3870 0) (f7 0 0 0 2903 3870 0 0)
private def m6 : Fin 49 → ℤ := f49 (f7 0 0 0 4399 8156 0 0) (f7 0 768 1254 (-23402) 3319 2351 0) (f7 0 11059 (-5479) (-36092) 416 (-551) 0) (f7 4122 (-22135) 3319 (-64461) (-52486) (-1519) (-551)) (f7 0 (-16196) (-22385) (-52998) (-1519) (-551) 416) (f7 0 918 968 0 (-551) 2351 0) (f7 0 0 0 968 1935 0 0)
private def m7 : Fin 49 → ℤ := f49 (f7 0 0 0 (-13941) 1293 0 0) (f7 0 (-10553) (-1593) 269 (-755) (-2803) 0) (f7 0 (-2105) (-57) 0 (-57) (-755) 0) (f7 (-2105) (-57) 1991 2048 0 0 0) (f7 0 (-2105) (-57) 1991 781 (-755) (-21931)) (f7 0 (-4153) (-2105) (-439) (-1267) (-2803) 0) (f7 0 0 0 (-15723) (-22635) 0 0)
private def m8 : Fin 49 → ℤ := f49 (f7 0 0 0 2487 (-657) 0 0) (f7 0 2803 1267 57 2105 4153 0) (f7 0 755 (-781) (-1991) 57 2105 0) (f7 0 (-1125) 0 (-20749) (-13581) 57 2105) (f7 0 755 (-6413) 0 (-6413) 2105 4153) (f7 0 2803 755 (-269) 1593 3641 0) (f7 0 0 0 755 3641 0 0)
private def m9 : Fin 49 → ℤ := f49 (f7 0 0 0 430 (-14415) 0 0) (f7 0 (-1994) 310 2614 1147 (-6997) 0) (f7 0 (-202) 2102 310 310 1147 0) (f7 (-11978) 2102 (-202) (-8906) (-4298) 2939 635) (f7 0 (-202) 310 (-1353) 951 1147 (-17468)) (f7 0 (-7190) (-202) 951 635 (-1157) 0) (f7 0 0 0 (-1353) (-18173) 0 0)
private def m10 : Fin 49 → ℤ := f49 (f7 0 0 0 1353 0 0 0) (f7 0 1157 (-635) (-2358) 202 1274 0) (f7 0 (-1147) (-951) 1353 (-310) 202 0) (f7 (-635) (-2939) (-17531) 0 202 (-2626) (-237)) (f7 0 (-1147) (-9851) (-310) (-9851) 202 2506) (f7 0 1157 (-1147) (-3066) (-310) 1994 0) (f7 0 0 0 (-430) 1874 0 0)
private def m11 : Fin 49 → ℤ := f49 (f7 0 0 0 (-2490) (-9605) 0 0) (f7 0 (-4352) 0 326 838 (-1978) 0) (f7 0 (-512) (-3072) (-8704) (-3072) 838 0) (f7 (-1609) (-856) (-8704) (-14336) (-8704) 57 (-7794)) (f7 0 (-54) (-3072) (-8704) (-3072) 838 (-12658)) (f7 0 (-2870) (-54) (-382) 838 (-1978) 0) (f7 0 0 0 (-7987) (-13363) 0 0)
private def m12 : Fin 49 → ℤ := f49 (f7 0 0 0 3198 2870 0 0) (f7 0 1978 (-838) (-5632) (-2048) 2870 0) (f7 0 (-838) (-15174) (-23878) (-15174) (-2048) 0) (f7 2759 (-6814) (-23878) (-32582) (-23878) (-5901) 1609) (f7 0 (-838) (-15174) (-23878) (-15174) 512 (-183)) (f7 0 1978 (-3398) (-326) (-2560) 2816 0) (f7 0 0 0 2490 (-888) 0 0)
private def a0 : Fin 7 → ℤ := f7 163 0 (-5788) (-1481) (-488) (-651) (-814)
private def a1 : Fin 7 → ℤ := f7 651 488 0 163 0 (-163) (-326)
private def a2 : Fin 7 → ℤ := f7 (-2152) 488 (-490) 163 (-531) (-163) (-326)
private def a3 : Fin 7 → ℤ := f7 5226 5389 5226 5063 4369 4738 4575
private def a4 : Fin 7 → ℤ := f7 (-5226) (-4412) (-4575) (-4738) (-4900) (-5063) (-5226)
private def a5 : Fin 7 → ℤ := f7 0 (-163) (-4731) (-488) (-651) (-814) (-977)
private def b0 : Fin 7 → ℤ := f7 20646 18947 17626 16683 16117 15928 16117
private def b1 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b2 : Fin 7 → ℤ := f7 1774 1774 (-198) 1774 1774 1774 1774
private def b3 : Fin 7 → ℤ := f7 (-6663) (-1774) (-3746) (-1774) (-2131) (-1774) (-1774)
private def b4 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b5 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def a6 : Fin 7 → ℤ := f7 (-232) 0 (-207) (-186) (-166) 66 87
private def a7 : Fin 7 → ℤ := f7 (-2524) 186 (-21) 0 21 253 273
private def a8 : Fin 7 → ℤ := f7 (-30645) (-16273) (-16366) (-16273) (-16366) (-16329) (-16423)
private def a9 : Fin 7 → ℤ := f7 93 0 (-93) (-186) (-280) (-243) (-337)
private def a10 : Fin 7 → ℤ := f7 (-9705) 16077 15983 16077 15983 15890 15797
private def a11 : Fin 7 → ℤ := f7 186 93 0 36 (-57) 36 (-57)
private def b6 : Fin 7 → ℤ := f7 540 455 85 0 (-85) 63 (-22)
private def b7 : Fin 7 → ℤ := f7 307 221 (-149) (-234) (-319) (-171) (-256)
private def b8 : Fin 7 → ℤ := f7 313 57 313 57 313 114 (-142)
private def b9 : Fin 7 → ℤ := f7 (-231) (-428) (-10288) (-370) (-114) (-1467) (-569)
private def b10 : Fin 7 → ℤ := f7 256 0 (-199) (-60) (-259) (-3) (-259)
private def b11 : Fin 7 → ℤ := f7 259 3 (-196) 60 (-831) 0 (-256)
private def a12 : Fin 7 → ℤ := f7 (-824) 0 (-824) 0 824 (-2952) 824
private def a13 : Fin 7 → ℤ := f7 (-824) 226 (-16082) 0 824 0 824
private def a14 : Fin 7 → ℤ := f7 (-316) 0 (-768) 0 (-768) 0 316
private def a15 : Fin 7 → ℤ := f7 (-512) (-256) 0 (-256) 0 (-768) (-7475)
private def b12 : Fin 7 → ℤ := f7 35746 36058 36371 38281 38594 38906 40817
private def b13 : Fin 7 → ℤ := f7 (-7239) (-6926) (-23028) (-4703) (-4390) (-4078) (-2167)
private def b14 : Fin 7 → ℤ := f7 (-657) (-401) (-145) 1647 2304 2899 4352
private def b15 : Fin 7 → ℤ := f7 (-879) 1425 2193 3473 3031 7057 8849
private def a16 : Fin 7 → ℤ := f7 (-1153) (-1153) (-1153) (-1153) (-1153) (-1153) (-1153)
private def a17 : Fin 7 → ℤ := f7 1153 0 (-6538) 1153 1153 1153 1153
private def a18 : Fin 7 → ℤ := f7 0 0 0 0 0 0 0
private def b16 : Fin 7 → ℤ := f7 (-1223) (-771) (-386) 0 452 838 1223
private def b17 : Fin 7 → ℤ := f7 (-452) 0 386 771 1223 1609 1994
private def b18 : Fin 7 → ℤ := f7 (-2579) (-1223) (-838) (-452) 0 386 (-66)
private def a19 : Fin 7 → ℤ := f7 1393 411 149 0 (-149) (-297) (-1853)
private def a20 : Fin 7 → ℤ := f7 2489 933 0 (-311) (-460) (-608) (-757)
private def a21 : Fin 7 → ℤ := f7 1493 559 237 149 0 (-149) (-1704)
private def a22 : Fin 7 → ℤ := f7 (-243) 0 (-499) (-256) (-499) (-512) (-755)
private def a23 : Fin 7 → ℤ := f7 256 499 0 243 0 (-13) (-256)
private def a24 : Fin 7 → ℤ := f7 512 13 (-499) 13 0 (-243) 0
private def b19 : Fin 7 → ℤ := f7 1549 13 (-850) 0 (-512) (-13) (-1549)
private def b20 : Fin 7 → ℤ := f7 14532 12996 12133 12983 12471 12971 0
private def b21 : Fin 7 → ℤ := f7 (-9387) (-10923) (-20448) (-12971) (-12471) (-12983) (-12484)
private def a25 : Fin 7 → ℤ := f7 (-14068) (-13679) (-15152) (-14909) (-15152) (-14387) (-13999)
private def a26 : Fin 7 → ℤ := f7 243 0 (-1868) (-1229) (-841) (-76) (-319)
private def a27 : Fin 7 → ℤ := f7 76 (-168) (-1154) (-1397) (-2933) (-243) (-487)
private def b22 : Fin 7 → ℤ := f7 (-515) 47 123 0 123 961 1084
private def b23 : Fin 7 → ℤ := f7 (-398) 164 (-1628) 117 240 1078 0
private def b24 : Fin 7 → ℤ := f7 (-117) 6 (-164) (-41) 521 920 796
private def Mtot (i s : Fin 49) : ℤ := match i.val with
  | 2 => a1 (xIdx s) + a8 (xIdx s) + b1 (yIdx s) + b8 (yIdx s)
  | 3 => a15 (xIdx s) + b15 (yIdx s)
  | 4 => a22 (xIdx s) + b19 (yIdx s)
  | 5 => m0 s + a0 (xIdx s) + a9 (xIdx s) + b0 (yIdx s) + b9 (yIdx s)
  | 6 => a16 (xIdx s) + a19 (xIdx s) + b16 (yIdx s)
  | 7 => a14 (xIdx s) + b14 (yIdx s)
  | 8 => m1 s + a2 (xIdx s) + a6 (xIdx s) + b2 (yIdx s) + b6 (yIdx s)
  | 10 => m3 s
  | 12 => a25 (xIdx s) + b22 (yIdx s)
  | 15 => m5 s + a12 (xIdx s) + b12 (yIdx s)
  | 16 => m7 s
  | 18 => m9 s
  | 22 => m11 s
  | 24 => a23 (xIdx s) + b20 (yIdx s)
  | 25 => a26 (xIdx s) + b23 (yIdx s)
  | 26 => m2 s + a3 (xIdx s) + a7 (xIdx s) + b3 (yIdx s) + b7 (yIdx s)
  | 31 => m6 s + a13 (xIdx s) + b13 (yIdx s)
  | 32 => m4 s + a4 (xIdx s) + a10 (xIdx s) + b4 (yIdx s) + b10 (yIdx s)
  | 33 => m8 s
  | 34 => a17 (xIdx s) + a20 (xIdx s) + a24 (xIdx s) + b17 (yIdx s) + b21 (yIdx s)
  | 37 => m10 s
  | 38 => a5 (xIdx s) + a11 (xIdx s) + a27 (xIdx s) + b5 (yIdx s) + b11 (yIdx s) + b24 (yIdx s)
  | 45 => m12 s
  | 48 => a18 (xIdx s) + a21 (xIdx s) + b18 (yIdx s)
  | _ => 0
private def okI (i : Fin 49) : Bool := i.val != 9 && i.val != 11 && i.val != 13 && i.val != 14 && i.val != 17 && i.val != 19 && i.val != 20 && i.val != 21 && i.val != 23 && i.val != 27 && i.val != 29 && i.val != 35 && i.val != 39 && i.val != 41 && i.val != 43 && i.val != 44 && i.val != 47
private def okS (s : Fin 49) : Bool := s.val != 28 && s.val != 35 && s.val != 20 && s.val != 44 && s.val != 43 && s.val != 47 && s.val != 5 && s.val != 14 && s.val != 48 && s.val != 2 && s.val != 13 && s.val != 6 && s.val != 1 && s.val != 42 && s.val != 41 && s.val != 7 && s.val != 0
private def okP (i s : Fin 49) : Bool := (!(i.val == 32 && s.val == 3)) && (!(i.val == 32 && s.val == 4)) && (!(i.val == 32 && s.val == 8)) && (!(i.val == 34 && s.val == 40)) && (!(i.val == 34 && s.val == 45))
private lemma pair_ok : ∀ i s : Fin 49, okI i = true → okS s = true → okP i s = true → 32 * W i * R s ≤ U i + V s + Mtot i s := by decide +kernel
private lemma b2_6_ok : ∀ s0 : Fin 49, okS s0 = true → m0 s0 - 16 * ((6 + X s0) ^ 2 + (-4 + Y s0) ^ 2) ≤ 135 := by decide +kernel
private lemma b2_9_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m1 s0 + m2 s1 - 163 * ((-4 + X s0 + X s1) ^ 2 + (-4 + Y s0 + Y s1) ^ 2) ≤ 1329 := by decide +kernel
private lemma b2_11_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m3 s0 + m4 s1 - 320 * ((2 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_16_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m5 s0 + m6 s1 - 241 * ((-6 + X s0 + X s1) ^ 2 + (-6 + Y s0 + Y s1) ^ 2) ≤ 2397 := by decide +kernel
private lemma b2_17_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m7 s0 + m8 s1 - 512 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_19_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m9 s0 + m10 s1 - 576 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private lemma b2_23_ok : ∀ s0 s1 : Fin 49, s0 ≠ s1 → okS s0 = true → okS s1 = true → m11 s0 + m12 s1 - 704 * ((0 + X s0 + X s1) ^ 2 + (0 + Y s0 + Y s1) ^ 2) ≤ 0 := by decide +kernel
private def sx0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, a0, 6, fun _ => 0), (2, a1, (-4), fun _ => 0), (8, a2, 0, fun _ => 0), (26, a3, 0, fun _ => 0), (32, a4, 0, fun _ => 0), (38, a5, 0, fun s => 40 * s ^ 2)]
private lemma dpX_0_ok : getL (dpList sx0 0 1) 0 ≤ 4 := by decide +kernel
private def sx1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, a6, (-4), fun _ => 0), (26, a7, 0, fun s => 28 * s ^ 2), (2, a8, 6, fun _ => 0), (5, a9, 0, fun _ => 0), (32, a10, 0, fun _ => 0), (38, a11, 0, fun s => 23 * s ^ 2)]
private lemma dpX_1_ok : getL (dpList sx1 0 1) 0 ≤ 3 := by decide +kernel
private def sx2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, a12, (-6), fun _ => 0), (31, a13, 0, fun s => 14 * s ^ 2), (7, a14, 0, fun s => 128 * s ^ 2), (3, a15, 2, fun s => 64 * s ^ 2)]
private lemma dpX_2_ok : getL (dpList sx2 0 1) 0 ≤ 828 := by decide +kernel
private def sx3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a16, (-8), fun _ => 0), (34, a17, 0, fun _ => 0), (48, a18, 0, fun _ => 0)]
private lemma dpX_3_ok : getL (dpList sx3 0 1) 0 ≤ 0 := by decide +kernel
private def sx4 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, a19, (-8), fun _ => 0), (34, a20, 0, fun _ => 0), (48, a21, 0, fun s => 77 * s ^ 2)]
private lemma dpX_4_ok : getL (dpList sx4 0 1) 0 ≤ -729 := by decide +kernel
private def sx5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, a22, 0, fun _ => 0), (24, a23, 0, fun _ => 0), (34, a24, 0, fun s => 128 * s ^ 2)]
private lemma dpX_5_ok : getL (dpList sx5 0 1) 0 ≤ 0 := by decide +kernel
private def sx6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, a25, 0, fun _ => 0), (25, a26, 0, fun _ => 0), (38, a27, 0, fun s => 384 * s ^ 2)]
private lemma dpX_6_ok : getL (dpList sx6 0 1) 0 ≤ -15151 := by decide +kernel
private def sy0 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(5, b0, (-4), fun s => 47 * s ^ 2), (2, b1, (-4), fun _ => 0), (8, b2, 0, fun _ => 0), (26, b3, 0, fun _ => 0), (32, b4, 0, fun _ => 0), (38, b5, 0, fun _ => 0)]
private lemma dpY_0_ok : getL (dpList sy0 0 1) 0 ≤ 15946 := by decide +kernel
private def sy1 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(8, b6, (-4), fun _ => 0), (26, b7, 0, fun s => 28 * s ^ 2), (2, b8, (-4), fun _ => 0), (5, b9, 0, fun _ => 0), (32, b10, 0, fun _ => 0), (38, b11, 0, fun s => 64 * s ^ 2)]
private lemma dpY_1_ok : getL (dpList sy1 0 1) 0 ≤ 93 := by decide +kernel
private def sy2 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(15, b12, (-6), fun _ => 0), (31, b13, 0, fun s => 14 * s ^ 2), (7, b14, 2, fun s => 128 * s ^ 2), (3, b15, 8, fun s => 64 * s ^ 2)]
private lemma dpY_2_ok : getL (dpList sy2 0 1) 0 ≤ 36375 := by decide +kernel
private def sy3 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(6, b16, 2, fun _ => 0), (34, b17, 0, fun _ => 0), (48, b18, 0, fun s => 112 * s ^ 2)]
private lemma dpY_3_ok : getL (dpList sy3 0 1) 0 ≤ 4 := by decide +kernel
private def sy5 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(4, b19, (-8), fun _ => 0), (24, b20, 0, fun _ => 0), (34, b21, 0, fun s => 128 * s ^ 2)]
private lemma dpY_5_ok : getL (dpList sy5 0 1) 0 ≤ -12 := by decide +kernel
private def sy6 : List (Fin 49 × (Fin 7 → ℤ) × ℤ × (ℤ → ℤ)) := [(12, b22, 0, fun _ => 0), (25, b23, 0, fun _ => 0), (38, b24, 0, fun s => 384 * s ^ 2)]
private lemma dpY_6_ok : getL (dpList sy6 0 1) 0 ≤ 1084 := by decide +kernel
private lemma sum_U : (∑ i : Fin 49, U i) = 4849601 := by decide +kernel
private lemma sum_V : (∑ s : Fin 49, V s) = 2436712 := by decide +kernel
private theorem bound (q : Equiv.Perm (Fin 49)) (hq9 : q 9 = 28) (hq11 : q 11 = 35) (hq13 : q 13 = 20) (hq14 : q 14 = 44) (hq17 : q 17 = 43) (hq19 : q 19 = 47) (hq20 : q 20 = 5) (hq21 : q 21 = 14) (hq23 : q 23 = 48) (hq27 : q 27 = 2) (hq29 : q 29 = 13) (hq35 : q 35 = 6) (hq39 : q 39 = 1) (hq41 : q 41 = 42) (hq43 : q 43 = 41) (hq44 : q 44 = 7) (hq47 : q 47 = 0) (hne_32_3 : q 32 ≠ 3) (hne_32_4 : q 32 ≠ 4) (hne_32_8 : q 32 ≠ 8) (hne_34_40 : q 34 ≠ 40) (hne_34_45 : q 34 ≠ 45) : obj q ≤ 228768 := by
  let xq : Fin 49 → Fin 7 := fun i => xIdx (q i)
  let yq : Fin 49 → Fin 7 := fun i => yIdx (q i)
  have hokS : ∀ i : Fin 49, okI i = true → okS (q i) = true := by
    intro i hi; simp only [okI, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq]
    simp only [and_assoc] at hi ⊢
    exact ⟨(fun h => hi.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq9.symm)))), (fun h => hi.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq11.symm)))), (fun h => hi.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq13.symm)))), (fun h => hi.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq14.symm)))), (fun h => hi.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq17.symm)))), (fun h => hi.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq19.symm)))), (fun h => hi.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq20.symm)))), (fun h => hi.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq21.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq23.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq27.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq29.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq35.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq39.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq41.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq43.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq44.symm)))), (fun h => hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (congrArg Fin.val (q.injective ((Fin.ext h).trans hq47.symm))))⟩
  have hokP : ∀ i : Fin 49, okP i (q i) = true := by
    intro i
    have hc1 : (!(i.val == 32 && (q i).val == 3)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 3) = false := beq_false_of_ne (fun e => hne_32_3 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc2 : (!(i.val == 32 && (q i).val == 4)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 4) = false := beq_false_of_ne (fun e => hne_32_4 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc3 : (!(i.val == 32 && (q i).val == 8)) = true := by
      by_cases hi : i = 32
      · subst hi; have : ((q 32).val == 8) = false := beq_false_of_ne (fun e => hne_32_8 (Fin.ext e)); simp [this]
      · have : (i.val == 32) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc4 : (!(i.val == 34 && (q i).val == 40)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 40) = false := beq_false_of_ne (fun e => hne_34_40 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    have hc5 : (!(i.val == 34 && (q i).val == 45)) = true := by
      by_cases hi : i = 34
      · subst hi; have : ((q 34).val == 45) = false := beq_false_of_ne (fun e => hne_34_45 (Fin.ext e)); simp [this]
      · have : (i.val == 34) = false := beq_false_of_ne (fun e => hi (Fin.ext e)); simp [this]
    unfold okP; simp only [hc1, hc2, hc3, hc4, hc5, Bool.and_true]
  have hlink : ∀ i : Fin 49, 32 * W i * R (q i) ≤ U i + V (q i) + Mtot i (q i) := by
    intro i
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
      exact ⟨fun e => hk9 (Fin.ext e), fun e => hk11 (Fin.ext e), fun e => hk13 (Fin.ext e), fun e => hk14 (Fin.ext e), fun e => hk17 (Fin.ext e), fun e => hk19 (Fin.ext e), fun e => hk20 (Fin.ext e), fun e => hk21 (Fin.ext e), fun e => hk23 (Fin.ext e), fun e => hk27 (Fin.ext e), fun e => hk29 (Fin.ext e), fun e => hk35 (Fin.ext e), fun e => hk39 (Fin.ext e), fun e => hk41 (Fin.ext e), fun e => hk43 (Fin.ext e), fun e => hk44 (Fin.ext e), fun e => hk47 (Fin.ext e)⟩
    exact pair_ok i (q i) hokI (hokS i hokI) (hokP i)
  have hsum_link : 32 * (∑ i : Fin 49, W i * R (q i)) ≤ 7286313 + ∑ i : Fin 49, Mtot i (q i) := by
    have h1 := Finset.sum_le_sum (s := (univ : Finset (Fin 49))) (fun i _ => hlink i)
    have h2 : (∑ i : Fin 49, (U i + V (q i) + Mtot i (q i))) = (∑ i : Fin 49, U i) + (∑ s : Fin 49, V s) + ∑ i : Fin 49, Mtot i (q i) := by
      simp only [Finset.sum_add_distrib, sum_perm_eq q V]
    have h3 : (∑ i : Fin 49, 32 * W i * R (q i)) = 32 * ∑ i : Fin 49, W i * R (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2, h3, sum_U, sum_V]
  have h2d_6 : m0 (q 5) - 16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) ≤ 135 := by
    have hb := b2_6_ok (q 5) (hokS 5 (by decide))
    rw [Sx_6, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Xf_35, Xf_43, Xf_48, Xf_13, Xf_6, Xf_42, Xf_0, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; linarith
  have h2d_9 : (m1 (q 8) + m2 (q 26)) - 163 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) ≤ 1329 := by
    have hne : q 8 ≠ q 26 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_9_ok (q 8) (q 26) hne (hokS 8 (by decide)) (hokS 26 (by decide))
    have heq : (Sx q 9 ^ 2 + Sy q 9 ^ 2) = (-4 + X (q 8) + X (q 26)) ^ 2 + (-4 + Y (q 8) + Y (q 26)) ^ 2 := by
      rw [Sx_9, Sy_9, hq17, hq35, hq44, Xf_43, Xf_6, Xf_7, Yf_43, Yf_6, Yf_7]; try ring
    rw [heq]; linarith
  have h2d_11 : (m3 (q 10) + m4 (q 32)) - 320 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) ≤ 0 := by
    have hne : q 10 ≠ q 32 := fun h => absurd (q.injective h) (by decide)
    have hb := b2_11_ok (q 10) (q 32) hne (hokS 10 (by decide)) (hokS 32 (by decide))
    have heq : (Sx q 11 ^ 2 + Sy q 11 ^ 2) = (2 + X (q 10) + X (q 32)) ^ 2 + (0 + Y (q 10) + Y (q 32)) ^ 2 := by
      rw [Sx_11, Sy_11, hq21, hq43, Xf_14, Xf_41, Yf_14, Yf_41]; try ring
    rw [heq]; linarith
  have h2d_16 : (m5 (q 15) + m6 (q 31)) - 241 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) ≤ 2397 := by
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
  have hcx_0 : (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) - (40 * Sx q 3 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList xq sx0 4 dpX_0_ok using 1
    simp only [sx0, chainVal, stepVal, xq, xIdx_coord, Sx_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_1 : (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) - (28 * Sx q 9 ^ 2 + 23 * Sx q 3 ^ 2) ≤ 3 := by
    convert chainVal_zero_le_dpList xq sx1 3 dpX_1_ok using 1
    simp only [sx1, chainVal, stepVal, xq, xIdx_coord, Sx_9, Sx_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Xf_35, Xf_44, Xf_43, Xf_5, Xf_48, Xf_13, Xf_6, Xf_42, Xf_7, Xf_0]; ring
  have hcx_2 : (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3)) - (14 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2 + 64 * Sx q 4 ^ 2) ≤ 828 := by
    convert chainVal_zero_le_dpList xq sx2 828 dpX_2_ok using 1
    simp only [sx2, chainVal, stepVal, xq, xIdx_coord, Sx_16, Sx_8, Sx_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Xf_35, Xf_47, Xf_48, Xf_2, Xf_6, Xf_1, Xf_41, Xf_0]; ring
  have hcx_3 : (a16 (xq 6) + a17 (xq 34) + a18 (xq 48)) - (0) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx3 0 dpX_3_ok using 1
    simp only [sx3, chainVal, stepVal, xq]; ring
  have hcx_4 : (a19 (xq 6) + a20 (xq 34) + a21 (xq 48)) - (77 * Sx q 7 ^ 2) ≤ -729 := by
    convert chainVal_zero_le_dpList xq sx4 (-729) dpX_4_ok using 1
    simp only [sx4, chainVal, stepVal, xq, xIdx_coord, Sx_7, hq13, hq20, hq27, hq41, Xf_20, Xf_5, Xf_2, Xf_42]; ring
  have hcx_5 : (a22 (xq 4) + a23 (xq 24) + a24 (xq 34)) - (128 * Sx q 5 ^ 2) ≤ 0 := by
    convert chainVal_zero_le_dpList xq sx5 0 dpX_5_ok using 1
    simp only [sx5, chainVal, stepVal, xq, xIdx_coord, Sx_5, hq9, hq14, hq19, hq29, hq39, hq44, Xf_28, Xf_44, Xf_47, Xf_13, Xf_1, Xf_7]; ring
  have hcx_6 : (a25 (xq 12) + a26 (xq 25) + a27 (xq 38)) - (384 * Sx q 13 ^ 2) ≤ -15151 := by
    convert chainVal_zero_le_dpList xq sx6 (-15151) dpX_6_ok using 1
    simp only [sx6, chainVal, stepVal, xq, xIdx_coord, Sx_13]; ring
  have hcy_0 : (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) - (47 * Sy q 6 ^ 2) ≤ 15946 := by
    convert chainVal_zero_le_dpList yq sy0 15946 dpY_0_ok using 1
    simp only [sy0, chainVal, stepVal, yq, yIdx_coord, Sy_6, hq11, hq17, hq23, hq29, hq35, hq41, hq47, Yf_35, Yf_43, Yf_48, Yf_13, Yf_6, Yf_42, Yf_0]; ring
  have hcy_1 : (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) - (28 * Sy q 9 ^ 2 + 64 * Sy q 3 ^ 2) ≤ 93 := by
    convert chainVal_zero_le_dpList yq sy1 93 dpY_1_ok using 1
    simp only [sy1, chainVal, stepVal, yq, yIdx_coord, Sy_9, Sy_3, hq11, hq14, hq17, hq20, hq23, hq29, hq35, hq41, hq44, hq47, Yf_35, Yf_44, Yf_43, Yf_5, Yf_48, Yf_13, Yf_6, Yf_42, Yf_7, Yf_0]; ring
  have hcy_2 : (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3)) - (14 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2 + 64 * Sy q 4 ^ 2) ≤ 36375 := by
    convert chainVal_zero_le_dpList yq sy2 36375 dpY_2_ok using 1
    simp only [sy2, chainVal, stepVal, yq, yIdx_coord, Sy_16, Sy_8, Sy_4, hq11, hq19, hq23, hq27, hq35, hq39, hq43, hq47, Yf_35, Yf_47, Yf_48, Yf_2, Yf_6, Yf_1, Yf_41, Yf_0]; ring
  have hcy_3 : (b16 (yq 6) + b17 (yq 34) + b18 (yq 48)) - (112 * Sy q 7 ^ 2) ≤ 4 := by
    convert chainVal_zero_le_dpList yq sy3 4 dpY_3_ok using 1
    simp only [sy3, chainVal, stepVal, yq, yIdx_coord, Sy_7, hq13, hq20, hq27, hq41, Yf_20, Yf_5, Yf_2, Yf_42]; ring
  have hcy_5 : (b19 (yq 4) + b20 (yq 24) + b21 (yq 34)) - (128 * Sy q 5 ^ 2) ≤ -12 := by
    convert chainVal_zero_le_dpList yq sy5 (-12) dpY_5_ok using 1
    simp only [sy5, chainVal, stepVal, yq, yIdx_coord, Sy_5, hq9, hq14, hq19, hq29, hq39, hq44, Yf_28, Yf_44, Yf_47, Yf_13, Yf_1, Yf_7]; ring
  have hcy_6 : (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) - (384 * Sy q 13 ^ 2) ≤ 1084 := by
    convert chainVal_zero_le_dpList yq sy6 1084 dpY_6_ok using 1
    simp only [sy6, chainVal, stepVal, yq, yIdx_coord, Sy_13]; ring
  have hz_10 : 4 * (Sx q 10 ^ 2 + Sy q 10 ^ 2) = 16 := by
    rw [Sx_10, Sy_10, hq9, hq19, hq29, hq39, Xf_28, Xf_47, Xf_13, Xf_1, Yf_28, Yf_47, Yf_13, Yf_1]; decide +kernel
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
  have hMtot_eq : (∑ i : Fin 49, Mtot i (q i)) = (m0 (q 5)) + (m1 (q 8) + m2 (q 26)) + (m3 (q 10) + m4 (q 32)) + (m5 (q 15) + m6 (q 31)) + (m7 (q 16) + m8 (q 33)) + (m9 (q 18) + m10 (q 37)) + (m11 (q 22) + m12 (q 45)) + (a0 (xq 5) + a1 (xq 2) + a2 (xq 8) + a3 (xq 26) + a4 (xq 32) + a5 (xq 38)) + (a6 (xq 8) + a7 (xq 26) + a8 (xq 2) + a9 (xq 5) + a10 (xq 32) + a11 (xq 38)) + (a12 (xq 15) + a13 (xq 31) + a14 (xq 7) + a15 (xq 3)) + (a16 (xq 6) + a17 (xq 34) + a18 (xq 48)) + (a19 (xq 6) + a20 (xq 34) + a21 (xq 48)) + (a22 (xq 4) + a23 (xq 24) + a24 (xq 34)) + (a25 (xq 12) + a26 (xq 25) + a27 (xq 38)) + (b0 (yq 5) + b1 (yq 2) + b2 (yq 8) + b3 (yq 26) + b4 (yq 32) + b5 (yq 38)) + (b6 (yq 8) + b7 (yq 26) + b8 (yq 2) + b9 (yq 5) + b10 (yq 32) + b11 (yq 38)) + (b12 (yq 15) + b13 (yq 31) + b14 (yq 7) + b15 (yq 3)) + (b16 (yq 6) + b17 (yq 34) + b18 (yq 48)) + (b19 (yq 4) + b20 (yq 24) + b21 (yq 34)) + (b22 (yq 12) + b23 (yq 25) + b24 (yq 38)) := by
    rw [sum_fin49]; change 0 + 0 + (a1 (xq 2) + a8 (xq 2) + b1 (yq 2) + b8 (yq 2)) + (a15 (xq 3) + b15 (yq 3)) + (a22 (xq 4) + b19 (yq 4)) + (m0 (q 5) + a0 (xq 5) + a9 (xq 5) + b0 (yq 5) + b9 (yq 5)) + (a16 (xq 6) + a19 (xq 6) + b16 (yq 6)) + (a14 (xq 7) + b14 (yq 7)) + (m1 (q 8) + a2 (xq 8) + a6 (xq 8) + b2 (yq 8) + b6 (yq 8)) + 0 + (m3 (q 10)) + 0 + (a25 (xq 12) + b22 (yq 12)) + 0 + 0 + (m5 (q 15) + a12 (xq 15) + b12 (yq 15)) + (m7 (q 16)) + 0 + (m9 (q 18)) + 0 + 0 + 0 + (m11 (q 22)) + 0 + (a23 (xq 24) + b20 (yq 24)) + (a26 (xq 25) + b23 (yq 25)) + (m2 (q 26) + a3 (xq 26) + a7 (xq 26) + b3 (yq 26) + b7 (yq 26)) + 0 + 0 + 0 + 0 + (m6 (q 31) + a13 (xq 31) + b13 (yq 31)) + (m4 (q 32) + a4 (xq 32) + a10 (xq 32) + b4 (yq 32) + b10 (yq 32)) + (m8 (q 33)) + (a17 (xq 34) + a20 (xq 34) + a24 (xq 34) + b17 (yq 34) + b21 (yq 34)) + 0 + 0 + (m10 (q 37)) + (a5 (xq 38) + a11 (xq 38) + a27 (xq 38) + b5 (yq 38) + b11 (yq 38) + b24 (yq 38)) + 0 + 0 + 0 + 0 + 0 + 0 + (m12 (q 45)) + 0 + 0 + (a18 (xq 48) + a21 (xq 48) + b18 (yq 48)) = _; abel
  have hbud : (16 * (Sx q 6 ^ 2 + Sy q 6 ^ 2) + 163 * (Sx q 9 ^ 2 + Sy q 9 ^ 2) + 320 * (Sx q 11 ^ 2 + Sy q 11 ^ 2) + 241 * (Sx q 16 ^ 2 + Sy q 16 ^ 2) + 512 * (Sx q 17 ^ 2 + Sy q 17 ^ 2) + 576 * (Sx q 19 ^ 2 + Sy q 19 ^ 2) + 704 * (Sx q 23 ^ 2 + Sy q 23 ^ 2) + 40 * Sx q 3 ^ 2 + 28 * Sx q 9 ^ 2 + 23 * Sx q 3 ^ 2 + 14 * Sx q 16 ^ 2 + 128 * Sx q 8 ^ 2 + 64 * Sx q 4 ^ 2 + 77 * Sx q 7 ^ 2 + 128 * Sx q 5 ^ 2 + 384 * Sx q 13 ^ 2 + 47 * Sy q 6 ^ 2 + 28 * Sy q 9 ^ 2 + 64 * Sy q 3 ^ 2 + 14 * Sy q 16 ^ 2 + 128 * Sy q 8 ^ 2 + 64 * Sy q 4 ^ 2 + 112 * Sy q 7 ^ 2 + 128 * Sy q 5 ^ 2 + 384 * Sy q 13 ^ 2) + 8192 ≤ 32 * ∑ d ∈ Icc 1 24, phiFast d * (Sx q d ^ 2 + Sy q d ^ 2) := by
    rw [sum_Icc24_phi]
    rw [hz_10, hz_12, hz_14, hz_15, hz_18, hz_20, hz_21, hz_22, hz_24]
    linarith only [sq_nonneg (Sx q 1), sq_nonneg (Sy q 1), sq_nonneg (Sx q 2), sq_nonneg (Sy q 2), sq_nonneg (Sx q 3), sq_nonneg (Sx q 6), sq_nonneg (Sy q 6), sq_nonneg (Sx q 7), sq_nonneg (Sy q 7), sq_nonneg (Sx q 9), sq_nonneg (Sy q 9), sq_nonneg (Sx q 16), sq_nonneg (Sy q 16)]
  unfold obj
  linarith only [hsum_link, hMtot_eq, hbud, h2d_6, h2d_9, h2d_11, h2d_16, h2d_17, h2d_19, h2d_23, hcx_0, hcx_1, hcx_2, hcx_3, hcx_4, hcx_5, hcx_6, hcy_0, hcy_1, hcy_2, hcy_3, hcy_5, hcy_6]
end L4


private noncomputable def toPerm (g : Fin 49 → Fin 7 × Fin 7) (hinj : Function.Injective g) : Equiv.Perm (Fin 49) :=
  Equiv.ofBijective (fun i => ⟨7 * (g i).1.val + (g i).2.val, by have := (g i).1.isLt; have := (g i).2.isLt; omega⟩)
    (Finite.injective_iff_bijective.mp fun i j h => hinj (by
      have hv : 7 * (g i).1.val + (g i).2.val = 7 * (g j).1.val + (g j).2.val := congrArg Fin.val h
      have h1 := (g i).2.isLt; have h2 := (g j).2.isLt
      ext <;> omega))

private theorem solve : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro g hinj h47 h23 h35 h41 h11 h17 h44 h19 h29 h39 h20 h27 h43 h21 he_13_20 he_9_28 he_14_44 hn_32_3 hn_13_34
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
  have hq_14_44 : q 14 = 44 := Fin.ext (by simp [hq, he_14_44])
  have hne_32_3 : q 32 ≠ 3 := fun e => hn_32_3 (by
    have hv : 7 * (g 32).1.val + (g 32).2.val = 3 := congrArg Fin.val e
    have hlt := (g 32).2.isLt; ext <;> (try simp) <;> omega)
  have hne_13_34 : q 13 ≠ 34 := fun e => hn_13_34 (by
    have hv : 7 * (g 13).1.val + (g 13).2.val = 34 := congrArg Fin.val e
    have hlt := (g 13).2.isLt; ext <;> (try simp) <;> omega)
  by_cases heq_34_45 : q 34 = 45
  · exact L0.bound q hq_9_28 hq11 hq_13_20 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 heq_34_45 hq35 hq39 hq41 hq43 hq44 hq47 hne_32_3
  ·
    by_cases heq_34_40 : q 34 = 40
    · exact L1.bound q hq_9_28 hq11 hq_13_20 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 heq_34_40 hq35 hq39 hq41 hq43 hq44 hq47 hne_32_3
    · by_cases heq_32_8 : q 32 = 8
      · exact L2.bound q hq_9_28 hq11 hq_13_20 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 heq_32_8 hq35 hq39 hq41 hq43 hq44 hq47 heq_34_40 heq_34_45
      ·
        by_cases heq_32_4 : q 32 = 4
        · exact L3.bound q hq_9_28 hq11 hq_13_20 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 heq_32_4 hq35 hq39 hq41 hq43 hq44 hq47 heq_34_40 heq_34_45
        · exact L4.bound q hq_9_28 hq11 hq_13_20 hq_14_44 hq17 hq19 hq20 hq21 hq23 hq27 hq29 hq35 hq39 hq41 hq43 hq44 hq47 hne_32_3 heq_32_4 heq_32_8 heq_34_40 heq_34_45

end OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := OMA.P_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3.solve
