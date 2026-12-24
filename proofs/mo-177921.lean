import OMAStatements.S_mo_177921
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_177921
open scoped BigOperators

namespace OMA.P_mo_177921

def s (a : ℕ) : ℚ := (-1 : ℚ) ^ a

lemma s_add (a b : ℕ) : s (a + b) = s a * s b := pow_add _ _ _
lemma s_next (a : ℕ) : s (a + 1) = -s a := by simp [s, pow_succ]
lemma s_par (a b : ℕ) (h : a % 2 = b % 2) : s a = s b := by
  unfold s
  rw [neg_one_pow_eq_pow_mod_two (n := a), neg_one_pow_eq_pow_mod_two (n := b), h]

lemma rev_val {n : ℕ} (i : Fin n) : i.rev.val = n - 1 - i.val := by rw [Fin.val_rev]; omega

def G (n x y : ℕ) : ℚ := s (x + y) * ((min x y : ℕ) - (x : ℚ) * y / (n + 1))

lemma matrix_G {n : ℕ} (i j : Fin n) :
    pluckerMatrix n i.rev j = G n (i.val + 1) (j.val + 1) := by
  have hi := i.isLt
  have hj := j.isLt
  have hr := rev_val i
  have hs : s i.rev.val * s j.val * s (n + 1) = s (i.val + 1 + (j.val + 1)) := by
    rw [← s_add, ← s_add]
    apply s_par
    omega
  have hd (a : ℚ) : a / (s (n + 1) * (n + 1 : ℚ)) = a * s (n + 1) / (n + 1) := by
    rcases neg_one_pow_eq_or ℚ (n + 1) with h | h
    · simp [show s (n + 1) = 1 from h]
    · rw [show s (n + 1) = -1 from h, show (-1 : ℚ) * (n + 1) = -(n + 1) by ring,
        div_neg, mul_neg_one, neg_div]
  change cotangentEntry n i.rev j + (s i.rev.val * ((i.rev.val + 1 : ℕ) : ℚ)) *
    (s j.val * ((j.val + 1 : ℕ) : ℚ)) / (s (n + 1) * ((n + 1 : ℕ) : ℚ)) = _
  push_cast
  rw [hd, show s i.rev.val * ((i.rev.val : ℚ) + 1) * (s j.val * ((j.val : ℚ) + 1)) *
    s (n + 1) = s (i.val + 1 + (j.val + 1)) * (((i.rev.val : ℚ) + 1) * ((j.val : ℚ) + 1)) by rw [← hs]; ring]
  have hc : (i.rev.val : ℚ) + 1 = (n : ℚ) - i.val := by
    have hq : (i.rev.val : ℚ) + 1 + i.val = n := by exact_mod_cast (show i.rev.val + 1 + i.val = n by omega)
    linarith
  rw [hc]
  unfold cotangentEntry G
  by_cases h : n ≤ i.rev.val + j.val
  · have he : i.rev.val + j.val - n + 1 + i.val = j.val := by omega
    have he' : ((i.rev.val + j.val - n + 1 : ℕ) : ℚ) = (j.val : ℚ) - i.val := by
      have hq : ((i.rev.val + j.val - n + 1 : ℕ) : ℚ) + i.val = (j.val : ℚ) := by exact_mod_cast he
      linarith
    have hp : s (i.rev.val + j.val - n + 1) = s (i.val + 1 + (j.val + 1)) := by apply s_par; omega
    have hneg : (-1 : ℚ) ^ (i.rev.val + j.val - n) = -s (i.rev.val + j.val - n + 1) := by
      rw [s_next, neg_neg]; rfl
    rw [if_pos h, min_eq_left (by omega), hneg, hp, he']
    push_cast
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    <;> ring
  · rw [if_neg h, min_eq_right (by omega)]
    push_cast
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    <;> ring

lemma G_rev {n : ℕ} (i j : Fin n) :
    G n (i.rev.val + 1) (j.rev.val + 1) = G n (i.val + 1) (j.val + 1) := by
  have hi := rev_val i
  have hj := rev_val j
  have il := i.isLt
  have jl := j.isLt
  have ci : (i.rev.val : ℚ) + 1 + i.val = n := by exact_mod_cast (show i.rev.val + 1 + i.val = n by omega)
  have cj : (j.rev.val : ℚ) + 1 + j.val = n := by exact_mod_cast (show j.rev.val + 1 + j.val = n by omega)
  have hp : s (i.rev.val + 1 + (j.rev.val + 1)) = s (i.val + 1 + (j.val + 1)) := by apply s_par; omega
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  unfold G
  rw [hp]
  by_cases h : i.val ≤ j.val
  · rw [min_eq_right (by omega), min_eq_left (by omega)]
    push_cast
    rw [show (i.rev.val : ℚ) = n - i.val - 1 by linarith, show (j.rev.val : ℚ) = n - j.val - 1 by linarith]
    field_simp
    <;> ring
  · rw [min_eq_left (by omega), min_eq_right (by omega)]
    push_cast
    rw [show (i.rev.val : ℚ) = n - i.val - 1 by linarith, show (j.rev.val : ℚ) = n - j.val - 1 by linarith]
    field_simp
    <;> ring

lemma matrix_rev {n : ℕ} (i j : Fin n) : pluckerMatrix n i.rev j.rev = pluckerMatrix n i j := by
  calc
    pluckerMatrix n i.rev j.rev = G n (i.val + 1) (j.rev.val + 1) := matrix_G i j.rev
    _ = G n (i.rev.val + 1) (j.val + 1) := by simpa only [Fin.rev_rev] using (G_rev i j.rev).symm
    _ = pluckerMatrix n i j := by simpa only [Fin.rev_rev] using (matrix_G i.rev j).symm

lemma G_boundary (n x y : ℕ) (hy : y ≤ n) (hx : x = 0 ∨ x = n + 1) : G n x y = 0 := by
  rcases hx with rfl | rfl
  · simp [G]
  · have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    rw [G, min_eq_right (by omega)]
    push_cast
    field_simp
    <;> ring

lemma G_sum {n : ℕ} (a y : ℕ) (ha : a ≤ n + 1) (hy : y ≤ n) :
    (∑ k : Fin n, if k.val + 1 = a then G n (k.val + 1) y else 0) = G n a y := by
  by_cases h : 1 ≤ a ∧ a ≤ n
  · let k : Fin n := ⟨a - 1, by omega⟩
    have hk : k.val + 1 = a := by dsimp [k]; omega
    have he (l : Fin n) : l.val + 1 = a ↔ l = k := by rw [← hk]; simp [Fin.ext_iff]
    simp [he, hk]
  · rw [G_boundary n a y hy (by omega)]
    apply Finset.sum_eq_zero
    intro k _
    have hk := k.isLt
    rw [if_neg (by omega)]

lemma G_diff (n x y : ℕ) :
    G n x y + 2 * G n (x + 1) y + G n (x + 2) y = if x + 1 = y then 1 else 0 := by
  have h1 : s (x + 1 + y) = -s (x + y) := by rw [show x + 1 + y = x + y + 1 by omega, s_next]
  have h2 : s (x + 2 + y) = s (x + y) := by rw [show x + 2 + y = x + 1 + y + 1 by omega, s_next, h1, neg_neg]
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  unfold G
  rw [h1, h2]
  rcases lt_trichotomy (x + 1) y with h | h | h
  · rw [if_neg (by omega), min_eq_left (by omega), min_eq_left (by omega), min_eq_left (by omega)]
    push_cast
    field_simp
    <;> ring
  · have hp : s (x + y) = -1 := by rw [show (-1 : ℚ) = s 1 by norm_num [s]]; apply s_par; omega
    rw [if_pos h, min_eq_left (by omega), min_eq_left (by omega), min_eq_right (by omega), hp, ← h]
    push_cast
    field_simp
    <;> ring
  · rw [if_neg (by omega), min_eq_right (by omega), min_eq_right (by omega), min_eq_right (by omega)]
    push_cast
    field_simp
    <;> ring

lemma inverse_left (n : ℕ) : pluckerInvMatrix n * pluckerMatrix n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← Equiv.sum_comp (@Fin.revPerm n) (fun k => pluckerInvMatrix n i k * pluckerMatrix n k j)]
  change (∑ k : Fin n, pluckerInvMatrix n i k.rev * pluckerMatrix n k.rev j) = _
  simp_rw [matrix_G]
  have h (k : Fin n) :
      pluckerInvMatrix n i k.rev * G n (k.val + 1) (j.val + 1) =
        (if k.val + 1 = i.val then G n (k.val + 1) (j.val + 1) else 0) +
        2 * (if k.val + 1 = i.val + 1 then G n (k.val + 1) (j.val + 1) else 0) +
        (if k.val + 1 = i.val + 2 then G n (k.val + 1) (j.val + 1) else 0) := by
    have hr := rev_val k
    have hk := k.isLt
    unfold pluckerInvMatrix
    split_ifs <;> first | omega | ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [G_sum _ _ (by omega) (by omega), G_sum _ _ (by omega) (by omega),
    G_sum _ _ (by have := i.isLt; omega) (by omega), G_diff]
  simp [Fin.ext_iff]

lemma eq_pair (n : ℕ) (c d : Fin n → ℚ) :
    pluckerPairing n c d = ∑ i, ∑ j, c i * pluckerMatrix n i j * d j := by
  unfold pluckerPairing cotangentPairing zeroSectionPairing pluckerMatrix
  simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma dual_pair (n : ℕ) (c d : Fin n → ℚ) :
    pluckerPairing n c d = pluckerPairing n (gkzDual n c) (gkzDual n d) := by
  rw [eq_pair, eq_pair, ← Equiv.sum_comp (@Fin.revPerm n) (fun i => ∑ j, c i * pluckerMatrix n i j * d j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (@Fin.revPerm n) (fun j => c (Fin.revPerm i) * pluckerMatrix n (Fin.revPerm i) j * d j)]
  apply Finset.sum_congr rfl
  intro j _
  have hd (v : Fin n → ℚ) (k : Fin n) : gkzDual n v k = v k.rev := by
    unfold gkzDual
    congr 1
    exact Fin.ext (rev_val k).symm
  simp only [Fin.revPerm_apply, matrix_rev, hd]


lemma entry_degree {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    zeroSectionWeight n i + 2 * cotangentEntry n i ⟨n - 1, by omega⟩ +
      cotangentEntry n i ⟨n - 2, by omega⟩ = if i.val = 0 then 1 else 0 := by
  change s i.val * ((i.val + 1 : ℕ) : ℚ) +
    2 * (if n ≤ i.val + (n-1) then s (i.val + (n-1) - n) * ((i.val + (n-1) - n + 1 : ℕ) : ℚ) else 0) +
    (if n ≤ i.val + (n-2) then s (i.val + (n-2) - n) * ((i.val + (n-2) - n + 1 : ℕ) : ℚ) else 0) = _
  by_cases h0 : i.val = 0
  · simp [h0, s, show ¬ n ≤ n - 1 by omega, show ¬ n ≤ n - 2 by omega]
  by_cases h1 : i.val = 1
  · simp [h1, s, show n ≤ 1 + (n-1) by omega, show ¬ n ≤ 1 + (n-2) by omega,
      show 1 + (n-1) - n = 0 by omega]
    <;> norm_num
  have hs : s i.val = -s (i.val + (n-1) - n) := by
    exact (congrArg s (show i.val = (i.val + (n-1) - n) + 1 by omega)).trans (s_next _)
  have hp : s (i.val + (n-2) - n) = -s (i.val + (n-1) - n) := by
    rw [show i.val + (n-1) - n = (i.val + (n-2) - n) + 1 by omega, s_next, neg_neg]
  have hc1 : ((i.val + (n-1) - n + 1 : ℕ) : ℚ) = (i.val : ℚ) := by
    exact_mod_cast (show i.val + (n-1) - n + 1 = i.val by omega)
  have hc2 : ((i.val + (n-2) - n + 1 : ℕ) : ℚ) + 1 = (i.val : ℚ) := by
    exact_mod_cast (show i.val + (n-2) - n + 1 + 1 = i.val by omega)
  rw [if_neg h0, if_pos (by omega), if_pos (by omega), hs, hp, hc1,
    show ((i.val + (n-2) - n + 1 : ℕ) : ℚ) = (i.val : ℚ) - 1 by linarith]
  push_cast
  ring

lemma degree {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℚ) :
    c ⟨0, by omega⟩ =
      zeroSectionPairing n c + 2 * cotangentPairing n c (stdBasis n ⟨n - 1, by omega⟩) +
      cotangentPairing n c (stdBasis n ⟨n - 2, by omega⟩) := by
  unfold zeroSectionPairing cotangentPairing stdBasis
  simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  calc
    _ = ∑ i : Fin n, if i.val = 0 then c i else 0 := by
      simp [show ∀ i : Fin n, i.val = 0 ↔ i = ⟨0, by omega⟩ from fun i => by simp [Fin.ext_iff]]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show _ * c i + 2 * (c i * _) + c i * _ =
        c i * (zeroSectionWeight n i + 2 * cotangentEntry n i ⟨n - 1, by omega⟩ +
          cotangentEntry n i ⟨n - 2, by omega⟩) by ring, entry_degree hn]
      split_ifs <;> simp

lemma nond {n : ℕ} (hn : 2 ≤ n) :
    let e := stdBasis n ⟨n - 1, by omega⟩
    cotangentPairing n e e ≠ cotangentPairing n (gkzDual n e) (gkzDual n e) ∧
    zeroSectionPairing n e ≠ zeroSectionPairing n (gkzDual n e) := by
  have he : gkzDual n (stdBasis n ⟨n - 1, by omega⟩) = stdBasis n ⟨0, by omega⟩ := by
    funext i
    simp only [gkzDual, stdBasis, Fin.ext_iff]
    split_ifs <;> first | rfl | have := i.isLt; omega
  dsimp only
  rw [he]
  unfold cotangentPairing zeroSectionPairing stdBasis
  simp only [mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  constructor
  · have hz : cotangentEntry n ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
      simp [cotangentEntry, show ¬ n ≤ 0 by omega]
    rw [hz]
    change (if n ≤ n - 1 + (n - 1) then
      (-1 : ℚ) ^ (n - 1 + (n - 1) - n) * ((n - 1 + (n - 1) - n + 1 : ℕ) : ℚ)
      else 0) ≠ 0
    rw [if_pos (by omega)]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  · have hz : zeroSectionWeight n ⟨0, by omega⟩ = 1 := by norm_num [zeroSectionWeight]
    rw [hz]
    change s (n - 1) * ((n - 1 + 1 : ℕ) : ℚ) ≠ 1
    rw [show n - 1 + 1 = n by omega]
    have hc : (2 : ℚ) ≤ n := by exact_mod_cast hn
    rcases neg_one_pow_eq_or ℚ (n - 1) with h | h <;> rw [show s (n - 1) = _ from h] <;> intro heq <;> linarith

end OMA.P_mo_177921

open OMA.P_mo_177921

theorem OMA.solution : type_of% @OMA.S_mo_177921.main := by
  refine ⟨fun n hn => nond hn, fun n c d _ => dual_pair n c d, ?_, ⟨fun n hn c => degree hn c, ?_⟩⟩
  · intro n _
    have h := inverse_left n
    refine ⟨h, Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _) |>.mp h⟩
  · intro c d δ κ hd hz
    have h := degree (n := 2) (by omega) c
    have hc : cotangentPairing 2 c (stdBasis 2 ⟨1, by omega⟩) = c ⟨1, by omega⟩ := by
      simp [cotangentPairing, stdBasis, cotangentEntry, Fin.sum_univ_two]
    have h0 : cotangentPairing 2 c (stdBasis 2 ⟨0, by omega⟩) = 0 := by
      simp [cotangentPairing, stdBasis, cotangentEntry, Fin.sum_univ_two]
    change c ⟨0, by omega⟩ = zeroSectionPairing 2 c + 2 * cotangentPairing 2 c (stdBasis 2 ⟨1, by omega⟩) +
      cotangentPairing 2 c (stdBasis 2 ⟨0, by omega⟩) at h
    rw [hc, h0, hd, hz] at h
    rw [h]
    ring
