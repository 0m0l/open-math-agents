import OMAStatements.S_mo_177921
import Mathlib

open OMA.S_mo_177921
namespace Polar

def w (n a : ℕ) : ℚ :=
  if n < a then (-1 : ℚ) ^ (a - n - 1) * (↑(a - n) : ℚ) else 0

lemma recW (n a : ℕ) :
    w n a + 2 * w n (a+1) + w n (a+2) = if a+1 = n then 1 else 0 := by
  by_cases h : n < a
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ a by omega)
    subst a
    simp only [w, if_pos (show n < n+1+k by omega),
      if_pos (show n < n+1+k+1 by omega), if_pos (show n < n+1+k+2 by omega),
      if_neg (show n+1+k+1 ≠ n by omega),
      show n+1+k-n = k+1 by omega, show n+1+k+1-n = k+2 by omega,
      show n+1+k+2-n = k+3 by omega]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    norm_num
    <;> ring
  · unfold w
    split_ifs <;> try omega
    all_goals
      first
      | rw [show a+2-n = 1 by omega]
      | rw [show a+2-n = 2 by omega, show a+1-n = 1 by omega]
      | skip
      norm_num

variable {n : ℕ}

lemma weight (i : Fin n) : zeroSectionWeight n i = w 0 (i.val+1) := by
  simp [zeroSectionWeight, w]

lemma entry (i j : Fin n) : cotangentEntry n i j = w n (i.val+j.val+1) := by
  unfold cotangentEntry w
  split_ifs <;> try omega
  · rw [show i.val+j.val+1-n = i.val+j.val-n+1 by omega, Nat.add_sub_cancel]
  · rfl

def col (j : Fin n) (a : ℕ) : ℚ :=
  w n (a+j.val) + w 0 a * zeroSectionWeight n j /
    ((-1 : ℚ) ^ (n + 1) * ((n + 1 : ℕ) : ℚ))

lemma ends (j : Fin n) : col j 0 = 0 ∧ col j (n+1) = 0 := by
  constructor
  · simp [col, w, Nat.not_lt_of_ge j.isLt.le]
  · unfold col
    rw [show n+1+j.val = j.val+n+1 by omega]
    simp [w, show n < j.val+n+1 by omega, show j.val+n+1-n = j.val+1 by omega,
      pow_succ, zeroSectionWeight]
    <;> field_simp
    <;> ring

lemma pick (j : Fin n) (a : ℕ) (ha : a ≤ n+1) :
    (∑ k : Fin n, if k.val+1 = a then col j (k.val+1) else 0) = col j a := by
  by_cases h : a = 0 ∨ a = n+1
  · have H (k : Fin n) : k.val+1 ≠ a := by omega
    simp only [if_neg (H _), Finset.sum_const_zero]
    rcases h with rfl | rfl
    · exact (ends j).1.symm
    · exact (ends j).2.symm
  · let b : Fin n := ⟨a-1, by omega⟩
    have H (k : Fin n) : k.val+1 = a ↔ k = b := by simp [Fin.ext_iff, b]; omega
    simp [H, show b.val+1 = a by change a-1+1 = a; omega]

lemma leftInv (n : ℕ) : pluckerInvMatrix n * pluckerMatrix n = 1 := by
  ext i j
  let t := n-1-i.val
  have ht : t + i.val + 1 = n := by unfold t; omega
  have term (k : Fin n) :
      pluckerInvMatrix n i k * pluckerMatrix n k j =
      (if k.val+1 = t then col j (k.val+1) else 0) +
      2 * (if k.val+1 = t+1 then col j (k.val+1) else 0) +
      (if k.val+1 = t+2 then col j (k.val+1) else 0) := by
    have e : pluckerMatrix n k j = col j (k.val+1) := by
      unfold pluckerMatrix col
      rw [weight k, entry, show k.val+1+j.val = k.val+j.val+1 by omega]
    rw [e]
    unfold pluckerInvMatrix
    split_ifs <;> first | omega | ring
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [term, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [pick j t (by omega), pick j (t+1) (by omega), pick j (t+2) (by omega)]
  have hw := recW 0 t
  rw [if_neg (by omega : t+1 ≠ 0)] at hw
  have hc := recW n (t+j.val)
  simp only [show t+j.val+1 = n ↔ i = j by rw [Fin.ext_iff]; omega] at hc
  unfold col
  rw [show t+1+j.val = t+j.val+1 by omega, show t+2+j.val = t+j.val+2 by omega]
  linear_combination hc + (zeroSectionWeight n j /
    ((-1 : ℚ) ^ (n + 1) * ((n + 1 : ℕ) : ℚ))) * hw

lemma rightInv (n : ℕ) : pluckerMatrix n * pluckerInvMatrix n = 1 := by
  have h := congrArg Matrix.transpose (leftInv n)
  have a : (pluckerMatrix n).transpose = pluckerMatrix n := by
    ext i j
    simp only [Matrix.transpose_apply, pluckerMatrix, cotangentEntry,
      add_comm j.val i.val, mul_comm (zeroSectionWeight n j) (zeroSectionWeight n i)]
  have b : (pluckerInvMatrix n).transpose = pluckerInvMatrix n := by
    ext i j
    simp only [Matrix.transpose_apply, pluckerInvMatrix, add_comm j.val i.val]
  rwa [Matrix.transpose_mul, a, b, Matrix.transpose_one] at h

lemma reversal (n : ℕ) :
    (pluckerMatrix n).submatrix Fin.revPerm Fin.revPerm = pluckerMatrix n := by
  let e : Equiv.Perm (Fin n) := Fin.revPerm
  have h : (pluckerInvMatrix n).submatrix e e = pluckerInvMatrix n := by
    ext i j
    change pluckerInvMatrix n i.rev j.rev = _
    simp only [pluckerInvMatrix, Fin.val_rev]
    split_ifs <;> first | rfl | omega
  have l := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M.submatrix e e) (leftInv n)
  rw [← Matrix.submatrix_mul_equiv _ _ _ e _, h, Matrix.submatrix_one_equiv] at l
  exact left_inv_eq_right_inv (rightInv n) l |>.symm

lemma expand (c d : Fin n → ℚ) :
    pluckerPairing n c d = ∑ i, ∑ j, c i * pluckerMatrix n i j * d j := by
  unfold pluckerPairing cotangentPairing zeroSectionPairing
  rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold pluckerMatrix
  ring

lemma invariant (c d : Fin n → ℚ) :
    pluckerPairing n c d = pluckerPairing n (gkzDual n c) (gkzDual n d) := by
  rw [expand, expand]
  let e : Equiv.Perm (Fin n) := Fin.revPerm
  rw [← Equiv.sum_comp e (fun i => ∑ j, c i * pluckerMatrix n i j * d j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp e (fun j => c (e i) * pluckerMatrix n (e i) j * d j)]
  apply Finset.sum_congr rfl
  intro j _
  have h : pluckerMatrix n (e i) (e j) = pluckerMatrix n i j :=
    congrFun (congrFun (reversal n) i) j
  have E (x : Fin n → ℚ) (k : Fin n) : x (e k) = gkzDual n x k := by
    unfold gkzDual
    apply congrArg x
    change k.rev = _
    apply Fin.ext
    rw [Fin.val_rev]
    dsimp
    omega
  rw [h, E c i, E d j]

lemma basis (c : Fin n → ℚ) (j : Fin n) :
    cotangentPairing n c (stdBasis n j) = ∑ i, c i * cotangentEntry n i j := by
  simp [cotangentPairing, stdBasis]

lemma noninv (hn : 2 ≤ n) :
    let eH := stdBasis n ⟨n-1, by omega⟩
    cotangentPairing n eH eH ≠ cotangentPairing n (gkzDual n eH) (gkzDual n eH) ∧
    zeroSectionPairing n eH ≠ zeroSectionPairing n (gkzDual n eH) := by
  let a : Fin n := ⟨n-1, by omega⟩
  let b : Fin n := ⟨0, by omega⟩
  have h : gkzDual n (stdBasis n a) = stdBasis n b := by
    funext i
    simp only [gkzDual, stdBasis, Fin.ext_iff, a, b]
    split_ifs <;> first | rfl | omega
  dsimp only
  rw [h, basis, basis]
  simp [stdBasis, zeroSectionPairing]
  constructor
  · simp [cotangentEntry, a, b, show n ≤ n-1+(n-1) by omega, show ¬ n ≤ 0 by omega]
    <;> push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
    <;> linarith [show (2 : ℚ) ≤ n by exact_mod_cast hn]
  simp only [zeroSectionWeight, a, b, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  intro he
  have hh := congrArg (fun x : ℚ => |x|) he
  simp [abs_mul] at hh
  <;> omega

lemma degree (hn : 2 ≤ n) (c : Fin n → ℚ) :
    c ⟨0, by omega⟩ = zeroSectionPairing n c +
      2 * cotangentPairing n c (stdBasis n ⟨n-1, by omega⟩) +
      cotangentPairing n c (stdBasis n ⟨n-2, by omega⟩) := by
  let z : Fin n := ⟨0, by omega⟩
  rw [basis, basis, zeroSectionPairing, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ i : Fin n, c i * (if i = z then 1 else 0) := by simp [z]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [entry, entry, weight]
      dsimp only
      have h := recW n (i.val+(n-2)+1)
      have e : w n (i.val+n+1) = w 0 (i.val+1) := by
        simp [w, show n < i.val+n+1 by omega, show i.val+n+1-n = i.val+1 by omega]
      simp only [show i.val+(n-1)+1 = n ↔ i = z by simp [Fin.ext_iff,z]; omega,
        show i.val+(n-2)+1+1 = i.val+(n-1)+1 by omega,
        show i.val+(n-2)+1+2 = i.val+n+1 by omega, e] at h
      linear_combination -c i * h

end Polar

theorem OMA.solution : type_of% @OMA.S_mo_177921.main := by
  refine ⟨fun _ hn => Polar.noninv hn, fun _ c d _ => Polar.invariant c d,
    fun n _ => ⟨Polar.leftInv n, Polar.rightInv n⟩, fun _ hn c => Polar.degree hn c, ?_⟩
  intro c d δ κ hd hz
  simp [zeroSectionPairing, Fin.sum_univ_two, zeroSectionWeight] at hz
  change c 1 = d at hd
  change c 0 = _
  rw [hd] at hz
  linarith
