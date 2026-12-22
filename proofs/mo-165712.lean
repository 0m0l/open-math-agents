import OMAStatements.S_mo_165712

namespace OMA.S_mo_165712_Helper

open OMA.S_mo_165712

private lemma add_zero (R : F2Ring) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private lemma mul_zero (R : F2Ring) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  rw [R.mul_comm, R.zero_mul]

private lemma mul_one (R : F2Ring) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private lemma add_cancel_outer (R : F2Ring) (a b : R.Carrier) :
    R.add (R.add a b) a = b := by
  rw [R.add_assoc, R.add_comm b a, ← R.add_assoc, R.add_self, R.zero_add]

private lemma sumRange_succ (R : F2Ring) (m : Nat) (f : Nat → R.Carrier) :
    sumRange R (m + 1) f = R.add (sumRange R m f) (f m) := rfl

private lemma sumRange_zero_of_all_zero (R : F2Ring) :
    ∀ (m : Nat) (f : Nat → R.Carrier), (∀ i, i < m → f i = R.zero) →
      sumRange R m f = R.zero
  | 0, _, _ => rfl
  | m + 1, f, h => by
    rw [sumRange_succ, sumRange_zero_of_all_zero R m f (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    rw [h m (Nat.lt_succ_self m), R.zero_add]

private lemma sumRange_succ_shift (R : F2Ring) :
    ∀ (m : Nat) (f : Nat → R.Carrier),
      sumRange R (m + 1) f = R.add (f 0) (sumRange R m (fun i => f (i + 1)))
  | 0, f => by
    rw [sumRange_succ]
    change R.add R.zero (f 0) = R.add (f 0) R.zero
    rw [R.zero_add, add_zero]
  | m + 1, f => by
    rw [sumRange_succ, sumRange_succ_shift R m f, R.add_assoc, sumRange_succ]

private lemma sumRange_symm_odd (R : F2Ring) :
    ∀ (r : Nat) (f : Nat → R.Carrier),
      (∀ i, i ≤ 2 * r + 1 → f (2 * r + 1 - i) = f i) →
      sumRange R (2 * r + 2) f = R.zero
  | 0, f, h => by
    change R.add (R.add R.zero (f 0)) (f 1) = R.zero
    rw [R.zero_add]
    have h0 : f 1 = f 0 := h 0 (Nat.zero_le 1)
    rw [h0, R.add_self]
  | r + 1, f, h => by
    have hstep : 2 * (r + 1) + 2 = (2 * r + 2 + 1) + 1 := by omega
    rw [hstep, sumRange_succ, sumRange_succ_shift R (2 * r + 2) f]
    have hih : sumRange R (2 * r + 2) (fun i => f (i + 1)) = R.zero := by
      apply sumRange_symm_odd R r (fun i => f (i + 1))
      intro i hi
      have h1 : 2 * r + 1 - i + 1 = 2 * (r + 1) + 1 - (i + 1) := by omega
      rw [h1]
      exact h (i + 1) (by omega)
    rw [hih, add_zero]
    have h0 : f (2 * r + 2 + 1) = f 0 := by
      have h1 : 2 * r + 2 + 1 = 2 * (r + 1) + 1 - 0 := by omega
      rw [h1]
      exact h 0 (by omega)
    rw [h0, R.add_self]

private lemma sumRange_symm_even (R : F2Ring) :
    ∀ (r : Nat) (f : Nat → R.Carrier),
      (∀ i, i ≤ 2 * r → f (2 * r - i) = f i) →
      sumRange R (2 * r + 1) f = f r
  | 0, f, _ => by
    change R.add R.zero (f 0) = f 0
    exact R.zero_add (f 0)
  | r + 1, f, h => by
    have hstep : 2 * (r + 1) + 1 = (2 * r + 1 + 1) + 1 := by omega
    rw [hstep, sumRange_succ, sumRange_succ_shift R (2 * r + 1) f]
    have hih : sumRange R (2 * r + 1) (fun i => f (i + 1)) = f (r + 1) := by
      apply sumRange_symm_even R r (fun i => f (i + 1))
      intro i hi
      have h1 : 2 * r - i + 1 = 2 * (r + 1) - (i + 1) := by omega
      rw [h1]
      exact h (i + 1) (by omega)
    rw [hih]
    have h0 : f (2 * r + 1 + 1) = f 0 := by
      have h1 : 2 * r + 1 + 1 = 2 * (r + 1) - 0 := by omega
      rw [h1]
      exact h 0 (by omega)
    rw [h0, add_cancel_outer]

private lemma whitneySum_trivialLine (R : F2Ring) (u : Nat → R.Carrier) (k : Nat) :
    whitneySum R u (trivialLineSW R) k = u k := by
  unfold whitneySum
  rw [sumRange_succ]
  have hz : sumRange R k (fun i => R.mul (u i) (trivialLineSW R (k - i))) = R.zero := by
    apply sumRange_zero_of_all_zero
    intro i hi
    have hsub : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
    rcases hsub with ⟨m, hm⟩
    rw [hm]
    exact mul_zero R (u i)
  rw [hz, R.zero_add, Nat.sub_self]
  exact mul_one R (u k)

private lemma whitneySum_self_odd (R : F2Ring) (w : Nat → R.Carrier) (r : Nat) :
    whitneySum R w w (2 * r + 1) = R.zero := by
  unfold whitneySum
  apply sumRange_symm_odd R r (fun i => R.mul (w i) (w (2 * r + 1 - i)))
  intro i hi
  have hsub : 2 * r + 1 - (2 * r + 1 - i) = i := by omega
  rw [hsub, R.mul_comm]

private lemma whitneySum_self_even (R : F2Ring) (w : Nat → R.Carrier) (r : Nat) :
    whitneySum R w w (2 * r) = R.mul (w r) (w r) := by
  unfold whitneySum
  have h := sumRange_symm_even R r (fun i => R.mul (w i) (w (2 * r - i))) (by
    intro i hi
    have hsub : 2 * r - (2 * r - i) = i := by omega
    rw [hsub, R.mul_comm])
  rw [h]
  have hr : 2 * r - r = r := by omega
  rw [hr]

end OMA.S_mo_165712_Helper

theorem OMA.solution : type_of% @OMA.S_mo_165712.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R n M k
    rw [M.bundle_split k]
    exact OMA.S_mo_165712_Helper.whitneySum_trivialLine R M.vert k
  · intro R n M k hk
    rw [M.bundle_split k, OMA.S_mo_165712_Helper.whitneySum_trivialLine R M.vert k]
    exact M.vert_rank k hk
  · intro R w r
    exact ⟨OMA.S_mo_165712_Helper.whitneySum_self_odd R w r,
      OMA.S_mo_165712_Helper.whitneySum_self_even R w r⟩
  · intro R n M k
    have h4 : 4 * k = 2 * (2 * k) := by omega
    have hp : OMA.S_mo_165712.pontryaginMod2 R M.total k =
        R.mul (M.total (2 * k)) (M.total (2 * k)) := by
      unfold OMA.S_mo_165712.pontryaginMod2
      rw [h4]
      exact OMA.S_mo_165712_Helper.whitneySum_self_even R M.total (2 * k)
    refine ⟨hp, ?_⟩
    intro hk
    rw [hp, M.bundle_split (2 * k),
      OMA.S_mo_165712_Helper.whitneySum_trivialLine R M.vert (2 * k),
      M.vert_rank (2 * k) hk, R.zero_mul]
