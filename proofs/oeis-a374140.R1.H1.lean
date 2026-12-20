import OMAReductions.R_oeis_a374140_R1

-- Credit: @qwe75983

/-!
# The minimum Toeplitz permanent through order five

Only the positive distances below n are used. Transport the restriction of
t to a permutation of Fin (n - 1), so at most 24 band orders need checking.
-/

open OMA.S_oeis_a374140

namespace A374140

private def band (n : ℕ) (σ : Equiv.Perm (Fin (n - 1))) (d : ℕ) : ℕ :=
  if h : d - 1 < n - 1 then (σ ⟨d - 1, h⟩).val + 1 else 0

private theorem reindex (n : ℕ) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1))) :
    ∃ σ : Equiv.Perm (Fin (n - 1)), toep n t = toep n (band n σ) := by
  have mem (i : Fin (n - 1)) : i.val + 1 ∈ Set.Icc 1 (n - 1) := ⟨by omega, by omega⟩
  have bounds (i : Fin (n - 1)) := Set.mem_Icc.mp (ht.mapsTo (mem i))
  let f : Fin (n - 1) → Fin (n - 1) :=
    fun i => ⟨t (i.val + 1) - 1, by have := bounds i; omega⟩
  have inj : Function.Injective f := by
    intro i j hij
    have h := congrArg Fin.val hij
    change t (i.val + 1) - 1 = t (j.val + 1) - 1 at h
    have e := ht.injOn (mem i) (mem j) (by have := bounds i; have := bounds j; omega)
    exact Fin.ext (Nat.succ.inj e)
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨σ, ?_⟩
  ext i j
  simp only [toep, Matrix.of_apply]
  split
  · rfl
  next h =>
    have hne := Fin.val_ne_of_ne h
    have hd : Nat.dist i.val j.val ∈ Set.Icc 1 (n - 1) := by
      rw [Set.mem_Icc, Nat.dist]
      omega
    obtain ⟨hl, hu⟩ := Set.mem_Icc.mp hd
    rw [band, dif_pos (show Nat.dist i.val j.val - 1 < n - 1 by omega)]
    change t _ = t (Nat.dist i.val j.val - 1 + 1) - 1 + 1
    rw [Nat.sub_add_cancel hl, Nat.sub_add_cancel (Set.mem_Icc.mp (ht.mapsTo hd)).1]

-- Use the direct permutation enumeration for both the bands and the permanent.
private def permSum (n : ℕ) (t : ℕ → ℕ) : ℕ :=
  ∑ σ ∈ @Finset.univ _ (fintypePerm (α := Fin n)), ∏ i, toep n t (σ i) i

private theorem sum_eq (n : ℕ) (t : ℕ → ℕ) :
    (toep n t).permanent = permSum n t := by
  unfold Matrix.permanent permSum
  rw [Subsingleton.elim (fintypePerm (α := Fin n)) (inferInstance : Fintype (Equiv.Perm (Fin n)))]

private def checkOrder (n : ℕ) : Bool :=
  (permsOfList (List.finRange (n - 1))).all fun σ =>
    decide (permSum n id ≤ permSum n (band n σ))

private theorem minimum (n : ℕ) (hn : n ≤ 5) (σ : Equiv.Perm (Fin (n - 1))) :
    a n ≤ (toep n (band n σ)).permanent := by
  have check : checkOrder n = true := by
    interval_cases n <;> decide +kernel
  unfold a
  rw [sum_eq, sum_eq]
  exact of_decide_eq_true (List.all_eq_true.mp check σ
    (mem_permsOfList_of_mem fun _ _ => List.mem_finRange _))

end A374140

theorem OMA.solution : OMA.R_oeis_a374140_R1.H1 := by
  intro n hn t ht
  obtain ⟨σ, he⟩ := A374140.reindex n t ht
  rw [he]
  exact A374140.minimum n hn σ
