import OMAStatements.S_mo_207552
import Mathlib

open OMA.S_mo_207552

private lemma multipodal_of_assignment {n k : ℕ} (a : Fin n → ℝ) (p : Fin n → Fin k) :
    Multipodal (fun i => vertex a (Finset.univ.filter fun j => p j = i)) := by
  constructor
  · intro i i' j
    have h (s : Finset (Fin n)) : |vertex a s j| = |a j| := by
      by_cases hj : j ∈ s <;> simp [vertex, hj]
    rw [h, h]
  · intro j hj
    obtain ⟨i, hi⟩ := hj
    have h : 0 < |a j| := abs_pos.mpr (fun hz => hi (by simp [vertex, hz]))
    have hpos (r : Fin k) :
        0 < vertex a (Finset.univ.filter fun l => p l = r) j ↔ p j = r := by
      by_cases he : p j = r <;> simp [vertex, he, h, h.not_gt]
    exact ⟨p j, (hpos _).2 rfl, fun r hr => ((hpos r).1 hr).symm⟩

private lemma three_parts_sum {n m : ℕ} (a : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
    (h : ∀ x : Fin (m + 3) → Fin n → ℝ, Multipodal x → ∑ i, f (x i) = 0)
    (s t : Finset (Fin n)) (hd : Disjoint s t) :
    f (vertex a s) + f (vertex a t) + f (vertex a (s ∪ t)ᶜ) +
      (m : ℝ) * f (vertex a ∅) = 0 := by
  let p (j : Fin n) : Fin (m + 3) :=
    if j ∈ s then ⟨0, by omega⟩ else if j ∈ t then ⟨1, by omega⟩ else ⟨2, by omega⟩
  let fibers (i : Fin (m + 3)) := Finset.univ.filter (fun j => p j = i)
  have hval (j : Fin n) :
      (p j).val = if j ∈ s then 0 else if j ∈ t then 1 else 2 := by
    by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [p, hs, ht]
  have hmem (i : Fin (m + 3)) (j : Fin n) :
      j ∈ fibers i ↔ (if j ∈ s then 0 else if j ∈ t then 1 else 2 : ℕ) = i.val := by
    simp only [fibers, Finset.mem_filter, Finset.mem_univ, true_and, ← Fin.val_inj, hval]
  have h0 : fibers 0 = s := by
    ext j
    by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [hmem, hs, ht]
  have h1 : fibers (0 : Fin (m + 2)).succ = t := by
    ext j
    by_cases hs : j ∈ s
    · have ht := Finset.disjoint_left.mp hd hs
      simp [hmem, hs, ht]
    · by_cases ht : j ∈ t <;> simp [hmem, hs, ht]
  have h2 : fibers (0 : Fin (m + 1)).succ.succ = (s ∪ t)ᶜ := by
    ext j
    simp only [hmem, Fin.val_succ, Fin.val_zero, Finset.mem_compl, Finset.mem_union]
    by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [hs, ht]
  have hrest (i : Fin m) : fibers i.succ.succ.succ = ∅ := by
    ext j
    by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [hmem, hs, ht]
  have hsum : ∑ i, f (vertex a (fibers i)) = 0 := h _ (multipodal_of_assignment a p)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, h0, h1, h2] at hsum
  simp_rw [hrest] at hsum
  simpa [nsmul_eq_mul, add_assoc] using hsum

theorem OMA.solution : type_of% @OMA.S_mo_207552.main := by
  classical
  intro n k hk f
  constructor
  · intro h a
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    -- Compare the partition with separate parts to the one with their union.
    have hadd (s t : Finset (Fin n)) (hd : Disjoint s t) :
        f (vertex a (s ∪ t)) = f (vertex a s) + f (vertex a t) - f (vertex a ∅) := by
      have hsplit := three_parts_sum a f h s t hd
      have hmerged := three_parts_sum a f h (s ∪ t) ∅ (by simp)
      simp only [Finset.union_empty] at hmerged
      linarith
    have hrepr (s : Finset (Fin n)) :
        f (vertex a s) =
          f (vertex a ∅) + ∑ j ∈ s, (f (vertex a {j}) - f (vertex a ∅)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        have hd : Disjoint {j} s := Finset.disjoint_singleton_left.mpr hj
        calc
          f (vertex a (insert j s)) =
              f (vertex a {j}) + f (vertex a s) - f (vertex a ∅) := by
            rw [← Finset.singleton_union, hadd _ _ hd]
          _ = _ := by rw [Finset.sum_insert hj, ih]; ring
    refine ⟨hrepr, ?_⟩
    have hall := three_parts_sum a f h Finset.univ ∅ (by simp)
    simp only [Finset.union_empty, Finset.compl_univ] at hall
    rw [hrepr Finset.univ] at hall
    rw [Nat.cast_add, Nat.cast_ofNat, add_mul]
    linarith
  · intro h x hx
    let first : Fin k := ⟨0, by omega⟩
    let a := x first
    -- A zero coordinate can be assigned to any index because its two signs give the same value.
    let p (j : Fin n) : Fin k :=
      if hj : ∃ i, x i j ≠ 0 then (hx.2 j hj).choose else first
    have hv (i : Fin k) : x i = vertex a (Finset.univ.filter fun j => p j = i) := by
      funext j
      have habs : |x i j| = |a j| := hx.1 i first j
      by_cases hj : ∃ r, x r j ≠ 0
      · have hp : 0 < x i j ↔ p j = i := by
          have hpos : 0 < x (p j) j := by
            simpa only [p, dif_pos hj] using (hx.2 j hj).choose_spec.1
          exact ⟨fun hi => (hx.2 j hj).unique hpos hi, fun he => he ▸ hpos⟩
        by_cases hi : 0 < x i j
        · simp [vertex, hp.1 hi, ← habs, abs_of_pos hi]
        · have hne : p j ≠ i := fun he => hi (hp.2 he)
          simp [vertex, hne, ← habs, abs_of_nonpos (le_of_not_gt hi)]
      · have hzero (r : Fin k) : x r j = 0 := by
          by_contra hn
          exact hj ⟨r, hn⟩
        simp [vertex, a, hzero]
    obtain ⟨ha, ha0⟩ := h a
    let d (j : Fin n) := f (vertex a {j}) - f (vertex a ∅)
    calc
      ∑ i, f (x i) =
          ∑ i : Fin k, (f (vertex a ∅) + ∑ j ∈ Finset.univ.filter (fun j => p j = i), d j) :=
        Finset.sum_congr rfl fun i _ => (congrArg f (hv i)).trans (ha _)
      _ = (k : ℝ) * f (vertex a ∅) + ∑ j, d j := by
        rw [Finset.sum_add_distrib, Finset.sum_fiberwise]
        simp [nsmul_eq_mul]
      _ = 0 := ha0
