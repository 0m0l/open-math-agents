import OMAStatements.S_mo_356424

/-!
If a nonidentity column permutation acts on a standard tableau, the
least letter moved is sent to a larger letter, in a strictly lower row.
Thus the matrix on standard tabloid coordinates is unit triangular.
Forward substitution stabilizes at each word after one more step than
the number of its predecessors.
-/

-- Credit: @fallen-blossom

namespace StandardRows

open OMA.S_mo_356424 Equiv

variable {n : ℕ} {S : Finset (Word n)} {r u v : Word n}

private theorem irrefl (r : Word n) : ¬ earlier r r := by
  rintro ⟨i, _, h⟩
  exact lt_irrefl _ h

private theorem trans (a : earlier u v) (b : earlier v r) : earlier u r := by
  obtain ⟨i, ai, bi⟩ := a
  obtain ⟨j, aj, bj⟩ := b
  rcases lt_trichotomy i j with h | h | h
  · exact ⟨i, fun k hk => (ai _ hk).trans (aj _ (hk.trans h)), bi.trans_eq (aj _ h)⟩
  · subst j
    exact ⟨i, fun k hk => (ai _ hk).trans (aj _ hk), bi.trans bj⟩
  · exact ⟨j, fun k hk => (ai _ (hk.trans h)).trans (aj _ hk),
      (ai _ h).trans_lt bj⟩

private theorem small (h : r ∈ S) : (prior S r).card < S.card := by
  apply Finset.card_lt_card
  exact ⟨Finset.filter_subset _ _, fun rev => irrefl r (Finset.mem_filter.mp (rev h)).2⟩

private theorem decrease (h : u ∈ prior S r) :
    (prior S u).card < (prior S r).card := by
  apply Finset.card_lt_card
  constructor
  · intro v hv
    obtain ⟨mem, lt⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨mem, trans lt (Finset.mem_filter.mp h).2⟩
  · exact fun rev => irrefl u (Finset.mem_filter.mp (rev h)).2

private theorem leading (T : Filling n) (hu : u ∈ standards T)
    (p : Perm (Fin n)) (hp : p ≠ 1)
    (he : ∀ i, column u (p i) = column u i ∧ u (p i) = r i) : earlier u r := by
  let moved := Finset.univ.filter fun i => p i ≠ i
  have hm : moved.Nonempty := by
    by_contra empty
    apply hp
    apply Equiv.ext
    intro i
    by_contra h
    exact empty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  let i := moved.min' hm
  have ne : p i ≠ i := (Finset.mem_filter.mp (moved.min'_mem hm)).2
  have fix (j : Fin n) (h : j < i) : p j = j := by
    by_contra bad
    exact (not_le.mpr h) (moved.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bad⟩))
  have hi : i < p i := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact (ne (p.injective (fix (p i) h))).elim
    · exact h
  refine ⟨i, fun j h => ?_, ?_⟩
  · exact (congrArg u (fix j h)).symm.trans (he j).2
  · exact ((Finset.mem_filter.mp hu).2.2 i (p i) hi (he i).1.symm).trans_eq (he i).2

private theorem diag (T : Filling n) (hu : u ∈ standards T) :
    entry (u, column u) u = 1 := by
  unfold entry
  rw [Finset.sum_eq_single (1 : Perm (Fin n))]
  · simp
  · intro p _ hp
    exact if_neg (fun h => irrefl u (leading T hu p hp h))
  · simp

private theorem zero (T : Filling n) (hu : u ∈ standards T) (hne : u ≠ r)
    (h : ¬ earlier u r) : entry (u, column u) r = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  apply if_neg
  intro he
  by_cases hp : p = 1
  · subst p
    exact hne (funext fun i => (he i).2)
  · exact h (leading T hu p hp he)

private theorem split_sum (T : Filling n) (hr : r ∈ standards T) (c : Word n → ℤ) :
    (∑ u ∈ standards T, c u * entry (u, column u) r) =
      c r + ∑ u ∈ prior (standards T) r, c u * entry (u, column u) r := by
  let A := prior (standards T) r
  have out : r ∉ A := fun h => irrefl r (Finset.mem_filter.mp h).2
  have sub : insert r A ⊆ standards T :=
    Finset.insert_subset hr (Finset.filter_subset _ _)
  rw [← Finset.sum_subset sub, Finset.sum_insert out, diag T hr, mul_one]
  intro u hu notin
  rw [zero T hu (fun e => notin (Finset.mem_insert.mpr (Or.inl e)))
    (fun e => notin (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hu, e⟩)))),
    mul_zero]

private theorem stable (b : Word n → ℤ) (k : ℕ) (h : (prior S r).card < k) :
    stage S b k r = stage S b (k+1) r := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    rw [stage, stage]
    congr 1
    apply Finset.sum_congr rfl
    intro u hu
    rw [ih (r := u) (by have := decrease hu; omega)]

private theorem solve (T : Filling n) (b c : Word n → ℤ) :
    (∀ r ∈ standards T, b r = ∑ u ∈ standards T, c u * entry (u, column u) r) ↔
    ∀ r ∈ standards T, c r = stage (standards T) b (standards T).card r := by
  constructor
  · intro h r hr
    suffices ∀ k, (prior (standards T) r).card < k → c r = stage (standards T) b k r from
      this _ (small hr)
    intro k
    induction k generalizing r with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk
      rw [stage]
      apply eq_sub_iff_add_eq.mpr
      rw [h r hr, split_sum T hr]
      congr 1
      apply Finset.sum_congr rfl
      intro u hu
      rw [← ih u (Finset.mem_filter.mp hu).1 (by have := decrease hu; omega)]
  · intro h r hr
    rw [split_sum T hr, h r hr, stable b _ (small hr), stage]
    have eq : (∑ u ∈ prior (standards T) r, c u * entry (u, column u) r) =
        ∑ u ∈ prior (standards T) r,
          stage (standards T) b (standards T).card u * entry (u, column u) r := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [h u (Finset.mem_filter.mp hu).1]
    rw [eq, sub_add_cancel]

end StandardRows

open OMA.S_mo_356424

theorem OMA.solution : type_of% @OMA.S_mo_356424.main := by
  intro n T
  refine ⟨StandardRows.solve T, ?_⟩
  intro c h r hr
  exact ((StandardRows.solve T (entry T) c).mp (fun u _ => h u) r hr).symm
