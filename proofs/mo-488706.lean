import OMAStatements.S_mo_488706

namespace DominoDerangements488706

open OMA.S_mo_488706

private def Fits {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Finset (Cell n)) : Prop :=
  ∀ p ∈ s, π p.1 = p.2

open Classical in
private noncomputable def extensions {n : ℕ} (s : Finset (Cell n)) :
    Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun π => Fits π s)

private theorem mem_extensions {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Finset (Cell n)} :
    π ∈ extensions s ↔ Fits π s := by classical simp [extensions]

private theorem fits_compatible {n : ℕ} {s : Finset (Cell n)} {π : Equiv.Perm (Fin n)}
    (h : Fits π s) : Compatible s := by
  constructor
  · intro p q hp
    exact Subtype.ext (Prod.ext hp ((h p p.2).symm.trans ((congrArg π hp).trans (h q q.2))))
  · intro p q hp
    exact Subtype.ext (Prod.ext (π.injective ((h p p.2).trans (hp.trans (h q q.2).symm))) hp)

/-- A compatible board prescribes an equivalence between its used rows and columns.
Its extensions are precisely the bijections between the two unused complements. -/
private theorem extensions_count {n : ℕ} (s : Finset (Cell n)) :
    ((extensions s).card : ℤ) = weight s := by
  classical
  by_cases hs : Compatible s
  · let f : s → Fin n := fun p => p.val.1
    let g : s → Fin n := fun p => p.val.2
    let rows : s ≃ Set.range f := Equiv.ofInjective f hs.1
    let cols : s ≃ Set.range g := Equiv.ofInjective g hs.2
    let e : Set.range f ≃ Set.range g := rows.symm.trans cols
    have prescribed (p : s) : e (rows p) = cols p := by simp [e]
    have agrees (π : Equiv.Perm (Fin n)) : π ∈ extensions s ↔
        ∀ x : Set.range f, π x = e x := by
      simp only [extensions, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h x
        obtain ⟨p, rfl⟩ := rows.surjective x
        rw [prescribed]
        exact h p p.2
      · intro h p hp
        have hx := h (rows ⟨p, hp⟩)
        rw [prescribed] at hx
        exact hx
    let restrict : ↥(extensions s) ≃ {π : Equiv.Perm (Fin n) //
        ∀ x : Set.range f, π x = e x} := Equiv.subtypeEquiv (Equiv.refl _) agrees
    have hrows : Fintype.card (Set.range f) = s.card :=
      (Fintype.card_congr rows).symm.trans (Fintype.card_coe s)
    have hcard : (extensions s).card = (n - s.card).factorial := by
      calc
        (extensions s).card = Fintype.card ↥(extensions s) := (Fintype.card_coe _).symm
        _ = Fintype.card (↥(Set.range f)ᶜ ≃ ↥(Set.range g)ᶜ) :=
          Fintype.card_congr (restrict.trans (Equiv.Set.compl e))
        _ = (Fintype.card ↥(Set.range f)ᶜ).factorial := Fintype.card_equiv e.toCompl
        _ = (n - s.card).factorial := by rw [Fintype.card_compl_set, Fintype.card_fin, hrows]
    simp [weight, hs, hcard]
  · have he : extensions s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro π hπ
      exact hs (fits_compatible (Finset.mem_filter.mp hπ).2)
    simp [weight, hs, he]

private theorem fits_union {n : ℕ} (t : Finset (Finset (Cell n))) :
    t.inf extensions = extensions (t.biUnion id) := by
  classical
  ext π
  simp only [Finset.mem_inf, mem_extensions, Fits]
  constructor
  · intro h p hp
    obtain ⟨d, hd, hp⟩ := Finset.mem_biUnion.mp hp
    exact h d hd p hp
  · intro h d hd p hp
    exact h p (Finset.mem_biUnion.mpr ⟨d, hd, hp⟩)

/-- The two kinds of forbidden patterns detect exactly the violations in the
original permutation problem. -/
private theorem avoids {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Admissible π ↔ ∀ d ∈ patterns n, ¬ Fits π d := by
  classical
  constructor
  · rintro ⟨hfix, hstep⟩ d hd hfit
    have hf : Forbidden d := (Finset.mem_filter.mp hd).2
    rcases hf with ⟨i, rfl⟩ | ⟨i, j, u, v, hij, huv, rfl⟩
    · exact hfix i (hfit (i, i) (by simp))
    · have hi : π i = u := hfit (i, u) (by simp)
      have hj : π j = v := hfit (j, v) (by simp)
      have ht := hstep i j hij
      rw [hi, hj] at ht
      unfold Nat.dist at ht
      omega
  · intro h
    constructor
    · intro i hi
      let d : Finset (Cell n) := {(i, i)}
      have hd : d ∈ patterns n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨i, rfl⟩⟩
      apply h d hd
      simpa [d, Fits] using hi
    · intro i j hij
      by_contra! ht
      have hne : (π i).val ≠ (π j).val := by
        intro he
        have h' := π.injective (Fin.ext he)
        have := congrArg Fin.val h'
        omega
      have huv : (π i).val + 1 = (π j).val ∨ (π j).val + 1 = (π i).val := by
        unfold Nat.dist at ht
        omega
      let d : Finset (Cell n) := {(i, π i), (j, π j)}
      have hd : d ∈ patterns n := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inr ⟨i, j, π i, π j, hij, huv, rfl⟩⟩
      exact h d hd (by simp [Fits, d])

theorem formula (n : ℕ) : (count n : ℤ) =
    ∑ t ∈ (patterns n).powerset, (-1 : ℤ) ^ t.card * weight (t.biUnion id) := by
  classical
  have h : Finset.univ.filter (Admissible (n := n)) =
      (patterns n).inf (fun d => (extensions d)ᶜ) := by
    ext π
    simpa [Finset.mem_inf, extensions] using avoids π
  rw [count, h, Finset.inclusion_exclusion_card_inf_compl]
  apply Finset.sum_congr rfl
  intro t ht
  rw [fits_union, extensions_count]

end DominoDerangements488706

theorem OMA.solution : type_of% @OMA.S_mo_488706.main :=
  DominoDerangements488706.formula
