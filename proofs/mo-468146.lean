import OMAStatements.S_mo_468146

open OMA.S_mo_468146

theorem OMA.solution : type_of% @OMA.S_mo_468146.main := by
  intro α _ S g z u D
  let encode (P : Finset (Finset α)) (T : Finset α) : Bool := decide (T ∈ P)
  let decode (x : Finset α → Bool) : Finset (Finset α) :=
    (columns S).filter (fun T => x T = true)
  have hcolumn (T : Finset α) : T ∈ columns S ↔ T.Nonempty ∧ T ⊆ S := by
    simp only [columns, Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty]
  have hweights (x : Finset α → Bool) (w : Finset α → ℝ) :
      (∑ T ∈ columns S, if x T = true then w T else 0) = ∑ T ∈ decode x, w T := by
    simp only [decode, Finset.sum_filter]
  have hcount (x : Finset α → Bool) :
      (∑ T ∈ columns S, if x T = true then (1 : ℕ) else 0) = (decode x).card := by
    simp only [decode, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hrows (x : Finset α → Bool) (a : α) :
      (∑ T ∈ columns S, if x T = true ∧ a ∈ T then (1 : ℕ) else 0) =
        ((decode x).filter (fun T => a ∈ T)).card := by
    simp only [decode, Finset.filter_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hsubset {P : Finset (Finset α)} (hP : PartitionOK S g z D P) : P ⊆ columns S :=
    fun T hT => (hcolumn T).2 (hP.1 T hT)
  have hrestore {P : Finset (Finset α)} (hP : PartitionOK S g z D P) :
      decode (encode P) = P := by
    ext T
    simp only [decode, encode, Finset.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨hsubset hP h, h⟩⟩
  have hencode {P : Finset (Finset α)} (hP : PartitionOK S g z D P) :
      BinaryOK S g z D (encode P) := by
    refine ⟨fun T hT => hsubset hP (by simpa [encode] using hT), ?_, ?_, ?_⟩
    · intro a ha
      rw [hrows, hrestore hP, Finset.card_eq_one_iff_existsUnique]
      simpa only [Finset.mem_filter] using hP.2.1 a ha
    · rw [hcount, hrestore hP]
      exact hP.2.2.1
    · rw [hweights, hrestore hP]
      exact hP.2.2.2
  have hdecode {x : Finset α → Bool} (hx : BinaryOK S g z D x) :
      PartitionOK S g z D (decode x) := by
    refine ⟨fun T hT => (hcolumn T).1 (Finset.mem_filter.mp hT).1, ?_, ?_, ?_⟩
    · intro a ha
      have h := hx.2.1 a ha
      rw [hrows, Finset.card_eq_one_iff_existsUnique] at h
      simpa only [Finset.mem_filter] using h
    · rw [← hcount]
      exact hx.2.2.1
    · rw [← hweights]
      exact hx.2.2.2
  let e : {P // PartitionOK S g z D P} ≃ {x // BinaryOK S g z D x} :=
    { toFun := fun P => ⟨encode P.val, hencode P.property⟩
      invFun := fun x => ⟨decode x.val, hdecode x.property⟩
      left_inv := fun P => Subtype.ext (hrestore P.property)
      right_inv := by
        intro x
        apply Subtype.ext
        funext T
        change decide (T ∈ decode x.val) = x.val T
        have hT : T ∈ decode x.val ↔ x.val T = true := by
          simp only [decode, Finset.mem_filter]
          exact ⟨And.right, fun h => ⟨x.property.1 T h, h⟩⟩
        cases h : x.val T <;> simp [hT, h] }
  refine ⟨e, fun P => ?_⟩
  have hcode : (e P).val = encode P.val := rfl
  rw [hcode, hweights, hweights, hrestore P.property]
  exact ⟨fun T => by simp [encode], rfl, rfl⟩
