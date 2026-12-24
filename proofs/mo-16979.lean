import OMAStatements.S_mo_16979

open OMA.S_mo_16979

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_16979.main := by
  constructor
  · refine ⟨{∅, {0}, {1}, {2}}, {∅, {0}, {1}}, ?_, ?_, Or.inr ?_, ?_⟩
    · unfold DownwardClosed
      decide
    · unfold DownwardClosed
      decide
    · unfold HalfCoverage
      decide
    · unfold LaxColorable
      decide
  · intro X Y _ _ _ _ TX TY hx hy
    obtain ⟨s, hs, t, ht, hst⟩ := hx
    obtain ⟨u, hu, v, hv, huv⟩ := hy
    have hxall (x : X) : x ∈ s ∨ x ∈ t := by
      apply Finset.mem_union.mp
      rw [hst]
      exact Finset.mem_univ x
    have hyall (y : Y) : y ∈ u ∨ y ∈ v := by
      apply Finset.mem_union.mp
      rw [huv]
      exact Finset.mem_univ y
    let A : Finset (X × Y) := Finset.univ.filter fun p =>
      if p.1 ∈ s then p.2 ∈ u else p.2 ∈ v
    let B : Finset (X × Y) := Finset.univ.filter fun p =>
      if p.2 ∈ u then p.1 ∈ t else p.1 ∈ s
    refine ⟨A, B, ?_, ?_, ?_⟩
    · ext ⟨x,y⟩
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      by_cases hxs : x ∈ s <;> by_cases hyu : y ∈ u
      · simp [hxs, hyu]
      · simp [hxs, hyu]
      · have hxt := (hxall x).resolve_left hxs
        simp [hxs, hyu, hxt]
      · have hyv := (hyall y).resolve_left hyu
        simp [hxs, hyu, hyv]
    · intro x
      by_cases h : x ∈ s
      · have he : (Finset.univ.filter fun y : Y => (x,y) ∈ A) = u := by
          ext y
          simp [A, h]
        rw [he]
        exact hu
      · have he : (Finset.univ.filter fun y : Y => (x,y) ∈ A) = v := by
          ext y
          simp [A, h]
        rw [he]
        exact hv
    · intro y
      by_cases h : y ∈ u
      · have he : (Finset.univ.filter fun x : X => (x,y) ∈ B) = t := by
          ext x
          simp [B, h]
        rw [he]
        exact ht
      · have he : (Finset.univ.filter fun x : X => (x,y) ∈ B) = s := by
          ext x
          simp [B, h]
        rw [he]
        exact hs
