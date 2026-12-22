import OMAStatements.S_arxiv_2506_24089

open OMA.S_arxiv_2506_24089

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_24089.main := by
  intro p hp A
  have left (u : ℤ_[p]) : unipotent u * representative 0 = representative u := by
    simp [unipotent, representative]
  have right (x t : ℤ_[p]) :
      representative x * unipotent t = representative ((p : ℤ_[p]) * t + x) := by
    simp [unipotent, representative]
  have rep_injective : Function.Injective (@representative p hp) := by
    intro x y h
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ_[p] => M 0 1) h
  simp only [left, right]
  constructor
  · rintro ⟨u, v, rfl⟩
    generalize (p : ℤ_[p]) * v + u = x
    have coset_iff (j : Fin p) :
        (∃ t : ℤ_[p],
          representative x = representative ((p : ℤ_[p]) * t + (j.val : ℤ_[p]))) ↔
        x - (j.val : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      simp only [rep_injective.eq_iff, PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton, dvd_def, sub_eq_iff_eq_add]
    let i : Fin p := ⟨x.zmodRepr, x.zmodRepr_lt_p⟩
    refine ⟨i, (coset_iff i).mpr x.sub_zmodRepr_mem, ?_⟩
    intro j hj
    exact Fin.ext (x.zmodRepr_unique j.val j.isLt ((coset_iff j).mp hj)).symm
  · rintro ⟨i, ⟨t, ht⟩, _⟩
    exact ⟨(i.val : ℤ_[p]), t, ht⟩
