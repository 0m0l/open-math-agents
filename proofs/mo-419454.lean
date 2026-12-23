import OMAStatements.S_mo_419454
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419454.main := by
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_419454.I
    rw [Ideal.mem_span_singleton]
    refine ⟨1, ?_⟩
    rw [Zsqrtd.ext_iff]
    constructor <;> simp
  · simp [Zsqrtd.norm]
  · unfold OMA.S_mo_419454.I
    rw [Ideal.mem_span_singleton]
    rintro ⟨⟨c, d⟩, h⟩
    rw [Zsqrtd.ext_iff] at h
    obtain ⟨h1, h2⟩ := h
    simp [Zsqrtd.norm] at h1 h2
    omega
