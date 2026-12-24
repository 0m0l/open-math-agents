import OMAStatements.S_oeis_a333852
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a333852.main := by
  intro m D hm hD
  have : Fact (1 < m*m+m+1) := ⟨by omega⟩
  obtain ⟨⟨a, b⟩, ⟨ha, hb, e⟩, hu⟩ := hD 1 one_ne_zero
  have key x (hx : x ∈ D) y (hy : y ∈ D) (h : y - x = 1) : x = a := congrArg Prod.fst (hu (x, y) ⟨hx, hy, h⟩)
  have inj : Function.Injective fun t => D.image (· + t) := by
    intro s t h
    simp only [Finset.ext_iff, Finset.mem_image] at h
    obtain ⟨x, hx, h1⟩ := (h _).1 ⟨a, ha, rfl⟩
    obtain ⟨y, hy, h2⟩ := (h _).1 ⟨b, hb, rfl⟩
    obtain rfl := key x hx y hy (by linear_combination h2 - h1 + e)
    exact (add_left_cancel h1).symm
  refine ⟨⟨-a, ⟨Finset.mem_image.2 ⟨a, ha, add_neg_cancel a⟩, Finset.mem_image.2 ⟨b, hb, by linear_combination e⟩⟩, fun t ⟨h0, h1⟩ => ?_⟩, inj, by rw [Finset.card_image_of_injective _ inj, Finset.card_univ, ZMod.card]⟩
  obtain ⟨x, hx, h0⟩ := Finset.mem_image.1 h0
  obtain ⟨y, hy, h1⟩ := Finset.mem_image.1 h1
  obtain rfl := key x hx y hy (by linear_combination h1 - h0)
  linear_combination h0
