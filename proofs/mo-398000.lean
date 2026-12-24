import OMAStatements.S_mo_398000
import Mathlib
open OMA.S_mo_398000
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_398000.main) := by
  classical
  rintro ⟨c, hc, N, h⟩
  have := h ((N+3)*(N+3)+(N+2)) (N+2) (N+3) (N+2) (by omega) (by omega) (by omega) (by nlinarith) (by omega) (by omega) (by omega)
  rw [Nat.add_sub_cancel, show H ((N+3)*(N+3)+(N+2)) (N+2) (N+3) = H ((N+3)*(N+3)) (N+2) (N+3) by
    unfold H; congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨h1, h2⟩, d, ⟨j, e⟩, h3, h4⟩ => ⟨⟨h1, ?_⟩, d, ⟨j, e⟩, h3, h4⟩, fun ⟨⟨h1, h2⟩, w⟩ => ⟨⟨h1, by omega⟩, w⟩⟩
    obtain rfl : d = N+3 := by omega
    subst e; by_contra k; have := Nat.lt_of_mul_lt_mul_left (not_le.1 k); nlinarith, sub_self] at this
  exact (mul_pos (div_pos (mul_pos hc (by positivity)) (by positivity)) (Nat.cast_pos.2 (Finset.card_pos.2 ⟨N+3, Finset.mem_filter.2 ⟨by simp, N+3, dvd_rfl, by omega⟩⟩))).not_ge this
