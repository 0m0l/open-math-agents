import OMAStatements.S_mo_226221
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_226221.main := by
  intro R _ _ _ ht σ I hI hmap
  obtain ⟨a, rfl⟩ : ∃ a, I = Ideal.span {a} := ⟨_, (Submodule.IsPrincipal.span_singleton_generator I).symm⟩
  have ha : a ≠ 0 := by rintro rfl; simp at hI
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_span_singleton] at hmap
  obtain ⟨u, hu⟩ := hmap.symm
  obtain ⟨n, hn, hun⟩ := ht u
  refine ⟨a ^ n, Ideal.mem_span_singleton.mpr (dvd_pow_self a hn.ne'), pow_ne_zero _ ha, ?_⟩
  have : σ a = a * u := by simpa using hu.symm
  rw [map_pow, this, mul_pow, ← Units.val_pow_eq_pow_val, hun]; simp
