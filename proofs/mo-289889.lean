import OMAStatements.S_mo_289889
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_289889.main := by
  intro n G F x hinj hhom hGx
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨hx, t, ht, h⟩
    choose a ha using h
    refine ⟨a, 1/t, ?_, by positivity, ?_⟩
    · intro hm; apply hx; funext i
      have := ha i
      rw [hm] at this
      simp at this
      simpa [ht.ne'] using this
    · have : x = fun i => (1/t) * (a i : ℝ) := by
        funext i; rw [← ha i]; field_simp
      rw [← hGx, this, hhom]
  · rintro ⟨m, s, hm, hs, hF⟩
    have hxs : x = fun i => s * (m i : ℝ) := hinj (by rw [hGx, hF, hhom])
    refine ⟨?_, 1/s, by positivity, fun i => ⟨m i, ?_⟩⟩
    · intro h0; apply hm; funext i
      have := congrFun hxs i
      rw [h0] at this
      rcases mul_eq_zero.mp this.symm with h1 | h1
      · exact absurd h1 hs.ne'
      · exact_mod_cast h1
    · rw [hxs]; field_simp
  · rintro ⟨hx, t, ht, h⟩
    refine ⟨hx, 1/t, by positivity, fun i => ?_⟩
    obtain ⟨a, ha⟩ := h i
    refine ⟨a, 1, one_pos, ?_⟩
    rw [← ha]; field_simp; simp
  · rintro ⟨hx, s, hs, h⟩
    choose a b hb hab using h
    refine ⟨hx, (∏ j, (b j : ℝ)) / s, ?_, fun i => ⟨a i * ∏ j ∈ Finset.univ.erase i, (b j : ℤ), ?_⟩⟩
    · exact div_pos (Finset.prod_pos fun j _ => by exact_mod_cast hb j) hs
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hbi : (b i : ℝ) ≠ 0 := by have := hb i; positivity
      have hx' : x i = s * a i / b i := by rw [eq_div_iff hbi, mul_comm, hab]
      rw [hx']; push_cast; field_simp
