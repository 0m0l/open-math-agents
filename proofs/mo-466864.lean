import OMAStatements.S_mo_466864

open OMA.S_mo_466864

theorem OMA.solution : type_of% @OMA.S_mo_466864.main := by
  classical
  intro G _ _ p hp hd
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p hd
  let f : Fin p → G × G := fun i => (a, a ^ (i : ℕ))
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := a)
    · rw [Set.mem_Iio, ha]
      exact i.isLt
    · rw [Set.mem_Iio, ha]
      exact j.isLt
    · exact congrArg Prod.snd hij
  refine ⟨Finset.univ.map ⟨f, hf⟩, by simp, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact (Commute.refl a).pow_right _
  · intro x hx y hy k h1 h2
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
    change k * a * k⁻¹ = a at h1
    change k * a ^ (i : ℕ) * k⁻¹ = a ^ (j : ℕ) at h2
    rw [← conj_pow, h1] at h2
    exact Prod.ext rfl h2
