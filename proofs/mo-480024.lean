import OMAStatements.S_mo_480024

theorem OMA.solution : type_of% @OMA.S_mo_480024.main := by
  intro M N _ _ degM degN
  let S : Submonoid (M × N) :=
    { carrier := {x : M × N | degM x.1 = degN x.2}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy => by
        change degM (x.1 * y.1) = degN (x.2 * y.2)
        rw [map_mul, map_mul, hx, hy] }
  let degS : S →* Multiplicative ℕ :=
    { toFun := fun x => degM x.1.1
      map_one' := by simp
      map_mul' := fun x y => by exact map_mul degM x.1.1 y.1.1 }
  refine ⟨S, degS, fun _ => Iff.rfl, fun x => ⟨rfl, x.2⟩, ?_⟩
  intro φ hφ p₁ p₂ m₁ m₂ n₁ n₂ hm₁ hn₁ hm₂ hn₂
  have h₁ : (m₁, n₁) ∈ S := hm₁.trans hn₁.symm
  have h₂ : (m₂, n₂) ∈ S := hm₂.trans hn₂.symm
  have h₁₂ : (m₁ * m₂, n₁ * n₂) ∈ S := S.mul_mem h₁ h₂
  refine ⟨h₁, h₂, h₁₂, ?_, ?_, ?_⟩
  · rw [hφ ⟨(m₁, n₁), h₁⟩]
    exact hm₁
  · rw [hφ ⟨(m₁ * m₂, n₁ * n₂), h₁₂⟩]
    change degM (m₁ * m₂) = Multiplicative.ofAdd (p₁ + p₂)
    rw [map_mul, hm₁, hm₂]
    rfl
  · exact map_mul φ ⟨(m₁, n₁), h₁⟩ ⟨(m₂, n₂), h₂⟩
