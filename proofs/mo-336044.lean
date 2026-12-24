import OMAStatements.S_mo_336044
import Mathlib
/-- Branch residues of units are units, so the ratio is 1 iff both residues agree; constants give
surjectivity. The second part is a direct diagram chase (lift through b₁, c₀, p, then i; j injective). -/
theorem OMA.solution : type_of% @OMA.S_mo_336044.main := by
  refine ⟨?_, ?_⟩
  · intro R S K _ _ _ u v
    refine ⟨?_, ?_⟩
    · intro x x' y y' hx hy
      have hX : u.r x * u.r x' = 1 := by rw [← u.mul, hx, u.one]
      have hY : v.r y * v.r y' = 1 := by rw [← v.mul, hy, v.one]
      grind
    · intro t ht
      obtain ⟨x, x', hxx, hrx⟩ := u.lift t ht
      refine ⟨x, x', 1, 1, hxx, by grind, ?_⟩
      rw [hrx, v.one]; grind
  · intro A₁ A₂ A₃ B₀ B₁ B₂ B₃ C₀ C₁ C₂ _ _ _ _ _ _ a a' b₀ b₁ b₂ c₀ c₁ i j k p q r
      hk0 hrj hja hb₂j hqb₀ hc₁q hqsub hb₁sub hb₁b₀ hp hqi hj hb₂ hc₁ x hx
    have h1 : b₂ (j x) = 0 := by rw [hb₂j, hx, hk0]
    obtain ⟨t, ht⟩ := hb₂ _ h1
    have h2 : c₁ (q t) = 0 := by rw [hc₁q, ht, hrj]
    obtain ⟨w, hw⟩ := hc₁ _ h2
    obtain ⟨y, hy⟩ := hp w
    have h3 : q (t - b₀ y) = 0 := by
      rw [hqsub, hqb₀, hy, hw]; grind
    obtain ⟨u, hu⟩ := hqi _ h3
    refine ⟨u, hj _ _ ?_⟩
    rw [hja, hu, hb₁sub, hb₁b₀, ht]; grind
