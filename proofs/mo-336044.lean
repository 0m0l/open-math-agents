import OMAStatements.S_mo_336044
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_336044.main := by
  refine ⟨fun {R S K} _ _ _ u v => ⟨?_, ?_⟩, ?_⟩
  · intro x x' y y' hx hy
    have h1 : u.r x * u.r x' = 1 := by rw [← u.mul, hx, u.one]
    have h2 : v.r y * v.r y' = 1 := by rw [← v.mul, hy, v.one]
    grind
  · intro t ht
    obtain ⟨x, x', hxx, hr⟩ := u.lift t ht
    exact ⟨x, x', 1, 1, hxx, by grind, by rw [v.one]; grind⟩
  · intro A₁ A₂ A₃ B₀ B₁ B₂ B₃ C₀ C₁ C₂ _ _ _ _ _ _ a a' b₀ b₁ b₂ c₀ c₁ i j k p q r
      hk0 hrj hja hb2 hqb hcq hqsub hbsub hbb hp hqi hj hb2e hc1 x hx
    obtain ⟨t, ht⟩ := hb2e (j x) (by rw [hb2, hx, hk0])
    obtain ⟨w, hw⟩ := hc1 (q t) (by rw [hcq, ht, hrj])
    obtain ⟨y₀, rfl⟩ := hp w
    obtain ⟨u, hu⟩ := hqi (t - b₀ y₀) (by rw [hqsub, hqb, hw]; grind)
    refine ⟨u, hj _ _ ?_⟩
    rw [hja, hu, hbsub, hbb, ht]
    grind
