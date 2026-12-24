import OMAStatements.S_mo_190919
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_190919.main := by
  intro A B N G Q _ _ _ _ _ a b i p s ha hb hi hker hs F
  have pi : ∀ n, p (i n) = 1 := fun n => (hker _).2 ⟨n, rfl⟩
  have lift : ∀ g, p g = 1 → ∃ u, i (a u) = g := by
    intro g hg
    obtain ⟨n, hn⟩ := (hker g).1 hg
    obtain ⟨u, hu⟩ := ha.2 n
    exact ⟨u, by rw [hu, hn]⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨u, x⟩ ⟨v, y⟩ h
    change i (a u) * s (b x) = i (a v) * s (b y) at h
    have h2 := congrArg p h
    rw [map_mul, map_mul, pi, pi, one_mul, one_mul, hs, hs] at h2
    have hxy := hb.1 h2
    subst hxy
    have := ha.1 (hi (mul_right_cancel h))
    subst this
    rfl
  · intro g
    obtain ⟨y, hy⟩ := hb.2 (p g)
    obtain ⟨u, hu⟩ := lift (g * (s (p g))⁻¹) (by rw [map_mul, map_inv, hs, mul_inv_cancel])
    refine ⟨(u, y), ?_⟩
    change i (a u) * s (b y) = g
    rw [hu, hy, inv_mul_cancel_right]
  · intro x y v
    obtain ⟨t1, h1⟩ := lift (s (b x) * i (a v) * (s (b x))⁻¹)
      (by rw [map_mul, map_mul, map_inv, pi, mul_one, mul_inv_cancel])
    obtain ⟨t2, h2⟩ := lift (s (b x) * s (b y) * (s (b (x*y)))⁻¹)
      (by rw [map_mul, map_mul, map_inv, hs, hs, hs, map_mul, mul_inv_cancel])
    refine ⟨(t1, t2), ⟨h1, h2, ?_⟩, ?_⟩
    · intro u
      change i (a (u * t1 * t2)) * s (b (x*y)) = (i (a u) * s (b x)) * (i (a v) * s (b y))
      simp only [map_mul a, map_mul i, h1, h2]
      group
    · rintro ⟨r1, r2⟩ ⟨k1, k2, -⟩
      have e1 : r1 = t1 := ha.1 (hi (k1.trans h1.symm))
      have e2 : r2 = t2 := ha.1 (hi (k2.trans h2.symm))
      rw [e1, e2]
