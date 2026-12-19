import OMAStatements.S_mo_120589
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_120589.main := by
  intro f g hf hg hfg
  have key : ∀ r : ℤ, r ≠ 0 → (∀ p : ℕ, p.Prime → ∀ n : ℤ, (p : ℤ) ∣ f.eval n →
      (p : ℤ) ∣ g.eval n → (p : ℤ) ∣ r) →
      {p : ℕ | p.Prime ∧ ∃ n : ℤ, (p : ℤ) ∣ f.eval n ∧ (p : ℤ) ∣ g.eval n}.Finite := by
    intro r hr h
    refine (Finset.finite_toSet r.natAbs.divisors).subset ?_
    rintro p ⟨hp, n, h1, h2⟩
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨Int.ofNat_dvd_left.mp (h p hp n h1 h2), by simpa using hr⟩
  by_cases hf0 : f.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hf0
    obtain ⟨a, rfl⟩ := hf0
    refine key a ?_ fun p _ n h1 _ => by simpa using h1
    rintro rfl
    exact hf.ne_zero (by simp)
  by_cases hg0 : g.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hg0
    obtain ⟨b, rfl⟩ := hg0
    refine key b ?_ fun p _ n _ h2 => by simpa using h2
    rintro rfl
    exact hg.ne_zero (by simp)
  have hfp := hf.isPrimitive hf0
  have hfq := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfp).1 hf
  have hcop : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) := by
    rw [hfq.coprime_iff_not_dvd, ← Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast f g hfp]
    intro hdvd
    exact hfg (hf.associated_of_dvd hg hdvd)
  have hres := Polynomial.resultant_ne_zero _ _ hcop
  rw [Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int,
    Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int,
    Polynomial.resultant_map_map] at hres
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (f := f) (g := g)
    (m := f.natDegree) (n := g.natDegree) le_rfl le_rfl (Or.inl hf0)
  refine key (Polynomial.resultant f g) (fun h => hres (by rw [h, map_zero])) fun pr _ n h1 h2 => ?_
  have := congrArg (Polynomial.eval n) hpq
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at this
  rw [← this]
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
