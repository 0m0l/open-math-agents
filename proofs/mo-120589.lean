import OMAStatements.S_mo_120589
import Mathlib

open Polynomial

theorem OMA.aux_mo_120589 (f g : ℤ[X]) (hf : Irreducible f) (hg : Irreducible g)
    (hfg : ¬ Associated f g) :
    ∃ r : ℤ, r ≠ 0 ∧ ∀ (p : ℕ) (n : ℤ), (p : ℤ) ∣ f.eval n → (p : ℤ) ∣ g.eval n → (p : ℤ) ∣ r := by
  by_cases hf0 : f.natDegree = 0
  · rw [natDegree_eq_zero] at hf0
    obtain ⟨a, rfl⟩ := hf0
    refine ⟨a, ?_, fun p n h1 _ => by simpa using h1⟩
    rintro rfl
    exact hf.ne_zero (by simp)
  by_cases hg0 : g.natDegree = 0
  · rw [natDegree_eq_zero] at hg0
    obtain ⟨b, rfl⟩ := hg0
    refine ⟨b, ?_, fun p n _ h2 => by simpa using h2⟩
    rintro rfl
    exact hg.ne_zero (by simp)
  have hfp := hf.isPrimitive hf0
  have hgp := hg.isPrimitive hg0
  have hF := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfp).mp hf
  have hndvd : ¬ map (Int.castRingHom ℚ) f ∣ map (Int.castRingHom ℚ) g := by
    intro h
    rw [← IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast f g hfp] at h
    exact hfg (associated_of_dvd_dvd h (hf.dvd_symm hg h))
  have hcop : IsCoprime (map (Int.castRingHom ℚ) f) (map (Int.castRingHom ℚ) g) :=
    (hF.coprime_iff_not_dvd).mpr hndvd
  have hres := resultant_ne_zero _ _ hcop
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have heq : (map (Int.castRingHom ℚ) f).resultant (map (Int.castRingHom ℚ) g) =
      Int.castRingHom ℚ (f.resultant g f.natDegree g.natDegree) := by
    rw [← resultant_map_map, natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj]
  rw [heq] at hres
  refine ⟨f.resultant g f.natDegree g.natDegree, fun h => hres (by rw [h]; simp), ?_⟩
  obtain ⟨P, Q, -, -, hPQ⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hf0)
  intro p n h1 h2
  have := congrArg (eval n) hPQ
  simp only [eval_add, eval_mul, eval_C] at this
  rw [← this]
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)

theorem OMA.solution : type_of% @OMA.S_mo_120589.main := by
  intro f g hf hg hfg
  obtain ⟨r, hr, hdiv⟩ := OMA.aux_mo_120589 f g hf hg hfg
  apply (Nat.divisors r.natAbs).finite_toSet.subset
  rintro p ⟨-, n, h1, h2⟩
  simp only [Finset.mem_coe, Nat.mem_divisors]
  refine ⟨?_, by simpa using hr⟩
  have := hdiv p n h1 h2
  exact Int.natCast_dvd.mp this
