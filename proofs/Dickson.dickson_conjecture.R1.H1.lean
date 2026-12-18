import OMAReductions.R_Dickson_dickson_conjecture_R1
import Mathlib

/-!
Degree one by primitivity and Dirichlet. Irreducibility already gives coprime
coefficients, so the Schinzel hypothesis is unnecessary in this case.
Original first proof: ivillar, PR 9902. Reduction: marcusbuffett.
Shorter argument: ANaka.
-/

open Polynomial

lemma linear_primes (f : ℤ[X]) (hd : f.natDegree = 1)
    (hi : Irreducible f) (hl : 0 < f.leadingCoeff) :
    Infinite {n : ℕ | (f.eval (n : ℤ)).natAbs.Prime} := by
  let a := f.coeff 1
  let b := f.coeff 0
  have ha : 0 < a := by simpa [a, ← hd] using hl
  have hf : f = C a * X + C b := f.eq_X_add_C_of_natDegree_le_one hd.le
  have he (x : ℤ) : f.eval x = a * x + b := by rw [hf]; simp
  have hu : IsUnit (Int.gcd b a : ℤ) :=
    hi.isPrimitive (by omega) _ (by
      rw [hf]
      exact dvd_add (dvd_mul_of_dvd_left (map_dvd C (Int.gcd_dvd_right b a)) _)
        (map_dvd C (Int.gcd_dvd_left b a)))
  have hc : IsCoprime b (a.toNat : ℤ) := by
    rw [Int.toNat_of_nonneg ha.le, Int.isCoprime_iff_gcd_eq_one]
    simpa only [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] using hu
  apply Set.infinite_coe_iff.mpr
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, hp, hprime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (N * a.toNat + b.natAbs) (by omega) hc
  have hdvd : a ∣ (p : ℤ) - b := by
    simpa [Int.toNat_of_nonneg ha.le] using (Int.ModEq.symm hmod).dvd
  obtain ⟨m, hm⟩ := hdvd
  have hbound : (N : ℤ) * a + |b| < p := by
    simpa only [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg ha.le,
      Int.natCast_natAbs] using Int.ofNat_lt.mpr hp
  have hNm : (N : ℤ) < m := by nlinarith [le_abs_self b]
  refine ⟨m.toNat, ?_, by omega⟩
  change (f.eval (m.toNat : ℤ)).natAbs.Prime
  rw [he, Int.toNat_of_nonneg (by omega), show a * m + b = p by omega]
  simpa using hprime

theorem OMA.solution : OMA.R_Dickson_dickson_conjecture_R1.H1 := by
  intro fs hB _ hcard
  obtain ⟨f, hf⟩ := Finset.card_le_one_iff_subset_singleton.mp hcard
  rcases Finset.subset_singleton_iff.mp hf with rfl | rfl
  · simpa using (Set.infinite_coe_iff.mpr Set.infinite_univ : Infinite (Set.univ : Set ℕ))
  · obtain ⟨hd, _, hi, hl⟩ := hB f (Finset.mem_singleton_self f)
    simpa using linear_primes f (natDegree_eq_of_degree_eq_some hd) hi hl
