import OMAReductions.R_oeis_a279486_R1

/-! Test the eight-term orbit polynomial at 2 in the field with 9829
elements. Its multiplicative order is 1404. Divisibility by the integral
cyclotomic polynomial would force the same zero after reduction. -/
namespace CubeOrbit
open Polynomial
private instance : Fact (Nat.Prime 9829) := ⟨by norm_num⟩

private theorem primitive : IsPrimitiveRoot (2 : ZMod 9829) 1404 := by
  rw [IsPrimitiveRoot.iff_orderOf]
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
  intro p hp hd
  have hm : p ∈ (1404 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,by decide⟩
  have factors : (1404 : ℕ).primeFactors = {2,3,13} := by decide +kernel
  rw [factors] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl <;> decide +kernel

private theorem transfer (P : ℤ[X]) (z : ℂ) (hz : IsPrimitiveRoot z 1404)
    (hn : aeval (2 : ZMod 9829) P ≠ 0) : aeval z P ≠ 0 := by
  intro h
  have div := minpoly.isIntegrallyClosed_dvd (hz.isIntegral (by decide)) h
  rw [← cyclotomic_eq_minpoly hz (by decide)] at div
  obtain ⟨Q,hQ⟩ := div
  apply hn
  rw [hQ,map_mul]
  have root : aeval (2 : ZMod 9829) (cyclotomic 1404 ℤ) = 0 := by
    rw [aeval_def,eval₂_eq_eval_map]
    change eval (2 : ZMod 9829) ((cyclotomic 1404 ℤ).map (Int.castRingHom _)) = 0
    rw [map_cyclotomic_int]
    exact primitive.isRoot_cyclotomic (by decide)
  rw [root,zero_mul]

private def exponents (r : ℕ) : List ℕ :=
  ([(23,1333),(41,199),(49,1151),(50,1387),(67,17),(68,253),(76,1205),(94,71)] : List (ℕ × ℕ)).map fun m => (m.2 + 1404*117 - 12*m.1*r) % 1404

set_option maxRecDepth 8000 in
private theorem checked : ∀ r : Fin 117, r.val % 13 ≠ 11 →
  ((exponents r.val).map (fun j => (2 : ZMod 9829)^j)).sum ≠ 0 := by decide +kernel

private theorem eval_sum {R : Type*} [CommRing R] (z : R) (es : List ℕ) :
    aeval z (es.map (fun j => (X : ℤ[X])^j)).sum =
      (es.map (fun j => z^j)).sum := by
  induction es with
  | nil => simp
  | cons a es ih => simp [ih]

theorem amplitude : OMA.R_oeis_a279486_R1.H1 := by
  intro r hr z hz
  have h := checked r hr
  rw [← eval_sum] at h
  have hc := transfer _ z hz h
  rw [eval_sum] at hc
  simpa only [exponents,List.map_map,Function.comp_def] using hc

end CubeOrbit

theorem OMA.solution : OMA.R_oeis_a279486_R1.H1 := CubeOrbit.amplitude
