import OMAStatements.S_mo_24066
import Mathlib

lemma w160_sq {U : Type} [CommRing U] [IsLocalRing U] (a b : U) (hab : a * a = b * b)
    (hu : IsUnit (a + a)) : b = a ∨ b = -a := by
  have h1 : (a - b) + (a + b) = a + a := by ring
  rw [← h1] at hu
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with h | h
  · right
    have : (a - b) * (a + b) = 0 := by linear_combination hab
    have := (h.mul_right_eq_zero).mp this
    linear_combination this
  · left
    have : (a + b) * (a - b) = 0 := by linear_combination hab
    have := (h.mul_right_eq_zero).mp this
    linear_combination -this

lemma w160_pm {U : Type} [CommRing U] [IsLocalRing U] (f g : ℝ →+* U) (x : ℝ) (hx : x ≠ 0)
    (q : ℕ) (hq : x * x = q) : g x = f x ∨ g x = - f x := by
  apply w160_sq
  · rw [← map_mul, ← map_mul, hq, map_natCast, map_natCast]
  · rw [← map_add]
    apply IsUnit.map
    exact isUnit_iff_ne_zero.mpr (by intro h; apply hx; linarith)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_24066.main) := by
  intro h
  obtain ⟨U, f, g, hU, hf, hg, hfg, hT⟩ := h (CommRingCat.of ℚ) (CommRingCat.of ℝ)
    inferInstance inferInstance (algebraMap ℚ ℝ) inferInstance (by
      intro T _ a b _ _ hab
      ext x
      exact (algebraMap ℚ ℝ).injective (RingHom.congr_fun hab x))
  let E := (f : ℝ →+* U).eqLocusField g
  obtain ⟨k, ⟨-, hk⟩, -⟩ := hT (CommRingCat.of E) inferInstance E.subtype inferInstance (by
    ext x; exact x.2)
  have hirr : ∀ c : ℝ, Irrational c → f c ≠ g c := by
    intro c hc hfgc
    apply hc
    refine ⟨k ⟨c, hfgc⟩, ?_⟩
    have := RingHom.congr_fun hk ⟨c, hfgc⟩
    simpa using this
  have h2 : Irrational (√2) := irrational_sqrt_two
  have h3 : Irrational (√3) := Nat.prime_three.irrational_sqrt
  have h6 : Irrational (√2 * √3) := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have p2 := w160_pm f g (√2) (by positivity) 2 (by simp)
  have p3 := w160_pm f g (√3) (by positivity) 3 (by simp)
  have p6 := w160_pm f g (√2 * √3) (by positivity) 6 (by
    rw [show √2 * √3 * (√2 * √3) = (√2 * √2) * (√3 * √3) by ring]; simp; norm_num)
  rcases p2 with p2 | p2
  · exact hirr _ h2 p2.symm
  rcases p3 with p3 | p3
  · exact hirr _ h3 p3.symm
  rcases p6 with p6 | p6
  · exact hirr _ h6 p6.symm
  rw [map_mul, map_mul, p2, p3] at p6
  have hu : IsUnit (f (√2 * √3) + f (√2 * √3)) := by
    rw [← map_add]; apply IsUnit.map; exact isUnit_iff_ne_zero.mpr (by positivity)
  rw [map_mul] at hu
  have : f √2 * f √3 + f √2 * f √3 = 0 := by linear_combination p6
  rw [this] at hu
  exact not_isUnit_zero hu
