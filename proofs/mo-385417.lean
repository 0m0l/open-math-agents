import OMAStatements.S_mo_385417
import Mathlib
-- Credit: @pankajarm


theorem OMA.S_mo_385417_helper_bij (p : Ideal ℚ) [p.IsPrime] :
    Function.Bijective (Localization.localRingHom (p.comap (Int.castRingHom ℚ)) p
      (Int.castRingHom ℚ) rfl) := by
  have hp : p = ⊥ := by
    rcases Ideal.eq_bot_or_top p with h | h
    · exact h
    · exact absurd h (Ideal.IsPrime.ne_top inferInstance)
  subst hp
  have hinj : Function.Injective (algebraMap ℚ (Localization.AtPrime (⊥ : Ideal ℚ))) := by
    apply IsLocalization.injective (M := (⊥ : Ideal ℚ).primeCompl)
    intro x hx
    have : x ≠ 0 := by
      simpa [Ideal.primeCompl] using hx
    exact mem_nonZeroDivisors_of_ne_zero this
  constructor
  · intro a b hab
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective
      ((⊥ : Ideal ℚ).comap (Int.castRingHom ℚ)).primeCompl a
    obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective
      ((⊥ : Ideal ℚ).comap (Int.castRingHom ℚ)).primeCompl b
    rw [Localization.localRingHom_mk', Localization.localRingHom_mk',
      IsLocalization.mk'_eq_iff_eq] at hab
    rw [IsLocalization.mk'_eq_iff_eq]
    have h2 := hinj hab
    simp only [Int.coe_castRingHom] at h2
    have h3 : (t : ℤ) * a = s * b := by exact_mod_cast h2
    rw [h3]
  · intro y
    obtain ⟨⟨q, s⟩, rfl⟩ := IsLocalization.mk'_surjective (⊥ : Ideal ℚ).primeCompl y
    have hs : (s : ℚ) ≠ 0 := by
      have := s.2
      simpa [Ideal.primeCompl] using this
    have hsn : (s : ℚ).num ≠ 0 := Rat.num_ne_zero.mpr hs
    have hmem : q.den * (s : ℚ).num ∈ ((⊥ : Ideal ℚ).comap (Int.castRingHom ℚ)).primeCompl := by
      simp [Ideal.primeCompl, hsn]
    refine ⟨IsLocalization.mk' (Localization.AtPrime ((⊥ : Ideal ℚ).comap (Int.castRingHom ℚ)))
      (q.num * (s : ℚ).den) ⟨_, hmem⟩, ?_⟩
    rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_iff_eq]
    congr 1
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
    have e1 : (q.num : ℚ) = q * q.den := by rw [Rat.mul_den_eq_num]
    have e2 : ((s : ℚ).num : ℚ) = (s : ℚ) * (s : ℚ).den := by rw [Rat.mul_den_eq_num]
    rw [e1, e2]; ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385417.main) := by
  intro h
  obtain ⟨e⟩ := h ℤ ℚ (Int.castRingHom ℚ) (fun p _ => OMA.S_mo_385417_helper_bij p)
  have : IsUnit (e.symm 2) := (isUnit_iff_ne_zero.mpr (by norm_num)).map e.symm
  have h2 : e.symm 2 = 2 := map_ofNat e.symm 2
  rw [h2, Int.isUnit_iff] at this
  omega
