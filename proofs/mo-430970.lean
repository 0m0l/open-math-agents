import OMAStatements.S_mo_430970
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_430970.main := by
  intro G _ C d hd h χ hadd hsurj
  let φ : G →* Multiplicative ℤ := MonoidHom.mk' (fun g => Multiplicative.ofAdd (χ g))
    (fun x y => by simp [hadd])
  have hD : OMA.S_mo_430970.Derived G ≤ φ.ker := by
    rw [OMA.S_mo_430970.Derived, Subgroup.closure_le]
    rintro z ⟨x, y, rfl⟩
    simp [MonoidHom.mem_ker, mul_comm]
  have key : ∀ K ∈ C, ∃ k ∈ K, χ k = d := by
    intro K hK
    obtain ⟨g, hg⟩ := hsurj 1
    obtain ⟨k, hk, c, hc, e⟩ := h K hK g
    refine ⟨k, hk, ?_⟩
    have h1 := congrArg φ e
    rw [map_pow, map_mul, hD hc, mul_one] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    simp [φ, hg] at h2
    exact h2.symm
  have hpow : ∀ (k : G) (m : ℕ), χ (k^m) = m * χ k := by
    intro k m
    have := congrArg Multiplicative.toAdd (map_pow φ k m)
    simpa [φ] using this
  constructor
  · intro n hn K hK
    obtain ⟨k, hk, e⟩ := key K hK
    refine ⟨fun i => ⟨k^(i:ℕ), pow_mem hk _⟩, ?_⟩
    intro i j hij
    simp only [hpow, e] at hij
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hij
    have h3 : (d:ℤ) * n ∣ d * ((j:ℕ) - (i:ℕ) : ℤ) := by
      push_cast at hij
      rw [mul_sub, mul_comm (d:ℤ) ((j:ℕ):ℤ), mul_comm (d:ℤ) ((i:ℕ):ℤ)]
      exact hij
    have h4 := Int.dvd_of_mul_dvd_mul_left (by omega : (d:ℤ) ≠ 0) h3
    have h5 : ((j:ℕ) - (i:ℕ) : ℤ) = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h4
      have := i.isLt
      have := j.isLt
      rw [abs_lt]; omega
    exact Fin.ext (by omega)
  · rintro ⟨K, hK, hall⟩
    obtain ⟨k, hk, e⟩ := key K hK
    have := hall k hk
    rw [e, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    push_cast at this
    have := Int.le_of_dvd (by omega) this
    omega
