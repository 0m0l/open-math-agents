import OMAStatements.S_mo_457572

open OMA.S_mo_457572

namespace OMA.P_mo_457572

def twist {R : Type*} [CommRing R] {p N : ℕ} (F : HidaEigenform R p N) (q : ℕ)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q ≠ p) : HidaEigenform R p (N * q) where
  coeff n := if q ∣ n then 0 else F.coeff n
  nebentypus := F.nebentypus
  coeff_one := by
    have : ¬ q ∣ 1 := hq.not_dvd_one
    simp only [this, if_false]
    exact F.coeff_one
  coeff_mul_coprime := by
    intro m n h
    by_cases hm : q ∣ m
    · have : q ∣ m * n := Dvd.dvd.mul_right hm n
      simp only [hm, this, if_true, zero_mul]
    by_cases hn : q ∣ n
    · have : q ∣ m * n := Dvd.dvd.mul_left hn m
      simp only [hn, this, if_true, mul_zero]
    have : ¬ q ∣ m * n := fun h' => (hq.dvd_mul.mp h').elim hm hn
    simp only [hm, hn, this, if_false]
    exact F.coeff_mul_coprime h
  hecke_prime_pow := by
    intro ℓ hℓ hdiv r
    have hqℓ : ¬ q ∣ ℓ := by
      intro h
      have hql : q = ℓ := (Nat.prime_dvd_prime_iff_eq hq hℓ).mp h
      apply hdiv
      subst hql
      exact Dvd.intro (N * p) (by ring)
    have hpow : ∀ k : ℕ, ¬ q ∣ ℓ ^ k := fun k h => hqℓ (hq.dvd_of_dvd_pow h)
    have hF : ¬ ℓ ∣ N * p := by
      intro h
      apply hdiv
      exact Dvd.dvd.trans h ⟨q, by ring⟩
    simp only [hpow, hqℓ, if_false]
    exact F.hecke_prime_pow hℓ hF r
  p_ordinary := by
    have : ¬ q ∣ p := by
      intro h
      exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
    simp only [this, if_false]
    exact F.p_ordinary

theorem twist_coeff {R : Type*} [CommRing R] {p N : ℕ} (F : HidaEigenform R p N) (q : ℕ)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q ≠ p) (n : ℕ) :
    (twist F q hp hq hqp).coeff n = if q ∣ n then 0 else F.coeff n := rfl

theorem part2 {R : Type*} [CommRing R] {p N q : ℕ} (F : HidaEigenform R p N)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q ≠ p) :
    ∃ G : HidaEigenform R p (N * q),
      (∀ n : ℕ, q ∣ n → G.coeff n = 0) ∧ (HasCM G ↔ HasCM F) := by
  refine ⟨twist F q hp hq hqp, ?_, ?_⟩
  · intro n hn
    rw [twist_coeff]
    simp only [hn, if_true]
  constructor
  · rintro ⟨D, η, ⟨h1, hmul, hz, hpm, hinf⟩, hG⟩
    refine ⟨D * q, fun n => if q ∣ n then 0 else η n, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · have : ¬ q ∣ 1 := hq.not_dvd_one
      simp only [this, if_false]
      exact h1
    · intro m n
      by_cases hm : q ∣ m
      · have : q ∣ m * n := Dvd.dvd.mul_right hm n
        simp only [hm, this, if_true, zero_mul]
      by_cases hn : q ∣ n
      · have : q ∣ m * n := Dvd.dvd.mul_left hn m
        simp only [hn, this, if_true, mul_zero]
      have : ¬ q ∣ m * n := fun h' => (hq.dvd_mul.mp h').elim hm hn
      simp only [hm, hn, this, if_false]
      exact hmul m n
    · intro n hn
      by_cases hqn : q ∣ n
      · simp only [hqn, if_true]
      simp only [hqn, if_false]
      apply hz
      intro hc
      apply hn
      rw [Nat.coprime_mul_iff_right]
      exact ⟨hc, ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqn).symm⟩
    · intro n hn
      rw [Nat.coprime_mul_iff_right] at hn
      have hqn : ¬ q ∣ n := by
        intro h
        have := Nat.Coprime.coprime_dvd_left h hn.2
        exact hq.one_lt.ne' ((Nat.coprime_self q).mp this)
      simp only [hqn, if_false]
      exact hpm n hn.1
    · intro M
      obtain ⟨ℓ, hMℓ, hℓ, hD, hη⟩ := hinf (M + q)
      refine ⟨ℓ, by omega, hℓ, ?_, ?_⟩
      · intro h
        rcases (Nat.Prime.dvd_mul hℓ).mp h with h' | h'
        · exact hD h'
        · have := Nat.le_of_dvd hq.pos h'
          omega
      · have hqℓ : ¬ q ∣ ℓ := by
          intro h
          have := (Nat.prime_dvd_prime_iff_eq hq hℓ).mp h
          omega
        simp only [hqℓ, if_false]
        exact hη
    · intro ℓ hℓ hDq
      have hD : ¬ ℓ ∣ D := fun h => hDq (Dvd.dvd.mul_right h q)
      have hqℓ : ¬ q ∣ ℓ := by
        intro h
        have := (Nat.prime_dvd_prime_iff_eq hq hℓ).mp h
        subst this
        exact hDq (Dvd.intro_left D rfl)
      have := hG ℓ hℓ hD
      rw [twist_coeff] at this
      simp only [hqℓ, if_false] at this ⊢
      exact this
  · rintro ⟨D, η, hη, hF⟩
    refine ⟨D, η, hη, ?_⟩
    intro ℓ hℓ hD
    rw [twist_coeff]
    by_cases hqℓ : q ∣ ℓ
    · simp only [hqℓ, if_true, mul_zero]
    · simp only [hqℓ, if_false]
      exact hF ℓ hℓ hD

def const1 (p : ℕ) : HidaEigenform ℤ p 0 where
  coeff _ := 1
  nebentypus _ := 0
  coeff_one := rfl
  coeff_mul_coprime := by
    intro m n _
    simp
  hecke_prime_pow := by
    intro ℓ _ h r
    exact absurd (by simp) h
  p_ordinary := isUnit_one

theorem const1_not_cm (p : ℕ) : ¬ HasCM (const1 p) := by
  rintro ⟨D, η, ⟨_, _, _, _, hinf⟩, hcm⟩
  obtain ⟨ℓ, _, hℓ, hD, hη⟩ := hinf 0
  have := hcm ℓ hℓ hD
  simp [const1, hη] at this

end OMA.P_mo_457572

theorem OMA.solution : type_of% @OMA.S_mo_457572.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ p N D F η h2 hcm ℓ hℓ hD hη
    have := hcm ℓ hℓ hD
    rw [hη] at this
    apply h2
    have h' : (((-1 : ℤ) : R)) * F.coeff ℓ = F.coeff ℓ := this
    push_cast at h'
    linear_combination -h'
  · intro R _ p N q F hp hq _ hqp
    exact OMA.P_mo_457572.part2 F hp hq hqp
  · intro p hp
    obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (p + 3)
    obtain ⟨G, hG0, hGcm⟩ := OMA.P_mo_457572.part2 (OMA.P_mo_457572.const1 p) hp hq
      (by omega)
    refine ⟨0 * q, G, ⟨q, hq.one_lt.le, hG0 q dvd_rfl⟩, ?_⟩
    intro h
    exact OMA.P_mo_457572.const1_not_cm p (hGcm.mp h)
