import OMAStatements.S_mo_457572

namespace OMA.Mo457572Helper

open OMA.S_mo_457572

private lemma part1 {R : Type*} [CommRing R] {p N D : ℕ}
    (F : HidaEigenform R p N) (η : ℕ → ℤ)
    (h2 : ∀ x : R, (2 : R) * x = 0 → x = 0)
    (hcm : HasCMBy F η D)
    (ℓ : ℕ) (hℓ : Nat.Prime ℓ) (hnd : ¬ ℓ ∣ D) (hη : η ℓ = -1) :
    F.coeff ℓ = 0 := by
  have h := hcm ℓ hℓ hnd
  rw [hη] at h
  apply h2
  have h' : (2 : R) * F.coeff ℓ = F.coeff ℓ - ((-1 : ℤ) : R) * F.coeff ℓ := by
    push_cast
    ring
  rw [h', h, sub_self]

private def restrictChar (η : ℕ → ℤ) (q : ℕ) : ℕ → ℤ :=
  fun n => if q ∣ n then 0 else η n

private lemma isQuadraticCharMod_restrict {η : ℕ → ℤ} {D q : ℕ}
    (hη : IsQuadraticCharMod η D) (hq : Nat.Prime q) :
    IsQuadraticCharMod (restrictChar η q) (D * q) := by
  rcases hη with ⟨h1, hmul, hzero, hpm, hinf⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [restrictChar, hq.not_dvd_one, h1]
  · intro m n
    by_cases hm : q ∣ m
    · have hmn : q ∣ m * n := dvd_mul_of_dvd_left hm n
      simp [restrictChar, hm, hmn]
    · by_cases hn : q ∣ n
      · have hmn : q ∣ m * n := dvd_mul_of_dvd_right hn m
        simp [restrictChar, hn, hmn]
      · have hmn : ¬ q ∣ m * n := fun h => (hq.dvd_mul.mp h).elim hm hn
        simp [restrictChar, hm, hn, hmn, hmul]
  · intro n hnc
    by_cases hqn : q ∣ n
    · simp [restrictChar, hqn]
    · have hcq : Nat.Coprime n q := (hq.coprime_iff_not_dvd.mpr hqn).symm
      have hncD : ¬ Nat.Coprime n D := fun hcD => hnc (hcD.mul_right hcq)
      simp [restrictChar, hqn, hzero n hncD]
  · intro n hc
    have hcq : Nat.Coprime n q := Nat.Coprime.coprime_mul_left_right hc
    have hcD : Nat.Coprime n D := Nat.Coprime.coprime_mul_right_right hc
    have hqn : ¬ q ∣ n := hq.coprime_iff_not_dvd.mp hcq.symm
    simp [restrictChar, hqn]
    exact hpm n hcD
  · intro M
    obtain ⟨ℓ, hMℓ, hℓ, hℓD, hηℓ⟩ := hinf (max M q)
    have hltM : M < ℓ := lt_of_le_of_lt (le_max_left M q) hMℓ
    have hltq : q < ℓ := lt_of_le_of_lt (le_max_right M q) hMℓ
    have hne : ℓ ≠ q := ne_of_gt hltq
    have hqndℓ : ¬ q ∣ ℓ := fun h => hne ((hℓ.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one).symm
    have hℓndq : ¬ ℓ ∣ q := fun h => not_le_of_gt hltq (Nat.le_of_dvd hq.pos h)
    have hℓndDq : ¬ ℓ ∣ D * q := fun h => (hℓ.dvd_mul.mp h).elim hℓD hℓndq
    refine ⟨ℓ, hltM, hℓ, hℓndDq, ?_⟩
    simp [restrictChar, hqndℓ, hηℓ]

private def twistByPrime {R : Type*} [CommRing R] {p N : ℕ}
    (F : HidaEigenform R p N) (q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q ≠ p) :
    HidaEigenform R p (N * q) where
  coeff := fun n => if q ∣ n then 0 else F.coeff n
  nebentypus := F.nebentypus
  coeff_one := by
    simp [hq.not_dvd_one, F.coeff_one]
  coeff_mul_coprime := by
    intro m n hcop
    by_cases hm : q ∣ m
    · have hmn : q ∣ m * n := dvd_mul_of_dvd_left hm n
      simp [hm, hmn]
    · by_cases hn : q ∣ n
      · have hmn : q ∣ m * n := dvd_mul_of_dvd_right hn m
        simp [hn, hmn]
      · have hmn : ¬ q ∣ m * n := fun h => (hq.dvd_mul.mp h).elim hm hn
        simp [hm, hn, hmn, F.coeff_mul_coprime hcop]
  hecke_prime_pow := by
    intro ℓ hℓ hnd r
    have hndNp : ¬ ℓ ∣ N * p := by
      intro h
      apply hnd
      have hmul : N * p ∣ N * q * p := by
        refine ⟨q, ?_⟩
        ring
      exact dvd_trans h hmul
    have hne : ℓ ≠ q := by
      intro heq
      apply hnd
      subst heq
      refine ⟨N * p, ?_⟩
      ring
    have hqndℓ : ¬ q ∣ ℓ := fun h => hne ((hℓ.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one).symm
    have hqnd_pow : ∀ k : ℕ, ¬ q ∣ ℓ ^ k := fun k h => hqndℓ (hq.dvd_of_dvd_pow h)
    simp [hqndℓ, hqnd_pow, F.hecke_prime_pow hℓ hndNp r]
  p_ordinary := by
    have hqndp : ¬ q ∣ p := fun h => hqp ((hp.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one)
    simp [hqndp, F.p_ordinary]

private lemma part2 {R : Type*} [CommRing R] {p N q : ℕ}
    (F : HidaEigenform R p N) (hp : Nat.Prime p) (hq : Nat.Prime q) (_hq2 : q ≠ 2) (hqp : q ≠ p) :
    ∃ G : HidaEigenform R p (N * q),
      (∀ n : ℕ, q ∣ n → G.coeff n = 0) ∧
      (HasCM G ↔ HasCM F) := by
  refine ⟨twistByPrime F q hp hq hqp, ?_, ?_⟩
  · intro n hqn
    simp [twistByPrime, hqn]
  · constructor
    · rintro ⟨D, η, hη, hcm⟩
      refine ⟨D * q, restrictChar η q, isQuadraticCharMod_restrict hη hq, ?_⟩
      intro ℓ hℓ hndDq
      have hℓndD : ¬ ℓ ∣ D := fun h => hndDq (dvd_mul_of_dvd_left h q)
      have hℓndq : ¬ ℓ ∣ q := fun h => hndDq (dvd_mul_of_dvd_right h D)
      have hqndℓ : ¬ q ∣ ℓ := by
        intro h
        have hqeq : q = ℓ := (hℓ.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one
        exact hℓndq (hqeq ▸ dvd_refl q)
      have h := hcm ℓ hℓ hℓndD
      simpa [twistByPrime, restrictChar, hqndℓ] using h
    · rintro ⟨D, η, hη, hcm⟩
      refine ⟨D, η, hη, ?_⟩
      intro ℓ hℓ hndD
      by_cases hqℓ : q ∣ ℓ
      · simp [twistByPrime, hqℓ]
      · simpa [twistByPrime, hqℓ] using hcm ℓ hℓ hndD

private def trivialEigenform (p : ℕ) : HidaEigenform ℤ p 1 where
  coeff := fun _ => 1
  nebentypus := fun _ => 0
  coeff_one := rfl
  coeff_mul_coprime := by intros; simp
  hecke_prime_pow := by intros; simp
  p_ordinary := isUnit_one

private lemma not_hasCM_trivial (p : ℕ) : ¬ HasCM (trivialEigenform p) := by
  rintro ⟨D, η, ⟨_, _, _, _, hinf⟩, hcm⟩
  obtain ⟨ℓ, _, hℓ, hndD, hηℓ⟩ := hinf 0
  have h := hcm ℓ hℓ hndD
  simp [trivialEigenform, hηℓ] at h

private lemma part3 (p : ℕ) (hp : Nat.Prime p) :
    ∃ (N : ℕ) (G : HidaEigenform ℤ p N),
      (∃ n : ℕ, 1 ≤ n ∧ G.coeff n = 0) ∧ ¬ HasCM G := by
  by_cases hp3 : p = 3
  · obtain ⟨G, hzero, hcm⟩ := part2 (trivialEigenform p) hp (by decide : Nat.Prime 5) (by decide) (by omega)
    refine ⟨1 * 5, G, ⟨5, by omega, hzero 5 (dvd_refl 5)⟩, ?_⟩
    rw [hcm]
    exact not_hasCM_trivial p
  · obtain ⟨G, hzero, hcm⟩ := part2 (trivialEigenform p) hp (by decide : Nat.Prime 3) (by decide) (Ne.symm hp3)
    refine ⟨1 * 3, G, ⟨3, by omega, hzero 3 (dvd_refl 3)⟩, ?_⟩
    rw [hcm]
    exact not_hasCM_trivial p

end OMA.Mo457572Helper

theorem OMA.solution : type_of% @OMA.S_mo_457572.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ p N D F η h2 hcm ℓ hℓ hnd hη
    exact OMA.Mo457572Helper.part1 F η h2 hcm ℓ hℓ hnd hη
  · intro R _ p N q F hp hq hq2 hqp
    exact OMA.Mo457572Helper.part2 F hp hq hq2 hqp
  · intro p hp
    exact OMA.Mo457572Helper.part3 p hp
