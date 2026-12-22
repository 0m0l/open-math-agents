import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H3_R1

/-! Taking norms turns the Eisenstein power equality into a primitive sum of two cubes. -/

-- Reduction BealConjecture.beal_conjecture.R3.H3.R2.H3.R1.H3.R1.H2.R1 of step BealConjecture.beal_conjecture.R3.H3.R2.H3.R1.H3.R1.H2
-- Credit: @para1lel

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H3_R1_H2_R1

private theorem norm_equation {r : ℕ} {b u v t y : ℤ} (hr : 1 ≤ r)
    (hb : b = u ^ 2 - u * v + v ^ 2)
    (heq : (⟨2 * u - v, v⟩ : Zsqrtd (-3)) ^ r =
      ⟨2 ^ (r - 1) * t, 2 ^ (r - 1) * y⟩) :
    t ^ 2 + 3 * y ^ 2 = 4 * b ^ r := by
  have hleft : (⟨2 * u - v, v⟩ : Zsqrtd (-3)).norm = 4 * b := by
    rw [hb, Zsqrtd.norm_def]
    change (2 * u - v) * (2 * u - v) - (-3) * v * v = _
    ring
  have hright :
      (⟨2 ^ (r - 1) * t, 2 ^ (r - 1) * y⟩ : Zsqrtd (-3)).norm =
        (2 ^ (r - 1)) ^ 2 * (t ^ 2 + 3 * y ^ 2) := by
    rw [Zsqrtd.norm_def]
    change (2 ^ (r - 1) * t) * (2 ^ (r - 1) * t) -
      (-3) * (2 ^ (r - 1) * y) * (2 ^ (r - 1) * y) = _
    ring
  have hnorm := congrArg (Zsqrtd.normMonoidHom (d := -3)) heq
  rw [map_pow] at hnorm
  change (⟨2 * u - v, v⟩ : Zsqrtd (-3)).norm ^ r =
    (⟨2 ^ (r - 1) * t, 2 ^ (r - 1) * y⟩ : Zsqrtd (-3)).norm at hnorm
  rw [hleft, hright, mul_pow] at hnorm
  have hpow : (4 : ℤ) ^ r = 4 * (2 ^ (r - 1)) ^ 2 := by
    have h₄ : (4 : ℤ) ^ (r - 1) = ((2 : ℤ) ^ (r - 1)) ^ 2 := by
      calc
        _ = ((2 : ℤ) ^ 2) ^ (r - 1) := by norm_num
        _ = _ := by rw [← pow_mul, Nat.mul_comm 2, pow_mul]
    calc
      _ = (4 : ℤ) ^ (r - 1) * 4 := by rw [← pow_succ, show r - 1 + 1 = r by omega]
      _ = _ := by rw [h₄, mul_comm]
  rw [hpow] at hnorm
  have hne : ((2 : ℤ) ^ (r - 1)) ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  calc
    _ = (4 * ((2 : ℤ) ^ (r - 1)) ^ 2) * b ^ r := hnorm.symm
    _ = _ := by ring

private theorem cubic_factors {r a b : ℕ} {t : ℤ} (hr : 2 ≤ r)
    (hab : a.Coprime b) (hb : ¬ 3 ∣ b)
    (heq : t ^ 2 + 3 * (3 ^ (r - 2) * (a : ℤ) ^ r) ^ 2 = 4 * (b : ℤ) ^ r) :
    ∃ x z : ℤ, x ≠ 0 ∧ z ≠ 0 ∧ IsCoprime x z ∧
      x ^ 3 + z ^ 3 = (3 * (a : ℤ) * (b : ℤ)) ^ r := by
  let y : ℤ := 3 ^ (r - 2) * (a : ℤ) ^ r
  change t ^ 2 + 3 * y ^ 2 = _ at heq
  have hmod : (t % 2) ^ 2 + 3 * (y % 2) ^ 2 ≡ 0 [ZMOD 2] := by
    calc
      _ ≡ t ^ 2 + 3 * y ^ 2 [ZMOD 2] :=
        ((Int.mod_modEq t 2).pow 2).add (Int.ModEq.refl _ |>.mul ((Int.mod_modEq y 2).pow 2))
      _ ≡ 0 [ZMOD 2] := by rw [heq]; exact Int.modEq_zero_iff_dvd.mpr ⟨2 * (b : ℤ) ^ r, by ring⟩
  have hparity : t % 2 = y % 2 := by
    have ht : t % 2 = 0 ∨ t % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases ht with ht | ht <;> rcases hy with hy | hy <;>
      first | omega | norm_num [Int.ModEq, ht, hy] at hmod
  let x : ℤ := (3 * y + t) / 2
  let z : ℤ := (3 * y - t) / 2
  have hx : 2 * x = 3 * y + t := by dsimp [x]; omega
  have hz : 2 * z = 3 * y - t := by dsimp [z]; omega
  have hsum : x + z = 3 * y := by omega
  have hdif : x - z = t := by omega
  have hproduct : x ^ 2 - x * z + z ^ 2 = 3 * (b : ℤ) ^ r := by
    nlinarith only [heq, congrArg (fun k : ℤ => k ^ 2) hsum,
      congrArg (fun k : ℤ => k ^ 2) hdif]
  have hbp : ¬ (3 : ℤ) ∣ (b : ℤ) ^ r := by
    exact fun h => hb (Nat.prime_three.dvd_of_dvd_pow (by exact_mod_cast h))
  have hcommon_three (hx₃ : (3 : ℤ) ∣ x) (hz₃ : (3 : ℤ) ∣ z) : False := by
    obtain ⟨j, hj⟩ := hx₃
    obtain ⟨k, hk⟩ := hz₃
    apply hbp
    refine ⟨j ^ 2 - j * k + k ^ 2, ?_⟩
    rw [hj, hk] at hproduct
    linarith
  have h3sum : (3 : ℤ) ∣ x + z := ⟨y, hsum⟩
  have hx₃ : ¬ (3 : ℤ) ∣ x := fun h => by
    apply hcommon_three h
    simpa using dvd_sub h3sum h
  have hz₃ : ¬ (3 : ℤ) ∣ z := fun h => by
    apply hcommon_three _ h
    simpa using dvd_sub h3sum h
  have hcop : IsCoprime x z := by
    rw [Int.isCoprime_iff_nat_coprime]
    by_contra h
    obtain ⟨p, hp, hpx, hpz⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hpx' := Int.natCast_dvd.mpr hpx
    have hpz' := Int.natCast_dvd.mpr hpz
    have hp₃ : p ≠ 3 := fun he => hx₃ (by simpa [he] using hpx')
    have hpnot₃ : ¬ p ∣ 3 := fun h => hp₃ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
    have hpa' : (p : ℤ) ∣ 3 * y := hsum ▸ dvd_add hpx' hpz'
    have hpa : p ∣ 3 * (3 ^ (r - 2) * a ^ r) := by
      dsimp [y] at hpa'
      exact_mod_cast hpa'
    have ha' := (hp.dvd_mul.mp hpa).resolve_left hpnot₃
    have ha := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp ha').resolve_left
      (fun hd => hpnot₃ (hp.dvd_of_dvd_pow hd)))
    have hpb' : (p : ℤ) ∣ 3 * (b : ℤ) ^ r := hproduct ▸
      dvd_add (dvd_sub (dvd_pow hpx' (by decide : 2 ≠ 0))
        (dvd_mul_of_dvd_left hpx' z)) (dvd_pow hpz' (by decide : 2 ≠ 0))
    have hpb : p ∣ 3 * b ^ r := by exact_mod_cast hpb'
    have hb' := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hpb).resolve_left hpnot₃)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, ha, hb'⟩) hab
  refine ⟨x, z, fun h => hx₃ (h.symm ▸ dvd_zero 3), fun h => hz₃ (h.symm ▸ dvd_zero 3), hcop, ?_⟩
  calc
    x ^ 3 + z ^ 3 = (x + z) * (x ^ 2 - x * z + z ^ 2) := by ring
    _ = (3 * (a : ℤ) * (b : ℤ)) ^ r := by
      rw [hsum, hproduct, mul_pow, mul_pow]
      dsimp [y]
      have h₃ : (3 : ℤ) ^ r = 3 ^ (r - 2) * 3 ^ 2 := by
        rw [← pow_add, show r - 2 + 2 = r by omega]
      rw [h₃]
      ring

-- The bounded range in the theorem of Chen and Siksek.
def H1 : Prop :=
  ∀ (r : ℕ) (x z c : ℤ), r.Prime → 7 ≤ r → r ≤ 10 ^ 9 →
    x ≠ 0 → z ≠ 0 → 0 < c → 3 ∣ c → IsCoprime x z → x ^ 3 + z ^ 3 ≠ c ^ r

-- The remaining prime exponents covered by Freitas's theorem.
def H2 : Prop :=
  ∀ (r : ℕ) (x z c : ℤ), r.Prime → 10 ^ 9 < r → r % 3 = 2 →
    x ≠ 0 → z ≠ 0 → 0 < c → 3 ∣ c → IsCoprime x z → x ^ 3 + z ^ 3 ≠ c ^ r

def H3 : Prop :=
  ∀ (r : ℕ) (x z c : ℤ), r.Prime → 10 ^ 9 < r → r % 3 = 1 →
    x ≠ 0 → z ≠ 0 → 0 < c → 3 ∣ c → IsCoprime x z → x ^ 3 + z ^ 3 ≠ c ^ r

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H3_R1.H2 := by
  intro h₁ h₂ h₃ r a b t u w hr hr₇ ha hb _ hab h3b _ _ _ _ heq hp
  let v : ℤ := 3 ^ (r - 2) * w
  have hv : (b : ℤ) = u ^ 2 - u * v + v ^ 2 := by
    rw [heq, show 2 * r - 4 = (r - 2) + (r - 2) by omega, pow_add]
    dsimp [v]
    ring
  have hn := norm_equation (by omega : 1 ≤ r) hv hp
  obtain ⟨x, z, hx, hz, hcop, hcubes⟩ := cubic_factors (by omega : 2 ≤ r) hab h3b hn
  have hc : 0 < 3 * (a : ℤ) * (b : ℤ) := by positivity
  have hd : (3 : ℤ) ∣ 3 * (a : ℤ) * (b : ℤ) := ⟨(a : ℤ) * (b : ℤ), by ring⟩
  by_cases hr₀ : r ≤ 10 ^ 9
  · exact h₁ r x z _ hr hr₇ hr₀ hx hz hc hd hcop hcubes
  have hn₃ : ¬ 3 ∣ r := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h
    omega
  have hc₃ : r % 3 = 2 ∨ r % 3 = 1 := by omega
  rcases hc₃ with h | h
  · exact h₂ r x z _ hr (by omega) h hx hz hc hd hcop hcubes
  · exact h₃ r x z _ hr (by omega) h hx hz hc hd hcop hcubes

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H3_R1_H2_R1
