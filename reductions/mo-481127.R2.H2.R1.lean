import OMAReductions.R_mo_481127_R2

-- Credit: @icypeppers
/-!
# A gap of 275 and two families of quartics for the primitive quintic

Negating all three coordinates if necessary gives x > z > y. Put
x = z + 15u and y = z - 10v using the congruences in the parent reduction.
After division by 150 the leading terms cancel, leaving a quartic in z.

Subtracting its value at u = v produces a factor D congruent to z^4 mod 5.
The diagonal value is 25v^2 B, where B is congruent to 2z^3 mod 5.
Primitivity makes both factors units modulo 5. Thus u and v are distinct
and the exponent of 5 in u - v is exactly two more than that in v^2.
In particular x - y = 15u + 10v is a multiple of 25 and at least 275.
The two remaining root problems have opposite leading signs.
-/

namespace OMA.R_mo_481127_R2_H2_R1

-- The next three private lemmas are from the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a940323db2da627117089ffd0895be86517d379/reductions/mo-481127.R2.lean#L15-L56 (via LTS Wiki)
private lemma fifth_mod_prime (p : ℕ) (hp : p.Prime) (hd : p - 1 ∣ 4) (a : ℤ) :
    a ^ 5 ≡ a [ZMOD (p : ℤ)] := by
  simpa using Int.ModEq.pow_eq_pow (x := 5) (y := 1) hp hd (by decide) (by decide) a

private lemma fifth_mod_twentyFive {x y : ℤ} (h : x ≡ y [ZMOD 5]) :
    x ^ 5 ≡ y ^ 5 [ZMOD 25] := by
  obtain ⟨k, hk⟩ := h.dvd
  have hy : y = x + 5 * k := by omega
  apply Int.modEq_iff_dvd.mpr
  refine ⟨k * (x ^ 4 + 10 * x ^ 3 * k + 50 * x ^ 2 * k ^ 2 +
    125 * x * k ^ 3 + 125 * k ^ 4), ?_⟩
  rw [hy]
  ring

private lemma solution_congruences {x y z : ℤ} (he : 2 * x ^ 5 + 3 * y ^ 5 = 5 * z ^ 5) :
    (x ≡ z [ZMOD 15]) ∧ (y ≡ z [ZMOD 10]) := by
  have f5 (a : ℤ) : a ^ 5 ≡ a [ZMOD 5] := fifth_mod_prime 5 (by decide) (by decide) a
  have hxz3 : x ≡ z [ZMOD 3] := by
    have hx := fifth_mod_prime 3 (by decide) (by decide) x
    have hz := fifth_mod_prime 3 (by decide) (by decide) z
    simp only [Int.ModEq] at hx hz ⊢
    omega
  have hyz2 : y ≡ z [ZMOD 2] := by
    have hy := fifth_mod_prime 2 (by decide) (by decide) y
    have hz := fifth_mod_prime 2 (by decide) (by decide) z
    simp only [Int.ModEq] at hy hz ⊢
    omega
  have hxy5 : x ≡ y [ZMOD 5] := by
    have hx := f5 x
    have hy := f5 y
    simp only [Int.ModEq] at hx hy ⊢
    omega
  have hxy25 := fifth_mod_twentyFive hxy5
  have hm : 5 * x ^ 5 ≡ 5 * z ^ 5 [ZMOD 25] := by
    rw [show (5 : ℤ) * x ^ 5 = 2 * x ^ 5 + 3 * x ^ 5 by ring, ← he]
    exact (Int.ModEq.refl _).add (hxy25.mul_left 3)
  have hp : x ^ 5 ≡ z ^ 5 [ZMOD 5] :=
    (Int.ModEq.mul_left_cancel_iff' (by decide : (5 : ℤ) ≠ 0)).mp hm
  have hxz5 := (f5 x).symm.trans (hp.trans (f5 z))
  have hyz5 := hxy5.symm.trans hxz5
  exact ⟨(Int.modEq_and_modEq_iff_modEq_mul (m := 3) (n := 5) (by decide)).mp ⟨hxz3, hxz5⟩,
    (Int.modEq_and_modEq_iff_modEq_mul (m := 2) (n := 5) (by decide)).mp ⟨hyz2, hyz5⟩⟩

/-- Exact divisibility at 5, including the case where 5 divides both parameters. -/
theorem lift_five (u v z : ℤ) (hv : 0 < v) (hz : ¬ 5 ∣ z)
    (he : 2 * (z + 15*u)^5 + 3 * (z - 10*v)^5 = 5 * z^5) :
    u ≠ v ∧ ∀ k : ℕ, (5 : ℤ)^(k+2) ∣ u-v ↔ (5 : ℤ)^k ∣ v^2 := by
  let D := z^4 + 5 * (6*(u+v)*z^3 + 90*(u^2+u*v+v^2)*z^2 +
    675*(u^3+u^2*v+u*v^2+v^3)*z + 2025*(u^4+u^3*v+u^2*v^2+u*v^3+v^4))
  let B := 2*z^3 + 5 * (2*v*z^2 + 35*v^2*z + 65*v^3)
  have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hd : ¬ 5 ∣ D := by
    intro h
    apply hz
    apply hp.dvd_of_dvd_pow (n := 4)
    dsimp only [D] at h
    omega
  have hb : ¬ 5 ∣ B := by
    intro h
    apply hz
    apply hp.dvd_of_dvd_pow (n := 3)
    dsimp only [B] at h
    omega
  have hprod : (u-v)*D = -(25*(v^2*B)) := by
    apply mul_left_cancel₀ (show (150 : ℤ) ≠ 0 by decide)
    dsimp only [D, B]
    linear_combination he
  constructor
  · intro huv
    have hB : B ≠ 0 := fun h => hb (h.symm ▸ dvd_zero (5 : ℤ))
    rw [huv, sub_self, zero_mul] at hprod
    exact (neg_ne_zero.mpr (mul_ne_zero (by decide : (25 : ℤ) ≠ 0)
      (mul_ne_zero (pow_ne_zero 2 hv.ne') hB))) hprod.symm
  · intro k
    calc
      _ ↔ (5 : ℤ)^(k+2) ∣ (u-v)*D :=
        ⟨fun h => dvd_mul_of_dvd_left h _, hp.pow_dvd_of_dvd_mul_right _ hd⟩
      _ ↔ (5 : ℤ)^k ∣ v^2*B := by
        rw [hprod, dvd_neg, show (5 : ℤ)^(k+2) = 25 * 5^k by rw [pow_add]; ring,
          Int.mul_dvd_mul_iff_left (by decide : (25 : ℤ) ≠ 0)]
      _ ↔ (5 : ℤ)^k ∣ v^2 :=
        ⟨hp.pow_dvd_of_dvd_mul_right _ hb, fun h => dvd_mul_of_dvd_left h _⟩

/-- Every oriented primitive solution off the diagonal has the stated larger gap. -/
theorem oriented_gap (x y z : ℤ) (hg : Int.gcd (Int.gcd x y) z = 1) (ho : y < x)
    (he : 2*x^5 + 3*y^5 = 5*z^5) :
    275 ≤ x-y ∧ 25 ∣ x-y ∧ ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ x = z + 15*u ∧ y = z - 10*v ∧
      ¬ 5 ∣ z ∧ (u + 25 ≤ v ∨ v + 25 ≤ u) ∧
      ∀ k : ℕ, (5 : ℤ)^(k+2) ∣ u-v ↔ (5 : ℤ)^k ∣ v^2 := by
  have mono : StrictMono (fun a : ℤ => a^5) := Odd.strictMono_pow (by decide : Odd (5 : ℕ))
  have hpow : y^5 < x^5 := mono ho
  have hyz : y < z := mono.lt_iff_lt.mp (by linarith only [he, hpow])
  have hzx : z < x := mono.lt_iff_lt.mp (by linarith only [he, hpow])
  obtain ⟨hx, hy⟩ := solution_congruences he
  obtain ⟨u, hu⟩ := hx.symm.dvd
  obtain ⟨v, hv⟩ := hy.dvd
  have hu' : 0 < u := by omega
  have hv' : 0 < v := by omega
  have ex : x = z + 15*u := by omega
  have ey : y = z - 10*v := by omega
  have hz : ¬ 5 ∣ z := by
    intro h
    have hxy := Int.dvd_coe_gcd (show (5 : ℤ) ∣ x by omega) (show (5 : ℤ) ∣ y by omega)
    have hbad := Int.dvd_coe_gcd hxy h
    rw [hg] at hbad
    norm_num at hbad
  rw [ex, ey] at he
  obtain ⟨hne, hl⟩ := lift_five u v z hv' hz he
  have h25 : (25 : ℤ) ∣ u-v := (hl 0).mpr (by simp)
  obtain ⟨t, ht⟩ := h25
  exact ⟨by omega, by omega, u, v, hu', hv', ex, ey, hz, by omega, hl⟩

/-- The quartic with negative leading coefficient. -/
def H1 : Prop :=
  ∀ u v z : ℤ, 0 < u → u + 25 ≤ v → ¬ 5 ∣ z →
    (∀ k : ℕ, (5 : ℤ)^(k+2) ∣ u-v ↔ (5 : ℤ)^k ∣ v^2) →
    (u-v)*z^4 + (30*u^2+20*v^2)*z^3 + (450*u^3-200*v^3)*z^2 +
      (3375*u^4+1000*v^4)*z + 10125*u^5-2000*v^5 ≠ 0

/-- The quartic with positive leading coefficient only needs negative roots tested. -/
def H2 : Prop :=
  ∀ u v z : ℤ, 0 < v → v + 25 ≤ u → ¬ 5 ∣ z → z < 0 →
    (∀ k : ℕ, (5 : ℤ)^(k+2) ∣ u-v ↔ (5 : ℤ)^k ∣ v^2) →
    (u-v)*z^4 + (30*u^2+20*v^2)*z^3 + (450*u^3-200*v^3)*z^2 +
      (3375*u^4+1000*v^4)*z + 10125*u^5-2000*v^5 ≠ 0

lemma ordered (h₁ : H1) (h₂ : H2) (x y z : ℤ)
    (hg : Int.gcd (Int.gcd x y) z = 1) (ho : y < x)
    (he : 2*x^5 + 3*y^5 = 5*z^5) : False := by
  obtain ⟨_, _, u, v, hu, hv, ex, ey, hz, hs, hl⟩ := oriented_gap x y z hg ho he
  rw [ex, ey] at he
  have hq : (u-v)*z^4 + (30*u^2+20*v^2)*z^3 + (450*u^3-200*v^3)*z^2 +
      (3375*u^4+1000*v^4)*z + 10125*u^5-2000*v^5 = 0 := by
    apply mul_left_cancel₀ (show (150 : ℤ) ≠ 0 by decide)
    linear_combination he
  rcases hs with h | h
  · exact h₁ u v z hu h hz hl hq
  · have hn : z < 0 := by
      by_contra! hz0
      have huv : 0 < u-v := by omega
      have h3 : 0 < 450*u^3-200*v^3 := by
        have hpow : v^3 < u^3 := (Odd.strictMono_pow (by decide : Odd (3 : ℕ))) (by omega)
        linarith [show 0 < v^3 by positivity]
      have h5 : 0 < 10125*u^5-2000*v^5 := by
        have hpow : v^5 < u^5 := (Odd.strictMono_pow (by decide : Odd (5 : ℕ))) (by omega)
        linarith [show 0 < v^5 by positivity]
      rw [add_sub_assoc] at hq
      exact (ne_of_gt (by positivity)) hq
    exact h₂ u v z hv h hz hn hl hq

theorem main : H1 → H2 → OMA.R_mo_481127_R2.H2 := by
  intro h₁ h₂ x y z hg _ hgap he
  rcases lt_or_gt_of_ne (show x ≠ y by rintro rfl; norm_num at hgap) with h | h
  · apply ordered h₁ h₂ (-x) (-y) (-z) _ (neg_lt_neg h)
    · linear_combination -he
    · simpa only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_neg] using hg
  · exact ordered h₁ h₂ x y z hg h he

end OMA.R_mo_481127_R2_H2_R1
