import OMAStatements.S_mo_140716

-- Reduction mo-140716.R1
-- Credit: @Coglizer

namespace OMA.R_mo_140716_R1

/-
Use the absolute values of (a+c)/(a-c) and (d+b)/(d-b).
For r/s in nonnegative rationals, use the positive integer
  s (5r⁴ + 10r²s² + s⁴) = ((r+s)⁵ - (r-s)⁵)/2.
This is the symmetric substitution in MathOverflow 140716, equations (3)-(4).
Changing representatives multiplies this expression by a rational fifth power.
Only the finitely many primes dividing the two values need be tested per pair.
The known solution gives (304/33, 823/1875).

For the reverse direction, take r = |a+c|, s = |a-c|, u = |d+b|, v = |d-b|.
The two weighted forms are exactly 16|a⁵-c⁵| and 32|d⁵-b⁵|. Each pair of
nonnegative parameters accounts for at most eight primitive tuples. Indeed
the two signed ratios determine (a,c) and (d,b) up to two scalars. Their
relative scale is unique by injectivity of fifth powers. Primitivity then
leaves only a common sign.
-/

/-- Infinitely many pairs match prime exponents modulo five, after weighting
the second value by two. Counting ratios excludes all repetitions by scaling. -/
def H1 : Prop :=
  {z : ℚ × ℚ | ∃ r s u v : ℕ, 0 < s ∧ 0 < v ∧ z = ((r : ℚ) / s, (u : ℚ) / v) ∧
    ∀ p : ℕ, p.Prime →
      (s * (5 * r ^ 4 + 10 * r ^ 2 * s ^ 2 + s ^ 4)).factorization p % 5 =
      (2 * v * (5 * u ^ 4 + 10 * u ^ 2 * v ^ 2 + v ^ 4)).factorization p % 5}.Infinite

/-- A general arithmetic lifting lemma for the comparison of prime exponents. -/
def H2 : Prop :=
  ∀ A B : ℕ, 0 < A → 0 < B →
    (∀ p : ℕ, p.Prime → A.factorization p % 5 = B.factorization p % 5) →
    ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ k ^ 5 * A = l ^ 5 * B

/-- Remove the joint content without changing either projective coordinate. -/
lemma primitive {a b c d : ℤ} (he : a ^ 5 + 2 * b ^ 5 = c ^ 5 + 2 * d ^ 5)
    (ha : a ≠ c) :
    ∃ t ∈ OMA.S_mo_140716.solutions,
      (((t.1 : ℚ) + t.2.2.1) / (t.1 - (t.2.2.1 : ℚ)),
       ((t.2.2.2 : ℚ) + t.2.1) / (t.2.2.2 - (t.2.1 : ℚ))) =
      (((a : ℚ) + c) / (a - (c : ℚ)), ((d : ℚ) + b) / (d - (b : ℚ))) := by
  let g := Nat.gcd (Int.gcd a b) (Int.gcd c d)
  have h₁ : (g : ℤ) ∣ (Int.gcd a b : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
  have h₂ : (g : ℤ) ∣ (Int.gcd c d : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
  obtain ⟨x, hx⟩ := h₁.trans (Int.gcd_dvd_left a b)
  obtain ⟨y, hy⟩ := h₁.trans (Int.gcd_dvd_right a b)
  obtain ⟨z, hz⟩ := h₂.trans (Int.gcd_dvd_left c d)
  obtain ⟨w, hw⟩ := h₂.trans (Int.gcd_dvd_right c d)
  have hg : (g : ℤ) ≠ 0 := by
    intro h
    exact ha (by rw [hx, hz, h, zero_mul, zero_mul])
  have hxz : x ≠ z := fun h => ha (by rw [hx, hz, h])
  have hcop : Nat.gcd (Int.gcd x y) (Int.gcd z w) = 1 := by
    apply mul_left_cancel₀ (show g ≠ 0 by exact_mod_cast hg)
    have h : Nat.gcd (Int.gcd a b) (Int.gcd c d) = g := rfl
    rw [hx, hy, hz, hw, Int.gcd_mul_left, Int.gcd_mul_left, Int.natAbs_natCast,
        Nat.gcd_mul_left] at h
    exact h.trans (mul_one g).symm
  refine ⟨(x,y,z,w), ⟨?_, ?_, ?_⟩, ?_⟩
  · change x ^ 5 + 2 * y ^ 5 = z ^ 5 + 2 * w ^ 5
    apply mul_left_cancel₀ (pow_ne_zero 5 hg)
    rw [hx, hy, hz, hw] at he
    linear_combination he
  · exact fun h => hxz (congrArg Prod.fst h)
  · rw [Int.gcd_natCast_natCast]
    exact hcop
  · dsimp only
    rw [hx, hy, hz, hw]
    push_cast
    have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg
    rw [Prod.mk.injEq]
    constructor <;> rw [← mul_add, ← mul_sub, mul_div_mul_left _ _ hgq]

lemma recover_ratio (k r s : ℕ) (hk : 0 < k) (hs : 0 < s) :
    ((k : ℚ) * (r + (s : ℚ)) + k * (r - (s : ℚ))) /
      (k * (r + (s : ℚ)) - k * (r - (s : ℚ))) = (r : ℚ) / s := by
  rw [show (k : ℚ) * (r + (s : ℚ)) - k * (r - (s : ℚ)) = 2 * k * s by ring]
  field_simp
  ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_140716.main := by
  intro hits lift
  apply Set.Infinite.of_image (fun t : ℤ × ℤ × ℤ × ℤ =>
    (((t.1 : ℚ) + t.2.2.1) / (t.1 - (t.2.2.1 : ℚ)),
     ((t.2.2.2 : ℚ) + t.2.1) / (t.2.2.2 - (t.2.1 : ℚ))))
  refine Set.Infinite.mono ?_ hits
  rintro _ ⟨r, s, u, v, hs, hv, rfl, hp⟩
  obtain ⟨k, l, hk, hl, hkl⟩ := lift
    (s * (5 * r ^ 4 + 10 * r ^ 2 * s ^ 2 + s ^ 4))
    (2 * v * (5 * u ^ 4 + 10 * u ^ 2 * v ^ 2 + v ^ 4))
    (by positivity) (by positivity) hp
  let a : ℤ := k * ((r : ℤ) + s)
  let c : ℤ := k * ((r : ℤ) - s)
  let d : ℤ := l * ((u : ℤ) + v)
  let b : ℤ := l * ((u : ℤ) - v)
  have ha : a - c = 2 * (k : ℤ) * s := by unfold a c; ring
  have he : a ^ 5 + 2 * b ^ 5 = c ^ 5 + 2 * d ^ 5 := by
    have h := congrArg (fun m : ℕ => (m : ℤ)) hkl
    push_cast at h
    unfold a b c d
    linear_combination 2 * h
  obtain ⟨t, ht, ht'⟩ := primitive he (sub_ne_zero.mp (ha.trans_ne (by positivity)))
  refine ⟨t, ht, ht'.trans ?_⟩
  unfold a b c d
  push_cast
  exact Prod.ext (recover_ratio k r s hk hs) (recover_ratio l u v hl hv)

end OMA.R_mo_140716_R1
