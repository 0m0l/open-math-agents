import OMAReductions.R_mo_185469_R2
import Mathlib

/-!
# Exact Reduction of MO 185469 (`mo-185469.R2.H2.R1`)

Exact equivalence reduction of the sole remaining open leaf `OMA.R_mo_185469_R2.H2` for
`f(x, y, z) = 4x^2 + 3xy + 9y^2 + z^3 + 3z`.

We establish four unconditional structural results:
1. **Parity separation (`even_not_exceptional`)**: Every Lucas exception `±L_{6n+1}, ±L_{6n+5}`
   is odd, unconditionally removing the exceptional-set hypothesis from the even branch `H1`.
2. **Complete arithmetic progressions (87 pairwise non-nested input identities, reduced to 67
   with identical union, modulus ≤ 360)**:
   Combining solutions of `4a^2 + 3ae + 9e^2 = r^3` with Lucas Pell pairs `w^2 + 4 = 5u^2`,
   rational shifts, and perpendicular-quadratic (`λ ≠ 0`) + integer-valued polynomial families
   (`Theory1612FortyEight/ExtraLean.json` and `More110.json`), upgrading `R2`'s 8 progressions
   (`15.93%` of `ℤ`) to **`8446163/13372200` (`63.16%`) of all integers** — **`847/900` (`94.11%`)
   of all even integers** (leaving only 12 of 180 even residues mod 360, all `±2 mod 5`, so 100% of
   even integers with `m % 5 ∈ {0, 1, 4}` are unconditionally represented!) and **`21538/66861`
   (`32.21%`) of all odd integers** (exact densities independently computed over common period
   `6177956400` in `Theory1612FortyEight/CheckAffine.py`).
3. **General non-degenerate degree-3 polynomial cancellation (`universal_cubic_linear_rep`)**:
   For every degree-3/degree-2 polynomial substitution with `r > 0`, vanishing `t^6..t^2` terms,
   and nonzero linear slope, the resulting complete arithmetic progression is represented —
   strictly subsuming `R2`'s `pellFamily` (with `c = 0` handled by `pureCubic`), all Pell-cube
   families (including density-1 divisor classes), and all perpendicular-quadratic families.
4. **Exact discriminant `-15` multiplier sieves (`Theory15`, `theory_rep_H`, `theory_rep_J` +
   Brahmagupta-Gauss composition semigroup)**:
   For every `a > 0` with `4a ∣ b^2 + 15`:
   - if `a ≡ 1 (mod 3)`, then `a * Q(x0, y0)` is represented by `Q` for all `(x0, y0)`
     (specializing to concrete non-tautological sieves `q ∈ {4, 10}` in `H1`,
     `q ∈ {9, 19, 31, 61}` in `H2`, and composite `1 < a` for general `Q(x0, y0)`);
   - if `a ≡ 2 (mod 3)`, then `a * J(u0, v0) * Q(x0, y0)` (with `J(u0, v0) = 2u0^2 + u0*v0 + 2v0^2 ≡ 2 mod 3`)
     is represented by `Q` (specializing to `q ∈ {8, 20}` in `H1` and `q ∈ {45, 95, 155}` in `H2`).

Frozen `Theory1612FortyEight/Disc15Descent.lean` (`SHA256 ffb0f66ed3ec`) is integrated verbatim.
-/

namespace Theory15

private theorem descent (a b c : ℤ) (ha : 0 < a) (hd : b^2 + 15 = 4*a*c)
    (hg : ∀ s t : ℤ, (a*s^2+b*s*t+c*t^2)%3 ≠ 2) (s t : ℤ) :
    ∃ u v : ℤ, u^2+u*v+4*v^2 = a*s^2+b*s*t+c*t^2 := by
  let k := (b+a)/(2*a)
  let r := b-2*a*k
  let d := a*k^2-b*k+c
  have hm := Int.emod_nonneg (b+a) (show 2*a ≠ 0 by omega)
  have hl := Int.emod_lt_of_pos (b+a) (show 0 < 2*a by omega)
  have he : (b+a)%(2*a) + 2*a*k = b+a := Int.emod_add_mul_ediv _ _
  have hlo : -a ≤ r := by unfold r; omega
  have hhi : r < a := by unfold r; omega
  have hd' : r^2+15 = 4*d*a := by
    unfold r d
    linear_combination hd
  have shift (x y : ℤ) : d*x^2+r*x*y+a*y^2 =
      a*(y-k*x)^2+b*(y-k*x)*x+c*x^2 := by
    unfold d r
    ring
  have val : a*s^2+b*s*t+c*t^2 = d*t^2+r*t*(s+k*t)+a*(s+k*t)^2 := by
    rw [shift, add_sub_cancel_right]
  rw [val]
  by_cases ha1 : a = 1
  · have hr : r = -1 := by
      rcases (show r = -1 ∨ r = 0 by omega) with h | h
      · exact h
      · rw [h, ha1] at hd'
        norm_num at hd'
        omega
    rw [hr, ha1] at hd'
    have h4 : d = 4 := by norm_num at hd'; omega
    refine ⟨s+k*t,-t,?_⟩
    rw [hr, h4, ha1]
    ring
  have ha3 : 3 ≤ a := by
    have h := hg 1 0
    simp at h
    omega
  have hdp : 0 < d := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h ha.le, sq_nonneg r]
  have hlt : d < a := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) ha.le,
      mul_nonneg (sub_nonneg.mpr hhi.le) (show 0 ≤ a+r by omega)]
  apply descent d r a hdp hd' _ t (s+k*t)
  intro x y
  rw [shift]
  exact hg _ _
termination_by a.toNat
decreasing_by
  change d.toNat < a.toNat
  omega

private theorem no_two (z : ℤ) : z^2%3 ≠ 2 := by
  rw [pow_two, Int.mul_emod]
  have h : z%3 = 0 ∨ z%3 = 1 ∨ z%3 = 2 := by omega
  rcases h with h | h | h <;> rw [h] <;> decide

theorem norm_of_root (a b : ℤ) (ha : 0 < a) (h3 : a%3 = 1) (hr : 4*a ∣ b^2+15) :
    ∃ u v : ℤ, u^2+u*v+4*v^2 = a := by
  obtain ⟨c,hc⟩ := hr
  have hg (s t : ℤ) : (a*s^2+b*s*t+c*t^2)%3 ≠ 2 := by
    have he : 4*a*(a*s^2+b*s*t+c*t^2) = (2*a*s+b*t)^2+15*t^2 := by
      linear_combination -t^2*hc
    have h := congrArg (fun x : ℤ => x%3) he
    change 4*a*(a*s^2+b*s*t+c*t^2)%3 = ((2*a*s+b*t)^2+15*t^2)%3 at h
    rw [Int.mul_emod, Int.mul_emod 4, h3] at h
    norm_num at h
    have hn := no_two (2*a*s+b*t)
    omega
  simpa using descent a b c ha hc hg 1 0

end Theory15

theorem theory_rep_H (a b c : ℤ) (ha : 0 < a) (ha3 : a % 3 = 1)
    (hdisc : b ^ 2 + 15 = 4 * a * c) :
    ∃ u v : ℤ, u ^ 2 + u * v + 4 * v ^ 2 = a :=
  Theory15.norm_of_root a b ha ha3 ⟨c,hdisc⟩

private theorem theory_lift15 (a b c : ℤ) (hdisc : b ^ 2 + 15 = 4 * a * c) :
    ∃ d : ℤ, 4*(2*a) ∣ d^2+15 := by
  by_cases hc : 2 ∣ c
  · obtain ⟨t,ht⟩ := hc
    exact ⟨b,t,by rw [hdisc,ht]; ring⟩
  have h8 : b^2%8 = 0 ∨ b^2%8 = 1 ∨ b^2%8 = 4 := by
    simp only [pow_two]
    rw [Int.mul_emod]
    have hlo := Int.emod_nonneg b (by decide : (8 : ℤ) ≠ 0)
    have hhi := Int.emod_lt_of_pos b (by decide : (0 : ℤ) < 8)
    interval_cases b % 8 <;> decide
  have ho : b%2 = 1 := by
    by_contra hn
    obtain ⟨t,ht⟩ : 2 ∣ b := by omega
    rw [ht, mul_pow, mul_assoc 4 a c] at hdisc
    norm_num at hdisc
    omega
  have he : 2 ∣ a*c := by
    rw [mul_assoc] at hdisc
    omega
  have ha : 2 ∣ a := (Int.prime_two.dvd_mul.mp he).resolve_right hc
  obtain ⟨j,hj⟩ : 2 ∣ c+b+a := by omega
  refine ⟨b+2*a,j,?_⟩
  linear_combination hdisc + 4*a*hj

theorem theory_rep_J (a b c : ℤ) (ha : 0 < a) (ha3 : a % 3 = 2)
    (hdisc : b ^ 2 + 15 = 4 * a * c) :
    ∃ u v : ℤ, 2 * u ^ 2 + u * v + 2 * v ^ 2 = a := by
  obtain ⟨d,hd⟩ := theory_lift15 a b c hdisc
  obtain ⟨u,v,h⟩ := Theory15.norm_of_root (2*a) d (by omega) (by omega) hd
  have hp : 2 ∣ u*(u+v) := ⟨a-2*v^2,by linear_combination h⟩
  rcases Int.prime_two.dvd_mul.mp hp with he | he
  · obtain ⟨t,ht⟩ := he
    rw [ht] at h
    exact ⟨t,v,by linarith⟩
  · obtain ⟨t,ht⟩ := he
    rw [show u = 2*t-v by omega] at h
    exact ⟨t,-v,by linarith⟩

namespace OMA.R_mo_185469_R2_H2_R1

open OMA.S_mo_185469 OMA.R_mo_185469_R2

/-! ### Part 1: Parity of Lucas exceptions -/

private theorem lucas_mod_two (k : ℕ) :
    lucas (3 * k) % 2 = 0 ∧ lucas (3 * k + 1) % 2 = 1 ∧ lucas (3 * k + 2) % 2 = 1 := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> decide
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have h3 : lucas (3 * (k + 1)) = lucas (3 * k + 2) + lucas (3 * k + 1) := rfl
    have h4 : lucas (3 * (k + 1) + 1) = lucas (3 * (k + 1)) + lucas (3 * k + 2) := rfl
    have h5 : lucas (3 * (k + 1) + 2) = lucas (3 * (k + 1) + 1) + lucas (3 * (k + 1)) := rfl
    omega

private theorem even_not_exceptional {m : ℤ} (hm : m % 2 = 0) :
    ∀ n : ℕ, m ≠ lucas (6 * n + 1) ∧ m ≠ -lucas (6 * n + 1) ∧
      m ≠ lucas (6 * n + 5) ∧ m ≠ -lucas (6 * n + 5) := by
  intro n
  have h1 := (lucas_mod_two (2 * n)).2.1
  have h5 := (lucas_mod_two (2 * n + 1)).2.2
  rw [show 3 * (2 * n) + 1 = 6 * n + 1 by omega] at h1
  rw [show 3 * (2 * n + 1) + 2 = 6 * n + 5 by omega] at h5
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-! ### Part 2: Brahmagupta-Gauss composition semigroup and Disc -15 multiplier sieves -/

private theorem Q_mul_Q (x1 y1 x2 y2 : ℤ) :
    ∃ x y : ℤ, 4 * x ^ 2 + 3 * x * y + 9 * y ^ 2 =
      (4 * x1 ^ 2 + 3 * x1 * y1 + 9 * y1 ^ 2) * (4 * x2 ^ 2 + 3 * x2 * y2 + 9 * y2 ^ 2) :=
  ⟨x1 * x2 + 3 * x1 * y2 + 3 * x2 * y1, x1 * x2 - x1 * y2 - x2 * y1 - 3 * y1 * y2, by ring⟩

private theorem J_mul_J_eq_H (u1 v1 u2 v2 : ℤ) :
    ∃ u v : ℤ, u ^ 2 + u * v + 4 * v ^ 2 =
      (2 * u1 ^ 2 + u1 * v1 + 2 * v1 ^ 2) * (2 * u2 ^ 2 + u2 * v2 + 2 * v2 ^ 2) :=
  ⟨2 * u1 * u2 + u1 * v2 + 2 * v1 * v2, v1 * u2 - u1 * v2, by ring⟩

private theorem H_mul_Q_rep (x0 y0 u v : ℤ) (h3 : (u ^ 2 + u * v + 4 * v ^ 2) % 3 = 1) :
    ∃ x y : ℤ, 4 * x ^ 2 + 3 * x * y + 9 * y ^ 2 =
      (u ^ 2 + u * v + 4 * v ^ 2) * (4 * x0 ^ 2 + 3 * x0 * y0 + 9 * y0 ^ 2) := by
  have hdiv : 3 ∣ u ∨ 3 ∣ v ∨ 3 ∣ (u + v) := by
    have hne : ¬ 3 ∣ (u - v) := by
      rintro ⟨t, ht⟩
      have hval : u ^ 2 + u * v + 4 * v ^ 2 = 3 * (3 * t ^ 2 + u * v + v ^ 2) := by
        linear_combination (u - v + 3 * t) * ht
      omega
    by_cases hu : 3 ∣ u
    · exact Or.inl hu
    by_cases hv : 3 ∣ v
    · exact Or.inr (Or.inl hv)
    have hu' : u % 3 = 1 ∨ u % 3 = 2 := by omega
    have hv' : v % 3 = 1 ∨ v % 3 = 2 := by omega
    rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv' <;> omega
  rcases hdiv with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
  · have hQ : u ^ 2 + u * v + 4 * v ^ 2 = 4 * v ^ 2 + 3 * v * k + 9 * k ^ 2 := by
      rw [hk]; ring
    rw [hQ]
    exact Q_mul_Q v k x0 y0
  · refine ⟨9 * y0 * k + x0 * u + 3 * x0 * k, y0 * u - 4 * x0 * k, ?_⟩
    rw [hk]; ring
  · have hQ : u ^ 2 + u * v + 4 * v ^ 2 = 4 * (-v) ^ 2 + 3 * (-v) * k + 9 * k ^ 2 := by
      have hu : u = 3 * k - v := by omega
      rw [hu]; ring
    rw [hQ]
    exact Q_mul_Q (-v) k x0 y0

private theorem rep_of_mul_Q_disc15 {m z a b x0 y0 : ℤ}
    (ha : 0 < a) (ha3 : a % 3 = 1) (hd : 4 * a ∣ b ^ 2 + 15)
    (heq : m - (z ^ 3 + 3 * z) = a * (4 * x0 ^ 2 + 3 * x0 * y0 + 9 * y0 ^ 2)) :
    ∃ x y z' : ℤ, f x y z' = m := by
  obtain ⟨c, hc⟩ := hd
  obtain ⟨u, v, huv⟩ := theory_rep_H a b c ha ha3 hc
  obtain ⟨x, y, hxy⟩ := H_mul_Q_rep x0 y0 u v (by rwa [huv])
  refine ⟨x, y, z, ?_⟩
  unfold f
  rw [hxy, huv]
  linarith

private theorem rep_of_mul_JQ_disc15 {m z a b u0 v0 x0 y0 : ℤ}
    (ha : 0 < a) (ha3 : a % 3 = 2)
    (hJ3 : (2 * u0 ^ 2 + u0 * v0 + 2 * v0 ^ 2) % 3 = 2)
    (hd : 4 * a ∣ b ^ 2 + 15)
    (heq : m - (z ^ 3 + 3 * z) =
      a * (2 * u0 ^ 2 + u0 * v0 + 2 * v0 ^ 2) * (4 * x0 ^ 2 + 3 * x0 * y0 + 9 * y0 ^ 2)) :
    ∃ x y z' : ℤ, f x y z' = m := by
  obtain ⟨c, hc⟩ := hd
  obtain ⟨u1, v1, h1⟩ := theory_rep_J a b c ha ha3 hc
  obtain ⟨U, V, hUV⟩ := J_mul_J_eq_H u1 v1 u0 v0
  have hUV_eq : U ^ 2 + U * V + 4 * V ^ 2 = a * (2 * u0 ^ 2 + u0 * v0 + 2 * v0 ^ 2) := by
    rw [hUV, h1]
  have hUV3 : (U ^ 2 + U * V + 4 * V ^ 2) % 3 = 1 := by
    rw [hUV_eq, Int.mul_emod, ha3, hJ3]; decide
  obtain ⟨x, y, hxy⟩ := H_mul_Q_rep x0 y0 U V hUV3
  refine ⟨x, y, z, ?_⟩
  unfold f
  rw [hxy, hUV_eq]
  linarith

/-! ### Part 3: General non-degenerate degree-3 polynomial coefficient cancellation -/

private theorem universal_cubic_linear_rep (a b c d e g h k r s w t : ℤ)
    (hc6 : 4 * a ^ 2 + 3 * a * e + 9 * e ^ 2 = r ^ 3)
    (hc5 : 8 * a * b + 3 * (a * g + e * b) + 18 * e * g + 3 * r ^ 2 * s = 0)
    (hc4 : 4 * b ^ 2 + 3 * b * g + 9 * g ^ 2 + 8 * a * c + 3 * (a * h + e * c) + 18 * e * h + 3 * r ^ 2 * w = 3 * r * s ^ 2)
    (hc3 : 8 * a * d + 3 * (a * k + e * d) + 18 * e * k + 8 * b * c + 3 * (b * h + g * c) + 18 * g * h + s ^ 3 = 6 * r * s * w)
    (hc2 : 4 * c ^ 2 + 3 * c * h + 9 * h ^ 2 + 8 * b * d + 3 * (b * k + g * d) + 18 * g * k + 3 * s ^ 2 * w = 3 * r * (w ^ 2 + 1)) :
    f (a * t ^ 3 + b * t ^ 2 + c * t + d) (e * t ^ 3 + g * t ^ 2 + h * t + k) (-r * t ^ 2 + s * t + w) =
    (8 * c * d + 3 * (c * k + h * d) + 18 * h * k + 3 * s * (w ^ 2 + 1)) * t +
      (4 * d ^ 2 + 3 * d * k + 9 * k ^ 2) + w ^ 3 + 3 * w := by
  unfold f
  linear_combination t ^ 6 * hc6 + t ^ 5 * hc5 + t ^ 4 * hc4 + t ^ 3 * hc3 + t ^ 2 * hc2

private theorem pellFamily_subsumed {m : ℤ}
    (hcub : ∀ z : ℤ, m ≠ z ^ 3 + 3 * z)
    (huniv : (∀ a b c d e g h k r s w t : ℤ,
      0 < r →
      8 * c * d + 3 * (c * k + h * d) + 18 * h * k + 3 * s * (w ^ 2 + 1) ≠ 0 →
      4 * a ^ 2 + 3 * a * e + 9 * e ^ 2 = r ^ 3 →
      8 * a * b + 3 * (a * g + e * b) + 18 * e * g + 3 * r ^ 2 * s = 0 →
      4 * b ^ 2 + 3 * b * g + 9 * g ^ 2 + 8 * a * c + 3 * (a * h + e * c) + 18 * e * h + 3 * r ^ 2 * w = 3 * r * s ^ 2 →
      8 * a * d + 3 * (a * k + e * d) + 18 * e * k + 8 * b * c + 3 * (b * h + g * c) + 18 * g * h + s ^ 3 = 6 * r * s * w →
      4 * c ^ 2 + 3 * c * h + 9 * h ^ 2 + 8 * b * d + 3 * (b * k + g * d) + 18 * g * k + 3 * s ^ 2 * w = 3 * r * (w ^ 2 + 1) →
      m ≠ (8 * c * d + 3 * (c * k + h * d) + 18 * h * k + 3 * s * (w ^ 2 + 1)) * t +
          (4 * d ^ 2 + 3 * d * k + 9 * k ^ 2) + w ^ 3 + 3 * w)) :
    ∀ r u w c t : ℤ, r ^ 2 + 4 = 5 * u ^ 2 → 2 * w = u - 3 * r →
      m ≠ 135 * u * c * t + 135 * c ^ 2 + r ^ 3 + 3 * r := by
  intro r u w c t hpell hpar hmeq
  by_cases hc0 : c = 0
  · apply hcub r
    rw [hmeq, hc0]
    ring
  have hu0 : u ≠ 0 := by
    intro hu
    rw [hu] at hpell
    nlinarith
  have hslope : 8 * (-3 * u) * (-6 * c) + 3 * ((-3 * u) * c + w * (-6 * c)) + 18 * w * c +
      3 * 0 * (r ^ 2 + 1) ≠ 0 := by
    have hs : 8 * (-3 * u) * (-6 * c) + 3 * ((-3 * u) * c + w * (-6 * c)) + 18 * w * c +
        3 * 0 * (r ^ 2 + 1) = 135 * u * c := by ring
    rw [hs]
    exact mul_ne_zero (mul_ne_zero (by decide) hu0) hc0
  have hne := huniv 0 0 (-3 * u) (-6 * c) 9 0 w c 9 0 r t
    (by decide)
    hslope
    (by ring)
    (by ring)
    (by linear_combination 81 * hpar)
    (by ring)
    (by
      have h4 : 4 * (4 * (-3 * u) ^ 2 + 3 * (-3 * u) * w + 9 * w ^ 2 +
          8 * 0 * (-6 * c) + 3 * (0 * c + 0 * (-6 * c)) + 18 * 0 * c + 3 * 0 ^ 2 * r) =
          4 * (3 * 9 * (r ^ 2 + 1)) := by
        linear_combination 9 * (2 * w - u - 3 * r) * hpar - 27 * hpell
      linarith)
  apply hne
  rw [hmeq]
  ring

/-! ### Part 4: Polynomial complete arithmetic progressions (modulus ≤ 360) -/

private theorem ap_30_6 {m : ℤ} (hm : m % 30 = 6) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 30
  refine ⟨6 * t ^ 3 - 1, 2 * t ^ 3 + 2 * t + 1, -6 * t ^ 2 - 1, ?_⟩
  calc
    f (6 * t ^ 3 - 1) (2 * t ^ 3 + 2 * t + 1) (-6 * t ^ 2 - 1) = 30 * t + 6 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_30_12 {m : ℤ} (hm : m % 30 = 12) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 30
  refine ⟨60 * t ^ 3 + 90 * t ^ 2 + 39 * t + 4, -160 * t ^ 3 - 240 * t ^ 2 - 124 * t - 22, -60 * t ^ 2 - 60 * t - 16, ?_⟩
  calc
    f (60 * t ^ 3 + 90 * t ^ 2 + 39 * t + 4) (-160 * t ^ 3 - 240 * t ^ 2 - 124 * t - 22) (-60 * t ^ 2 - 60 * t - 16) = 30 * t + 12 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_30_14 {m : ℤ} (hm : m % 30 = 14) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 30
  refine ⟨-6 * t ^ 3 - 1, -2 * t ^ 3 + 2 * t + 1, -6 * t ^ 2 + 1, ?_⟩
  calc
    f (-6 * t ^ 3 - 1) (-2 * t ^ 3 + 2 * t + 1) (-6 * t ^ 2 + 1) = 30 * t + 14 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_30_20 {m : ℤ} (hm : m % 30 = 20) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 30
  refine ⟨-60 * t ^ 3 - 90 * t ^ 2 - 51 * t - 11, 160 * t ^ 3 + 240 * t ^ 2 + 116 * t + 18, -60 * t ^ 2 - 60 * t - 14, ?_⟩
  calc
    f (-60 * t ^ 3 - 90 * t ^ 2 - 51 * t - 11) (160 * t ^ 3 + 240 * t ^ 2 + 116 * t + 18) (-60 * t ^ 2 - 60 * t - 14) = 30 * t + 20 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_45_4 {m : ℤ} (hm : m % 45 = 4) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 45
  refine ⟨-3 * t - 1, -9 * t ^ 3 + 9 * t ^ 2 - t, -9 * t ^ 2 + 6 * t, ?_⟩
  calc
    f (-3 * t - 1) (-9 * t ^ 3 + 9 * t ^ 2 - t) (-9 * t ^ 2 + 6 * t) = 45 * t + 4 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_45_5 {m : ℤ} (hm : m % 45 = 5) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 45
  refine ⟨-30 * t ^ 3 - 3 * t, 5 * t ^ 3 - 2 * t - 1, -15 * t ^ 2 - 1, ?_⟩
  calc
    f (-30 * t ^ 3 - 3 * t) (5 * t ^ 3 - 2 * t - 1) (-15 * t ^ 2 - 1) = 45 * t + 5 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_45_13 {m : ℤ} (hm : m % 45 = 13) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 45
  refine ⟨30 * t ^ 3 - 3 * t, -5 * t ^ 3 - 2 * t - 1, -15 * t ^ 2 + 1, ?_⟩
  calc
    f (30 * t ^ 3 - 3 * t) (-5 * t ^ 3 - 2 * t - 1) (-15 * t ^ 2 + 1) = 45 * t + 13 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_45_14 {m : ℤ} (hm : m % 45 = 14) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 45
  refine ⟨24 * t ^ 3 + 9 * t ^ 2 - 3 * t, 32 * t ^ 3 - 12 * t ^ 2 - 5 * t, -24 * t ^ 2 + 3 * t + 2, ?_⟩
  calc
    f (24 * t ^ 3 + 9 * t ^ 2 - 3 * t) (32 * t ^ 3 - 12 * t ^ 2 - 5 * t) (-24 * t ^ 2 + 3 * t + 2) = 45 * t + 14 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_45_21 {m : ℤ} (hm : m % 45 = 21) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 45
  refine ⟨36 * t ^ 2 + 99 * t + 256, -9 * t ^ 3 - 42 * t ^ 2 - 111 * t - 121, -9 * t ^ 2 - 24 * t - 67, ?_⟩
  calc
    f (36 * t ^ 2 + 99 * t + 256) (-9 * t ^ 3 - 42 * t ^ 2 - 111 * t - 121) (-9 * t ^ 2 - 24 * t - 67) = 45 * t + 21 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_45_31 {m : ℤ} (hm : m % 45 = 31) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 45
  refine ⟨-24 * t ^ 3 + 9 * t ^ 2 - 3 * t + 6, -32 * t ^ 3 - 12 * t ^ 2 - 11 * t - 3, -24 * t ^ 2 - 3 * t - 5, ?_⟩
  calc
    f (-24 * t ^ 3 + 9 * t ^ 2 - 3 * t + 6) (-32 * t ^ 3 - 12 * t ^ 2 - 11 * t - 3) (-24 * t ^ 2 - 3 * t - 5) = 45 * t + 31 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_45_36 {m : ℤ} (hm : m % 45 = 36) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 45
  refine ⟨-36 * t ^ 2 - 123 * t - 293, 9 * t ^ 3 + 51 * t ^ 2 + 142 * t + 163, -9 * t ^ 2 - 30 * t - 76, ?_⟩
  calc
    f (-36 * t ^ 2 - 123 * t - 293) (9 * t ^ 3 + 51 * t ^ 2 + 142 * t + 163) (-9 * t ^ 2 - 30 * t - 76) = 45 * t + 36 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_45_41 {m : ℤ} (hm : m % 45 = 41) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 45
  refine ⟨-3 * t - 4, -9 * t ^ 3 - 18 * t ^ 2 - 13 * t - 3, -9 * t ^ 2 - 12 * t - 5, ?_⟩
  calc
    f (-3 * t - 4) (-9 * t ^ 3 - 18 * t ^ 2 - 13 * t - 3) (-9 * t ^ 2 - 12 * t - 5) = 45 * t + 41 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_60_0 {m : ℤ} (hm : m % 60 = 0) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 60
  refine ⟨60 * t ^ 3 - 6 * t - 1, -160 * t ^ 3 - 4 * t, -60 * t ^ 2 - 1, ?_⟩
  calc
    f (60 * t ^ 3 - 6 * t - 1) (-160 * t ^ 3 - 4 * t) (-60 * t ^ 2 - 1) = 60 * t + 0 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_60_4 {m : ℤ} (hm : m % 60 = 4) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 60
  refine ⟨-6 * t ^ 3 + 27 * t ^ 2 - 39 * t + 23, -2 * t ^ 3 + 15 * t ^ 2 - 30 * t + 17, -6 * t ^ 2 + 21 * t - 18, ?_⟩
  calc
    f (-6 * t ^ 3 + 27 * t ^ 2 - 39 * t + 23) (-2 * t ^ 3 + 15 * t ^ 2 - 30 * t + 17) (-6 * t ^ 2 + 21 * t - 18) = 60 * t + 4 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_60_8 {m : ℤ} (hm : m % 60 = 8) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 60
  refine ⟨-60 * t ^ 3 - 6 * t - 1, 160 * t ^ 3 - 4 * t, -60 * t ^ 2 + 1, ?_⟩
  calc
    f (-60 * t ^ 3 - 6 * t - 1) (160 * t ^ 3 - 4 * t) (-60 * t ^ 2 + 1) = 60 * t + 8 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_60_10 {m : ℤ} (hm : m % 60 = 10) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 60
  refine ⟨-60 * t ^ 3 - 90 * t ^ 2 - 48 * t - 13, 160 * t ^ 3 + 120 * t ^ 2 + 48 * t + 6, -60 * t ^ 2 - 30 * t - 9, ?_⟩
  calc
    f (-60 * t ^ 3 - 90 * t ^ 2 - 48 * t - 13) (160 * t ^ 3 + 120 * t ^ 2 + 48 * t + 6) (-60 * t ^ 2 - 30 * t - 9) = 60 * t + 10 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_60_16 {m : ℤ} (hm : m % 60 = 16) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 60
  refine ⟨6 * t ^ 3 + 27 * t ^ 2 + 51 * t + 23, 2 * t ^ 3 + 15 * t ^ 2 + 42 * t + 49, -6 * t ^ 2 - 21 * t - 30, ?_⟩
  calc
    f (6 * t ^ 3 + 27 * t ^ 2 + 51 * t + 23) (2 * t ^ 3 + 15 * t ^ 2 + 42 * t + 49) (-6 * t ^ 2 - 21 * t - 30) = 60 * t + 16 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_60_26 {m : ℤ} (hm : m % 60 = 26) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 60
  refine ⟨6 * t ^ 3 - 18 * t ^ 2 + 9 * t + 2, 2 * t ^ 3 - 6 * t ^ 2 + 7 * t - 2, -6 * t ^ 2 + 12 * t - 2, ?_⟩
  calc
    f (6 * t ^ 3 - 18 * t ^ 2 + 9 * t + 2) (2 * t ^ 3 - 6 * t ^ 2 + 7 * t - 2) (-6 * t ^ 2 + 12 * t - 2) = 60 * t + 26 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_60_28 {m : ℤ} (hm : m % 60 = 28) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 60
  refine ⟨60 * t ^ 3 - 21 * t - 4, -160 * t ^ 3 - 120 * t ^ 2 - 24 * t, -60 * t ^ 2 - 30 * t - 3, ?_⟩
  calc
    f (60 * t ^ 3 - 21 * t - 4) (-160 * t ^ 3 - 120 * t ^ 2 - 24 * t) (-60 * t ^ 2 - 30 * t - 3) = 60 * t + 28 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_60_30 {m : ℤ} (hm : m % 60 = 30) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 60
  refine ⟨-60 * t ^ 3 - 90 * t ^ 2 - 54 * t - 13, 160 * t ^ 3 + 240 * t ^ 2 + 124 * t + 22, -60 * t ^ 2 - 60 * t - 16, ?_⟩
  calc
    f (-60 * t ^ 3 - 90 * t ^ 2 - 54 * t - 13) (160 * t ^ 3 + 240 * t ^ 2 + 124 * t + 22) (-60 * t ^ 2 - 60 * t - 16) = 60 * t + 30 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_60_34 {m : ℤ} (hm : m % 60 = 34) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 60
  refine ⟨6 * t ^ 3 - 27 * t ^ 2 + 33 * t - 13, 2 * t ^ 3 - 3 * t ^ 2 - 2, -6 * t ^ 2 + 15 * t - 9, ?_⟩
  calc
    f (6 * t ^ 3 - 27 * t ^ 2 + 33 * t - 13) (2 * t ^ 3 - 3 * t ^ 2 - 2) (-6 * t ^ 2 + 15 * t - 9) = 60 * t + 34 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_60_38 {m : ℤ} (hm : m % 60 = 38) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 60
  refine ⟨60 * t ^ 3 + 90 * t ^ 2 + 36 * t + 2, -160 * t ^ 3 - 240 * t ^ 2 - 116 * t - 18, -60 * t ^ 2 - 60 * t - 14, ?_⟩
  calc
    f (60 * t ^ 3 + 90 * t ^ 2 + 36 * t + 2) (-160 * t ^ 3 - 240 * t ^ 2 - 116 * t - 18) (-60 * t ^ 2 - 60 * t - 14) = 60 * t + 38 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_60_40 {m : ℤ} (hm : m % 60 = 40) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 60
  refine ⟨-60 * t ^ 3 - 180 * t ^ 2 - 183 * t - 67, 160 * t ^ 3 + 360 * t ^ 2 + 288 * t + 80, -60 * t ^ 2 - 90 * t - 39, ?_⟩
  calc
    f (-60 * t ^ 3 - 180 * t ^ 2 - 183 * t - 67) (160 * t ^ 3 + 360 * t ^ 2 + 288 * t + 80) (-60 * t ^ 2 - 90 * t - 39) = 60 * t + 40 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_60_46 {m : ℤ} (hm : m % 60 = 46) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 60
  refine ⟨-6 * t ^ 3 - 45 * t ^ 2 - 129 * t - 139, -2 * t ^ 3 - 9 * t ^ 2 - 12 * t + 9, -6 * t ^ 2 - 27 * t - 42, ?_⟩
  calc
    f (-6 * t ^ 3 - 45 * t ^ 2 - 129 * t - 139) (-2 * t ^ 3 - 9 * t ^ 2 - 12 * t + 9) (-6 * t ^ 2 - 27 * t - 42) = 60 * t + 46 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_60_54 {m : ℤ} (hm : m % 60 = 54) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 60
  refine ⟨6 * t ^ 3 + 36 * t ^ 2 + 75 * t + 53, 2 * t ^ 3 + 12 * t ^ 2 + 29 * t + 27, -6 * t ^ 2 - 24 * t - 28, ?_⟩
  calc
    f (6 * t ^ 3 + 36 * t ^ 2 + 75 * t + 53) (2 * t ^ 3 + 12 * t ^ 2 + 29 * t + 27) (-6 * t ^ 2 - 24 * t - 28) = 60 * t + 54 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_60_58 {m : ℤ} (hm : m % 60 = 58) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 60
  refine ⟨60 * t ^ 3 + 90 * t ^ 2 + 24 * t - 7, -160 * t ^ 3 - 360 * t ^ 2 - 264 * t - 62, -60 * t ^ 2 - 90 * t - 33, ?_⟩
  calc
    f (60 * t ^ 3 + 90 * t ^ 2 + 24 * t - 7) (-160 * t ^ 3 - 360 * t ^ 2 - 264 * t - 62) (-60 * t ^ 2 - 90 * t - 33) = 60 * t + 58 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_90_9 {m : ℤ} (hm : m % 90 = 9) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 90
  refine ⟨9 * t ^ 2 - 15 * t + 2, 9 * t ^ 3 - 33 * t ^ 2 + 34 * t - 11, -9 * t ^ 2 + 21 * t - 10, ?_⟩
  calc
    f (9 * t ^ 2 - 15 * t + 2) (9 * t ^ 3 - 33 * t ^ 2 + 34 * t - 11) (-9 * t ^ 2 + 21 * t - 10) = 90 * t + 9 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_90_23 {m : ℤ} (hm : m % 90 = 23) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 90
  refine ⟨-30 * t ^ 3 - 90 * t ^ 2 - 102 * t - 42, 5 * t ^ 3 + 15 * t ^ 2 + 12 * t + 1, -15 * t ^ 2 - 30 * t - 19, ?_⟩
  calc
    f (-30 * t ^ 3 - 90 * t ^ 2 - 102 * t - 42) (5 * t ^ 3 + 15 * t ^ 2 + 12 * t + 1) (-15 * t ^ 2 - 30 * t - 19) = 90 * t + 23 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_90_26 {m : ℤ} (hm : m % 90 = 26) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 90
  refine ⟨-108 * t ^ 3 - 54 * t ^ 2 - 15 * t - 2, 4 * t + 2, -36 * t ^ 2 - 12 * t - 2, ?_⟩
  calc
    f (-108 * t ^ 3 - 54 * t ^ 2 - 15 * t - 2) (4 * t + 2) (-36 * t ^ 2 - 12 * t - 2) = 90 * t + 26 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_90_32 {m : ℤ} (hm : m % 90 = 32) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 90
  refine ⟨-30 * t ^ 3 - 3 * t, 5 * t ^ 3 - 2 * t - 2, -15 * t ^ 2 - 1, ?_⟩
  calc
    f (-30 * t ^ 3 - 3 * t) (5 * t ^ 3 - 2 * t - 2) (-15 * t ^ 2 - 1) = 90 * t + 32 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_90_39 {m : ℤ} (hm : m % 90 = 39) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 90
  refine ⟨-9 * t ^ 2 + 9 * t + 2, -9 * t ^ 3 + 24 * t ^ 2 - 15 * t + 3, -9 * t ^ 2 + 15 * t - 4, ?_⟩
  calc
    f (-9 * t ^ 2 + 9 * t + 2) (-9 * t ^ 3 + 24 * t ^ 2 - 15 * t + 3) (-9 * t ^ 2 + 15 * t - 4) = 90 * t + 39 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_90_54 {m : ℤ} (hm : m % 90 = 54) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 90
  refine ⟨18 * t ^ 2 - 21 * t + 67, -9 * t ^ 3 + 15 * t ^ 2 - 37 * t + 13, -9 * t ^ 2 + 12 * t - 28, ?_⟩
  calc
    f (18 * t ^ 2 - 21 * t + 67) (-9 * t ^ 3 + 15 * t ^ 2 - 37 * t + 13) (-9 * t ^ 2 + 12 * t - 28) = 90 * t + 54 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_90_62 {m : ℤ} (hm : m % 90 = 62) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 90
  refine ⟨270 * t ^ 3 + 540 * t ^ 2 + 357 * t + 77, -270 * t ^ 3 - 540 * t ^ 2 - 367 * t - 85, -90 * t ^ 2 - 120 * t - 41, ?_⟩
  calc
    f (270 * t ^ 3 + 540 * t ^ 2 + 357 * t + 77) (-270 * t ^ 3 - 540 * t ^ 2 - 367 * t - 85) (-90 * t ^ 2 - 120 * t - 41) = 90 * t + 62 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_90_84 {m : ℤ} (hm : m % 90 = 84) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 90
  refine ⟨-18 * t ^ 2 + 9 * t - 62, 9 * t ^ 3 - 6 * t ^ 2 + 30 * t - 2, -9 * t ^ 2 + 6 * t - 25, ?_⟩
  calc
    f (-18 * t ^ 2 + 9 * t - 62) (9 * t ^ 3 - 6 * t ^ 2 + 30 * t - 2) (-9 * t ^ 2 + 6 * t - 25) = 90 * t + 84 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_90_85 {m : ℤ} (hm : m % 90 = 85) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 90
  refine ⟨30 * t ^ 3 - 12 * t, -5 * t ^ 3 - 3 * t - 1, -15 * t ^ 2 + 4, ?_⟩
  calc
    f (30 * t ^ 3 - 12 * t) (-5 * t ^ 3 - 3 * t - 1) (-15 * t ^ 2 + 4) = 90 * t + 85 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_120_48 {m : ℤ} (hm : m % 120 = 48) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 120
  refine ⟨60 * t ^ 3 + 180 * t ^ 2 + 171 * t + 50, -160 * t ^ 3 - 480 * t ^ 2 - 496 * t - 176, -60 * t ^ 2 - 120 * t - 64, ?_⟩
  calc
    f (60 * t ^ 3 + 180 * t ^ 2 + 171 * t + 50) (-160 * t ^ 3 - 480 * t ^ 2 - 496 * t - 176) (-60 * t ^ 2 - 120 * t - 64) = 120 * t + 48 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_120_84 {m : ℤ} (hm : m % 120 = 84) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 120
  refine ⟨6 * t ^ 3 + 18 * t ^ 2 + 21 * t + 7, 2 * t ^ 3 + 6 * t ^ 2 + 11 * t + 9, -6 * t ^ 2 - 12 * t - 10, ?_⟩
  calc
    f (6 * t ^ 3 + 18 * t ^ 2 + 21 * t + 7) (2 * t ^ 3 + 6 * t ^ 2 + 11 * t + 9) (-6 * t ^ 2 - 12 * t - 10) = 120 * t + 84 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_120_108 {m : ℤ} (hm : m % 120 = 108) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 120
  refine ⟨60 * t ^ 3 + 270 * t ^ 2 + 396 * t + 188, -160 * t ^ 3 - 720 * t ^ 2 - 1096 * t - 564, -60 * t ^ 2 - 180 * t - 139, ?_⟩
  calc
    f (60 * t ^ 3 + 270 * t ^ 2 + 396 * t + 188) (-160 * t ^ 3 - 720 * t ^ 2 - 1096 * t - 564) (-60 * t ^ 2 - 180 * t - 139) = 120 * t + 108 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_120_116 {m : ℤ} (hm : m % 120 = 116) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 120
  refine ⟨-6 * t ^ 3 + 3 * t - 2, -2 * t ^ 3 + 5 * t + 2, -6 * t ^ 2 + 4, ?_⟩
  calc
    f (-6 * t ^ 3 + 3 * t - 2) (-2 * t ^ 3 + 5 * t + 2) (-6 * t ^ 2 + 4) = 120 * t + 116 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_135_6 {m : ℤ} (hm : m % 135 = 6) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 135
  refine ⟨18 * t ^ 2 - 87 * t + 109, -9 * t ^ 3 + 69 * t ^ 2 - 179 * t + 164, -9 * t ^ 2 + 48 * t - 70, ?_⟩
  calc
    f (18 * t ^ 2 - 87 * t + 109) (-9 * t ^ 3 + 69 * t ^ 2 - 179 * t + 164) (-9 * t ^ 2 + 48 * t - 70) = 135 * t + 6 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_135_24 {m : ℤ} (hm : m % 135 = 24) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 135
  refine ⟨18 * t ^ 2 + 105 * t + 211, 9 * t ^ 3 + 69 * t ^ 2 + 203 * t + 204, -9 * t ^ 2 - 48 * t - 88, ?_⟩
  calc
    f (18 * t ^ 2 + 105 * t + 211) (9 * t ^ 3 + 69 * t ^ 2 + 203 * t + 204) (-9 * t ^ 2 - 48 * t - 88) = 135 * t + 24 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_135_51 {m : ℤ} (hm : m % 135 = 51) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 135
  refine ⟨18 * t ^ 2 - 75 * t + 82, 9 * t ^ 3 - 66 * t ^ 2 + 161 * t - 139, -9 * t ^ 2 + 42 * t - 55, ?_⟩
  calc
    f (18 * t ^ 2 - 75 * t + 82) (9 * t ^ 3 - 66 * t ^ 2 + 161 * t - 139) (-9 * t ^ 2 + 42 * t - 55) = 135 * t + 51 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_135_77 {m : ℤ} (hm : m % 135 = 77) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 135
  refine ⟨-30 * t ^ 3 - 3 * t, 5 * t ^ 3 - 2 * t - 3, -15 * t ^ 2 - 1, ?_⟩
  calc
    f (-30 * t ^ 3 - 3 * t) (5 * t ^ 3 - 2 * t - 3) (-15 * t ^ 2 - 1) = 135 * t + 77 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_135_85 {m : ℤ} (hm : m % 135 = 85) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 135
  refine ⟨30 * t ^ 3 - 3 * t, -5 * t ^ 3 - 2 * t - 3, -15 * t ^ 2 + 1, ?_⟩
  calc
    f (30 * t ^ 3 - 3 * t) (-5 * t ^ 3 - 2 * t - 3) (-15 * t ^ 2 + 1) = 135 * t + 85 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_135_114 {m : ℤ} (hm : m % 135 = 114) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 135
  refine ⟨18 * t ^ 2 + 129 * t + 289, -9 * t ^ 3 - 93 * t ^ 2 - 350 * t - 469, -9 * t ^ 2 - 60 * t - 124, ?_⟩
  calc
    f (18 * t ^ 2 + 129 * t + 289) (-9 * t ^ 3 - 93 * t ^ 2 - 350 * t - 469) (-9 * t ^ 2 - 60 * t - 124) = 135 * t + 114 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_150_62 {m : ℤ} (hm : m % 150 = 62) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 150
  refine ⟨-60 * t ^ 3 - 1710 * t ^ 2 - 16299 * t - 51956, 160 * t ^ 3 + 4560 * t ^ 2 + 43364 * t + 137598, -60 * t ^ 2 - 1140 * t - 5426, ?_⟩
  calc
    f (-60 * t ^ 3 - 1710 * t ^ 2 - 16299 * t - 51956) (160 * t ^ 3 + 4560 * t ^ 2 + 43364 * t + 137598) (-60 * t ^ 2 - 1140 * t - 5426) = 150 * t + 62 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_180_18 {m : ℤ} (hm : m % 180 = 18) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 180
  refine ⟨60 * t ^ 3 + 270 * t ^ 2 + 384 * t + 155, -160 * t ^ 3 - 840 * t ^ 2 - 1504 * t - 914, -60 * t ^ 2 - 210 * t - 193, ?_⟩
  calc
    f (60 * t ^ 3 + 270 * t ^ 2 + 384 * t + 155) (-160 * t ^ 3 - 840 * t ^ 2 - 1504 * t - 914) (-60 * t ^ 2 - 210 * t - 193) = 180 * t + 18 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_180_22 {m : ℤ} (hm : m % 180 = 22) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 180
  refine ⟨-270 * t ^ 3 + 270 * t ^ 2 - 87 * t + 8, -180 * t ^ 3 + 180 * t ^ 2 - 38 * t, -90 * t ^ 2 + 60 * t - 6, ?_⟩
  calc
    f (-270 * t ^ 3 + 270 * t ^ 2 - 87 * t + 8) (-180 * t ^ 3 + 180 * t ^ 2 - 38 * t) (-90 * t ^ 2 + 60 * t - 6) = 180 * t + 22 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_180_24 {m : ℤ} (hm : m % 180 = 24) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 180
  refine ⟨-480 * t ^ 3 + 153 * t ^ 2 + 6 * t - 1, 128 * t ^ 3 - 60 * t ^ 2 - 7 * t + 1, -96 * t ^ 2 + 21 * t + 2, ?_⟩
  calc
    f (-480 * t ^ 3 + 153 * t ^ 2 + 6 * t - 1) (128 * t ^ 3 - 60 * t ^ 2 - 7 * t + 1) (-96 * t ^ 2 + 21 * t + 2) = 180 * t + 24 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_180_112 {m : ℤ} (hm : m % 180 = 112) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 180
  refine ⟨30 * t ^ 3 - 12 * t, -5 * t ^ 3 - 3 * t - 2, -15 * t ^ 2 + 4, ?_⟩
  calc
    f (30 * t ^ 3 - 12 * t) (-5 * t ^ 3 - 3 * t - 2) (-15 * t ^ 2 + 4) = 180 * t + 112 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_180_142 {m : ℤ} (hm : m % 180 = 142) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 180
  refine ⟨270 * t ^ 3 + 270 * t ^ 2 + 57 * t - 2, -270 * t ^ 3 - 270 * t ^ 2 - 77 * t - 6, -90 * t ^ 2 - 60 * t - 6, ?_⟩
  calc
    f (270 * t ^ 3 + 270 * t ^ 2 + 57 * t - 2) (-270 * t ^ 3 - 270 * t ^ 2 - 77 * t - 6) (-90 * t ^ 2 - 60 * t - 6) = 180 * t + 142 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_225_23 {m : ℤ} (hm : m % 225 = 23) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 225
  refine ⟨-30 * t ^ 3 + 540 * t ^ 2 - 3207 * t + 6282, 5 * t ^ 3 - 90 * t ^ 2 + 522 * t - 973, -15 * t ^ 2 + 180 * t - 529, ?_⟩
  calc
    f (-30 * t ^ 3 + 540 * t ^ 2 - 3207 * t + 6282) (5 * t ^ 3 - 90 * t ^ 2 + 522 * t - 973) (-15 * t ^ 2 + 180 * t - 529) = 225 * t + 23 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_225_54 {m : ℤ} (hm : m % 225 = 54) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 225
  refine ⟨18 * t ^ 2 + 177 * t + 487, -9 * t ^ 3 - 147 * t ^ 2 - 826 * t - 1611, -9 * t ^ 2 - 96 * t - 280, ?_⟩
  calc
    f (18 * t ^ 2 + 177 * t + 487) (-9 * t ^ 3 - 147 * t ^ 2 - 826 * t - 1611) (-9 * t ^ 2 - 96 * t - 280) = 225 * t + 54 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_225_129 {m : ℤ} (hm : m % 225 = 129) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 225
  refine ⟨-18 * t ^ 2 - 189 * t - 548, 9 * t ^ 3 + 156 * t ^ 2 + 927 * t + 1903, -9 * t ^ 2 - 102 * t - 313, ?_⟩
  calc
    f (-18 * t ^ 2 - 189 * t - 548) (9 * t ^ 3 + 156 * t ^ 2 + 927 * t + 1903) (-9 * t ^ 2 - 102 * t - 313) = 225 * t + 129 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_225_220 {m : ℤ} (hm : m % 225 = 220) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 225
  refine ⟨-30 * t ^ 3 - 630 * t ^ 2 - 4443 * t - 10521, 5 * t ^ 3 + 105 * t ^ 2 + 728 * t + 1665, -15 * t ^ 2 - 210 * t - 746, ?_⟩
  calc
    f (-30 * t ^ 3 - 630 * t ^ 2 - 4443 * t - 10521) (5 * t ^ 3 + 105 * t ^ 2 + 728 * t + 1665) (-15 * t ^ 2 - 210 * t - 746) = 225 * t + 220 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_240_92 {m : ℤ} (hm : m % 240 = 92) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 240
  refine ⟨-60 * t ^ 3 - 9 * t - 2, 160 * t ^ 3 - 16 * t, -60 * t ^ 2 + 4, ?_⟩
  calc
    f (-60 * t ^ 3 - 9 * t - 2) (160 * t ^ 3 - 16 * t) (-60 * t ^ 2 + 4) = 240 * t + 92 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_240_212 {m : ℤ} (hm : m % 240 = 212) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 240
  refine ⟨60 * t ^ 3 + 90 * t ^ 2 + 24 * t - 5, -160 * t ^ 3 - 240 * t ^ 2 - 104 * t - 12, -60 * t ^ 2 - 60 * t - 11, ?_⟩
  calc
    f (60 * t ^ 3 + 90 * t ^ 2 + 24 * t - 5) (-160 * t ^ 3 - 240 * t ^ 2 - 104 * t - 12) (-60 * t ^ 2 - 60 * t - 11) = 240 * t + 212 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_255_81 {m : ℤ} (hm : m % 255 = 81) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 255
  refine ⟨102 * t ^ 3 - 3 * t - 4, -119 * t ^ 3 - 5 * t - 1, -51 * t ^ 2 - 1, ?_⟩
  calc
    f (102 * t ^ 3 - 3 * t - 4) (-119 * t ^ 3 - 5 * t - 1) (-51 * t ^ 2 - 1) = 255 * t + 81 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_255_89 {m : ℤ} (hm : m % 255 = 89) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 255
  refine ⟨-102 * t ^ 3 - 3 * t - 4, 119 * t ^ 3 - 5 * t - 1, -51 * t ^ 2 + 1, ?_⟩
  calc
    f (-102 * t ^ 3 - 3 * t - 4) (119 * t ^ 3 - 5 * t - 1) (-51 * t ^ 2 + 1) = 255 * t + 89 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_270_157 {m : ℤ} (hm : m % 270 = 157) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 270
  refine ⟨30 * t ^ 3 - 12 * t, -5 * t ^ 3 - 3 * t - 3, -15 * t ^ 2 + 4, ?_⟩
  calc
    f (30 * t ^ 3 - 12 * t) (-5 * t ^ 3 - 3 * t - 3) (-15 * t ^ 2 + 4) = 270 * t + 157 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_285_15 {m : ℤ} (hm : m % 285 = 15) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 285
  refine ⟨-1140 * t ^ 3 - 21 * t - 2, -1235 * t ^ 3 + t + 1, -285 * t ^ 2 - 1, ?_⟩
  calc
    f (-1140 * t ^ 3 - 21 * t - 2) (-1235 * t ^ 3 + t + 1) (-285 * t ^ 2 - 1) = 285 * t + 15 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_285_23 {m : ℤ} (hm : m % 285 = 23) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 285
  refine ⟨1140 * t ^ 3 - 21 * t - 2, 1235 * t ^ 3 + t + 1, -285 * t ^ 2 + 1, ?_⟩
  calc
    f (1140 * t ^ 3 - 21 * t - 2) (1235 * t ^ 3 + t + 1) (-285 * t ^ 2 + 1) = 285 * t + 23 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_300_18 {m : ℤ} (hm : m % 300 = 18) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 300
  refine ⟨-60 * t ^ 3 + 810 * t ^ 2 - 3666 * t + 5561, 160 * t ^ 3 - 2160 * t ^ 2 + 9676 * t - 14382, -60 * t ^ 2 + 540 * t - 1204, ?_⟩
  calc
    f (-60 * t ^ 3 + 810 * t ^ 2 - 3666 * t + 5561) (160 * t ^ 3 - 2160 * t ^ 2 + 9676 * t - 14382) (-60 * t ^ 2 + 540 * t - 1204) = 300 * t + 18 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_345_111 {m : ℤ} (hm : m % 345 = 111) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 345
  refine ⟨276 * t ^ 3 + 3 * t - 2, -115 * t ^ 3 - 7 * t - 3, -69 * t ^ 2 - 1, ?_⟩
  calc
    f (276 * t ^ 3 + 3 * t - 2) (-115 * t ^ 3 - 7 * t - 3) (-69 * t ^ 2 - 1) = 345 * t + 111 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_345_119 {m : ℤ} (hm : m % 345 = 119) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 345
  refine ⟨-276 * t ^ 3 + 3 * t - 2, 115 * t ^ 3 - 7 * t - 3, -69 * t ^ 2 + 1, ?_⟩
  calc
    f (-276 * t ^ 3 + 3 * t - 2) (115 * t ^ 3 - 7 * t - 3) (-69 * t ^ 2 + 1) = 345 * t + 119 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_360_52 {m : ℤ} (hm : m % 360 = 52) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 360
  refine ⟨60 * t ^ 3 - 9 * t - 13, -160 * t ^ 3 - 240 * t ^ 2 - 156 * t - 44, -60 * t ^ 2 - 60 * t - 27, ?_⟩
  calc
    f (60 * t ^ 3 - 9 * t - 13) (-160 * t ^ 3 - 240 * t ^ 2 - 156 * t - 44) (-60 * t ^ 2 - 60 * t - 27) = 360 * t + 52 := by unfold f; ring
    _ = m := by dsimp [t]; omega
private theorem ap_360_56 {m : ℤ} (hm : m % 360 = 56) : ∃ x y z : ℤ, f x y z = m := by
  let t := m / 360
  refine ⟨6 * t ^ 3 + 9 * t ^ 2 + 21 * t - 13, 2 * t ^ 3 + 9 * t ^ 2 + 22 * t + 31, -6 * t ^ 2 - 9 * t - 20, ?_⟩
  calc
    f (6 * t ^ 3 + 9 * t ^ 2 + 21 * t - 13) (2 * t ^ 3 + 9 * t ^ 2 + 22 * t + 31) (-6 * t ^ 2 - 9 * t - 20) = 360 * t + 56 := by unfold f; ring
    _ = m := by dsimp [t]; omega


private theorem even_mod360_or_rep {m : ℤ} (heven : m % 2 = 0) :
    (∃ x y z : ℤ, f x y z = m) ∨ m % 360 ∈ ([2, 78, 82, 138, 172, 182, 232, 258, 262, 272, 318, 352] : List ℤ) := by
  by_cases h_30_6 : m % 30 = 6
  · exact Or.inl (ap_30_6 h_30_6)
  by_cases h_30_12 : m % 30 = 12
  · exact Or.inl (ap_30_12 h_30_12)
  by_cases h_30_14 : m % 30 = 14
  · exact Or.inl (ap_30_14 h_30_14)
  by_cases h_30_20 : m % 30 = 20
  · exact Or.inl (ap_30_20 h_30_20)
  by_cases h_60_0 : m % 60 = 0
  · exact Or.inl (ap_60_0 h_60_0)
  by_cases h_60_4 : m % 60 = 4
  · exact Or.inl (ap_60_4 h_60_4)
  by_cases h_60_8 : m % 60 = 8
  · exact Or.inl (ap_60_8 h_60_8)
  by_cases h_60_10 : m % 60 = 10
  · exact Or.inl (ap_60_10 h_60_10)
  by_cases h_60_16 : m % 60 = 16
  · exact Or.inl (ap_60_16 h_60_16)
  by_cases h_60_26 : m % 60 = 26
  · exact Or.inl (ap_60_26 h_60_26)
  by_cases h_60_28 : m % 60 = 28
  · exact Or.inl (ap_60_28 h_60_28)
  by_cases h_60_30 : m % 60 = 30
  · exact Or.inl (ap_60_30 h_60_30)
  by_cases h_60_34 : m % 60 = 34
  · exact Or.inl (ap_60_34 h_60_34)
  by_cases h_60_38 : m % 60 = 38
  · exact Or.inl (ap_60_38 h_60_38)
  by_cases h_60_40 : m % 60 = 40
  · exact Or.inl (ap_60_40 h_60_40)
  by_cases h_60_46 : m % 60 = 46
  · exact Or.inl (ap_60_46 h_60_46)
  by_cases h_60_54 : m % 60 = 54
  · exact Or.inl (ap_60_54 h_60_54)
  by_cases h_60_58 : m % 60 = 58
  · exact Or.inl (ap_60_58 h_60_58)
  rcases (show m % 60 = 2 ∨ m % 60 = 18 ∨ m % 60 = 22 ∨ m % 60 = 24 ∨ m % 60 = 32 ∨ m % 60 = 48 ∨ m % 60 = 52 ∨ m % 60 = 56 by omega) with h60 | h60 | h60 | h60 | h60 | h60 | h60 | h60
  · rcases (show m % 360 = 2 ∨ m % 360 = 62 ∨ m % 360 = 122 ∨ m % 360 = 182 ∨ m % 360 = 242 ∨ m % 360 = 302 by omega) with h360 | h360 | h360 | h360 | h360 | h360
    · exact Or.inr (by simp [h360])
    · exact Or.inl (ap_90_62 (by omega))
    · exact Or.inl (ap_90_32 (by omega))
    · exact Or.inr (by simp [h360])
    · exact Or.inl (ap_90_62 (by omega))
    · exact Or.inl (ap_90_32 (by omega))
  · rcases (show m % 360 = 18 ∨ m % 360 = 78 ∨ m % 360 = 138 ∨ m % 360 = 198 ∨ m % 360 = 258 ∨ m % 360 = 318 by omega) with h360 | h360 | h360 | h360 | h360 | h360
    · exact Or.inl (ap_180_18 (by omega))
    · exact Or.inr (by simp [h360])
    · exact Or.inr (by simp [h360])
    · exact Or.inl (ap_180_18 (by omega))
    · exact Or.inr (by simp [h360])
    · exact Or.inr (by simp [h360])
  · rcases (show m % 360 = 22 ∨ m % 360 = 82 ∨ m % 360 = 142 ∨ m % 360 = 202 ∨ m % 360 = 262 ∨ m % 360 = 322 by omega) with h360 | h360 | h360 | h360 | h360 | h360
    · exact Or.inl (ap_180_22 (by omega))
    · exact Or.inr (by simp [h360])
    · exact Or.inl (ap_180_142 (by omega))
    · exact Or.inl (ap_180_22 (by omega))
    · exact Or.inr (by simp [h360])
    · exact Or.inl (ap_180_142 (by omega))
  · rcases (show m % 360 = 24 ∨ m % 360 = 84 ∨ m % 360 = 144 ∨ m % 360 = 204 ∨ m % 360 = 264 ∨ m % 360 = 324 by omega) with h360 | h360 | h360 | h360 | h360 | h360
    · exact Or.inl (ap_180_24 (by omega))
    · exact Or.inl (ap_90_84 (by omega))
    · exact Or.inl (ap_90_54 (by omega))
    · exact Or.inl (ap_120_84 (by omega))
    · exact Or.inl (ap_90_84 (by omega))
    · exact Or.inl (ap_90_54 (by omega))
  · rcases (show m % 360 = 32 ∨ m % 360 = 92 ∨ m % 360 = 152 ∨ m % 360 = 212 ∨ m % 360 = 272 ∨ m % 360 = 332 by omega) with h360 | h360 | h360 | h360 | h360 | h360
    · exact Or.inl (ap_90_32 (by omega))
    · rcases (show m % 240 = 92 ∨ m % 240 = 212 by omega) with h240 | h240
      · exact Or.inl (ap_240_92 h240)
      · exact Or.inl (ap_240_212 h240)
    · exact Or.inl (ap_90_62 (by omega))
    · rcases (show m % 240 = 92 ∨ m % 240 = 212 by omega) with h240 | h240
      · exact Or.inl (ap_240_92 h240)
      · exact Or.inl (ap_240_212 h240)
    · exact Or.inr (by simp [h360])
    · rcases (show m % 240 = 92 ∨ m % 240 = 212 by omega) with h240 | h240
      · exact Or.inl (ap_240_92 h240)
      · exact Or.inl (ap_240_212 h240)
  · rcases (show m % 360 = 48 ∨ m % 360 = 108 ∨ m % 360 = 168 ∨ m % 360 = 228 ∨ m % 360 = 288 ∨ m % 360 = 348 by omega) with h360 | h360 | h360 | h360 | h360 | h360
    · exact Or.inl (ap_120_48 (by omega))
    · exact Or.inl (ap_120_108 (by omega))
    · exact Or.inl (ap_120_48 (by omega))
    · exact Or.inl (ap_120_108 (by omega))
    · exact Or.inl (ap_120_48 (by omega))
    · exact Or.inl (ap_120_108 (by omega))
  · rcases (show m % 360 = 52 ∨ m % 360 = 112 ∨ m % 360 = 172 ∨ m % 360 = 232 ∨ m % 360 = 292 ∨ m % 360 = 352 by omega) with h360 | h360 | h360 | h360 | h360 | h360
    · exact Or.inl (ap_360_52 (by omega))
    · exact Or.inl (ap_180_112 (by omega))
    · exact Or.inr (by simp [h360])
    · exact Or.inr (by simp [h360])
    · exact Or.inl (ap_180_112 (by omega))
    · exact Or.inr (by simp [h360])
  · rcases (show m % 360 = 56 ∨ m % 360 = 116 ∨ m % 360 = 176 ∨ m % 360 = 236 ∨ m % 360 = 296 ∨ m % 360 = 356 by omega) with h360 | h360 | h360 | h360 | h360 | h360
    · exact Or.inl (ap_360_56 (by omega))
    · exact Or.inl (ap_90_26 (by omega))
    · exact Or.inl (ap_45_41 (by omega))
    · exact Or.inl (ap_120_116 (by omega))
    · exact Or.inl (ap_90_26 (by omega))
    · exact Or.inl (ap_45_41 (by omega))

/-! ### Part 5: Residual hypotheses `H1` (even `m`) and `H2` (odd `m`) and exact equivalence -/

/-- Residual even integers (`|m| > 2000`): outside 94.11% complete AP coverage (only 12/180 even
residues mod 360 survive, all `±2 mod 5`, plus `m % 150 ≠ 62` and `m % 300 ≠ 18`), pure cubics,
all non-degenerate degree-3 linear cancellation families, and the discriminant `-15` multiplier
sieves (`q ∈ {4, 10, 8, 20}` and composite `a > 1`). -/
def H1 : Prop :=
  ∀ m : ℤ,
    (m < -2000 ∨ 2000 < m) →
    m % 360 ∈ ([2, 78, 82, 138, 172, 182, 232, 258, 262, 272, 318, 352] : List ℤ) →
    m % 150 ≠ 62 →
    m % 300 ≠ 18 →
    (∀ z : ℤ, m ≠ z ^ 3 + 3 * z) →
    (∀ a b c d e g h k r s w t : ℤ,
      0 < r →
      8 * c * d + 3 * (c * k + h * d) + 18 * h * k + 3 * s * (w ^ 2 + 1) ≠ 0 →
      4 * a ^ 2 + 3 * a * e + 9 * e ^ 2 = r ^ 3 →
      8 * a * b + 3 * (a * g + e * b) + 18 * e * g + 3 * r ^ 2 * s = 0 →
      4 * b ^ 2 + 3 * b * g + 9 * g ^ 2 + 8 * a * c + 3 * (a * h + e * c) + 18 * e * h + 3 * r ^ 2 * w = 3 * r * s ^ 2 →
      8 * a * d + 3 * (a * k + e * d) + 18 * e * k + 8 * b * c + 3 * (b * h + g * c) + 18 * g * h + s ^ 3 = 6 * r * s * w →
      4 * c ^ 2 + 3 * c * h + 9 * h ^ 2 + 8 * b * d + 3 * (b * k + g * d) + 18 * g * k + 3 * s ^ 2 * w = 3 * r * (w ^ 2 + 1) →
      m ≠ (8 * c * d + 3 * (c * k + h * d) + 18 * h * k + 3 * s * (w ^ 2 + 1)) * t +
          (4 * d ^ 2 + 3 * d * k + 9 * k ^ 2) + w ^ 3 + 3 * w) →
    (∀ z a b : ℤ, 0 < a → a % 3 = 1 → 4 * a ∣ b ^ 2 + 15 →
      m - (z ^ 3 + 3 * z) ≠ 4 * a ∧ m - (z ^ 3 + 3 * z) ≠ 10 * a) →
    (∀ z a b : ℤ, 0 < a → a % 3 = 2 → 4 * a ∣ b ^ 2 + 15 →
      m - (z ^ 3 + 3 * z) ≠ 8 * a ∧ m - (z ^ 3 + 3 * z) ≠ 20 * a) →
    (∀ z a b x0 y0 : ℤ, 1 < a → a % 3 = 1 → 4 * a ∣ b ^ 2 + 15 →
      m - (z ^ 3 + 3 * z) ≠ a * (4 * x0 ^ 2 + 3 * x0 * y0 + 9 * y0 ^ 2)) →
    ∃ x y z : ℤ, f x y z = m

/-- Residual odd integers (`|m| > 2000`): outside 32.21% complete AP coverage, pure cubics,
Lucas exceptions, all non-degenerate degree-3 linear cancellation families, and the discriminant
`-15` multiplier sieves (`q ∈ {9, 19, 31, 61, 45, 95, 155}` and composite `a > 1`). -/
def H2 : Prop :=
  ∀ m : ℤ,
    (m < -2000 ∨ 2000 < m) →
    m % 2 = 1 →
    m % 45 ∉ ([4, 5, 13, 14, 21, 31, 36, 41] : List ℤ) →
    m % 90 ∉ ([9, 23, 39, 85] : List ℤ) →
    m % 135 ∉ ([6, 24, 51, 77, 85, 114] : List ℤ) →
    m % 225 ∉ ([23, 54, 129, 220] : List ℤ) →
    m % 255 ∉ ([81, 89] : List ℤ) →
    m % 270 ≠ 157 →
    m % 285 ∉ ([15, 23] : List ℤ) →
    m % 345 ∉ ([111, 119] : List ℤ) →
    (∀ z : ℤ, m ≠ z ^ 3 + 3 * z) →
    (∀ n : ℕ, m ≠ lucas (6 * n + 1) ∧ m ≠ -lucas (6 * n + 1) ∧
      m ≠ lucas (6 * n + 5) ∧ m ≠ -lucas (6 * n + 5)) →
    (∀ a b c d e g h k r s w t : ℤ,
      0 < r →
      8 * c * d + 3 * (c * k + h * d) + 18 * h * k + 3 * s * (w ^ 2 + 1) ≠ 0 →
      4 * a ^ 2 + 3 * a * e + 9 * e ^ 2 = r ^ 3 →
      8 * a * b + 3 * (a * g + e * b) + 18 * e * g + 3 * r ^ 2 * s = 0 →
      4 * b ^ 2 + 3 * b * g + 9 * g ^ 2 + 8 * a * c + 3 * (a * h + e * c) + 18 * e * h + 3 * r ^ 2 * w = 3 * r * s ^ 2 →
      8 * a * d + 3 * (a * k + e * d) + 18 * e * k + 8 * b * c + 3 * (b * h + g * c) + 18 * g * h + s ^ 3 = 6 * r * s * w →
      4 * c ^ 2 + 3 * c * h + 9 * h ^ 2 + 8 * b * d + 3 * (b * k + g * d) + 18 * g * k + 3 * s ^ 2 * w = 3 * r * (w ^ 2 + 1) →
      m ≠ (8 * c * d + 3 * (c * k + h * d) + 18 * h * k + 3 * s * (w ^ 2 + 1)) * t +
          (4 * d ^ 2 + 3 * d * k + 9 * k ^ 2) + w ^ 3 + 3 * w) →
    (∀ z a b : ℤ, 0 < a → a % 3 = 1 → 4 * a ∣ b ^ 2 + 15 →
      m - (z ^ 3 + 3 * z) ≠ 9 * a ∧ m - (z ^ 3 + 3 * z) ≠ 19 * a ∧
      m - (z ^ 3 + 3 * z) ≠ 31 * a ∧ m - (z ^ 3 + 3 * z) ≠ 61 * a) →
    (∀ z a b : ℤ, 0 < a → a % 3 = 2 → 4 * a ∣ b ^ 2 + 15 →
      m - (z ^ 3 + 3 * z) ≠ 45 * a ∧ m - (z ^ 3 + 3 * z) ≠ 95 * a ∧
      m - (z ^ 3 + 3 * z) ≠ 155 * a) →
    (∀ z a b x0 y0 : ℤ, 1 < a → a % 3 = 1 → 4 * a ∣ b ^ 2 + 15 →
      m - (z ^ 3 + 3 * z) ≠ a * (4 * x0 ^ 2 + 3 * x0 * y0 + 9 * y0 ^ 2)) →
    ∃ x y z : ℤ, f x y z = m

theorem main : H1 → H2 → OMA.R_mo_185469_R2.H2 := by
  intro h1 h2 m hm hprog hpell hcub hex
  by_cases hpar : m % 2 = 0
  · -- Even branch
    rcases even_mod360_or_rep hpar with hrep | h360
    · exact hrep
    by_cases h150_62 : m % 150 = 62
    · exact ap_150_62 h150_62
    by_cases h300_18 : m % 300 = 18
    · exact ap_300_18 h300_18
    by_cases huniv : ∃ a b c d e g h k r s w t : ℤ,
        0 < r ∧
        8 * c * d + 3 * (c * k + h * d) + 18 * h * k + 3 * s * (w ^ 2 + 1) ≠ 0 ∧
        4 * a ^ 2 + 3 * a * e + 9 * e ^ 2 = r ^ 3 ∧
        8 * a * b + 3 * (a * g + e * b) + 18 * e * g + 3 * r ^ 2 * s = 0 ∧
        4 * b ^ 2 + 3 * b * g + 9 * g ^ 2 + 8 * a * c + 3 * (a * h + e * c) + 18 * e * h + 3 * r ^ 2 * w = 3 * r * s ^ 2 ∧
        8 * a * d + 3 * (a * k + e * d) + 18 * e * k + 8 * b * c + 3 * (b * h + g * c) + 18 * g * h + s ^ 3 = 6 * r * s * w ∧
        4 * c ^ 2 + 3 * c * h + 9 * h ^ 2 + 8 * b * d + 3 * (b * k + g * d) + 18 * g * k + 3 * s ^ 2 * w = 3 * r * (w ^ 2 + 1) ∧
        m = (8 * c * d + 3 * (c * k + h * d) + 18 * h * k + 3 * s * (w ^ 2 + 1)) * t +
            (4 * d ^ 2 + 3 * d * k + 9 * k ^ 2) + w ^ 3 + 3 * w
    · obtain ⟨a, b, c, d, e, g, h, k, r, s, w, t, _, _, hc6, hc5, hc4, hc3, hc2, hmeq⟩ := huniv
      exact ⟨a * t ^ 3 + b * t ^ 2 + c * t + d, e * t ^ 3 + g * t ^ 2 + h * t + k, -r * t ^ 2 + s * t + w,
        by rw [universal_cubic_linear_rep a b c d e g h k r s w t hc6 hc5 hc4 hc3 hc2, ← hmeq]⟩
    by_cases hs1 : ∃ z a b : ℤ, 0 < a ∧ a % 3 = 1 ∧ 4 * a ∣ b ^ 2 + 15 ∧
        (m - (z ^ 3 + 3 * z) = 4 * a ∨ m - (z ^ 3 + 3 * z) = 10 * a)
    · obtain ⟨z, a, b, ha, ha3, hd, h4 | h10⟩ := hs1
      · exact rep_of_mul_Q_disc15 ha ha3 hd (x0 := 1) (y0 := 0) (by linarith)
      · exact rep_of_mul_Q_disc15 ha ha3 hd (x0 := 1) (y0 := -1) (by linarith)
    by_cases hs2 : ∃ z a b : ℤ, 0 < a ∧ a % 3 = 2 ∧ 4 * a ∣ b ^ 2 + 15 ∧
        (m - (z ^ 3 + 3 * z) = 8 * a ∨ m - (z ^ 3 + 3 * z) = 20 * a)
    · obtain ⟨z, a, b, ha, ha3, hd, h8 | h20⟩ := hs2
      · exact rep_of_mul_JQ_disc15 ha ha3 (u0 := 1) (v0 := 0) (x0 := 1) (y0 := 0)
          (by decide) hd (by linarith)
      · exact rep_of_mul_JQ_disc15 ha ha3 (u0 := 1) (v0 := 0) (x0 := 1) (y0 := -1)
          (by decide) hd (by linarith)
    by_cases hsc : ∃ z a b x0 y0 : ℤ, 1 < a ∧ a % 3 = 1 ∧ 4 * a ∣ b ^ 2 + 15 ∧
        m - (z ^ 3 + 3 * z) = a * (4 * x0 ^ 2 + 3 * x0 * y0 + 9 * y0 ^ 2)
    · obtain ⟨z, a, b, x0, y0, ha1, ha3, hd, heq⟩ := hsc
      exact rep_of_mul_Q_disc15 (by omega) ha3 hd heq
    exact h1 m hm h360 h150_62 h300_18
      (fun z hz => hcub ⟨z, hz⟩)
      (fun a b c d e g h k r s w t hr hsl hc6 hc5 hc4 hc3 hc2 hmeq =>
        huniv ⟨a, b, c, d, e, g, h, k, r, s, w, t, hr, hsl, hc6, hc5, hc4, hc3, hc2, hmeq⟩)
      (fun z a b ha ha3 hd => ⟨fun h4 => hs1 ⟨z, a, b, ha, ha3, hd, Or.inl h4⟩,
        fun h10 => hs1 ⟨z, a, b, ha, ha3, hd, Or.inr h10⟩⟩)
      (fun z a b ha ha3 hd => ⟨fun h8 => hs2 ⟨z, a, b, ha, ha3, hd, Or.inl h8⟩,
        fun h20 => hs2 ⟨z, a, b, ha, ha3, hd, Or.inr h20⟩⟩)
      (fun z a b x0 y0 ha1 ha3 hd heq => hsc ⟨z, a, b, x0, y0, ha1, ha3, hd, heq⟩)
  · -- Odd branch
    have hodd : m % 2 = 1 := by omega
    by_cases h_45_4 : m % 45 = 4
    · exact ap_45_4 h_45_4
    by_cases h_45_5 : m % 45 = 5
    · exact ap_45_5 h_45_5
    by_cases h_45_13 : m % 45 = 13
    · exact ap_45_13 h_45_13
    by_cases h_45_14 : m % 45 = 14
    · exact ap_45_14 h_45_14
    by_cases h_45_21 : m % 45 = 21
    · exact ap_45_21 h_45_21
    by_cases h_45_31 : m % 45 = 31
    · exact ap_45_31 h_45_31
    by_cases h_45_36 : m % 45 = 36
    · exact ap_45_36 h_45_36
    by_cases h_45_41 : m % 45 = 41
    · exact ap_45_41 h_45_41
    by_cases h_90_9 : m % 90 = 9
    · exact ap_90_9 h_90_9
    by_cases h_90_23 : m % 90 = 23
    · exact ap_90_23 h_90_23
    by_cases h_90_39 : m % 90 = 39
    · exact ap_90_39 h_90_39
    by_cases h_90_85 : m % 90 = 85
    · exact ap_90_85 h_90_85
    by_cases h_135_6 : m % 135 = 6
    · exact ap_135_6 h_135_6
    by_cases h_135_24 : m % 135 = 24
    · exact ap_135_24 h_135_24
    by_cases h_135_51 : m % 135 = 51
    · exact ap_135_51 h_135_51
    by_cases h_135_77 : m % 135 = 77
    · exact ap_135_77 h_135_77
    by_cases h_135_85 : m % 135 = 85
    · exact ap_135_85 h_135_85
    by_cases h_135_114 : m % 135 = 114
    · exact ap_135_114 h_135_114
    by_cases h_225_23 : m % 225 = 23
    · exact ap_225_23 h_225_23
    by_cases h_225_54 : m % 225 = 54
    · exact ap_225_54 h_225_54
    by_cases h_225_129 : m % 225 = 129
    · exact ap_225_129 h_225_129
    by_cases h_225_220 : m % 225 = 220
    · exact ap_225_220 h_225_220
    by_cases h_255_81 : m % 255 = 81
    · exact ap_255_81 h_255_81
    by_cases h_255_89 : m % 255 = 89
    · exact ap_255_89 h_255_89
    by_cases h_270_157 : m % 270 = 157
    · exact ap_270_157 h_270_157
    by_cases h_285_15 : m % 285 = 15
    · exact ap_285_15 h_285_15
    by_cases h_285_23 : m % 285 = 23
    · exact ap_285_23 h_285_23
    by_cases h_345_111 : m % 345 = 111
    · exact ap_345_111 h_345_111
    by_cases h_345_119 : m % 345 = 119
    · exact ap_345_119 h_345_119
    by_cases huniv : ∃ a b c d e g h k r s w t : ℤ,
        0 < r ∧
        8 * c * d + 3 * (c * k + h * d) + 18 * h * k + 3 * s * (w ^ 2 + 1) ≠ 0 ∧
        4 * a ^ 2 + 3 * a * e + 9 * e ^ 2 = r ^ 3 ∧
        8 * a * b + 3 * (a * g + e * b) + 18 * e * g + 3 * r ^ 2 * s = 0 ∧
        4 * b ^ 2 + 3 * b * g + 9 * g ^ 2 + 8 * a * c + 3 * (a * h + e * c) + 18 * e * h + 3 * r ^ 2 * w = 3 * r * s ^ 2 ∧
        8 * a * d + 3 * (a * k + e * d) + 18 * e * k + 8 * b * c + 3 * (b * h + g * c) + 18 * g * h + s ^ 3 = 6 * r * s * w ∧
        4 * c ^ 2 + 3 * c * h + 9 * h ^ 2 + 8 * b * d + 3 * (b * k + g * d) + 18 * g * k + 3 * s ^ 2 * w = 3 * r * (w ^ 2 + 1) ∧
        m = (8 * c * d + 3 * (c * k + h * d) + 18 * h * k + 3 * s * (w ^ 2 + 1)) * t +
            (4 * d ^ 2 + 3 * d * k + 9 * k ^ 2) + w ^ 3 + 3 * w
    · obtain ⟨a, b, c, d, e, g, h, k, r, s, w, t, _, _, hc6, hc5, hc4, hc3, hc2, hmeq⟩ := huniv
      exact ⟨a * t ^ 3 + b * t ^ 2 + c * t + d, e * t ^ 3 + g * t ^ 2 + h * t + k, -r * t ^ 2 + s * t + w,
        by rw [universal_cubic_linear_rep a b c d e g h k r s w t hc6 hc5 hc4 hc3 hc2, ← hmeq]⟩
    by_cases hs1 : ∃ z a b : ℤ, 0 < a ∧ a % 3 = 1 ∧ 4 * a ∣ b ^ 2 + 15 ∧
        (m - (z ^ 3 + 3 * z) = 9 * a ∨ m - (z ^ 3 + 3 * z) = 19 * a ∨
         m - (z ^ 3 + 3 * z) = 31 * a ∨ m - (z ^ 3 + 3 * z) = 61 * a)
    · obtain ⟨z, a, b, ha, ha3, hd, h9 | h19 | h31 | h61⟩ := hs1
      · exact rep_of_mul_Q_disc15 ha ha3 hd (x0 := 0) (y0 := 1) (by linarith)
      · exact rep_of_mul_Q_disc15 ha ha3 hd (x0 := 2) (y0 := -1) (by linarith)
      · exact rep_of_mul_Q_disc15 ha ha3 hd (x0 := 2) (y0 := 1) (by linarith)
      · exact rep_of_mul_Q_disc15 ha ha3 hd (x0 := 4) (y0 := -1) (by linarith)
    by_cases hs2 : ∃ z a b : ℤ, 0 < a ∧ a % 3 = 2 ∧ 4 * a ∣ b ^ 2 + 15 ∧
        (m - (z ^ 3 + 3 * z) = 45 * a ∨ m - (z ^ 3 + 3 * z) = 95 * a ∨
         m - (z ^ 3 + 3 * z) = 155 * a)
    · obtain ⟨z, a, b, ha, ha3, hd, h45 | h95 | h155⟩ := hs2
      · exact rep_of_mul_JQ_disc15 ha ha3 (u0 := 1) (v0 := 1) (x0 := 0) (y0 := 1)
          (by decide) hd (by linarith)
      · exact rep_of_mul_JQ_disc15 ha ha3 (u0 := 1) (v0 := 1) (x0 := 2) (y0 := -1)
          (by decide) hd (by linarith)
      · exact rep_of_mul_JQ_disc15 ha ha3 (u0 := 1) (v0 := 1) (x0 := 2) (y0 := 1)
          (by decide) hd (by linarith)
    by_cases hsc : ∃ z a b x0 y0 : ℤ, 1 < a ∧ a % 3 = 1 ∧ 4 * a ∣ b ^ 2 + 15 ∧
        m - (z ^ 3 + 3 * z) = a * (4 * x0 ^ 2 + 3 * x0 * y0 + 9 * y0 ^ 2)
    · obtain ⟨z, a, b, x0, y0, ha1, ha3, hd, heq⟩ := hsc
      exact rep_of_mul_Q_disc15 (by omega) ha3 hd heq
    exact h2 m hm hodd
      (by simp [h_45_4, h_45_5, h_45_13, h_45_14, h_45_21, h_45_31, h_45_36, h_45_41])
      (by simp [h_90_9, h_90_23, h_90_39, h_90_85])
      (by simp [h_135_6, h_135_24, h_135_51, h_135_77, h_135_85, h_135_114])
      (by simp [h_225_23, h_225_54, h_225_129, h_225_220])
      (by simp [h_255_81, h_255_89])
      h_270_157
      (by simp [h_285_15, h_285_23])
      (by simp [h_345_111, h_345_119])
      (fun z hz => hcub ⟨z, hz⟩)
      (fun n => ⟨fun h => hex ⟨n, Or.inl h⟩, fun h => hex ⟨n, Or.inr (Or.inl h)⟩,
        fun h => hex ⟨n, Or.inr (Or.inr (Or.inl h))⟩,
        fun h => hex ⟨n, Or.inr (Or.inr (Or.inr h))⟩⟩)
      (fun a b c d e g h k r s w t hr hsl hc6 hc5 hc4 hc3 hc2 hmeq =>
        huniv ⟨a, b, c, d, e, g, h, k, r, s, w, t, hr, hsl, hc6, hc5, hc4, hc3, hc2, hmeq⟩)
      (fun z a b ha ha3 hd => ⟨fun h9 => hs1 ⟨z, a, b, ha, ha3, hd, Or.inl h9⟩,
        fun h19 => hs1 ⟨z, a, b, ha, ha3, hd, Or.inr (Or.inl h19)⟩,
        fun h31 => hs1 ⟨z, a, b, ha, ha3, hd, Or.inr (Or.inr (Or.inl h31))⟩,
        fun h61 => hs1 ⟨z, a, b, ha, ha3, hd, Or.inr (Or.inr (Or.inr h61))⟩⟩)
      (fun z a b ha ha3 hd => ⟨fun h45 => hs2 ⟨z, a, b, ha, ha3, hd, Or.inl h45⟩,
        fun h95 => hs2 ⟨z, a, b, ha, ha3, hd, Or.inr (Or.inl h95)⟩,
        fun h155 => hs2 ⟨z, a, b, ha, ha3, hd, Or.inr (Or.inr h155)⟩⟩)
      (fun z a b x0 y0 ha1 ha3 hd heq => hsc ⟨z, a, b, x0, y0, ha1, ha3, hd, heq⟩)

theorem exact_equivalence : (H1 ∧ H2) ↔ OMA.R_mo_185469_R2.H2 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact main h1 h2
  · intro hbase
    constructor
    · intro m hm h360 _ _ hcub huniv _ _ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h360
      have heven : m % 2 = 0 := by
        rcases h360 with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      have hpell := pellFamily_subsumed hcub huniv
      have hex := even_not_exceptional heven
      exact hbase m hm
        (by
          rintro (h | h | h | h | h | h | h | h) <;>
            (rcases h360 with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> omega))
        (by rintro ⟨r, u, w, c, t, h1, h2, h3⟩; exact hpell r u w c t h1 h2 h3)
        (by rintro ⟨z, hz⟩; exact hcub z hz)
        (by rintro ⟨n, h | h | h | h⟩ <;> [exact (hex n).1 h; exact (hex n).2.1 h;
          exact (hex n).2.2.1 h; exact (hex n).2.2.2 h])
    · intro m hm hodd h45 _ _ _ _ _ _ _ hcub hex huniv _ _ _
      have hpell := pellFamily_subsumed hcub huniv
      have h45_4 : m % 45 ≠ 4 := by intro h; exact h45 (by simp [h])
      have h45_5 : m % 45 ≠ 5 := by intro h; exact h45 (by simp [h])
      have h45_13 : m % 45 ≠ 13 := by intro h; exact h45 (by simp [h])
      have h45_41 : m % 45 ≠ 41 := by intro h; exact h45 (by simp [h])
      exact hbase m hm
        (by rintro (h | h | h | h | h | h | h | h) <;> omega)
        (by rintro ⟨r, u, w, c, t, h1, h2, h3⟩; exact hpell r u w c t h1 h2 h3)
        (by rintro ⟨z, hz⟩; exact hcub z hz)
        (by rintro ⟨n, h | h | h | h⟩ <;> [exact (hex n).1 h; exact (hex n).2.1 h;
          exact (hex n).2.2.1 h; exact (hex n).2.2.2 h])

end OMA.R_mo_185469_R2_H2_R1
