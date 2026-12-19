import OMAReductions.R_oeis_a266003_R1

/-!
-- uses note #2516459 by @vavo (the affine identity)
-- uses note #2516557 by @vavo (fixed multiplier idea)
-- see also note #2527435 by @BlackCatAndWhiteRabbit on the scaling obstruction

We obtain an integral point at B^12 m for EVERY integer m, B = 16791852.
Equivalently the weighted denominators at m divide B^3, B^4 and B^6.
This uses a multiple of the slope which is itself a twelfth power.
It remains to descend one prime at a time, separating the bad
characteristics 2 and 3 of the gradient from the four other primes.
-/

namespace OMA.R_oeis_a266003_R1_H2_R1

theorem seed (m : ℤ) :
    ∃ x y z : ℕ, (x : ℤ)^4 - (y : ℤ)^3 + (z : ℤ)^2 = 16791852^12 * m := by
  let t := -32 - 2330972593661198592*m
  let x := 159844837636*t^3 + 842542139179356*t + 273903400289868888
  let y := 2904860234359028*t^4 - 49899689105819382984*t^2 +
    3542999930643019271040*t + 319078437813708635165796
  let z := 154463613264133357959544*t^6 - 4133519457922912722166957224*t^4 +
    275842226201373767598715911936*t^3 + 40726968030169615910194447936968*t^2 -
    2821829003060403578231537898489216*t - 141273114472394136716414864533333272
  have e : x^4 - y^3 + z^2 = 16791852^12 * m := by
    dsimp [x,y,z,t]
    ring
  have hy : 0 ≤ y := by
    rcases le_or_gt m 0 with h|h
    · by_contra! neg
      have h₁ : 0 < (-y)^3 := pow_pos (neg_pos.mpr neg) _
      have h₂ : 16791852^12 * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) h
      linarith only [e,h₁,h₂,sq_nonneg z,sq_nonneg (x^2)]
    · obtain ⟨u,hu⟩ : ∃ u : ℤ, 0 ≤ u ∧ t = -(u+1000) :=
        ⟨-t-1000,by unfold t; omega,by ring⟩
      obtain ⟨hu,ht⟩ := hu
      unfold y
      rw [ht]
      ring_nf
      positivity
  refine ⟨x.natAbs,y.toNat,z.natAbs,?_⟩
  rw [Int.toNat_of_nonneg hy, Int.natCast_natAbs, Int.natCast_natAbs,
      ← abs_pow, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ x^4),
      abs_of_nonneg (by positivity : 0 ≤ z^2)]
  exact e

def H1 : Prop := ∀ (p : ℕ), p ∈ ({2,3} : Finset ℕ) → ∀ m : ℤ,
  (∃ x y z : ℕ, (x : ℤ)^4 - (y : ℤ)^3 + (z : ℤ)^2 = (p : ℤ)^12 * m) →
  ∃ x y z : ℕ, (x : ℤ)^4 - (y : ℤ)^3 + (z : ℤ)^2 = m

def H2 : Prop := ∀ (p : ℕ), p ∈ ({7,11,17,1069} : Finset ℕ) → ∀ m : ℤ,
  (∃ x y z : ℕ, (x : ℤ)^4 - (y : ℤ)^3 + (z : ℤ)^2 = (p : ℤ)^12 * m) →
  ∃ x y z : ℕ, (x : ℤ)^4 - (y : ℤ)^3 + (z : ℤ)^2 = m

theorem main : H1 → H2 → OMA.R_oeis_a266003_R1.H2 := by
  intro small large m _ _
  apply small 2 (by decide)
  apply small 2 (by decide)
  apply small 3 (by decide)
  apply large 7 (by decide)
  apply large 11 (by decide)
  apply large 17 (by decide)
  apply large 1069 (by decide)
  obtain ⟨x,y,z,h⟩ := seed m
  exact ⟨x,y,z,h.trans (by norm_num; ring)⟩

end OMA.R_oeis_a266003_R1_H2_R1
