import OMAReductions.R_oeis_a198443_R1

/-!
# Two growing families of bases for the square–fifth-power gap

For a base near `t²`, multiply the second-order expansion of its five-halves
power by eight. The resulting polynomial is integral. For `x=t²+c` it lies
strictly below `8√(x⁵)`, forcing any larger square root to miss it by at
least one unit on this integral scale. For `x=t²−c` the polynomial lies on
the other side; its squared overshoot gives a positive lower bound even
when it is divisible by eight. All comparisons below use integer arithmetic.

The parent reduction by @gblacher2 treats exact squares. OEIS A198443,
by Artur Jasinski, reports numerical search for x < 10^8. These bands
have unbounded base and their allowed width grows with the square root.
-/

namespace OMA.R_oeis_a198443_R1_H2_R1

open OMA.S_oeis_a198443

/-- A lower bound for every square strictly above the fifth power of t²+c. -/
theorem fifth_gap_in_band (t c y : ℕ) (ht : 64*c^3 ≤ t)
    (hy : (t^2+c)^5 < y^2) : t^5 + 8*(t^2+c)^5 ≤ 8*y^2 := by
  let z := 8*t^5 + 20*c*t^3 + 15*c^2*t
  have hc3 : c ≤ c^3 := Nat.le_self_pow (by decide) _
  have ht2 : t ≤ t^2 := Nat.le_self_pow (by decide) _
  have hct : 8*c ≤ t^2 := by omega
  have hfour := Nat.mul_le_mul_right (c^3*t^2) hct
  have hfive := Nat.mul_le_mul_right (c^4) hct
  have hlim := Nat.mul_le_mul_right (t^4) ht
  have identity : 64*(t^2+c)^5 =
      z^2 + 40*c^3*t^4 + 95*c^4*t^2 + 64*c^5 := by dsimp [z]; ring
  have hz : z^2 < (8*y)^2 := by
    have hz' : z^2 ≤ 64*(t^2+c)^5 := by omega
    calc
      z^2 ≤ 64*(t^2+c)^5 := hz'
      _ < 64*y^2 := by omega
      _ = (8*y)^2 := by ring
  have hzle : z+1 ≤ 8*y := by
    by_contra! h
    have sq := Nat.pow_le_pow_left (show 8*y ≤ z by omega) 2
    omega
  have hzsq := Nat.pow_le_pow_left hzle 2
  have hgap : 40*c^3*t^4 + 95*c^4*t^2 + 64*c^5 ≤ t^5 := by
    nlinarith only [hfour, hfive, hlim, Nat.zero_le (c^3*t^4)]
  have hrest : 64*(t^2+c)^5 ≤ z^2 + t^5 := by omega
  have hbig : 8*t^5 ≤ z := by dsimp [z]; omega
  have hnear : z^2 + 2*z + 1 ≤ 64*y^2 := by
    convert hzsq using 1 <;> ring
  omega


/-- Below a square, the same second-order approximation lies on the other side. -/
theorem fifth_gap_below_band (t c x y : ℕ) (hc : 0 < c) (ht : 64*c^3 ≤ t)
    (hx : x+c=t^2) (hy : x^5 < y^2) : t^4 + 4*x^5 ≤ 4*y^2 := by
  have hc3 : c ≤ c^3 := Nat.le_self_pow (by decide) _
  have ht2 : t ≤ t^2 := Nat.le_self_pow (by decide) _
  have hct : 8*c ≤ t^2 := by omega
  have hpos : 1 ≤ c^3 := Nat.one_le_pow _ _ hc
  have hd1 := Nat.mul_le_mul_right (c^3*t^2) hct
  have hd2 := Nat.mul_le_mul_right (c^4) hct
  have hlim := Nat.mul_le_mul_right (t^4) ht
  have hlow := Nat.mul_le_mul_right (t^4) hpos
  have hsize := Nat.mul_le_mul_right (t^3) hct
  have hzpos : 20*c*t^3 + 4*t^5 ≤ 8*t^5 + 15*c^2*t := by
    nlinarith only [hsize, Nat.zero_le (c*t^3), Nat.zero_le (c^2*t)]
  let z := 8*t^5 + 15*c^2*t - 20*c*t^3
  have hz : z + 20*c*t^3 = 8*t^5 + 15*c^2*t := by dsimp [z]; omega
  have hzlarge : 4*t^5 ≤ z := by omega
  have identity : z^2 + 95*c^4*t^2 = 64*x^5 + 40*c^3*t^4 + 64*c^5 := by
    have hxsum : (x:ℤ)+(c:ℤ)=(t:ℤ)^2 := by exact_mod_cast hx
    have hx' : (x : ℤ) = (t:ℤ)^2 - (c:ℤ) := by omega
    have hz' : (z:ℤ) + 20*c*t^3 = 8*(t:ℤ)^5 + 15*c^2*t := by exact_mod_cast hz
    have he : (z:ℤ) = 8*(t:ℤ)^5 - 20*c*t^3 + 15*c^2*t := by omega
    have hi : (z:ℤ)^2 + 95*c^4*t^2 = 64*(x:ℤ)^5 + 40*c^3*t^4 + 64*c^5 := by
      rw [he, hx']; ring
    exact_mod_cast hi
  have upper : z^2 ≤ 64*x^5 + t^5 := by
    nlinarith only [identity, hd1, hd2, hlim, Nat.zero_le (c^3*t^4)]
  have lower : 64*x^5 + 16*t^4 ≤ z^2 := by
    nlinarith only [identity, hd1, hlow, Nat.zero_le (c^3*t^4), Nat.zero_le (c^5)]
  have hnear : z ≤ 8*y := by
    by_contra! h
    have hh := Nat.pow_le_pow_left (show 8*y+1 ≤ z by omega) 2
    have hstrict : 64*x^5 < 64*y^2 := by omega
    have hu : 64*y^2 + 16*y+1 ≤ z^2 := by convert hh using 1; ring
    have hdiff : 16*y+1 < t^5 := by omega
    have hu' : 8*y+1 ≤ t^5 := by omega
    have hz' := Nat.pow_le_pow_left hu' 2
    have hcontra : 64*y^2 ≤ 64*x^5 := by
      have hxa : t^2 ≤ 2*x := by omega
      have hxp := Nat.pow_le_pow_left hxa 5
      nlinarith only [hxp, hz', Nat.zero_le y, Nat.zero_le (x^5)]
    omega
  have hsq := Nat.pow_le_pow_left hnear 2
  have hh : z^2 ≤ 64*y^2 := by convert hsq using 1; ring
  omega

/-- Remaining bases in the lower half of an interval between successive squares.
The quintic bound excludes a widening band above its lower endpoint. -/
def H1 : Prop := ∀ i t c : ℕ, i < 31 → 0 < c → c ≤ t →
  xs.getD i 0 ≤ t^2+c → 1023 < t^2+c →
  (t < 64*c^3 ∨ t^5 < 8*ds.getD i 0) → ds.getD i 0 + (t^2+c)^5 ≤ (Nat.sqrt ((t^2+c)^5)+1)^2

/-- Remaining bases in the upper half of an interval between successive squares.
The quartic bound excludes a widening band below its upper endpoint. -/
def H2 : Prop := ∀ i t c x : ℕ, i < 31 → 0 < c → c < t → x+c=t^2 →
  xs.getD i 0 ≤ x → 1023 < x →
  (t < 64*c^3 ∨ t^4 < 4*ds.getD i 0) → ds.getD i 0 + x^5 ≤ (Nat.sqrt (x^5)+1)^2

theorem main : H1 → H2 → OMA.R_oeis_a198443_R1.H2 := by
  intro above below i hi x hx hxlarge hnon
  let t := Nat.sqrt x
  have hlo : t^2 < x := by
    have h := Nat.sqrt_le' x
    have hne : x ≠ t^2 := fun e => hnon ⟨t,e⟩
    change t^2 ≤ x at h
    omega
  have hhi : x < (t+1)^2 := Nat.lt_succ_sqrt' x
  have expand : (t+1)^2 = t^2+2*t+1 := by ring
  have hy : x^5 < (Nat.sqrt (x^5)+1)^2 := Nat.lt_succ_sqrt' (x^5)
  by_cases hhalf : x ≤ t^2+t
  · let c := x-t^2
    have hxc : t^2+c=x := by dsimp [c]; omega
    have hc : 0<c := by dsimp [c]; omega
    have hct : c≤t := by dsimp [c]; omega
    by_cases rem : t < 64*c^3 ∨ t^5 < 8*ds.getD i 0
    · exact hxc ▸ above i t c hi hc hct (hxc ▸ hx) (hxc ▸ hxlarge) rem
    · have ht : 64*c^3 ≤ t := by omega
      have h := fifth_gap_in_band t c _ ht (hxc ▸ hy)
      rw [hxc] at h
      omega
  · let c := (t+1)^2-x
    have he : x+c=(t+1)^2 := by dsimp [c]; omega
    have hc : 0<c := by dsimp [c]; omega
    have hct : c<t+1 := by dsimp [c]; omega
    by_cases rem : t+1 < 64*c^3 ∨ (t+1)^4 < 4*ds.getD i 0
    · exact below i (t+1) c x hi hc hct he hx hxlarge rem
    · have ht : 64*c^3 ≤ t+1 := by omega
      have h := fifth_gap_below_band (t+1) c x _ hc ht he hy
      omega

end OMA.R_oeis_a198443_R1_H2_R1
