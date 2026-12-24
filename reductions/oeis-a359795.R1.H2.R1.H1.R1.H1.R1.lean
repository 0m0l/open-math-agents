import OMAReductions.R_oeis_a359795_R1_H2_R1_H1_R1

/-!
# A cubic separation bound for the lower side of the A359795 square window

The original step is due to @jknollm and the adjacent-square reduction is
from @qtyan0721. The common minimum is a, in the original zero-based notation.
For x = k+1, D = 2^(2*r+1), m = 2^(a+2), z = x+m*(D-x*(x+1)), the
quadratic truncation of the inverse congruence misses x by a NONZERO
multiple of m^3 when m^2 divides D. The strictness uses an odd factor of D.
H1 isolates the size estimates suggested by Bauer and Bennett, Ramanujan J.
6 (2002), Corollary 1.7. H2 is a reciprocal-sum estimate. What remains in
H3 at large scales is a collision with a second early disagreement.
No theorem of Diophantine approximation is assumed in the proved lemmas.
-/

namespace OMA.R_oeis_a359795_R1_H2_R1_H1_R1_H1_R1

/- A nonzero third-order residue for an arbitrary power of two.
The sign of m is free. All congruence witnesses are explicit. -/
private theorem odd_factor (b : Int) (hb : b % 2 = 1) (n : Nat)
    (h : b ∣ (2 : Int)^n) : b ∣ 1 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih
    rw [Int.pow_succ] at h
    obtain ⟨x,hx⟩ := h
    have he : b = 2 * (b/2) + 1 := by omega
    refine ⟨(2:Int)^n - b/2*x, ?_⟩
    grind

private theorem not_exact (x m z t u v : Int) (n : Nat)
    (hm : m ≠ 0)
    (hx : x = z + m*v)
    (hv : v = x*(x+1) - 2^n)
    (ht : t = z*(z+1)) (hu : u = 2*z+1) :
    x ≠ z + m*t + m^2*t*u := by
  intro he
  have hh : v = t*(1+m*u) := by
    apply Int.eq_of_mul_eq_mul_left hm
    grind
  have ha : (2:Int)^n = t + m*v*u + m^2*v^2 - v := by grind
  let B := u^2 + t*(1+m*u)^2
  have hd : (2:Int)^n = B*(m^2*t) := by
    unfold B
    grind
  have hpos : 0 < (2:Int)^n := Int.pow_pos (by decide)
  have ht0 : t ≠ 0 := by
    intro ht0
    rw [ht0,Int.mul_zero,Int.mul_zero] at hd
    omega
  have htpos : 0 < t := by
    rcases Int.lt_or_le z 0 with hn | hn
    · have := Int.mul_nonneg (show 0 ≤ -z by omega) (show 0 ≤ -(z+1) by omega)
      rw [Int.neg_mul_neg] at this
      omega
    · have := Int.mul_nonneg hn (show 0 ≤ z+1 by omega)
      omega
  have ht2 : t % 2 = 0 := by
    rw [ht,Int.mul_emod]
    have hz : z%2 = 0 ∨ z%2 = 1 := by omega
    rcases hz with h|h
    · rw [h,Int.zero_mul]; decide
    · rw [show (z+1)%2 = 0 by omega,Int.mul_zero]; decide
  have hsq : u^2 = 4*t + 1 := by grind
  have hb : B % 2 = 1 := by
    unfold B
    rw [hsq,Int.add_emod,Int.mul_emod t,ht2, Int.zero_mul]
    omega
  have hnn : 0 ≤ (1+m*u)^2 := by
    rw [Int.pow_succ,Int.pow_one]
    rcases Int.lt_or_le (1+m*u) 0 with hl | hl
    · have hl' : 0 ≤ -(1+m*u) := by omega
      have hh' := Int.mul_nonneg hl' hl'
      rw [Int.neg_mul_neg] at hh'
      exact hh'
    · exact Int.mul_nonneg hl hl
  have hn := Int.mul_nonneg (Int.le_of_lt htpos) hnn
  have h1 : 1 < B := by unfold B; omega
  have := Int.eq_one_of_dvd_one (by omega : 0 ≤ B) (odd_factor B hb n ⟨m^2*t,hd⟩)
  omega

theorem cube_gap (x m : Int) (n : Nat) (hm : m ≠ 0)
    (hD : m^2 ∣ (2:Int)^n) :
    let z := x + m*(2^n-x*(x+1))
    let t := z*(z+1)
    let R := x - (z + m*t + m^2*t*(2*z+1))
    m^3 ∣ R ∧ R ≠ 0 := by
  let z := x + m*(2^n-x*(x+1))
  let t := z*(z+1)
  let u := 2*z+1
  let v := x*(x+1) - 2^n
  have hx : x = z + m*v := by unfold z v; grind
  have he := not_exact x m z t u v n hm hx rfl rfl rfl
  change m^3 ∣ x - (z + m*t + m^2*t*u) ∧ x - (z + m*t + m^2*t*u) ≠ 0
  refine ⟨?_, by omega⟩
  obtain ⟨d,hd⟩ := hD
  let w := v*u + m*v^2 - m*d
  have h0 : v = t + m*v*u + m^2*v^2 - m^2*d := by
    have ht : t = z*(z+1) := rfl
    have hu : u = 2*z+1 := rfl
    have hv : v = x*(x+1) - 2^n := rfl
    grind
  have h1 : v = t + m*w := by unfold w; grind
  have h2 : w = t*u + m*(w*u+v^2-d) := by
    have hw : w = v*u + m*v^2 - m*d := rfl
    grind
  refine ⟨w*u+v^2-d, ?_⟩
  grind

theorem prevent_small_lift (x m : Int) (n : Nat)
    (hm : m ≠ 0) (hD : m^2 ∣ (2:Int)^n)
    (hx : 2*x.natAbs < m.natAbs^3) :
    let z := x + m*(2^n-x*(x+1))
    let t := z*(z+1)
    let P := z + m*t + m^2*t*(2*z+1)
    2*P.natAbs < m.natAbs^3 → False := by
  intro z t P hp
  obtain ⟨hd,hne⟩ := cube_gap x m n hm hD
  have hlt : (x-P).natAbs < (m^3).natAbs := by
    rw [Int.natAbs_pow]
    omega
  exact hne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt)

/-- The arithmetic window. A dyadic square estimate at the two scales
2*r+3 and 2*r+2*a+7 suffices. -/
def H1 : Prop :=
  ∀ k a r : ℕ, 200 ≤ r →
    (k+1)^2 < 2^(2*r+1) → 2^(2*r+1) < (k+2)^2 →
    let x : Int := ↑(k+1)
    let m : Int := 2^(a+2)
    let z := x + m*(2^(2*r+1)-x*(x+1))
    let t := z*(z+1)
    (4*(z.natAbs+2))^111 ≤ 2^(13*r) →
    m^2 ∣ (2:Int)^(2*r+1) ∧ 2*x.natAbs < m.natAbs^3 ∧
    2*(z + m*t + m^2*t*(2*z+1)).natAbs < m.natAbs^3

/-- Reciprocal sums for supports agreeing from offset 2 up to the cutoff. -/
def H2 : Prop :=
  let W (b : ℕ) (U : Finset ℕ) :=
    ∑ I ∈ U.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)
  ∀ k a r : ℕ, ∀ S T : Finset ℕ,
    5 ≤ k → Odd k → k % 3 ≠ 1 → S.card = k → T.card = k →
    a ∈ S → a ∈ T → (∀ i ∈ S, a ≤ i) → (∀ i ∈ T, a ≤ i) →
    (∑ i ∈ S, (i+1)) = (∑ i ∈ T, (i+1)) + 2*r →
    (k+1)^2 < 2^(2*r+1) → 2^(2*r+1) < (k+2)^2 →
    (k-1)*(k+1)*(2^(a+1)*(k+2)+1) < (2^(a+1)*(k-1)+2)*2^(2*r+1) →
    (2^(a+1)*k+1)*2^(2*r+1) < k*(k+2)*(2^(a+1)*(k+1)+2) →
    2^(2*r+1) ≤ (k+1)*(k+2) →
    200 ≤ r →
    (∀ j : ℕ, 2 ≤ j → 111*j < 98*r+666 → (a+j ∈ S ↔ a+j ∈ T)) →
    W 1 S = W 3 T →
    let x : Int := ↑(k+1)
    let m : Int := 2^(a+2)
    let z := x + m*(2^(2*r+1)-x*(x+1))
    (4*(z.natAbs+2))^111 ≤ 2^(13*r)

/-- Small scales or a second differing digit strictly before the cutoff. -/
def H3 : Prop :=
  let W (b : ℕ) (U : Finset ℕ) :=
    ∑ I ∈ U.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)
  ∀ k a r : ℕ, ∀ S T : Finset ℕ,
    5 ≤ k → Odd k → k % 3 ≠ 1 → S.card = k → T.card = k →
    a ∈ S → a ∈ T → (∀ i ∈ S, a ≤ i) → (∀ i ∈ T, a ≤ i) →
    (∑ i ∈ S, (i+1)) = (∑ i ∈ T, (i+1)) + 2*r →
    (k+1)^2 < 2^(2*r+1) → 2^(2*r+1) < (k+2)^2 →
    (k-1)*(k+1)*(2^(a+1)*(k+2)+1) < (2^(a+1)*(k-1)+2)*2^(2*r+1) →
    (2^(a+1)*k+1)*2^(2*r+1) < k*(k+2)*(2^(a+1)*(k+1)+2) →
    2^(2*r+1) ≤ (k+1)*(k+2) →
    (r < 200 ∨ ∃ j : ℕ, 2 ≤ j ∧ 111*j < 98*r+666 ∧ ¬(a+j ∈ S ↔ a+j ∈ T)) →
    W 1 S ≠ W 3 T

theorem main : H1 → H2 → H3 → OMA.R_oeis_a359795_R1_H2_R1_H1_R1.H1 := by
  intro sizes tails early k a r S T hk ho ht hs hu ha hb ls lt hsum ld ud ll uu low he
  have e := early k a r S T hk ho ht hs hu ha hb ls lt hsum ld ud ll uu low
  have hr : 200 ≤ r := Nat.le_of_not_lt (fun h => e (Or.inl h) he)
  have same : ∀ j : ℕ, 2 ≤ j → 111*j < 98*r+666 → (a+j ∈ S ↔ a+j ∈ T) := by
    intro j hj hj'
    apply Classical.byContradiction
    intro hn
    exact e (Or.inr ⟨j,hj,hj',hn⟩) he
  have bound := tails k a r S T hk ho ht hs hu ha hb ls lt hsum ld ud ll uu low hr same he
  obtain ⟨divD, smallN, smallP⟩ := sizes k a r hr ld ud bound
  exact prevent_small_lift (↑(k+1)) (2^(a+2)) (2*r+1)
    (Int.pow_ne_zero (by decide)) divD smallN smallP

end OMA.R_oeis_a359795_R1_H2_R1_H1_R1_H1_R1

