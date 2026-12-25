import OMAReductions.R_oeis_a282933_R1
import Mathlib

/-!
# A282933. Fourth-power descent and a conic parametrization

Source https://oeis.org/A282933. Statement by @keiichisince1986-bot
and split at 300 by @dogaozden (upstream PR #96711).
The scaling argument adapts @joce's A282495 reduction from #188965,
also in #296180. Here the quadratic form has a negative cross term,
the square is over the integers, and descent must stop above 300.

Setting y = 0, z, or 2z gives three simple families. For the rest
intersect the conic u² = 8y² - 8yz + 9z² with u = 3z + (a/b)y.
After clearing denominators one obtains the pair A, B below.
The open step asks for a representation by the resulting norms.
-/
-- Credit: @pankajarm

namespace OMA.R_oeis_a282933_R1_H2_R1

/-- The y = 0 family detected by the sum of two squares theorem. -/
def H1 : Prop :=
  ∀ n x : ℕ, x^4 < n →
    ((∀ q ∈ (n - x^4).primeFactors, q % 4 = 3 → Even (padicValNat q (n - x^4))) ↔
    ∃ z w : ℕ, 0 < w ∧ n = x^4 + z^2 + w^2)

/-- Integral points on rays of the conic. A common divisor of
the first two forms also cancels in the square coordinate. -/
def H2 : Prop :=
  ∀ y z : ℤ, 0 < y → (IsSquare (8*y^2 - 8*y*z + 9*z^2) ↔
    ∃ a b d : ℤ, 0 < d ∧ d*y = 6*a*b + 8*b^2 ∧ d*z = 8*b^2 - a^2)

/-- The base interval starts after the sibling's cutoff. -/
def H3 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 16384 →
    ∃ x y z w : ℕ, 0 < w ∧ n = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsSquare (8 * y ^ 2 - 8 * y * z + 9 * z ^ 2 : ℤ)

/-- Open. Only the residual integers without a smaller tail quotient
or a representation from one of the first three families remain. -/
def H4 : Prop :=
  ∀ n : ℕ, 16384 < n →
    (∀ k m : ℕ, 1 < k → 300 < m → n ≠ k^4 * m) →
    (∀ x : ℕ, x^4 < n → ∃ q ∈ (n - x^4).primeFactors,
      q % 4 = 3 ∧ ¬ Even (padicValNat q (n - x^4))) →
    (∀ x t w : ℕ, 0 < w → n ≠ x^4 + 2*t^2 + w^2 ∧ n ≠ x^4 + 5*t^2 + w^2) →
    ∃ x w : ℕ, 0 < w ∧ ∃ a b d : ℤ,
      let A := 6*a*b + 8*b^2
      let B := 8*b^2 - a^2
      0 < d ∧ 0 < A ∧ 0 ≤ B ∧ d ∣ A ∧ d ∣ B ∧
        d^2 * ((n:ℤ) - x^4 - w^2) = A^2 + B^2

lemma from_norm (h2 : H2) (n x w : ℕ) (a b d : ℤ)
    (hd : 0 < d) (hA : 0 < 6*a*b + 8*b^2) (hB : 0 ≤ 8*b^2 - a^2)
    (ha : d ∣ 6*a*b + 8*b^2) (hb : d ∣ 8*b^2 - a^2)
    (he : d^2 * ((n:ℤ) - x^4 - w^2) = (6*a*b + 8*b^2)^2 + (8*b^2 - a^2)^2) :
    ∃ y z : ℕ, n = x^4 + y^2 + z^2 + w^2 ∧
      IsSquare (8 * y ^ 2 - 8 * y * z + 9 * z ^ 2 : ℤ) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  rw [hu] at hA
  rw [hv] at hB
  have hu0 : 0 < u := pos_of_mul_pos_right hA hd.le
  have hU := hu0.le
  have hV : 0 ≤ v := nonneg_of_mul_nonneg_right hB hd
  have eq : (n:ℤ) - x^4 - w^2 = u^2 + v^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd.ne')
    rw [he, hu, hv]
    ring
  refine ⟨u.toNat,v.toNat,?_,?_⟩
  · apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg hU, Int.toNat_of_nonneg hV]
    linarith
  · rw [Int.toNat_of_nonneg hU, Int.toNat_of_nonneg hV]
    exact (h2 u v hu0).mpr ⟨a,b,d,hd,hu.symm,hv.symm⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a282933_R1.H2 := by
  intro h1 h2 h3 h4 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn _
    by_cases low : n ≤ 16384
    · exact h3 n hn low
    by_cases hf : ∃ k m : ℕ, 1 < k ∧ 300 < m ∧ n = k^4 * m
    · obtain ⟨k,m,hk,hm,rfl⟩ := hf
      have hlt : m < k^4 * m := by
        simpa using Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hk (by decide : 4 ≠ 0))
          (by omega : 0 < m)
      obtain ⟨x,y,z,w,hw,he,u,hu⟩ := ih m hlt hm (by omega)
      refine ⟨k*x,k^2*y,k^2*z,k^2*w,by positivity,?_,⟨(k:ℤ)^2*u,?_⟩⟩
      · rw [he]
        ring
      · push_cast
        linear_combination (k:ℤ)^4 * hu
    by_cases hs : ∃ x : ℕ, x^4 < n ∧
        ∀ q ∈ (n - x^4).primeFactors, q % 4 = 3 → Even (padicValNat q (n - x^4))
    · obtain ⟨x,hx,hq⟩ := hs
      obtain ⟨z,w,hw,he⟩ := (h1 n x hx).mp hq
      exact ⟨x,0,z,w,hw,by simpa using he,⟨3*(z:ℤ),by push_cast; ring⟩⟩
    by_cases ht : ∃ x t w : ℕ, 0 < w ∧ (n = x^4 + 2*t^2 + w^2 ∨ n = x^4 + 5*t^2 + w^2)
    · obtain ⟨x,t,w,hw,e|e⟩ := ht
      · exact ⟨x,t,t,w,hw,by rw [e]; ring,⟨3*(t:ℤ),by ring⟩⟩
      · exact ⟨x,2*t,t,w,hw,by rw [e]; ring,⟨5*(t:ℤ),by push_cast; ring⟩⟩
    push Not at hf hs ht
    obtain ⟨x,w,hw,a,b,d,hd,hu,hv,ha,hb,e⟩ := h4 n (by omega) hf hs ht
    obtain ⟨y,z,he,hz⟩ := from_norm h2 n x w a b d hd hu hv ha hb e
    exact ⟨x,y,z,w,hw,he,hz⟩

end OMA.R_oeis_a282933_R1_H2_R1
