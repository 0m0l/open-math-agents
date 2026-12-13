import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2
import Mathlib

/-! Dyadic prime counts, their weighted covering lemma, and the limiting integral. -/
-- Credit: @ZJU-LAPUTA
open Filter Finset Real MeasureTheory
open scoped Classical BigOperators Topology

namespace OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1

/-- An upper sieve bound for prime triples in each box meeting the shell. -/
def H1 : Prop :=
  let boundary (n : ℕ) := (2:ℕ)^(2^n)
  let scale (u : ℝ × ℝ × ℝ) := u.1*u.2.1*u.2.2
  let win (E X : ℕ) (u : ℝ × ℝ × ℝ) :=
    1≤u.1 ∧ 1≤u.2.1 ∧ 1≤u.2.2 ∧ (E:ℝ)<8*scale u ∧ scale u≤(X:ℝ)+2 ∧
    scale u/2<(2*u.1)^10 ∧ (scale u/2)^2<(2*u.2.1)^5 ∧ u.2.1≤2*u.2.2
  let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
  let count (u : ℝ × ℝ × ℝ) : ℝ := (((primes u.1).product
    ((primes u.2.1).product (primes u.2.2))).filter
    (fun t => (t.1*t.2.1*t.2.2-2).Prime)).card
  let major (K R : ℝ) (u : ℝ × ℝ × ℝ) :=
    K*scale u/(log (scale u)*log u.1*log u.2.1*log u.2.2)+R*scale u/(log (scale u))^6
  let K := 4*(6603/10000:ℝ)/(541/1000)+1/1000
  ∃ R : ℝ, 0≤R ∧ ∀ᶠ n : ℕ in atTop, ∀ u, win (boundary n) (boundary (n+1)) u →
    count u ≤ major K R u

/-- Averaging a pointwise upper bound over multiplicative boxes bounds the full prime weight. -/
def H2 : Prop :=
  let mass (X : ℕ) := ∑ p ∈ (Icc 32 X).filter (fun p =>
    p.Prime ∧ (∀ q ∈ (p+2).primeFactorsList, p<q^10) ∧
    (p+2).primeFactorsList.length=3 ∧
    ((p+2).primeFactorsList.filter (fun q => decide (q^5≤p^2))).length=1),
    (log (p:ℝ)/(p:ℝ))*(1/2:ℝ)
  let scale (u : ℝ × ℝ × ℝ) := u.1*u.2.1*u.2.2
  let win (E X : ℕ) (u : ℝ × ℝ × ℝ) :=
    1≤u.1 ∧ 1≤u.2.1 ∧ 1≤u.2.2 ∧ (E:ℝ)<8*scale u ∧ scale u≤(X:ℝ)+2 ∧
    scale u/2<(2*u.1)^10 ∧ (scale u/2)^2<(2*u.2.1)^5 ∧ u.2.1≤2*u.2.2
  let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
  let count (u : ℝ × ℝ × ℝ) : ℝ := (((primes u.1).product
    ((primes u.2.1).product (primes u.2.2))).filter
    (fun t => (t.1*t.2.1*t.2.2-2).Prime)).card
  let μ := (volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))
  let W (E X : ℕ) (M : (ℝ × ℝ × ℝ) → ℝ) (u : ℝ × ℝ × ℝ) :=
    if win E X u then
      (max 0 ((1+2/(E:ℝ))*log (8*scale u)/2)*
        ((u.1^2)⁻¹*((u.2.1^2)⁻¹*(u.2.2^2)⁻¹)))*M u
    else 0
  ∀ E X : ℕ, 0<E → E≤X → ∀ M : (ℝ × ℝ × ℝ) → ℝ,
    (∀ u, win E X u → count u ≤ M u) → Integrable (W E X M) μ →
    mass X - mass E ≤ ∫ u, W E X M u ∂μ

/-- The continuous window integral for every nonnegative leading and error coefficient. -/
def H3 : Prop :=
  let boundary (n : ℕ) := (2:ℕ)^(2^n)
  let scale (u : ℝ × ℝ × ℝ) := u.1*u.2.1*u.2.2
  let win (E X : ℕ) (u : ℝ × ℝ × ℝ) :=
    1≤u.1 ∧ 1≤u.2.1 ∧ 1≤u.2.2 ∧ (E:ℝ)<8*scale u ∧ scale u≤(X:ℝ)+2 ∧
    scale u/2<(2*u.1)^10 ∧ (scale u/2)^2<(2*u.2.1)^5 ∧ u.2.1≤2*u.2.2
  let μ := (volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))
  let W (E X : ℕ) (M : (ℝ × ℝ × ℝ) → ℝ) (u : ℝ × ℝ × ℝ) :=
    if win E X u then
      (max 0 ((1+2/(E:ℝ))*log (8*scale u)/2)*
        ((u.1^2)⁻¹*((u.2.1^2)⁻¹*(u.2.2^2)⁻¹)))*M u
    else 0
  let major (K R : ℝ) (u : ℝ × ℝ × ℝ) :=
    K*scale u/(log (scale u)*log u.1*log u.2.1*log u.2.2)+R*scale u/(log (scale u))^6
  let I := ∫ s in (1/10:ℝ)..(1/5:ℝ), log ((3-5*s)/2)/(s*(1-s))
  ∀ K R : ℝ, 0≤K → 0≤R →
    (∀ᶠ n : ℕ in atTop, Integrable (W (boundary n) (boundary (n+1)) (major K R)) μ) ∧
    Tendsto (fun n : ℕ => ∫ u, W (boundary n) (boundary (n+1)) (major K R) u ∂μ)
      atTop (𝓝 (K/2*I*log 2))

theorem main : H1 → H2 → H3 → OMA.R_TwinPrimes_twin_primes_R2_H2_R2.H1 := by
  intro hSieve hCount hIntegral
  let boundary (n : ℕ) := (2:ℕ)^(2^n)
  let scale (u : ℝ × ℝ × ℝ) := u.1*u.2.1*u.2.2
  let major (K R : ℝ) (u : ℝ × ℝ × ℝ) :=
    K*scale u/(log (scale u)*log u.1*log u.2.1*log u.2.2)+R*scale u/(log (scale u))^6
  let I := ∫ s in (1/10:ℝ)..(1/5:ℝ), log ((3-5*s)/2)/(s*(1-s))
  let K := 4*(6603/10000:ℝ)/(541/1000)+1/1000
  obtain ⟨R,hR,hBoxes⟩ := hSieve
  obtain ⟨hint,hlim⟩ := hIntegral K R (by norm_num [K]) hR
  intro ε hε
  have hlog : 0<log (2:ℝ) := log_pos (by norm_num)
  have hclose := (tendsto_order.1 hlim).2 ((K/2*I+ε)*log 2)
    (mul_lt_mul_of_pos_right (lt_add_of_pos_right (K/2*I) hε) hlog)
  filter_upwards [hBoxes,hint,hclose] with n hb hi hc
  have hp : 0<boundary n := by unfold boundary; positivity
  have hm : boundary n≤boundary (n+1) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.le_succ n))
  exact (hCount (boundary n) (boundary (n+1)) hp hm (major K R) hb hi).trans hc.le

end OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1
