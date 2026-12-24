import OMAReductions.R_oeis_a259899_R1
import Mathlib

/- A259899: separate the spectral sign envelope from one-sided approximation
on the quadratic height grid. The correction is chosen using the formal
expansion from desk note 1213910. With x = L/sqrt(n), put E = x d/dx.
Then g = -(E+9)(E+3)f/24, f' = heightDensity/sqrt(pi). At the simple
stationary point of heightDensity this gives the expression for q below.
The unresolved arithmetic condition only concerns the positive side of
the gap. An exact square is on the rising side, not an obstruction. -/
namespace OMA.R_oeis_a259899_R1_H3_R1

open OMA.S_oeis_a259899

/-- Locate a maximizer and bound its canonical intercept. -/
def H1 : Prop :=
  ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
    q = K / 12 * (17*K + (K^2-2) * deriv (deriv (deriv heightDensity)) K /
      deriv (deriv heightDensity) K) ∧
    267/100 ≤ K^2 ∧ K^2 ≤ 269/100 ∧ 359/100 ≤ q ∧ q ≤ 360/100

/-- A sign estimate on the crossing strip. No sign is required in the
thin band above K^2*n+q of width K^2/(4L^2), except for the base L=3. -/
def H2 : Prop :=
  let F (n h : ℕ) : ℝ :=
    2 / ((h:ℝ)+2) * ∑ j ∈ Finset.range (h+1),
      let θ := Real.pi * ((j:ℝ)+1) / ((h:ℝ)+2)
      (Real.sin θ)^2 * (2 * Real.cos θ)^(2*n)
  ∀ K q : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
    q = K / 12 * (17*K + (K^2-2) * deriv (deriv (deriv heightDensity)) K /
      deriv (deriv heightDensity) K) →
    ∀ n k : ℕ, 1 ≤ n →
      let L := (k:ℝ)+3
      let y := K^2 * n + q
      (L-1)^2 ≤ y → y ≤ (L+1)^2 →
      (L^2 ≤ y → 2 * F n (k+1) < F n k + F n (k+2)) ∧
      (y < L^2 → (k = 0 ∨ K^2 ≤ 4 * L^2 * (L^2 - y)) →
        F n k + F n (k+2) ≤ 2 * F n (k+1))

/-- One-sided separation on heights, independent of the finite path sums. -/
def H3 : Prop :=
  ∀ K q : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
    q = K / 12 * (17*K + (K^2-2) * deriv (deriv (deriv heightDensity)) K /
      deriv (deriv heightDensity) K) →
    ∀ L : ℕ, 4 ≤ L →
      let z := Int.fract (((L:ℝ)^2-q)/K^2)
      z = 0 ∨ 1 ≤ 4 * (L:ℝ)^2 * z

/-- A sign test can enter the omitted band only at the floor of the
real crossing row. If the crossing is integral no row enters the band. -/
lemma narrow_band (s q L : ℝ) (n : ℕ) (hs : 0 < s) (hL : 1 ≤ L)
    (h : s*n+q < L^2) (small : 4 * L^2 * (L^2-(s*n+q)) < s) :
    ⌊(L^2-q)/s⌋ = (n : ℤ) ∧
    0 < Int.fract ((L^2-q)/s) ∧ 4 * L^2 * Int.fract ((L^2-q)/s) < 1 := by
  have lt : (n:ℝ) < (L^2-q)/s := (lt_div_iff₀ hs).mpr (by linarith)
  have h4 : (1:ℝ) ≤ 4*L^2 := by nlinarith
  have lo := mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr h.le)
  have ub : (L^2-q)/s < (n:ℝ)+1 := (div_lt_iff₀ hs).mpr (by linarith)
  have eq : ⌊(L^2-q)/s⌋ = (n:ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨lt.le,ub⟩
  refine ⟨eq, ?_⟩
  rw [Int.fract,eq,Int.cast_natCast]
  refine ⟨sub_pos.mpr lt,?_⟩
  rw [div_sub' hs.ne', ← mul_div_assoc]
  exact (div_lt_iff₀ hs).mpr (by linarith)

lemma bracket (s q : ℝ) (sl : 267/100 ≤ s) (su : s ≤ 269/100)
    (ql : 359/100 ≤ q) (qu : q ≤ 360/100) (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ (m:ℤ) = ⌊Real.sqrt (s*n+q)-1⌋ ∧
      ((m:ℝ)+1)^2 ≤ s*n+q ∧ s*n+q < ((m:ℝ)+2)^2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 4 ≤ s*n+q := by nlinarith
  have hu : s*n+q < ((n:ℝ)+2)^2 := by nlinarith
  set x := Real.sqrt (s*n+q)
  have hsq : x^2 = s*n+q := Real.sq_sqrt (by linarith)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have h2 : 2 ≤ x := by nlinarith
  let m := ⌊x-1⌋₊
  have hm : (m:ℝ) ≤ x-1 := Nat.floor_le (by linarith)
  have he : x-1 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have one : (1:ℝ) ≤ m := by
    exact_mod_cast (show 1 ≤ m from (Nat.le_floor (by norm_num; linarith)))
  have ub : (m:ℝ) < (n:ℝ)+1 := by
    have : x < (n:ℝ)+2 := by nlinarith
    linarith
  refine ⟨m,by exact_mod_cast one,?_,?_,?_,?_⟩
  · have : m < n+1 := by exact_mod_cast ub
    omega
  · symm
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨hm,he⟩
  · nlinarith
  · nlinarith

theorem main : H1 → H2 → H3 → OMA.R_oeis_a259899_R1.H3 := by
  intro locate sign gap
  obtain ⟨K,q,hK,hmax,hq,hsl,hsu,hql,hqu⟩ := locate
  have hs : 0 < K^2 := by positivity
  refine ⟨K,q,hK,hmax,by linarith,?_⟩
  intro n hn
  obtain ⟨m,h1,h2,hf,hl,hu⟩ := bracket _ _ hsl hsu hql hqu n hn
  refine ⟨m,h1,h2,hf,?_,?_⟩
  · intro k hk
    subst m
    push_cast at hl hu
    have hk' : (0:ℝ) ≤ k := by positivity
    apply (sign K q hK hmax hq n k hn (by nlinarith) (by nlinarith)).1
    nlinarith
  · intro k hk _
    subst m
    push_cast at hl hu
    have hk' : (0:ℝ) ≤ k := by positivity
    have hy : K^2*n+q < ((k:ℝ)+3)^2 := by linarith
    apply (sign K q hK hmax hq n k hn (by nlinarith) (by nlinarith)).2 hy
    by_cases h : k = 0
    · exact Or.inl h
    right
    by_contra! small
    have bad := narrow_band _ _ _ _ hs (by linarith : 1 ≤ (k:ℝ)+3) hy small
    have hg := gap K q hK hmax hq (k+3) (by omega)
    dsimp only at hg
    push_cast at hg
    exact hg.elim (ne_of_gt bad.2.1) (not_le.mpr bad.2.2)

end OMA.R_oeis_a259899_R1_H3_R1

