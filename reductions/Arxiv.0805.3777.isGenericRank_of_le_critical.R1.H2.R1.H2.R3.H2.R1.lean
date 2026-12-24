import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R3

/- Restart widths for the square case of Friedland, arXiv 0805.3777,
Conjecture 5.1. A width-two construction propagates the tangent span
through every uninterrupted run of the rank formula. This leaves a
finite list of initial widths for each fixed first dimension. The first
two lists stop at first dimension 12. The last list ranges over all
larger first dimensions. The finite-coordinate conversion comes from R1.
-/

namespace SquareDimensionCount

theorem threshold_le_iff {a m : ℕ} :
    ((a*(a-2)^2 - (a-2)) ⌈/⌉ 2) ≤ m ↔ a*(a-2)^2 ≤ 2*m+(a-2) := by
  rw [ceilDiv_le_iff_le_mul (by decide : 0 < 2)]
  omega

theorem threshold_le_cube (a : ℕ) : ((a*(a-2)^2 - (a-2)) ⌈/⌉ 2) ≤ a^3 := by
  apply threshold_le_iff.mpr
  have h := Nat.mul_le_mul_left a (Nat.mul_le_mul (Nat.sub_le a 2) (Nat.sub_le a 2))
  nlinarith only [h, Nat.zero_le (a-2), Nat.zero_le (a^3)]

private lemma bounds {a m : ℕ} (ha : 3 ≤ a) (hm : ((a*(a-2)^2 - (a-2)) ⌈/⌉ 2) ≤ m) :
    a-2 ≤ 2*m ∧ a*(a-2)^2 ≤ 2*m+(a-2) := by
  have he := threshold_le_iff.mp hm
  have h₂ : 2 * (a-2) ≤ a*(a-2)^2 := calc
    2*(a-2) ≤ a*(a-2) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ a*(a-2)*(a-2) := Nat.le_mul_of_pos_right _ (by omega)
    _ = _ := by ring
  omega

/-- Closed form for the predicted rank in the stable range. -/
theorem rank_eq {a m : ℕ} (ha : 3 ≤ a) (hm : ((a*(a-2)^2 - (a-2)) ⌈/⌉ 2) ≤ m) :
    (a*(m)*(m) ⌈/⌉ (a+(m)+(m)-2)) = a*(2*m-(a-2))/4 + 1 := by
  let h := a-2
  let D := 2*m+h
  let k := a*(2*m-h)
  let n := a*m*m
  let q := k/4
  obtain ⟨hsub, hrem⟩ := bounds ha hm
  change h ≤ 2*m at hsub
  change a*h^2 ≤ D at hrem
  have hh : 0 < h := by dsimp [h]; omega
  have hp : 0 < D := by dsimp [D]; omega
  have hz : 0 < a*h^2 := by positivity
  have hd : a+m+m-2 = D := by dsimp [D,h]; omega
  have id : D*k + a*h^2 = 4*n := by
    have hx := congrArg (fun x : ℕ => (2*m+h)*a*x) (Nat.sub_add_cancel hsub)
    dsimp only [D,k,n]
    nlinarith only [hx]
  have lq : 4*q ≤ k := by dsimp [q]; omega
  have uq : k+1 ≤ 4*(q+1) := by dsimp [q]; omega
  have lo : D*q < n := by nlinarith only [id, hz, Nat.mul_le_mul_left D lq]
  have hi : n ≤ D*(q+1) := by nlinarith only [id, hrem, Nat.mul_le_mul_left D uq]
  rw [hd]
  refine le_antisymm ((ceilDiv_le_iff_le_mul hp).mpr hi) ?_
  by_contra! he
  exact (not_lt_of_ge ((ceilDiv_le_iff_le_mul hp).mp
    (show n ⌈/⌉ D ≤ q by change n ⌈/⌉ D < q+1 at he; omega))) lo

/-- Increasing the two equal dimensions by two adds exactly a to the rank prediction. -/
theorem rank_add_two {a m : ℕ} (ha : 3 ≤ a) (hm : ((a*(a-2)^2 - (a-2)) ⌈/⌉ 2) ≤ m) :
    (a*(m+2)*(m+2) ⌈/⌉ (a+(m+2)+(m+2)-2)) = (a*(m)*(m) ⌈/⌉ (a+(m)+(m)-2)) + a := by
  rw [rank_eq ha (show ((a*(a-2)^2 - (a-2)) ⌈/⌉ 2) ≤ m+2 by omega), rank_eq ha hm]
  have hb := (bounds ha hm).1
  have hstep : 2*(m+2)-(a-2) = (2*m-(a-2))+4 := by omega
  rw [hstep, Nat.mul_add, Nat.mul_comm a 4, Nat.add_mul_div_left _ _ (by decide : 0 < 4)]
  omega


/-- Each run begins no later than one step beyond the uniform threshold.
Within it, adding two to the width adds exactly a points. -/
theorem origin {a : ℕ} (ha : 3 ≤ a) (m : ℕ) (hm : a ≤ m) :
    let R (i : ℕ) := a*i*i ⌈/⌉ (a+i+i-2)
    let N := (a*(a-2)^2-(a-2)) ⌈/⌉ 2
    ∃ d t : ℕ, a ≤ d ∧ d ≤ max a N+1 ∧ (d<a+2 ∨ R d ≠ R (d-2)+a) ∧
      m=d+2*t ∧ R m=R d+a*t := by
  intro R N
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases start : m<a+2 ∨ R m ≠ R (m-2)+a
    · have bound : m ≤ max a N+1 := by
        by_contra! big
        rcases start with low|gap
        · omega
        · apply gap
          have hit : R (m-2+2)=R (m-2)+a :=
            rank_add_two ha (show N ≤ m-2 by omega)
          rwa [Nat.sub_add_cancel (show 2 ≤ m by omega)] at hit
      exact ⟨m,0,hm,bound,start,by simp,by simp⟩
    push Not at start
    obtain ⟨d,t,hd,bound,first,eq,rk⟩ := ih (m-2) (by omega) (by omega)
    refine ⟨d,t+1,hd,bound,first,by omega,?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc,← rk]
    exact start.2

end SquareDimensionCount

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R3_H2_R1

/-- A single seed propagates across any number of width-two blocks. -/
def H1 : Prop :=
  ∀ a d t : ℕ, 7 ≤ a → a ≤ d →
    let r := a*d*d ⌈/⌉ (a+d+d-2)
    (∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin d → ℂ, ∃ z : Fin r → Fin d → ℂ,
      ∀ T : Fin a → Fin d → Fin d → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin d → ℂ, ∃ w : Fin r → Fin d → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))) →
    let m := d+2*t
    let n := r+a*t
    ∃ x : Fin n → Fin a → ℂ, ∃ y : Fin n → Fin m → ℂ, ∃ z : Fin n → Fin m → ℂ,
      ∀ T : Fin a → Fin m → Fin m → ℂ, ∃ u : Fin n → Fin a → ℂ,
      ∃ v : Fin n → Fin m → ℂ, ∃ w : Fin n → Fin m → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

/-- The 37 starting widths in dimensions seven to ten. -/
def H2 : Prop :=
  ∀ a d : ℕ, 7 ≤ a → a ≤ 10 → a ≤ d →
    let R (i : ℕ) := a*i*i ⌈/⌉ (a+i+i-2)
    let N := (a*(a-2)^2-(a-2)) ⌈/⌉ 2
    d ≤ max a N+1 → (d<a+2 ∨ R d ≠ R (d-2)+a) →
    let r := R d
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin d → ℂ, ∃ z : Fin r → Fin d → ℂ,
      ∀ T : Fin a → Fin d → Fin d → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin d → ℂ, ∃ w : Fin r → Fin d → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

/-- The 33 starting widths in dimensions eleven and twelve. -/
def H3 : Prop :=
  ∀ a d : ℕ, 11 ≤ a → a ≤ 12 → a ≤ d →
    let R (i : ℕ) := a*i*i ⌈/⌉ (a+i+i-2)
    let N := (a*(a-2)^2-(a-2)) ⌈/⌉ 2
    d ≤ max a N+1 → (d<a+2 ∨ R d ≠ R (d-2)+a) →
    let r := R d
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin d → ℂ, ∃ z : Fin r → Fin d → ℂ,
      ∀ T : Fin a → Fin d → Fin d → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin d → ℂ, ∃ w : Fin r → Fin d → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

/-- Only finitely many widths for each larger first dimension. -/
def H4 : Prop :=
  ∀ a d : ℕ, 13 ≤ a → a ≤ d →
    let R (i : ℕ) := a*i*i ⌈/⌉ (a+i+i-2)
    let N := (a*(a-2)^2-(a-2)) ⌈/⌉ 2
    d ≤ max a N+1 → (d<a+2 ∨ R d ≠ R (d-2)+a) →
    let r := R d
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin d → ℂ, ∃ z : Fin r → Fin d → ℂ,
      ∀ T : Fin a → Fin d → Fin d → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin d → ℂ, ∃ w : Fin r → Fin d → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))


theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R3.H2 := by
  intro step first second remaining a m low ab critical r D
  obtain ⟨d,t,lo,hi,start,eq,count⟩ := SquareDimensionCount.origin (by omega : 3 ≤ a) m ab
  apply CriticalReduction.bounded_of_witness
  change r = _ at count
  rw [count,eq]
  apply step a d t low lo
  by_cases early : a ≤ 10
  · exact first a d low early lo hi start
  by_cases mid : a ≤ 12
  · exact second a d (by omega) mid lo hi start
  exact remaining a d (by omega) lo hi start

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R3_H2_R1
