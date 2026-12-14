import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1
import Mathlib

/-! Separate the known rank-one proportion from the higher-rank construction problem.
The scale 27t^(24m) and the loss of a single integer power permit entirely discrete
input families. The interpolation below absorbs the gaps between consecutive heights. -/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H2_R1
open Filter EllipticCurveRank EllipticCurveRank.RatEllipticCurve

def H1 : Prop :=
  (∀ H : ℕ, (heightLE H).Finite) ∧ (∀ t : ℕ, t^5 ≤ 2*(heightLE (27*t^6)).ncard)

def H2 : Prop :=
  ∀ (F : ℕ → ℕ) (a : ℕ), 1 ≤ a → a ≤ 20 → Monotone F →
    (∀ m : ℕ, 1 ≤ m → ∀ᶠ t : ℕ in atTop, t^(a*m-1) ≤ F (27*t^(24*m))) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop, (H:ℝ)^((a:ℝ)/24-ε) ≤ F H

/-- Positive proportion of rank-one curves, as in Bhargava and Skinner, arXiv 1401.0233. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ᶠ H : ℕ in atTop,
    (heightLE H).ncard ≤ C * {E ∈ heightLE H | E.rank = 1}.ncard

/-- Construct large families at integer scales. Only ranks 2 through 20 remain here. -/
def H4 : Prop :=
  ∀ r : ℕ, 2 ≤ r → r ≤ 20 → ∀ m : ℕ, 1 ≤ m → ∀ᶠ t : ℕ in atTop,
    ∃ f : Fin (t^((21-r)*m-1)) → RatEllipticCurve, Function.Injective f ∧
      ∀ i, (f i).naiveHeight ≤ 27*t^(24*m) ∧ r ≤ (f i).rank

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1.H2 := by
  rintro ⟨finite,box⟩ interp ⟨C,hC⟩ higher r hr hr'
  let F (H : ℕ) := {E ∈ heightLE H | r ≤ E.rank}.ncard
  have hf (H : ℕ) : {E ∈ heightLE H | r ≤ E.rank}.Finite :=
    (finite H).subset (fun _ h => h.1)
  have mono : Monotone F := by
    intro x y hxy
    exact Set.ncard_le_ncard (fun E h => ⟨le_trans h.1 hxy,h.2⟩) (hf y)
  rw [show (21:ℝ)-r = ((21-r:ℕ):ℝ) by rw [Nat.cast_sub (by omega)]; norm_num]
  apply interp F (21-r) (by omega) (by omega) mono
  intro m hm
  by_cases h : r = 1
  · subst r
    obtain ⟨T,hT⟩ := eventually_atTop.1 hC
    filter_upwards [eventually_ge_atTop (T+2*C+1)] with t ht
    let H := 27*t^(24*m)
    have hH : T ≤ H := by
      have := Nat.le_self_pow (by omega : 24*m ≠ 0) t
      unfold H
      omega
    have hl : {E ∈ heightLE H | E.rank = 1}.ncard ≤ F H :=
      Set.ncard_le_ncard (fun E h => ⟨h.1,h.2.ge⟩) (hf H)
    have hb : t^(20*m) ≤ 2*(heightLE H).ncard := by
      have hh := box (t^(4*m))
      rw [← pow_mul,← pow_mul,show 4*m*5 = 20*m by omega,show 4*m*6 = 24*m by omega] at hh
      exact hh
    change t^(20*m-1) ≤ F H
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t by omega)
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ 20*m)]
    calc
      _ ≤ 2*(C*F H) := hb.trans (Nat.mul_le_mul_left _ ((hT H hH).trans (Nat.mul_le_mul_left _ hl)))
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  · filter_upwards [higher r (by omega) hr' m hm] with t hs
    obtain ⟨f,hi,hu⟩ := hs
    have hh := Set.ncard_le_ncard_of_injOn f (s := Set.univ)
      (fun i _ => hu i) hi.injOn (hf (27*t^(24*m)))
    simpa [F] using hh

end OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H2_R1
