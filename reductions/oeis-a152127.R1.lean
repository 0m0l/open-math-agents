import OMAStatements.S_oeis_a152127
import Mathlib

-- Credit: @Zihanbubu
-- A152127. Compare two counting functions without fitting either leading term.
namespace OMA.R_oeis_a152127_R1
open OMA.S_oeis_a152127 Finset Filter Asymptotics
open scoped Topology Classical
noncomputable section

/-- Cancellation with triangular weights (the sum of prefix differences).
The scale is the total observed count, not a conjectured asymptotic. -/
def H1 : Prop :=
  let T (n : ℕ) := (twinPairCount n:ℝ)
  let C (n : ℕ) := (cousinPairCount n:ℝ)
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    |∑ i ∈ range n, (C i - T i)| ≤ δ * n * (C n + T n)

/-- Local regularity only of the combined count, not its split by gap. -/
def H2 : Prop :=
  let A (n : ℕ) := (cousinPairCount n:ℝ) + twinPairCount n
  ∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∃ m : ℕ,
    n < m ∧ m ≤ 2*n ∧ a*n ≤ (m:ℝ)-n ∧ A m ≤ (1+η)*A n

lemma desmooth (C T : ℕ → ℝ) (cm : Monotone C) (tm : Monotone T)
    {n m : ℕ} (nm : n ≤ m) (r : ℝ)
    (growth : C m + T m ≤ C n + T n + r) :
    |(∑ i ∈ range m, (C i - T i)) - (∑ i ∈ range n, (C i - T i)) -
      ((m:ℝ)-n)*(C n-T n)| ≤ ((m:ℝ)-n)*r := by
  let D (i : ℕ) := C i - T i
  have cnt (x : ℝ) : (∑ _i ∈ Ico n m, x) = ((m:ℝ)-n)*x := by
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub nm]
  have eq : (∑ i ∈ Ico n m, D i) =
      (∑ i ∈ range m, D i) - ∑ i ∈ range n, D i :=
    sum_Ico_eq_sub _ nm
  rw [← eq,← cnt (C n - T n),← sum_sub_distrib,← cnt r]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  obtain ⟨l,u⟩ := mem_Ico.mp hi
  unfold D
  exact abs_le.mpr (by constructor <;> linarith [cm l,tm l,cm u.le,tm u.le])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a152127.main := by
  intro cancel reg
  let C (n : ℕ) := (cousinPairCount n:ℝ)
  let T (n : ℕ) := (twinPairCount n:ℝ)
  let A (n : ℕ) := C n + T n
  let F (n : ℕ) := ∑ i ∈ range n, (C i - T i)
  have cm : Monotone C := by
    intro x y xy
    unfold C cousinPairCount
    exact_mod_cast card_le_card (filter_subset_filter _ (range_mono (Nat.succ_le_succ xy)))
  have tm : Monotone T := by
    intro x y xy
    unfold T twinPairCount
    exact_mod_cast card_le_card (filter_subset_filter _ (range_mono (Nat.succ_le_succ xy)))
  have tp (n : ℕ) (hn : 3 ≤ n) : 0 < T n := by
    refine lt_of_lt_of_le ?_ (tm hn)
    unfold T twinPairCount
    exact_mod_cast (show 0 < ((range (3+1)).filter fun p => p.Prime ∧ (p+2).Prime).card from
      card_pos.mpr ⟨3, by decide⟩)
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact (tp n hn).ne'
  rw [Metric.tendsto_nhds]
  intro ε he
  let η := min (1/4:ℝ) (ε/10)
  have hp : 0 < η := by unfold η; positivity
  have u : η ≤ 1/4 := min_le_left _ _
  have v : η ≤ ε/10 := min_le_right _ _
  obtain ⟨a,ap,win⟩ := reg η hp
  let δ := a*η/5
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 (cancel δ dp)
  filter_upwards [win,eventually_ge_atTop 3,eventually_ge_atTop N] with n hw hn hNn
  obtain ⟨m,l,z,wide,g⟩ := hw
  change A m ≤ (1+η)*A n at g
  have an : 0 ≤ A n := by unfold A C T; positivity
  have am : A m ≤ 2*A n := g.trans (mul_le_mul_of_nonneg_right (by linarith) an)
  have k : |F m - F n| ≤ ((m:ℝ)-n)*η*A n := by
    have nn : (m:ℝ) ≤ 2*n := by exact_mod_cast z
    have w : |F m| ≤ δ*m*A m := hN m (hNn.trans l.le)
    have b : |F n| ≤ δ*n*A n := hN n hNn
    calc
      _ ≤ |F m| + |F n| := abs_sub _ _
      _ ≤ δ*(2*n)*(2*A n) + δ*n*A n := by
        exact add_le_add (w.trans (by gcongr)) b
      _ = a*n*η*A n := by unfold δ; ring
      _ ≤ _ := by gcongr
  have hi := desmooth C T cm tm l.le (η*A n) (by change A m ≤ A n+η*A n; linarith)
  change |F m - F n - ((m:ℝ)-n)*(C n-T n)| ≤ ((m:ℝ)-n)*(η*A n) at hi
  have d : |C n-T n| ≤ 2*η*A n := by
    have pos : 0 < (m:ℝ)-n := sub_pos.mpr (by exact_mod_cast l)
    apply le_of_mul_le_mul_left _ pos
    rw [← abs_of_pos pos,← abs_mul,abs_of_pos pos]
    obtain ⟨i,j⟩ := abs_le.mp hi
    obtain ⟨b,c⟩ := abs_le.mp k
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hpos := tp n hn
  have b : C n-T n ≤ A n/2 :=
    (le_abs_self _).trans (d.trans (by nlinarith [mul_le_mul_of_nonneg_right u an]))
  have small : A n ≤ 4*T n := by unfold A at b ⊢; linarith
  change dist (C n / T n) 1 < ε
  rw [Real.dist_eq,div_sub_one hpos.ne',abs_div,abs_of_pos hpos,div_lt_iff₀ hpos]
  calc
    _ ≤ 2*η*A n := d
    _ ≤ 2*(ε/10)*(4*T n) := by gcongr
    _ < _ := by nlinarith [mul_pos he hpos]

end
end OMA.R_oeis_a152127_R1
