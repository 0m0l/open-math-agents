import OMAStatements.S_oeis_a258158
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A258158. First-repeat positions in surviving prefixes.
-- The generic counting-to-index lemma is reused from my A258157 submission (PR #349604).
namespace OMA.R_oeis_a258158_R1
open OMA.S_oeis_a258158 Filter Finset Asymptotics
open scoped Topology Classical
noncomputable section

/-- One marked position only. On distinct prefixes the next digit
repeats the first with frequency one tenth in the indicated averaged sense. -/
def H1 : Prop :=
  let P (k i : ℕ) := 1 ≤ i ∧ ∀ j l : ℕ, j < l → l < k → digit (i+j) ≠ digit (i+l)
  let R (k j n : ℕ) :=
    (∑ i ∈ range n, if P k i ∧ digit (i+j) = digit (i+k) then (1:ℝ) else 0) / n
  let D (k n : ℕ) := (∑ i ∈ range n, if P k i then (1:ℝ) else 0) / n
  ∀ k : ℕ, 1 ≤ k → k ≤ 8 →
    Tendsto (fun n : ℕ => R k 0 n - D k n / 10) atTop (𝓝 0)

/-- Symmetry of the other repeat positions, with no frequency specified. -/
def H2 : Prop :=
  let P (k i : ℕ) := 1 ≤ i ∧ ∀ j l : ℕ, j < l → l < k → digit (i+j) ≠ digit (i+l)
  let R (k j n : ℕ) :=
    (∑ i ∈ range n, if P k i ∧ digit (i+j) = digit (i+k) then (1:ℝ) else 0) / n
  ∀ k : ℕ, 1 ≤ k → k ≤ 8 → ∀ j : ℕ, j < k →
    Tendsto (fun n : ℕ => R k j n - R k 0 n) atTop (𝓝 0)

theorem inverseIndex (P : ℕ → Prop) [DecidablePred P] {c : ℝ} (hc : 0 < c)
    (hd : Tendsto (fun n : ℕ => (Nat.count P n : ℝ) / n) atTop (𝓝 c)) :
    IsEquivalent atTop (fun n : ℕ => (Nat.nth P (n - 1) : ℝ))
      (fun n : ℕ => c⁻¹ * (n : ℝ)) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi : (Set.ofPred P).Infinite := by
    intro h
    have hg := hd.pos_mul_atTop hc ht
    obtain ⟨n, hn, hlt⟩ := ((eventually_ge_atTop (1:ℕ)).and
      (hg.eventually (eventually_gt_atTop (h.toFinset.card : ℝ)))).exists
    change _ < (Nat.count P n : ℝ) / n * n at hlt
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hn0] at hlt
    exact hlt.not_ge (by exact_mod_cast Nat.count_le_card h n)
  have hu : Tendsto (fun n : ℕ => Nat.nth P (n - 1)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+1)] with n hn
    exact le_trans (by omega : b ≤ n-1) (Nat.le_nth fun hf => (hi hf).elim)
  have hratio : Tendsto (fun n : ℕ => (n:ℝ) / Nat.nth P (n-1)) atTop (𝓝 c) := by
    have he := (hd.comp hu).add (ht.comp hu).inv_tendsto_atTop
    rw [add_zero] at he
    apply he.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    simp only [Function.comp_apply, Pi.inv_apply, Nat.count_nth_of_infinite hi,
      Nat.cast_sub hn, Nat.cast_one]
    ring
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    dsimp
    positivity
  · have he := (hratio.inv₀ hc.ne').mul_const c
    rw [inv_mul_cancel₀ hc.ne'] at he
    apply he.congr'
    filter_upwards with n
    simp only [Pi.div_apply, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258158.main := by
  intro first symm
  let P (k i : ℕ) := 1 ≤ i ∧ ∀ j l : ℕ, j < l → l < k → digit (i+j) ≠ digit (i+l)
  let R (k j n : ℕ) :=
    (∑ i ∈ range n, if P k i ∧ digit (i+j) = digit (i+k) then (1:ℝ) else 0) / n
  let D (k n : ℕ) := (∑ i ∈ range n, if P k i then (1:ℝ) else 0) / n
  have loss (k i : ℕ) :
      (if P k i then (1:ℝ) else 0) - (if P (k+1) i then (1:ℝ) else 0) =
        ∑ j ∈ range k, if P k i ∧ digit (i+j) = digit (i+k) then (1:ℝ) else 0 := by
    by_cases h : P k i
    · by_cases e : ∃ j < k, digit (i+j) = digit (i+k)
      · obtain ⟨l,u,t⟩ := e
        have no : ¬ P (k+1) i := fun z => z.2 l k u (by omega) t
        rw [sum_eq_single_of_mem l (mem_range.mpr u)]
        · simp [h,no,t]
        intro j hj ne
        have v : digit (i+j) ≠ digit (i+k) := by
          rw [← t]
          rcases ne.lt_or_gt with a|a
          · exact h.2 _ _ a u
          · exact (h.2 _ _ a (mem_range.mp hj)).symm
        simp [v]
      · have y : P (k+1) i := by
          refine ⟨h.1,?_⟩
          intro j l jl u
          by_cases z : l = k
          · subst l
            exact fun t => e ⟨j,jl,t⟩
          exact h.2 _ _ jl (by omega)
        rw [if_pos h,if_pos y,sub_self]
        symm
        apply sum_eq_zero
        exact fun j hj => if_neg (fun p => e ⟨j,mem_range.mp hj,p.2⟩)
    · have no : ¬ P (k+1) i := fun z => h ⟨z.1,fun j l a b => z.2 j l a (by omega)⟩
      simp [h,no]
  have balance (k n : ℕ) : D (k+1) n = D k n - ∑ j ∈ range k, R k j n := by
    apply eq_sub_iff_add_eq.mpr
    unfold D R
    rw [← sum_div, sum_comm (s:=range k), ← add_div, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← loss]
    ring
  have one : Tendsto (D 1) atTop (𝓝 1) := by
    have t := (tendsto_const_nhds (x:=(1:ℝ))).sub
      (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
    rw [sub_zero] at t
    apply t.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have f : (range n).filter (P 1) = Ico 1 n := by
      ext i
      simp only [mem_filter,mem_range,mem_Ico,P]
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,fun j l a b => by omega⟩⟩
    unfold D
    simp only [Pi.inv_apply]
    rw [sum_boole,f,Nat.card_Ico,Nat.cast_sub hn,Nat.cast_one]
    field_simp
  have step (k : ℕ) (a : 1 ≤ k) (b : k ≤ 8) {x : ℝ}
      (t : Tendsto (D k) atTop (𝓝 x)) :
      Tendsto (D (k+1)) atTop (𝓝 (x - k*(x/10))) := by
    have r : Tendsto (R k 0) atTop (𝓝 (x/10)) := by
      have u := (first k a b).add (t.div_const 10)
      rw [zero_add] at u
      exact u.congr' (Eventually.of_forall fun n => sub_add_cancel _ _)
    have v (j : ℕ) (h : j ∈ range k) : Tendsto (R k j) atTop (𝓝 (x/10)) := by
      have u := (symm k a b j (mem_range.mp h)).add r
      rw [zero_add] at u
      exact u.congr' (Eventually.of_forall fun n => sub_add_cancel _ _)
    have s := tendsto_finsetSum (range k) v
    simp only [sum_const,card_range,nsmul_eq_mul] at s
    exact (t.sub s).congr' (Eventually.of_forall fun n => (balance k n).symm)
  have freq2 := step 1 (by decide) (by decide) one
  have freq3 := step 2 (by decide) (by decide) freq2
  have freq4 := step 3 (by decide) (by decide) freq3
  have freq5 := step 4 (by decide) (by decide) freq4
  have freq6 := step 5 (by decide) (by decide) freq5
  have freq7 := step 6 (by decide) (by decide) freq6
  have freq8 := step 7 (by decide) (by decide) freq7
  have freq9 := step 8 (by decide) (by decide) freq8
  have limit := freq9
  have hd : Tendsto (fun n : ℕ => (Nat.count IsStart n:ℝ)/n) atTop
      (𝓝 (567/156250:ℝ)) := by
    norm_num at limit
    apply limit.congr'
    filter_upwards with n
    unfold D
    rw [sum_boole,Nat.count_eq_card_filter_range]
    have f : (range n).filter (P 9) = (range n).filter IsStart := by
      ext i
      simp only [mem_filter]
      rfl
    exact congrArg (fun s : Finset ℕ => (s.card:ℝ) / n) f
  have h := inverseIndex IsStart (by norm_num : (0:ℝ)<567/156250) hd
  rw [show (567/156250:ℝ)⁻¹ = 156250/567 by norm_num] at h
  exact h

end
end OMA.R_oeis_a258158_R1
