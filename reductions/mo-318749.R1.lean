import OMAStatements.S_mo_318749

/-!
For even starts at least four the trajectory grows strictly until the
divisor sum becomes odd. Each fixed iterate has odd divisor sum on a set
of density zero by H1. H2 asks for a summable envelope in time for the
proportions of first occurrences. Tannery then rules out termination
for all even starts. H2 is a uniformity hypothesis, still open.
-/
namespace OMA.R_mo_318749_R1
open OMA.S_mo_318749 Finset Filter
open scoped Topology ArithmeticFunction.sigma

private theorem hit (h : ∀ n : ℕ, 4 ≤ n → 2 ∣ n → 2 ∣ σ 1 n → n < step n ∧ 2 ∣ step n) (n : ℕ) (hn : 4 ≤ n) (he : 2 ∣ n)
    (bound : BddAbove (Set.range fun j : ℕ => step^[j] n)) :
    ∃ j : ℕ, ¬2 ∣ σ 1 (step^[j] n) ∧ ∀ i ∈ range j, 2 ∣ σ 1 (step^[i] n) := by
  have ex : ∃ j : ℕ, ¬2 ∣ σ 1 (step^[j] n) := by
    by_contra! no
    have grow : ∀ j : ℕ, n+j ≤ step^[j] n ∧ 2 ∣ step^[j] n := by
      intro j
      induction j with
      | zero => exact ⟨le_rfl,he⟩
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨lt,ev⟩ := h _ (by have := ih.1;omega) ih.2 (no j)
        exact ⟨by have := ih.1;omega,ev⟩
    obtain ⟨B,hB⟩ := bound
    have l : step^[B] n ≤ B := hB ⟨B,rfl⟩
    have := (grow B).1
    omega
  exact ⟨Nat.find ex,Nat.find_spec ex,fun i hi =>
    Classical.byContradiction fun h => Nat.find_min ex (mem_range.mp hi) h⟩

def H1 : Prop :=
  ∀ j q : ℕ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    ((#((Icc 1 X).filter (fun n => ¬q ∣ σ 1 (step^[j] n)))) : ℝ) ≤ ε * X

def H2 : Prop :=
  ∃ w : ℕ → ℝ, Summable w ∧ ∀ j X : ℕ, 0 < X →
    ((#((Icc 1 X).filter (fun n => ¬2 ∣ σ 1 (step^[j] n) ∧
      ∀ i ∈ range j, 2 ∣ σ 1 (step^[i] n)))) : ℝ) / X ≤ w j

def H3 : Prop :=
  ∀ n : ℕ, 4 ≤ n → 2 ∣ n → 2 ∣ σ 1 n → n < step n ∧ 2 ∣ step n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_318749.main := by
  rintro h₁ ⟨w,sw,maj⟩ h₃
  by_contra! finite
  let T := fun X j : ℕ => (Icc 1 X).filter (fun n => ¬2 ∣ σ 1 (step^[j] n) ∧
    ∀ i ∈ range j, 2 ∣ σ 1 (step^[i] n))
  let a := fun X j : ℕ => ((T X j).card : ℝ) / X
  have lim : ∀ j, Tendsto (fun X => a X j) atTop (𝓝 0) := by
    intro j
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h₁ j 2 (by decide) _ (half_pos hε),eventually_ge_atTop 1] with X hx hX
    have pos : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by unfold a;positivity)]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply (div_le_iff₀ pos).mpr
    apply le_trans _ hx
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨mem,h,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem,h⟩
  have dom : ∀ᶠ X : ℕ in atTop, ∀ j, ‖a X j‖ ≤ w j := by
    filter_upwards [eventually_ge_atTop 1] with X hX j
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold a;positivity)]
    exact maj j X hX
  have limit := tendsto_tsum_of_dominated_convergence (g:=fun _ => 0) sw lim dom
  rw [tsum_zero] at limit
  obtain ⟨X,hX,small⟩ := ((eventually_ge_atTop 8).and
    (limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)))).exists
  change (∑' j, a X j) < 1/4 at small
  have chooseHit : ∀ i : ℕ, ∃ j, ¬2 ∣ σ 1 (step^[j] (2*i+4)) ∧
      ∀ t ∈ range j, 2 ∣ σ 1 (step^[t] (2*i+4)) :=
    fun i => hit h₃ _ (by omega) (by omega) (finite _)
  choose g hg using chooseHit
  let U := range (X/2-1)
  let J := U.image g
  have lower : #U ≤ #(J.biUnion (T X)) := by
    apply card_le_card_of_injOn (fun i => 2*i+4)
    · intro i hi
      have l := mem_range.mp hi
      exact mem_biUnion.mpr ⟨g i,mem_image_of_mem _ hi,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,hg i⟩⟩
    · intro i _ j _ eq
      dsimp at eq
      omega
  have mass : (X:ℝ)/4 ≤ ∑ j ∈ J, ((T X j).card:ℝ) := by
    have c := lower.trans card_biUnion_le
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<4)]
    have l : X ≤ (∑ j ∈ J, (T X j).card) * 4 := by
      unfold U at c
      rw [card_range] at c
      omega
    exact_mod_cast l
  have sm : Summable (a X) := Summable.of_nonneg_of_le (fun j => by unfold a;positivity)
    (fun j => maj j X (by omega)) sw
  have l := sm.sum_le_tsum J (fun j _ => by unfold a;positivity)
  have f : (∑ j ∈ J, a X j) < 1/4 := lt_of_le_of_lt l small
  unfold a at f
  rw [← sum_div,div_lt_iff₀ (by exact_mod_cast (show 0 < X by omega) : (0:ℝ)<X)] at f
  linarith

end OMA.R_mo_318749_R1