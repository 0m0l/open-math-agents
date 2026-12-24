import OMAStatements.S_oeis_a122276
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A122276 and A096535. Replace the two-coordinate carry by one
-- normalized residue, a telescoping difference and a harmonic correction.
namespace OMA.R_oeis_a122276_R1
open OMA.S_oeis_a122276 Finset Filter
open scoped Topology Classical
noncomputable section

/-- A first moment of the individual normalized residues. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => (∑ i ∈ range n, (b i:ℝ)/((i:ℝ)+1)) / n)
    atTop (𝓝 (1/2))

/-- Exact carry accounting, proved below for the stated initial values. -/
def H2 : Prop :=
  let r (i : ℕ) := (b i:ℝ)/((i:ℝ)+1)
  ∀ n : ℕ, x (n+1) + y (n+1) = n ∧
    (y (n+1):ℝ) = (∑ i ∈ range n, r i) + r 1 - r (n+1) -
      ∑ i ∈ range n, (r i + r (i+2)) / ((i:ℝ)+2)

lemma bounded (n : ℕ) : b n ≤ n+1 := by
  match n with
  | 0 => decide
  | 1 => decide
  | n+2 => rw [b]; exact le_trans (Nat.mod_lt _ (by omega)).le (by omega)

lemma newCount (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((Icc 2 (n+2)).filter P).card =
      ((Icc 2 (n+1)).filter P).card + if P (n+2) then 1 else 0 := by
  have hi : Icc 2 (n+2) = insert (n+2) (Icc 2 (n+1)) := by
    ext i
    simp only [mem_Icc,mem_insert]
    omega
  rw [hi, filter_insert]
  split
  · exact card_insert_of_notMem (by simp)
  · simp

lemma step (n : ℕ) :
    x (n+2) + y (n+2) = x (n+1) + y (n+1) + 1 ∧
    ((y (n+2):ℝ) - y (n+1))*((n:ℝ)+2) = (b n:ℝ)+b (n+1)-b (n+2) := by
  have bound : b (n+1)+b n < 2*(n+2) := by
    have := bounded (n+1)
    have := bounded n
    omega
  have cases' : b (n+2) = b (n+1)+b n ∨ b (n+2)+(n+2) = b (n+1)+b n := by
    rw [b]
    rcases lt_or_ge (b (n+1)+b n) (n+2) with l|l
    · exact Or.inl (Nat.mod_eq_of_lt l)
    · right
      rw [Nat.mod_eq_sub_mod l,Nat.mod_eq_of_lt (by omega)]
      omega
  unfold x y
  rw [newCount,newCount]
  simp only [show n+2-1 = n+1 by omega,show n+2-2 = n by omega]
  split_ifs with h j
  · omega
  · have eq : (b (n+2):ℝ) = (b (n+1):ℝ)+b n := by
      exact_mod_cast (show b (n+2) = b (n+1)+b n by omega)
    constructor
    · omega
    · push_cast; linarith only [eq]
  · have eq : (b (n+2):ℝ)+(n+2) = (b (n+1):ℝ)+b n := by
      exact_mod_cast (show b (n+2)+(n+2) = b (n+1)+b n by omega)
    constructor
    · omega
    · push_cast; linarith only [eq]
  · omega

theorem H2_holds : H2 := by
  let r (i : ℕ) := (b i:ℝ)/((i:ℝ)+1)
  intro n
  change x (n+1)+y (n+1) = n ∧
    (y (n+1):ℝ) = (∑ i ∈ range n, r i) + r 1 - r (n+1) -
      ∑ i ∈ range n, (r i + r (i+2)) / ((i:ℝ)+2)
  induction n with
  | zero => simp [x,y]
  | succ n ih =>
    obtain ⟨ct,eq⟩ := step n
    refine ⟨ct.trans (congrArg (·+1) ih.1),?_⟩
    have loc : (y (n+2):ℝ)-y (n+1) = r n + r (n+1)-r (n+2) -
        (r n + r (n+2))/((n:ℝ)+2) := by
      apply mul_right_cancel₀ (show (n:ℝ)+2 ≠ 0 by positivity)
      rw [eq]
      unfold r
      push_cast
      field_simp
      ring
    rw [sum_range_succ,sum_range_succ]
    linarith [ih.2]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a122276.main := by
  intro mean acc
  let r (i : ℕ) := (b i:ℝ)/((i:ℝ)+1)
  let w (i : ℕ) := (r i + r (i+2)) / ((i:ℝ)+2)
  have rb (i) : 0 ≤ r i ∧ r i ≤ 1 := by
    unfold r
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast bounded i)⟩
  have top := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hw : Tendsto w atTop (𝓝 0) := by
    have d : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
      tendsto_atTop_mono (fun n => by linarith) top
    have upper : Tendsto (fun n : ℕ => (2:ℝ)/((n:ℝ)+2)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop d
    refine squeeze_zero (fun i => div_nonneg (add_nonneg (rb i).1 (rb _).1) (by positivity))
      (fun i => div_le_div_of_nonneg_right (by linarith [(rb i).2,(rb (i+2)).2]) (by positivity))
      upper
  have hwMean : Tendsto (fun n:ℕ => (∑ i ∈ range n,w i)/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_inv_mul] using hw.cesaro
  have endpt : Tendsto (fun n:ℕ => r (n+1)/(n:ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun n => div_nonneg (rb _).1 (by positivity))
      (fun n => div_le_div_of_nonneg_right (rb _).2 (by positivity))
      (tendsto_const_nhds.div_atTop top)
  have c : Tendsto (fun n:ℕ => r 1/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop top
  have hy : Tendsto (fun n:ℕ => (y (n+1):ℝ)/n) atTop (𝓝 (1/2)) := by
    unfold H1 at mean
    have t := ((mean.add c).sub endpt).sub hwMean
    rw [add_zero,sub_zero,sub_zero] at t
    apply t.congr'
    filter_upwards with n
    rw [(acc n).2,sub_div,sub_div,add_div]
  have hx : Tendsto (fun n:ℕ => (x (n+1):ℝ)/n) atTop (𝓝 (1/2)) := by
    have t := (tendsto_const_nhds (x := (1:ℝ))).sub hy
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have e : (x (n+1):ℝ)+y (n+1) = n := by exact_mod_cast (acc n).1
    field_simp
    linarith
  rw [← tendsto_add_atTop_iff_nat 1]
  have t := hx.div hy (by norm_num)
  rw [show (1/2:ℝ)/(1/2) = 1 by norm_num] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply div_div_div_cancel_right₀
  positivity

end
end OMA.R_oeis_a122276_R1
