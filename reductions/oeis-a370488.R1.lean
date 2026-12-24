import OMAStatements.S_oeis_a370488
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A370488. A constructive admissibility argument for the sInf,
-- followed by recovery from the smoothed fourth-order statistic.
namespace OMA.R_oeis_a370488_R1
open OMA.S_oeis_a370488 Filter Finset
open scoped Topology Classical
noncomputable section

/-- A cumulative limit. No estimates on individual jumps are imposed. -/
def H1 : Prop :=
  ∃ d : ℝ, 1/50 < d ∧ d < 1/40 ∧
    Tendsto (fun n : ℕ => (∑ i ∈ range n, (a (i+1):ℝ)) / (n:ℝ)^4) atTop (𝓝 d)

/-- Admissible successors exist for every nonempty prefix. Proved below. -/
def H2 : Prop :=
  ∀ l : List ℕ, 0 < l.length → ∃ k : ℕ,
    l.getLast?.getD 0 < k ∧ ∃ z : ℤ, avgDev (l ++ [k]) = z

lemma oldDev (l : List ℕ) (m : ℕ) (hm : l.sum ≤ m) :
    (l.map (fun t : ℕ => |(t:ℚ) - (m:ℚ)|)).sum = l.length * (m:ℚ) - l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons] at hm
    have t : (x:ℚ) ≤ m := by exact_mod_cast (show x ≤ m by omega)
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih (by omega),
      abs_of_nonpos (sub_nonpos.mpr t)]
    push_cast
    ring

theorem H2_holds : H2 := by
  intro l h
  let m := l.length
  let S := l.sum
  let B := l.getLast?.getD 0 + 1
  let M := m*S + (m+1)*B
  let D := (m-1)*S + m*B
  let k := M + (m+1)*D
  have mpos : 1 ≤ m := h
  have big : S ≤ M := by unfold M; nlinarith
  have last : l.getLast?.getD 0 < k := by
    have step : B ≤ M := by unfold M; nlinarith
    unfold k
    unfold B at step
    omega
  have e : m*M = S + (m+1)*D := by
    have t : (m-1+1) * S = m*S := by rw [Nat.sub_add_cancel mpos]
    unfold M D
    have g : (m-1)*S + S = m*S := by simpa [add_mul] using t
    nlinarith only [congrArg (fun z : ℕ => (m+1)*z) g]
  have mean : S+k = (m+1)*M := by
    unfold k
    rw [add_mul m 1 M,one_mul,e]
    omega
  refine ⟨k,last, (2:ℤ)*D, ?_⟩
  have den : (0:ℚ) < m+1 := by positivity
  have av : ((S:ℚ) + k)/(m+1) = M := by
    rw [div_eq_iff den.ne',mul_comm]
    exact_mod_cast mean
  have extra : (k:ℚ) - M = (m+1)*(D:ℚ) := by
    unfold k
    push_cast
    ring
  have old : (m:ℚ) * M = S+(m+1)*(D:ℚ) := by exact_mod_cast e
  have lift (w : List ℕ) : (do let a ← w; pure (a:ℚ)) =
      w.map (fun a : ℕ => (a:ℚ)) := by
    induction w with
    | nil => rfl
    | cons a w ih => exact congrArg (List.cons (a:ℚ)) ih
  unfold avgDev
  rw [lift,List.map_map]
  simp only [List.length_append,List.length_singleton,List.sum_append,List.sum_singleton,
    Nat.cast_add,Nat.cast_one,List.map_append,List.map_singleton]
  change ((l.map fun x : ℕ => |(x:ℚ)-((S:ℚ)+k)/(m+1)|).sum +
    |(k:ℚ)-((S:ℚ)+k)/(m+1)|) / (m+1) = _
  rw [av,oldDev l M big,extra,abs_of_nonneg (by positivity)]
  change ((m:ℚ)*M - S + (m+1)*D) / (m+1) = _
  rw [div_eq_iff den.ne',old]
  push_cast
  ring

lemma increasing (ex : H2) : Monotone a := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => exact le_rfl
  | succ n =>
    have pos : 0 < (terms n).length := by
      cases n <;> simp [terms]
    have mem : nextTerm (terms n) ∈
        {k : ℕ | (terms n).getLast?.getD 0 < k ∧
          ∃ z : ℤ, avgDev (terms n ++ [k]) = z} :=
      Nat.sInf_mem (ex _ pos)
    have eq : a (n+2) = nextTerm (terms n) := by simp [a,terms]
    rw [eq]
    exact mem.1.le

lemma secant (A : ℕ → ℝ) (inc : Monotone A) (m n : ℕ) :
    ((m:ℝ)-n)*A n ≤ (∑ i ∈ range m, A (i+1)) - ∑ i ∈ range n, A (i+1) := by
  rcases le_total n m with h|h
  · rw [← sum_Ico_eq_sub (fun i => A (i+1)) h]
    have e : ((m:ℝ)-n)*A n = ∑ _i ∈ Ico n m,A n := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub h]
    rw [e]
    exact sum_le_sum fun i hi => inc (by have := mem_Ico.mp hi; omega)
  · have t : (∑ i ∈ Ico m n, A (i+1)) ≤ ∑ _i ∈ Ico m n,A n :=
      sum_le_sum fun i hi => inc (by have := mem_Ico.mp hi; omega)
    rw [sum_Ico_eq_sub _ h,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub h] at t
    linarith

lemma recover (A : ℕ → ℝ) (inc : Monotone A) (d : ℝ)
    (mean : Tendsto (fun n : ℕ => (∑ i ∈ range n, A (i+1)) / (n:ℝ)^4) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => A n / (n:ℝ)^3) atTop (𝓝 (4*d)) := by
  let S (n : ℕ) := ∑ i ∈ range n, A (i+1)
  let P (x : ℝ) := d * (x^3+x^2+x+1)
  have p1 : P 1 = 4*d := by unfold P; ring
  have cont : Continuous P := by unfold P; fun_prop
  have test (x l : ℝ) (hx : 0 < x) (h : d*x^4-d < (x-1)*l) :
      ∀ᶠ n : ℕ in atTop, ∃ r : ℝ,
        (r-1)*(A n/(n:ℝ)^3) < (r-1)*l ∧
        (x < 1 → r < 1) ∧ (1 < x → 1 < r) := by
    let m (n : ℕ) := ⌊x*(n:ℝ)⌋₊
    let r (n : ℕ) := (m n:ℝ)/n
    have top := tendsto_natCast_atTop_atTop (R:=ℝ)
    have tr : Tendsto r atTop (𝓝 x) := (tendsto_nat_floor_mul_div_atTop hx.le).comp top
    have tm : Tendsto m atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [(tr.pos_mul_atTop hx top).eventually (eventually_ge_atTop (b:ℝ)),
        eventually_gt_atTop 0] with n bn hn
      change (b:ℝ) ≤ (m n:ℝ)/n*n at bn
      rw [div_mul_cancel₀ _ (by positivity)] at bn
      exact_mod_cast bn
    have scaled : Tendsto (fun n : ℕ => S (m n)/(n:ℝ)^4) atTop (𝓝 (d*x^4)) := by
      apply ((mean.comp tm).mul (tr.pow 4)).congr'
      filter_upwards [tm.eventually (eventually_gt_atTop 0)] with n hn
      change S (m n)/(m n:ℝ)^4 * ((m n:ℝ)/n)^4 = _
      rw [div_pow]
      field_simp
    have side : ∀ᶠ n in atTop, (x<1 → r n<1) ∧ (1<x → 1<r n) := by
      rcases lt_trichotomy x 1 with u|u|u
      · filter_upwards [tr.eventually_lt_const u] with n hn
        exact ⟨fun _ => hn,fun w => (u.not_ge w.le).elim⟩
      · exact Eventually.of_forall fun n => by simp [u]
      · filter_upwards [tr.eventually_const_lt u] with n hn
        exact ⟨fun w => (u.not_ge w.le).elim,fun _ => hn⟩
    filter_upwards [side,eventually_gt_atTop 0,
      (scaled.sub mean).eventually_lt ((tr.sub_const 1).mul_const l) h] with n hs hn hl
    refine ⟨r n,lt_of_le_of_lt ?_ hl,hs⟩
    have w := div_le_div_of_nonneg_right (secant A inc (m n) n) (show (0:ℝ) ≤ (n:ℝ)^4 by positivity)
    rw [sub_div] at w
    convert w using 1
    unfold r
    field_simp
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have left : Tendsto P (𝓝[<] (1:ℝ)) (𝓝 (4*d)) := by
      rw [← p1]
      exact cont.continuousWithinAt
    obtain ⟨x,bl,hx,x1⟩ := ((left.eventually_const_lt hl).and
      ((eventually_nhdsWithin_of_eventually_nhds
        (lt_mem_nhds (show (0:ℝ)<1 by norm_num))).and self_mem_nhdsWithin)).exists
    change x < 1 at x1
    have e : d*x^4-d < (x-1)*l := by
      have g := mul_lt_mul_of_neg_left bl (sub_neg.mpr x1)
      unfold P at g
      linarith
    filter_upwards [test x l hx e] with n hn
    obtain ⟨r,t,v,_⟩ := hn
    by_contra! bad
    exact t.not_ge (mul_le_mul_of_nonpos_left bad (sub_nonpos.mpr (v x1).le))
  · intro l hl
    have right : Tendsto P (𝓝[>] (1:ℝ)) (𝓝 (4*d)) := by
      rw [← p1]
      exact cont.continuousWithinAt
    obtain ⟨x,bl,x1⟩ := ((right.eventually_lt_const hl).and self_mem_nhdsWithin).exists
    change 1 < x at x1
    have e : d*x^4-d < (x-1)*l := by
      have g := mul_lt_mul_of_pos_left bl (sub_pos.mpr x1)
      unfold P at g
      linarith
    filter_upwards [test x l (by linarith) e] with n hn
    obtain ⟨r,t,_,v⟩ := hn
    by_contra! bad
    exact t.not_ge (mul_le_mul_of_nonneg_left bad (sub_nonneg.mpr (v x1).le))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a370488.main := by
  rintro ⟨d,lo,hi,mean⟩ h
  refine ⟨4*d,by linarith,by linarith,?_⟩
  exact recover (fun i => (a i:ℝ)) (fun _ _ p => Nat.cast_le.mpr (increasing h p)) d mean

end
end OMA.R_oeis_a370488_R1
