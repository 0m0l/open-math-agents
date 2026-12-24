import OMAReductions.R_Bugeaud61_problem_10_61_R1

-- Reduction Bugeaud61.problem_10_61.R1.H3.R2 of step Bugeaud61.problem_10_61.R1.H3
-- Credit: @bravehon8690

namespace OMA.R_Bugeaud61_problem_10_61_R1_H3_R2


open Bugeaud61 Polynomial Filter Finset
open scoped Topology

/- Following Ralf Stephan (aiXiv:2609.01723), use a finite symbolic
obstruction. Here it is expressed directly as a bound on a signed sum
of interval counts via a sliding-block potential. -/

/-- The trace approximation input, with no digit streams or frequencies. -/
def H1 : Prop := ∀ α : ℝ, IsPisot α → 2 < α → 4 ≤ (minpoly ℚ α).natDegree →
    ∃ z : ℕ → ℤ, Summable fun i : ℕ => |(α-1)*α^(i+1) - z i|

/-- A finite system of potential inequalities. Each edge is a binary word,
with the first and last 2m bits as its endpoints. A positive visit rate
to every interval is allowed. Only the weighted score must be too small. -/
def H2 : Prop := ∀ α : ℝ, IsPisot α → 2 < α → 4 ≤ (minpoly ℚ α).natDegree →
    ∃ η : ℝ, 0 < η ∧ ∀ M : ℕ, ∃ m ≥ M, ∃ (l : ℕ) (a b w : Fin l → ℝ)
      (c : ℝ) (V : (Fin (2*m) → Bool) → ℝ),
    (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) ∧
    c < ∑ i, w i * (b i - a i) ∧ (∀ u, 0 ≤ V u) ∧
    ∀ (u : Fin (2*m+1) → Bool) (x : ℝ), x ∈ Set.Ico (0:ℝ) 1 →
    (∃ z : ℤ, |x - (∑ j, if u j then (α-1)*α^m*α⁻¹^j.val else 0) - z| ≤ η) →
    (∑ i, if x ∈ Set.Icc (a i) (b i) then w i else 0) ≤
      c + (V (fun j => u j.castSucc) - V (fun j => u j.succ))

lemma window (α : ℝ) (big : 2 < α) (z : ℕ → ℤ)
    (hz : Summable fun i : ℕ => |(α-1)*α^(i+1) - z i|) (η : ℝ) (hη : 0 < η) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (d : ℕ → Bool) (n : ℕ), ∃ k : ℤ,
    |Int.fract (((α - 1) * ∑' i, (if d i then (1 : ℝ) else 0) * α⁻¹ ^ (i + 1)) * α^(n+m+1)) -
      (∑ j : Fin (2*m+1), if d (n+j.val) then (α-1)*α^m*α⁻¹^j.val else 0) - k| ≤ η := by
  have ha : 0 < α := by linarith
  have hb : 0 < α-1 := by linarith
  let E (i : ℕ) := |(α-1)*α^(i+1) - z i|
  let G (i : ℕ) := (α-1)*α⁻¹^(i+1)
  have sg : Summable G := ((summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (inv_nonneg.mpr ha.le)
      (inv_lt_one_of_one_lt₀ (by linarith : 1 < α)))).mul_left _
  have lim := (tendsto_sum_nat_add E).add (tendsto_sum_nat_add G)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (by simpa using hη)))
  refine ⟨M,?_⟩
  intro m hm d n
  let N := n + (2*m+1)
  let F (i : ℕ) := (α-1)*((if d i then (1:ℝ) else 0)*α⁻¹^(i+1))*α^(n+m+1)
  let Z (i : ℕ) : ℤ := if d (n-1-i) then z (i+m) else 0
  have past : |(∑ i ∈ range n, F i) - ((∑ i ∈ range n, Z i : ℤ):ℝ)| ≤ ∑' i, E (i+m) := by
    rw [← sum_range_reflect F, Int.cast_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
      (((summable_nat_add_iff m).mpr hz).sum_le_tsum (range n) (fun _ _ => abs_nonneg _)))
    intro i hi
    have li := mem_range.mp hi
    have e : n+m+1 = (n-1-i+1)+(i+m+1) := by omega
    simp only [F,Z,E]
    split
    · rw [e,pow_add α (n-1-i+1) (i+m+1),inv_pow,one_mul]
      apply le_of_eq
      congr 2
      field_simp
    · simp
  have mid : (∑ i ∈ range (2*m+1), F (n+i)) =
      ∑ j : Fin (2*m+1), if d (n+j.val) then (α-1)*α^m*α⁻¹^j.val else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if d (n+i) then (α-1)*α^m*α⁻¹^i else 0)]
    refine sum_congr rfl fun i _ => ?_
    simp only [F]
    split
    · rw [show n+i+1 = n+1+i by omega,show n+m+1 = n+1+m by omega,
        pow_add α⁻¹,pow_add α, inv_pow α (n+1)]
      field_simp
    · simp
  have later (i : ℕ) : F (i+N) = if d (i+N) then G (i+m) else 0 := by
    simp only [F,G]
    split
    · rw [show i+N+1 = (n+m+1)+(i+m+1) by unfold N; omega,
        pow_add α⁻¹,inv_pow α (n+m+1)]
      field_simp
    · simp
  have nonneg (i : ℕ) : 0 ≤ F (i+N) := by rw [later]; unfold G; split <;> positivity
  have le (i : ℕ) : F (i+N) ≤ G (i+m) := by rw [later]; unfold G; split <;> first | exact le_rfl | positivity
  have sg' := (summable_nat_add_iff m).mpr sg
  have sf := Summable.of_nonneg_of_le nonneg le sg'
  have future : |∑' i, F (i+N)| ≤ ∑' i, G (i+m) := by
    rw [abs_of_nonneg (tsum_nonneg nonneg)]
    exact sf.tsum_le_tsum le sg'
  rw [← tsum_mul_left,← tsum_mul_right]
  change ∃ k : ℤ, |Int.fract (∑' i, F i) - _ - k| ≤ η
  refine ⟨(∑ i ∈ range n, Z i) - ⌊∑' i, F i⌋,?_⟩
  rw [Int.cast_sub,← mid]
  have e : ∑ i ∈ range n, F i + (∑ i ∈ range (2*m+1), F (n+i)) +
      (∑' i, F (i+N)) = ∑' i, F i := by
    rw [← sum_range_add]
    exact sf.sum_add_tsum_nat_add'
  have h := hM m hm
  change (∑' i, E (i+m)) + (∑' i, G (i+m)) < η at h
  have floor := Int.fract_add_floor (∑' i, F i)
  rw [abs_le] at past future ⊢
  constructor <;> linarith


lemma limit_score {s : ℕ → ℝ} (he : IsEquidistributedModuloOne s)
    {l : ℕ} (a b w : Fin l → ℝ) (ok : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, ∑ i,
        if Int.fract (s n) ∈ Set.Icc (a i) (b i) then w i else 0) / (N:ℝ))
      atTop (𝓝 (∑ i, w i * (b i - a i))) := by
  have h (i : Fin l) := (he (a i) (b i) (ok i).2.1
    (Set.Icc_subset_Icc (ok i).1 (ok i).2.2)).const_mul (w i)
  simp only [sub_zero,div_one] at h
  refine (tendsto_finsetSum univ (fun i _ => h i)).congr' (Eventually.of_forall ?_)
  intro N
  dsimp
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  ring

lemma cap (f V : ℕ → ℝ) (m : ℕ) (c L : ℝ) (nn : ∀ n, 0 ≤ V n)
    (step : ∀ n, f (n+m) ≤ c + (V n - V (n+1)))
    (lim : Tendsto (fun N : ℕ => (∑ n ∈ range N, f n)/(N:ℝ)) atTop (𝓝 L)) :
    L ≤ c := by
  let K := (∑ n ∈ range m, f n) + V 0 - m*c
  have h (q : ℕ) : (∑ n ∈ range (m+q), f n) ≤ c * ((m+q:ℕ):ℝ) + K := by
    have e := sum_le_sum (s:=range q) (fun n _ => step n)
    simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_range_sub'] at e
    rw [sum_range_add]
    simp_rw [Nat.add_comm m]
    unfold K
    push_cast
    linarith [nn q]
  have tend := (tendsto_const_div_atTop_nhds_zero_nat K).const_add c
  rw [add_zero] at tend
  apply le_of_tendsto_of_tendsto lim tend
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0] with N hm hp
  have hn : 0 < (N:ℝ) := by exact_mod_cast hp
  rw [div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne']
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact h q

theorem main : H1 → H2 → OMA.R_Bugeaud61_problem_10_61_R1.H3 := by
  intro approx cert α pis big deg ξ mem he
  obtain ⟨d,rfl⟩ := mem
  obtain ⟨η,hη,h⟩ := cert α pis big deg
  obtain ⟨z,hz⟩ := approx α pis big deg
  obtain ⟨M,hm⟩ := window α big z hz η hη
  obtain ⟨m,ge,l,a,b,w,c,V,ok,lt,nn,step⟩ := h M
  let s (n : ℕ) := cantorPoint α d * α^(n+1)
  let f (n : ℕ) := ∑ i, if Int.fract (s n) ∈ Set.Icc (a i) (b i) then w i else 0
  let v (n : ℕ) := V (fun j => d (n+j.val))
  refine (not_le.mpr lt) (cap f v m c _ (fun n => nn _) ?_ (limit_score he a b w ok))
  intro n
  have e := step (fun j => d (n+j.val)) (Int.fract (s (n+m)))
    ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩ (hm m ge d n)
  simpa only [f,v,Fin.val_castSucc,Fin.val_succ,Nat.add_assoc,Nat.add_comm 1] using e

end OMA.R_Bugeaud61_problem_10_61_R1_H3_R2
