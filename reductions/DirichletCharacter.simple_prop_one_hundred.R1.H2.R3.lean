import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R1
import Mathlib

/-! Reduce the weighted defect in the count of distinct Dirichlet L-function zeros
to a classical dyadic second moment and an unweighted common-zero incidence estimate. -/

namespace OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R3
open ZetaZeros Filter Real Asymptotics
open scoped Topology Classical

/-- The squared zero multiplicities sum to at most a character-dependent
constant times the total weighted count. -/
def H1 : Prop := ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
  ∃ C : ℝ, 0<C ∧ ∀ᶠ T : ℝ in atTop,
    (∑ᶠ z ∈ nontrivialZeros χ.LFunction T (2*T), (analyticOrderNatAt χ.LFunction z:ℝ)^2) ≤
      C * N χ.LFunction T (2*T)

/-- Among the distinct complex zero positions in a dyadic strip window, the
fraction where the derivative also vanishes goes to zero. Each position counts once. -/
def H2 : Prop := ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
  Tendsto (fun T : ℝ =>
    ({z ∈ nontrivialZeros χ.LFunction T (2*T) | deriv χ.LFunction z = 0}.ncard:ℝ) /
      Nd χ.LFunction T (2*T)) atTop (𝓝 0)

theorem finite_counts {A : Type*} (Z : Finset A) (m : A → ℕ) :
    ((Z.filter (fun z => 2≤ m z)).card ≤ ∑ z ∈ Z, (m z - 1)) ∧
    (∑ z ∈ Z, ((m z - 1 : ℕ):ℝ))^2 ≤
      ((Z.filter (fun z => 2≤ m z)).card:ℝ) * ∑ z ∈ Z, (m z:ℝ)^2 := by
  let B := Z.filter (fun z => 2≤ m z)
  have he : ∑ z ∈ Z, ((m z-1:ℕ):ℝ) = ∑ z ∈ B, ((m z-1:ℕ):ℝ) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hz hn
    have hh : ¬2 ≤ m z := fun h => hn (Finset.mem_filter.2 ⟨hz,h⟩)
    simp [show m z-1=0 by omega]
  have h₁ : B.card ≤ ∑ z ∈ B, (m z-1) := by
    calc B.card = ∑ _z ∈ B, 1 := by simp
         _ ≤ _ := Finset.sum_le_sum (fun z hz => by have := (Finset.mem_filter.1 hz).2; omega)
  refine ⟨h₁.trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)),?_⟩
  rw [he]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) (fun z => ((m z-1:ℕ):ℝ))
  simp only [one_mul,one_pow,Finset.sum_const, nsmul_eq_mul,mul_one] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (Finset.sum_le_sum fun z _ => by
    have h : ((m z-1:ℕ):ℝ) ≤ (m z:ℝ) := by exact_mod_cast Nat.sub_le (m z) 1
    exact pow_le_pow_left₀ (by positivity) h 2).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))

theorem is_multiple_iff {f : ℂ → ℂ} {z : ℂ} (hz : f z=0) (hm : 1≤analyticOrderNatAt f z) :
    2≤analyticOrderNatAt f z ↔ deriv f z=0 := by
  have ha : AnalyticAt ℂ f z := by
    by_contra hn
    rw [analyticOrderNatAt_of_not_analyticAt hn] at hm
    omega
  have he : analyticOrderAt f z=1 ↔ deriv f z≠0 := by
    have he' := analyticOrderAt_deriv_eq_iff (n:=0) ha hz
    simpa [ha.deriv.analyticOrderAt_eq_zero] using he'
  have hh := OMA.R_DirichletCharacter_simple_prop_one_hundred_R1.toNat_eq_one_iff (analyticOrderAt f z)
  change (analyticOrderNatAt f z=1 ↔ analyticOrderAt f z=1) at hh
  exact ⟨fun h => by by_contra hd; have := hh.2 (he.2 hd); omega,
    fun hd => by by_contra! h; have := he.1 (hh.1 (by omega)); contradiction⟩

lemma window_comparison {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (hp : χ.IsPrimitive)
    {T : ℝ} (hT : 0 < T) :
    let f := χ.LFunction
    let n := N f T (2*T)
    let d := Nd f T (2*T)
    let b := {z ∈ nontrivialZeros f T (2*T) | deriv f z = 0}.ncard
    b ≤ d ∧ d ≤ n ∧ (((n-d : ℕ):ℝ)^2 ≤
       (b:ℝ) * ∑ᶠ z ∈ nontrivialZeros f T (2*T), (analyticOrderNatAt f z:ℝ)^2) := by
  dsimp only
  let f := χ.LFunction
  let Z := (OMA.R_DirichletCharacter_simple_prop_one_hundred_R1.finite_window_LFunction χ hp hT).toFinset
  let m := analyticOrderNatAt f
  have hZ : (Z:Set ℂ) = nontrivialZeros f T (2*T) := Set.Finite.coe_toFinset _
  have hpz (z : ℂ) (hz : z∈Z) : 1 ≤ m z := by
    have hz' : z∈nontrivialZeros f T (2*T) := by rwa [←hZ]
    have hne : z≠1 := by rintro rfl; have := hz'.2.2.1; norm_num at this
    exact OMA.R_DirichletCharacter_simple_prop_one_hundred_R1.one_le_mult_LFunction χ hp hz'.1 hne
  have hset : {z ∈ nontrivialZeros f T (2*T) | deriv f z = 0} = ((Z.filter (fun z => 2 ≤ m z)):Set ℂ) := by
    ext z
    simp only [Finset.coe_filter,Set.mem_ofPred,←hZ,Finset.mem_coe,and_congr_right_iff]
    intro hz
    have hz' : z∈nontrivialZeros f T (2*T) := by rwa [←hZ]
    exact (is_multiple_iff hz'.1 (hpz z hz)).symm
  have he : (∑ z ∈ Z, m z) = (∑ z ∈ Z, (m z-1)) + Z.card := by
    calc _ = ∑ z ∈ Z, ((m z-1)+1) := Finset.sum_congr rfl fun z hz => by have := hpz z hz; omega
         _ = _ := by simp [Finset.sum_add_distrib]
  change {z ∈ nontrivialZeros f T (2*T) | deriv f z = 0}.ncard ≤ Nd f T (2*T) ∧ _
  rw [hset,Set.ncard_coe_finset]
  change _ ≤ Nd f T (2*T) ∧ Nd f T (2*T) ≤ N f T (2*T) ∧ _
  rw [N,Nd,Complex.zeroCountOn,←hZ,Set.ncard_coe_finset,finsum_mem_coe_finset,finsum_mem_coe_finset]
  refine ⟨Finset.card_filter_le _ _,by dsimp [m] at he; omega,?_⟩
  change (((∑ z ∈ Z, m z)-Z.card : ℕ):ℝ)^2 ≤ _
  rw [show (∑ z ∈ Z,m z)-Z.card = ∑ z ∈ Z,(m z-1) by omega, Nat.cast_sum]
  exact (finite_counts Z m).2

theorem main : H1 → H2 → OMA.R_DirichletCharacter_simple_prop_one_hundred_R1.H2 := by
  intro hmoment hcommon M _ χ hp
  obtain ⟨C,hC,hb⟩ := hmoment M χ hp
  let n (T:ℝ) := N χ.LFunction T (2*T)
  let d (T:ℝ) := Nd χ.LFunction T (2*T)
  let b (T:ℝ) := {z ∈ nontrivialZeros χ.LFunction T (2*T) | deriv χ.LFunction z = 0}.ncard
  let e (T:ℝ) := ((n T-d T:ℕ):ℝ)/(n T:ℝ)
  have hupper : ∀ᶠ T : ℝ in atTop, e T ^ 2 ≤ C * ((b T:ℝ)/(d T:ℝ)) := by
    filter_upwards [hb,eventually_gt_atTop (0:ℝ)] with T hB hT
    obtain ⟨hb',hd',hcs⟩ := window_comparison χ hp hT
    change b T ≤ d T at hb'
    change d T ≤ n T at hd'
    have hs := hcs.trans (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _))
    change ((n T-d T:ℕ):ℝ)^2 ≤ (b T:ℝ)*(C*(n T:ℝ)) at hs
    by_cases hz : n T=0
    · simp [e,hz]; positivity
    have hn : (0:ℝ)<n T := Nat.cast_pos.2 (Nat.pos_of_ne_zero hz)
    by_cases hd : d T=0
    · have h0 : b T=0 := by omega
      rw [h0,Nat.cast_zero,zero_mul] at hs
      have hgap : ((n T-d T:ℕ):ℝ)=0 := by nlinarith
      change (((n T - d T : ℕ):ℝ) / n T)^2 ≤ _
      rw [hgap, hd]
      simp
    have h₁ : e T^2 ≤ C * ((b T:ℝ)/(n T:ℝ)) := by
      unfold e
      field_simp [hn.ne']
      nlinarith only [hs]
    exact h₁.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)) (by exact_mod_cast hd')) hC.le)
  have hlim : Tendsto (fun T : ℝ => C*((b T:ℝ)/(d T:ℝ))) atTop (𝓝 0) := by
    simpa [b,d] using (hcommon M χ hp).const_mul C
  refine ⟨e,(Asymptotics.isLittleO_one_iff ℝ).2 ?_,?_⟩
  · apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hupper,hlim.eventually_lt_const (by positivity : 0 < ε^2)] with T h1 h2
    have he : 0≤ e T := by unfold e; positivity
    rw [Real.dist_eq,sub_zero,abs_of_nonneg he]
    nlinarith
  · intro T hT
    have hdn := (window_comparison χ hp hT).2.1
    change d T ≤ n T at hdn
    change (1-e T)*(n T:ℝ) ≤ d T
    unfold e
    by_cases hz : n T=0
    · simp [hz]
    · rw [sub_mul,one_mul,div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hz),Nat.cast_sub hdn]
      linarith

end OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R3
