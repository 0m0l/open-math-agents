import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3
import Mathlib

/-! # Adjacent rank frequencies and the upper tail

The first step compares counts at two consecutive ranks. The second bounds the
proportion of fields at large rank. Their combination gives the exact rank law
in the parent. The proof normalizes the weights using Durfee rectangles.
The rank distribution is due to Cohen and Lenstra, and to Fulman and Kaplan
in this form. Credit: @Atlascassiel (Syxtek).
-/

namespace OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3_H1_R1

open CohenLenstraHeuristics Filter
open scoped BigOperators Classical NumberField Topology

/-- The error in the two adjacent field counts tends to zero for each fixed rank. -/
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  let B (r : ℕ) (d : ℤ) : Prop := ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    Nat.card (powMonoidHom p : A →* A).ker = p^r
  let P (r X : ℕ) : ℝ := (((imagQuadRadicandsUpTo X).filter (B r)).card : ℝ) /
    (imagQuadRadicandsUpTo X).card
  ∀ r, Tendsto (fun X => P (r+1) X - (p:ℝ)/((p:ℝ)^(r+1)-1)^2 * P r X)
    atTop (𝓝 0)

/-- Eventually a finite set of ranks captures all but any given fraction of the fields. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  let B (r : ℕ) (d : ℤ) : Prop := ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    Nat.card (powMonoidHom p : A →* A).ker = p^r
  let P (r X : ℕ) : ℝ := (((imagQuadRadicandsUpTo X).filter (B r)).card : ℝ) /
    (imagQuadRadicandsUpTo X).card
  ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ,
      ∀ R ≥ R₀, ∀ᶠ X in atTop, |(∑ r ∈ Finset.range R, P r X)-1| < ε

section

private theorem atom_limits_of_adjacent_balance (P : ℕ → ℕ → ℝ) (w a : ℕ → ℝ)
    (model : HasSum w 1) (ratios : ∀ r, w (r+1) = a r * w r)
    (balance : ∀ r, Tendsto (fun X => P (r+1) X - a r * P r X) atTop (𝓝 0))
    (tight : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ,
      ∀ R ≥ R₀, ∀ᶠ X in atTop, |(∑ r ∈ Finset.range R, P r X)-1| < ε) : ∀ r, Tendsto (P r) atTop (𝓝 (w r)) := by
  have w0 : w 0 ≠ 0 := by
    intro h
    have zeros (r : ℕ) : w r = 0 := by
      induction r with
      | zero => exact h
      | succ r ih => rw [ratios r,ih,mul_zero]
    have bad : HasSum (fun _ : ℕ => (0:ℝ)) 1 := by simpa only [funext zeros] using model
    exact one_ne_zero (bad.unique hasSum_zero)
  let scale (X : ℕ) := P 0 X / w 0
  have errors (r : ℕ) : Tendsto (fun X => P r X - scale X*w r) atTop (𝓝 0) := by
    induction r with
    | zero => simp [scale,w0]
    | succ r ih =>
      have h := (balance r).add (ih.const_mul (a r))
      have eq (X : ℕ) : (P (r+1) X-a r*P r X)+a r*(P r X-scale X*w r) =
          P (r+1) X-scale X*w (r+1) := by rw [ratios r]; ring
      simpa only [mul_zero,add_zero,eq] using h
  have finiteErrors (R : ℕ) : Tendsto (fun X =>
      (∑ r ∈ Finset.range R, P r X)-scale X*(∑ r ∈ Finset.range R, w r)) atTop (𝓝 0) := by
    simpa only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range R) (fun r _ => errors r)
  have calibrated : Tendsto scale atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε he
    let δ := min (ε/8) (1/4)
    have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
    have small : δ ≤ ε/8 := min_le_left _ _
    have quarter : δ ≤ 1/4 := min_le_right _ _
    obtain ⟨R₀,hR₀⟩ := tight δ hδ
    obtain ⟨R₁,hR₁⟩ := (Metric.tendsto_atTop.mp model.tendsto_sum_nat) δ hδ
    let R := max R₀ R₁
    let W := ∑ r ∈ Finset.range R, w r
    have wm : |W-1|<δ := by simpa [W,Real.dist_eq] using hR₁ R (le_max_right _ _)
    have hw : 1/2 < W := by linarith [(abs_lt.mp wm).1]
    obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hR₀ R (le_max_left _ _))
    obtain ⟨N₁,hN₁⟩ := (Metric.tendsto_atTop.mp (finiteErrors R)) δ hδ
    refine ⟨max N₀ N₁,fun X hX => ?_⟩
    have hm := hN₀ X ((le_max_left _ _).trans hX)
    have hd := hN₁ X ((le_max_right _ _).trans hX)
    rw [Real.dist_eq,sub_zero] at hd
    change |(∑ r ∈ Finset.range R, P r X)-scale X*W| < δ at hd
    have err : |(scale X-1)*W| < 3*δ := by
      rw [abs_lt]
      constructor <;> linarith [(abs_lt.mp hd).1,(abs_lt.mp hd).2,(abs_lt.mp hm).1,
        (abs_lt.mp hm).2,(abs_lt.mp wm).1,(abs_lt.mp wm).2]
    rw [abs_mul,abs_of_pos (lt_trans (by norm_num) hw)] at err
    rw [Real.dist_eq]
    nlinarith [mul_nonneg (abs_nonneg (scale X-1)) (show 0 ≤ W-1/2 by linarith)]
  intro r
  have h := (errors r).add (calibrated.mul_const (w r))
  simpa using h

private theorem model_facts (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    let η (m : ℕ) : ℝ := ∏ i ∈ Finset.range m, (1-1/(p:ℝ)^(i+1))
    let w (r : ℕ) : ℝ := cohenLenstraWeight p 0 Unit * (1/((p:ℝ)^(r*r)*(η r)^2))
    HasSum w 1 ∧ ∀ r, w (r+1) = (p:ℝ)/((p:ℝ)^(r+1)-1)^2 * w r := by
  let firstRankWeight (p r : ℕ) : ℝ :=
    let η (m : ℕ) : ℝ := ∏ i ∈ Finset.range m, (1 - 1 / (p:ℝ)^(i+1))
    cohenLenstraWeight p 0 Unit * (1 / ((p:ℝ)^(r*r) * (η r)^2))
  change HasSum (firstRankWeight p) 1 ∧ ∀ r,
    firstRankWeight p (r+1) = (p:ℝ)/((p:ℝ)^(r+1)-1)^2 * firstRankWeight p r
  constructor
  · let etaRect (q : ℝ) (r : ℕ) := ∏ j ∈ Finset.range r, (1-q^(j+1))

    have etaRect_succ (q : ℝ) (n : ℕ) :
        etaRect q (n+1) = etaRect q n * (1-q^(n+1)) := Finset.prod_range_succ _ n

    have etaRect_bounds {q : ℝ} (hq : 0 < q) (hq3 : q ≤ 1/3) (n : ℕ) :
        1/2 + (1/2 : ℝ)*(1/3 : ℝ)^n ≤ etaRect q n ∧ etaRect q n ≤ 1 := by
      induction n with
      | zero => norm_num [etaRect]
      | succ n ih =>
        have nonneg : 0 ≤ etaRect q n := by
          have : 0 ≤ (1/3:ℝ)^n := by positivity
          linarith [ih.1]
        have loss : etaRect q n * q^(n+1) ≤ (1/3:ℝ)^(n+1) :=
          (mul_le_of_le_one_left (pow_nonneg hq.le _) ih.2).trans
            (pow_le_pow_left₀ hq.le hq3 _)
        rw [etaRect_succ]
        constructor
        · rw [pow_succ (1/3:ℝ) n] at loss ⊢
          linarith [ih.1]
        · exact (mul_le_of_le_one_right nonneg (by linarith [pow_nonneg hq.le (n+1)])).trans ih.2

    let rectangleTerm (q : ℝ) (m r : ℕ) : ℝ :=
      q^(r*(r+m)) / (etaRect q r * etaRect q (r+m))
    have durfee_rectangle_mass {q : ℝ} (hq : 0 < q) (hq3 : q ≤ 1/3) (m : ℕ) :
        (∑' r, rectangleTerm q m r) = 1 / (∏' j : ℕ, (1-q^(j+1))) := by
      let c := ∏' j : ℕ, (1-q^(j+1))
      have qlt : q < 1 := by linarith
      have etaLow (r : ℕ) : (1/2:ℝ) ≤ etaRect q r := by
        have h := (etaRect_bounds hq hq3 r).1
        have : 0 ≤ (1/3:ℝ)^r := by positivity
        linarith
      have etaPos (r : ℕ) : 0 < etaRect q r := lt_of_lt_of_le (by norm_num) (etaLow r)
      have fpos (r : ℕ) : 0 < 1-q^(r+1) := sub_pos.mpr (pow_lt_one₀ hq.le qlt (by omega))
      have gsum := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq.le qlt)
      have multi : Multipliable (fun j : ℕ => 1-q^(j+1)) := by
        simpa [sub_eq_add_neg] using Real.multipliable_one_add_of_summable gsum.neg
      have etaLim : Tendsto (etaRect q) atTop (𝓝 c) := multi.hasProd.tendsto_prod_nat
      have cPos : 0 < c := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (ge_of_tendsto' etaLim etaLow)
      let major (r : ℕ) := 4 * (1/3:ℝ)^r
      have smajor : Summable major :=
        (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)).mul_left 4
      have bound (a r : ℕ) : ‖rectangleTerm q a r‖ ≤ major r := by
        have hden : (1/4:ℝ) ≤ etaRect q r * etaRect q (r+a) := by
          have h := mul_le_mul (etaLow r) (etaLow (r+a)) (by norm_num) (etaPos r).le
          linarith
        have exponent : r ≤ r*(r+a) := by nlinarith [Nat.le_mul_self r]
        have num : q^(r*(r+a)) ≤ (1/3:ℝ)^r :=
          (pow_le_pow_of_le_one hq.le qlt.le exponent).trans (pow_le_pow_left₀ hq.le hq3 r)
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ rectangleTerm q a r from
          div_nonneg (pow_nonneg hq.le _) (mul_nonneg (etaPos _).le (etaPos _).le))]
        apply (div_le_iff₀ (mul_pos (etaPos _) (etaPos _))).2
        calc
          q^(r*(r+a)) ≤ (1/3:ℝ)^r := num
          _ = major r * (1/4) := by dsimp [major]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hden (by dsimp [major]; positivity)
      have summ (a : ℕ) := smajor.of_norm_bounded (bound a)
      have up (a r : ℕ) : q^r * rectangleTerm q a r =
          (1-q^(r+a+1)) * rectangleTerm q (a+1) r := by
        have powers : q^r*q^(r*(r+a)) = q^(r*(r+(a+1))) := by rw [←pow_add]; congr 1; ring
        dsimp only [rectangleTerm]
        rw [show r+(a+1)=r+a+1 by omega,etaRect_succ q (r+a)]
        field_simp [(etaPos r).ne',(etaPos (r+a)).ne',(fpos (r+a)).ne']
        linear_combination powers
      have down (a r : ℕ) : (1-q^(r+1))*rectangleTerm q a (r+1) =
          q^(r+a+1) * rectangleTerm q (a+1) r := by
        have powers : q^((r+1)*(r+(a+1))) = q^(r+a+1)*q^(r*(r+(a+1))) := by
          rw [←pow_add]; congr 1; ring
        dsimp only [rectangleTerm]
        rw [show r+1+a = r+(a+1) by omega,etaRect_succ q r]
        field_simp [(etaPos r).ne',(etaPos (r+(a+1))).ne',(fpos r).ne']
        linear_combination powers
      have partialSums (a n : ℕ) :
          (∑ r ∈ Finset.range (n+1), rectangleTerm q a r) =
          (∑ r ∈ Finset.range (n+1), rectangleTerm q (a+1) r) -
            q^(n+a+1)*rectangleTerm q (a+1) n := by
        induction n with
        | zero =>
          have start := up a 0
          simp only [pow_zero,one_mul,Nat.zero_add] at start
          simpa only [Finset.sum_range_one,Nat.zero_add,sub_mul,one_mul] using start
        | succ n ih =>
          rw [Finset.sum_range_succ _ (n+1),Finset.sum_range_succ _ (n+1),ih]
          linarith [up a (n+1),down a n]
      have pows := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le qlt
      have same (a : ℕ) : (∑' r, rectangleTerm q a r) = ∑' r, rectangleTerm q (a+1) r := by
        have left := (summ a).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
        have right := (summ (a+1)).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
        have pref : Tendsto (fun n : ℕ => q^(n+a+1)) atTop (𝓝 0) := by
          simpa only [Function.comp_def,Nat.add_assoc] using pows.comp (tendsto_add_atTop_nat (a+1))
        have vanish := pref.mul (summ (a+1)).tendsto_atTop_zero
        have h := right.sub vanish
        apply tendsto_nhds_unique left
        simpa only [Function.comp_def,← partialSums,zero_mul,sub_zero] using h
      have constS (a : ℕ) : (∑' r, rectangleTerm q a r) = ∑' r, rectangleTerm q 0 r := by
        induction a with
        | zero => rfl
        | succ a ih => exact (same a).symm.trans ih
      have points (r : ℕ) : Tendsto (fun a => rectangleTerm q a r) atTop
          (𝓝 (if r=0 then 1/c else 0)) := by
        cases r with
        | zero =>
          have e0 : etaRect q 0 = 1 := by simp [etaRect]
          have h : Tendsto (fun a => (etaRect q a)⁻¹) atTop (𝓝 c⁻¹) := etaLim.inv₀ cPos.ne'
          simpa [rectangleTerm,e0,one_div] using h
        | succ r =>
          have z : Tendsto (fun a : ℕ => q^(r+1+a)) atTop (𝓝 0) := by
            simpa only [Function.comp_def,Nat.add_comm (r+1)] using pows.comp (tendsto_add_atTop_nat (r+1))
          have num := z.pow (r+1)
          have den : Tendsto (fun a => etaRect q (r+1) * etaRect q (r+1+a)) atTop
              (𝓝 (etaRect q (r+1)*c)) := by
            simpa only [Function.comp_def,Nat.add_comm (r+1)] using
              (etaLim.comp (tendsto_add_atTop_nat (r+1))).const_mul (etaRect q (r+1))
          have h : Tendsto (fun a : ℕ => (q^(r+1+a))^(r+1) /
              (etaRect q (r+1)*etaRect q (r+1+a))) atTop
              (𝓝 (0^(r+1)/(etaRect q (r+1)*c))) := num.div den (mul_pos (etaPos _) cPos).ne'
          simpa [rectangleTerm,←pow_mul,Nat.mul_comm (r+1)] using h
      have limit := tendsto_tsum_of_dominated_convergence smajor points (Eventually.of_forall bound)
      have finalLim : Tendsto (fun _ : ℕ => ∑' r, rectangleTerm q 0 r) atTop (𝓝 (1/c)) := by
        have atom : (∑' k : ℕ, if k=0 then 1/c else 0) = 1/c := tsum_ite_eq 0 (fun _ => 1/c)
        simpa only [constS,atom] using limit
      exact (constS m).trans (tendsto_nhds_unique tendsto_const_nhds finalLim)
    let q := (p:ℝ)⁻¹
    let c := ∏' j : ℕ, (1-q^(j+1))
    have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have hp3 : (3:ℝ) ≤ p := by
      exact_mod_cast (show 3 ≤ p by have := (Fact.out : p.Prime).two_le; omega)
    have hq : 0 < q := inv_pos.mpr hp
    have hq3 : q ≤ 1/3 := by
      simpa only [q,one_div] using inv_anti₀ (by norm_num : (0:ℝ)<3) hp3
    have qlt : q < 1 := by linarith
    have em (j : ℕ) : (1/2:ℝ) ≤ etaRect q j := by
      have h := (etaRect_bounds hq hq3 j).1
      have : 0 ≤ (1/3:ℝ)^j := by positivity
      linarith
    have ep (j : ℕ) : 0 < etaRect q j := lt_of_lt_of_le (by norm_num) (em j)
    have g := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq.le qlt)
    have prodq : Multipliable (fun j : ℕ => 1-q^(j+1)) := by
      simpa [sub_eq_add_neg] using Real.multipliable_one_add_of_summable g.neg
    have cl : Tendsto (etaRect q) atTop (𝓝 c) := prodq.hasProd.tendsto_prod_nat
    have cp : 0<c := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (ge_of_tendsto' cl em)
    have rows (m : ℕ) : HasSum (fun r => c*rectangleTerm q m r) 1 := by
      have val := durfee_rectangle_mass hq hq3 m
      change (∑' r, rectangleTerm q m r) = 1/c at val
      have hs : Summable (rectangleTerm q m) := by
        by_contra no
        rw [tsum_eq_zero_of_not_summable no] at val
        exact (one_div_ne_zero cp.ne') val.symm
      have h := hs.hasSum.mul_left c
      simpa only [val,mul_one_div_cancel cp.ne'] using h
    have wt (r : ℕ) : firstRankWeight p r = c*rectangleTerm q 0 r := by
      have base : cohenLenstraWeight p 0 Unit = c := by
        simp only [cohenLenstraWeight,Nat.add_zero,pow_zero,one_mul,zpow_neg,zpow_natCast,c,q,inv_pow]
        simp
      dsimp only [firstRankWeight]
      rw [base]
      apply congrArg (fun x : ℝ => c*x)
      simp [rectangleTerm,etaRect,q,inv_pow,pow_two,div_eq_mul_inv,mul_comm,mul_left_comm]
    simpa only [←wt] using rows 0
  · intro r
    let E := ∏ i ∈ Finset.range r, (1-1/(p:ℝ)^(i+1))
    have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have pp : 0 < (p:ℝ) := lt_trans zero_lt_one hp
    have high (i : ℕ) : 1 < (p:ℝ)^(i+1) := one_lt_pow₀ hp (by omega)
    have diff (i : ℕ) : 0 < 1-1/(p:ℝ)^(i+1) :=
      sub_pos.mpr ((div_lt_one (by positivity)).mpr (high i))
    have en : E ≠ 0 := (Finset.prod_pos (fun i _ => diff i)).ne'
    have hn : (p:ℝ)^(r+1)-1 ≠ 0 := sub_ne_zero.mpr (high r).ne'
    have powers : (p:ℝ)^((r+1)*(r+1)) * p = (p:ℝ)^(r*r)*((p:ℝ)^(r+1))^2 := by
      rw [←pow_succ,←pow_mul,←pow_add]
      congr 1
      ring
    have step : (∏ i ∈ Finset.range (r+1), (1-1/(p:ℝ)^(i+1))) =
      E*(1-1/(p:ℝ)^(r+1)) := Finset.prod_range_succ _ r
    dsimp only [firstRankWeight]
    rw [step]
    change _ = _ * (_ * (1 / ((p:ℝ)^(r*r)*E^2)))
    field_simp [en,hn,(diff r).ne',pp.ne',pow_ne_zero _ pp.ne']
    linear_combination (CohenLenstraHeuristics.cohenLenstraWeight p 0 Unit) * powers

end

theorem main : H1 → H2 → OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3.H1 := by
  intro balance tight p _ hp r
  have w := model_facts p hp
  exact atom_limits_of_adjacent_balance _ _ _ w.1 w.2 (balance p hp) (tight p hp) r

end OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3_H1_R1
