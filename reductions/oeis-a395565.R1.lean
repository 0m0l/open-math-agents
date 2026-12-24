import OMAStatements.S_oeis_a395565
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A395565. Count windows anchored at the preceding prime.
namespace OMA.R_oeis_a395565_R1
open OMA.S_oeis_a395565 Filter Finset
open scoped Topology Classical
noncomputable section

/-- No prime in the left-anchored window. We index it by the next prime p. -/
def H1 : Prop :=
  let L (p : ℕ) := Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)
  Tendsto (fun x : ℕ => ((((range (x+1)).filter fun p : ℕ =>
    p.Prime ∧ 3 ≤ p ∧ 2*Real.log (L p) < (p:ℝ)-L p).card : ℝ) / Nat.primeCounting x))
    atTop (𝓝 (1 / Real.exp 2))

/-- Exactly one prime in that window. -/
def H2 : Prop :=
  let L (p : ℕ) := Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)
  let U (p : ℕ) := Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)
  Tendsto (fun x : ℕ => ((((range (x+1)).filter fun p : ℕ =>
    p.Prime ∧ 3 ≤ p ∧ (p:ℝ)-L p ≤ 2*Real.log (L p) ∧
    2*Real.log (L p) < (U p:ℝ)-L p).card : ℝ) / Nat.primeCounting x))
    atTop (𝓝 (2 / Real.exp 2))

/-- Chebyshev suffices to discard even one error per integer span. -/
lemma rare (e : ℝ) (he : 0 < e) : ∀ᶠ n : ℕ in atTop,
    2*Real.log n + 1 < e * (Nat.primeCounting n:ℝ) := by
  have u : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
    simpa only [Pi.div_apply,Real.rpow_two,Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero
  have v : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [Pi.div_apply,Real.rpow_one] using
      (isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero
  have w := (u.const_mul 2).add (v.const_mul (1+2*e))
  rw [mul_zero,mul_zero,add_zero] at w
  have l2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  filter_upwards [eventually_ge_atTop 2,
    (w.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (gt_mem_nhds (show 0 < e*Real.log 2 by positivity))] with n hn h
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have pn : (0:ℝ)<n := by linarith
  have ln := Real.log_le_log (by norm_num) hn'
  have ln' : Real.log ((n:ℝ)+1) ≤ 2*Real.log n := by
    have t := Real.log_le_log (show (0:ℝ)<n+1 by positivity)
      (show (n:ℝ)+1 ≤ n^2 by nlinarith)
    rw [Real.log_pow,Nat.cast_ofNat] at t
    exact t
  change 2*(Real.log n ^ 2/(n:ℝ))+(1+2*e)*(Real.log n/(n:ℝ)) < e*Real.log 2 at h
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_lt_iff₀ pn] at h
  have ch := (Chebyshev.psi_ge n).trans (Chebyshev.psi_le_primeCounting_mul_log n)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ Real.log n by linarith)
  linarith only [h,mul_le_mul_of_nonneg_left ch he.le,mul_le_mul_of_nonneg_left ln' he.le]

lemma along (d : ℝ) (hd : 0 < d)
    (h : Tendsto (fun x : ℕ => (Nat.count Q (x+1):ℝ)/Nat.primeCounting x)
      atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (n:ℝ)/Nat.primeCounting (a n)) atTop (𝓝 d) := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
  have hi : (Set.ofPred Q).Infinite := by
    intro hf
    obtain ⟨n,hn,hg⟩ := ((ht.eventually (eventually_gt_atTop 0)).and
      ((h.pos_mul_atTop hd ht).eventually (eventually_gt_atTop (hf.toFinset.card:ℝ)))).exists
    change 0 < (Nat.primeCounting n:ℝ) at hn
    change _ < (Nat.count Q (n+1):ℝ)/Nat.primeCounting n*Nat.primeCounting n at hg
    rw [div_mul_cancel₀ _ hn.ne'] at hg
    exact hg.not_ge (by exact_mod_cast Nat.count_le_card hf (n+1))
  have hu : Tendsto a atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+1)] with n hn
    exact le_trans (by omega : b ≤ n-1) (Nat.le_nth fun hf => (hi hf).elim)
  apply (h.comp hu).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  simp only [Function.comp_apply,a,Nat.count_nth_succ_of_infinite hi,Nat.sub_add_cancel hn]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395565.main := by
  intro hz ho
  let L (p : ℕ) := Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)
  let U (p : ℕ) := Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)
  let Z (x : ℕ) := (range (x+1)).filter fun p : ℕ =>
    p.Prime ∧ 3 ≤ p ∧ 2*Real.log (L p) < (p:ℝ)-L p
  let O (x : ℕ) := (range (x+1)).filter fun p : ℕ =>
    p.Prime ∧ 3 ≤ p ∧ (p:ℝ)-L p ≤ 2*Real.log (L p) ∧
      2*Real.log (L p) < (U p:ℝ)-L p
  let W (x : ℕ) := Z x ∪ O x
  let G (x : ℕ) := (range (x+1)).filter Q
  have hw : Tendsto (fun x : ℕ => ((W x).card:ℝ)/Nat.primeCounting x)
      atTop (𝓝 (3/Real.exp 2)) := by
    have t := (show Tendsto (fun x : ℕ => ((Z x).card:ℝ)/Nat.primeCounting x)
      atTop (𝓝 (1/Real.exp 2)) from hz).add
        (show Tendsto (fun x : ℕ => ((O x).card:ℝ)/Nat.primeCounting x)
          atTop (𝓝 (2/Real.exp 2)) from ho)
    rw [← add_div,show (1:ℝ)+2 = 3 by norm_num] at t
    apply t.congr'
    filter_upwards with x
    have d : Disjoint (Z x) (O x) := by
      apply Finset.disjoint_left.mpr
      intro p hp hq
      exact ((mem_filter.mp hp).2.2.2).not_ge (mem_filter.mp hq).2.2.2.1
    unfold W
    rw [card_union_of_disjoint d,Nat.cast_add,add_div]
  have mono := Nat.nth_monotone (p:=Nat.Prime) Nat.infinite_setOfPred_prime
  have bounds (p : ℕ) (hp : p.Prime) : L p ≤ p ∧ p ≤ U p := by
    have eq := Nat.nth_count (p:=Nat.Prime) hp
    exact ⟨(mono (Nat.sub_le _ 1)).trans eq.le,eq.ge.trans (mono (Nat.le_succ _))⟩
  have logL (p : ℕ) (hp : p.Prime) : Real.log (L p) ≤ Real.log p := by
    have t : (L p).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    exact Real.log_le_log (by exact_mod_cast t.pos) (by exact_mod_cast (bounds p hp).1)
  have mem (x p : ℕ) : p ∈ W x ↔
      p ∈ range (x+1) ∧ p.Prime ∧ 3 ≤ p ∧ 2*Real.log (L p) < (U p:ℝ)-L p := by
    simp only [W,Z,O,mem_union,mem_filter]
    constructor
    · rintro (⟨a,b,c,d⟩|⟨a,b,c,_,d⟩)
      · have : (p:ℝ) ≤ U p := by exact_mod_cast (bounds p b).2
        exact ⟨a,b,c,by linarith⟩
      · exact ⟨a,b,c,d⟩
    · rintro ⟨a,b,c,d⟩
      rcases lt_or_ge (2*Real.log (L p)) ((p:ℝ)-L p) with e|e
      · exact Or.inl ⟨a,b,c,e⟩
      · exact Or.inr ⟨a,b,c,e,d⟩
  have sub (x : ℕ) : G x ⊆ W x := by
    intro p hp
    obtain ⟨a,b,c,d⟩ := mem_filter.mp hp
    change 2*Real.log p < (U p:ℝ)-L p at d
    exact (mem x p).mpr ⟨a,b,c,by linarith [logL p b]⟩
  let D (p : ℕ) := U p-L p
  have err (x : ℕ) : ((W x \ G x).card : ℝ) ≤ 2*Real.log x+1 := by
    have bd (p : ℕ) (hp : p ∈ W x \ G x) :
        p.Prime ∧ p ≤ x ∧ 2*Real.log (L p) < (D p:ℝ) ∧ (D p:ℝ) ≤ 2*Real.log p := by
      obtain ⟨i,j⟩ := mem_sdiff.mp hp
      obtain ⟨a,b,c,d⟩ := (mem x p).mp i
      unfold D
      rw [Nat.cast_sub ((bounds p b).1.trans (bounds p b).2)]
      exact ⟨b,Nat.le_of_lt_succ (mem_range.mp a),d,le_of_not_gt
        (fun t => j (mem_filter.mpr ⟨a,b,c,t⟩))⟩
    have inc {p q : ℕ} (hp : p ∈ W x \ G x) (hq : q ∈ W x \ G x) (lt : p < q) :
        D p < D q := by
      have prime := (bd p hp).1
      have le : p ≤ L q := by
        have h := Nat.count_strict_mono (p:=Nat.Prime) prime lt
        unfold L
        exact (Nat.nth_count (p:=Nat.Prime) prime).ge.trans (mono (by omega))
      have log := Real.log_le_log (show (0:ℝ)<p by exact_mod_cast prime.pos)
        (show (p:ℝ) ≤ L q by exact_mod_cast le)
      exact Nat.cast_lt (α:=ℝ) |>.mp (by linarith [(bd p hp).2.2.2,(bd q hq).2.2.1])
    have card : (W x \ G x).card ≤ (range (⌊2*Real.log x⌋₊+1)).card := by
      apply card_le_card_of_injOn D
      · intro p hp
        obtain ⟨b,c,_,d⟩ := bd p hp
        have t := Real.log_le_log (show (0:ℝ)<p by exact_mod_cast b.pos)
          (show (p:ℝ) ≤ x by exact_mod_cast c)
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by linarith)))
      · intro p hp q hq eq
        exact le_antisymm (le_of_not_gt fun a => (inc hq hp a).ne eq.symm)
          (le_of_not_gt fun a => (inc hp hq a).ne eq)
    rw [card_range] at card
    have lx : 0 ≤ Real.log x := by
      by_cases hx : x = 0
      · simp [hx]
      · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
    have hh : ((W x \ G x).card : ℝ) ≤ (⌊2*Real.log x⌋₊:ℝ)+1 := by exact_mod_cast card
    exact hh.trans (add_le_add_left (Nat.floor_le (by positivity)) _)
  apply along (3/Real.exp 2) (by positivity)
  rw [Metric.tendsto_nhds]
  intro e he
  filter_upwards [rare (e/2) (by positivity),Metric.tendsto_nhds.mp hw (e/2) (by positivity),
    Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)] with x r t p
  have px : 0 < (Nat.primeCounting x:ℝ) := by exact_mod_cast p
  have er := (div_lt_iff₀ px).mpr ((err x).trans_lt r)
  have non : 0 ≤ ((W x \ G x).card:ℝ)/Nat.primeCounting x := by positivity
  have eq : ((W x \ G x).card:ℝ) + (G x).card = (W x).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (sub x)
  rw [Real.dist_eq,abs_lt,← eq,add_div] at t
  rw [Real.dist_eq,abs_lt,Nat.count_eq_card_filter_range]
  change -(e) < ((G x).card:ℝ)/Nat.primeCounting x-3/Real.exp 2 ∧
    ((G x).card:ℝ)/Nat.primeCounting x-3/Real.exp 2 < e
  constructor <;> linarith only [t.1,t.2,non,er,he]

end
end OMA.R_oeis_a395565_R1
