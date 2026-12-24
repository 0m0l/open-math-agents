import OMAStatements.S_oeis_a370305
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A370305. The endpoint issue noted by @perturbedmuffin in discussion #2727206 is
-- settled below by a factorial polynomial and a mean value argument.
namespace OMA.R_oeis_a370305_R1
open OMA.S_oeis_a370305 Filter Finset
open scoped Topology Classical
noncomputable section

/-- Positive linear growth on dyadic cutoffs in the exponent index. -/
def H1 : Prop :=
  ∃ d : ℝ, 0 < d ∧
    Tendsto (fun n : ℕ => (count inSequence (2^n):ℝ)/n) atTop (𝓝 d)

/-- Sublinear signed imbalance on the same sparse subsequence,
using only the sign of the error (no rounding operation). -/
def H2 : Prop :=
  let P (k : ℕ) := inSequence k ∧ midpoint k < Real.exp k
  let Q (k : ℕ) := inSequence k ∧ Real.exp k < midpoint k
  Tendsto (fun n : ℕ => ((count P (2^n):ℝ) - count Q (2^n))/n) atTop (𝓝 0)

/-- Exact conversion, including strictness. Proved here. -/
def H3 : Prop :=
  ∀ k : ℕ, (floorPart k ↔ inSequence k ∧ midpoint k < Real.exp k) ∧
    (ceilPart k ↔ inSequence k ∧ Real.exp k < midpoint k) ∧
    (inSequence k → midpoint k ≠ Real.exp k)

lemma exp_not_int (k : ℕ) (hk : 0 < k) (z : ℤ) (hz : Real.exp k = z) : False := by
  let K : ℝ := k
  have pos : 0 < K := by unfold K; positivity
  let p (x : ℝ) := x*(K-x)
  let w (x : ℝ) := K-2*x
  let f (n : ℕ) (x : ℝ) := p x ^ n / (n.factorial:ℝ)
  have dp (x : ℝ) : HasDerivAt p (w x) x := by
    convert (hasDerivAt_id' x).mul ((hasDerivAt_const x K).sub (hasDerivAt_id' x)) using 1 <;> try rfl
    simp only [Pi.sub_apply,w]
    ring
  have dw (x : ℝ) : HasDerivAt w (-2) x := by
    convert (hasDerivAt_const x K).sub ((hasDerivAt_id' x).const_mul 2) using 1 <;> try rfl
    norm_num
  have df (n : ℕ) (x : ℝ) : HasDerivAt (f (n+1)) (w x * f n x) x := by
    convert ((dp x).pow (n+1)).div_const (((n+1).factorial):ℝ) using 1 <;> try rfl
    unfold f
    rw [Nat.factorial_succ,Nat.add_sub_cancel]
    push_cast
    have : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  have recF (n : ℕ) (x : ℝ) : p x * f n x = ((n:ℝ)+1)*f (n+1) x := by
    unfold f
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    have : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  have build (n : ℕ) : ∃ (G : ℝ → ℝ) (a : ℤ),
      (∀ x, HasDerivAt G (Real.exp x*f n x) x) ∧ G K-G 0 = (a:ℝ) := by
    induction n using Nat.twoStepInduction with
    | zero =>
      refine ⟨Real.exp,z-1,fun x => ?_,?_⟩
      · simpa [f] using Real.hasDerivAt_exp x
      · simp [K,hz]
    | one =>
      refine ⟨fun x => Real.exp x * (p x - w x - 2),z*((k:ℤ)-2)+k+2,fun x => ?_,?_⟩
      · convert (Real.hasDerivAt_exp x).mul (((dp x).sub (dw x)).sub_const 2) using 1 <;> try rfl
        simp [f]
        ring
      · simp [p,w,K,hz]
        ring
    | more n g h =>
      obtain ⟨G,a,dg,eg⟩ := g
      obtain ⟨H,b,dh,eh⟩ := h
      let c : ℝ := 4*n+6
      let B (x : ℝ) := f (n+2) x - w x * f (n+1) x
      refine ⟨fun x => Real.exp x * B x + K^2*G x - c*H x,
        (k:ℤ)^2*a-(4*n+6)*b,fun x => ?_,?_⟩
      · have dB := (df (n+1) x).sub ((dw x).mul (df n x))
        convert (((Real.hasDerivAt_exp x).mul dB).add
          ((dg x).const_mul (K^2))).sub ((dh x).const_mul c) using 1 <;> try rfl
        have key : w x ^ 2 * f n x = K^2 * f n x - 4*((n:ℝ)+1)*f (n+1) x := by
          have u := recF n x
          unfold p at u
          unfold w
          linarith
        simp only [Pi.sub_apply,Pi.mul_apply,c]
        linear_combination Real.exp x * key
      · have e₀ : B 0 = 0 := by simp [B,f,p]
        have eK : B K = 0 := by simp [B,f,p]
        dsimp only
        rw [e₀,eK]
        push_cast
        change _ = K^2*(a:ℝ)-(4*n+6)*(b:ℝ)
        rw [← eg,← eh]
        unfold c
        ring
  have ht := (Real.summable_pow_div_factorial (K^2)).tendsto_atTop_zero
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const
    (show (0:ℝ) < 1/(K*Real.exp K) by positivity)).exists
  obtain ⟨G,a,dg,eg⟩ := build n
  have hc : Continuous G := continuous_iff_continuousAt.2 fun x => (dg x).continuousAt
  obtain ⟨x,⟨hx,xk⟩,eq⟩ := exists_hasDerivAt_eq_slope G
    (fun x => Real.exp x*f n x) pos hc.continuousOn (fun x _ => dg x)
  rw [eg,sub_zero,eq_div_iff pos.ne'] at eq
  have px : 0 < p x := mul_pos hx (by linarith)
  have pa : 0 < (a:ℝ) := by rw [← eq];unfold f; positivity
  have pb : (a:ℝ) < 1 := by
    have bound : p x ≤ K^2 := by unfold p;nlinarith
    change (K^2)^n/(n.factorial:ℝ) < 1/(K*Real.exp K) at hn
    rw [lt_div_iff₀ (by positivity : 0 < K*Real.exp K)] at hn
    rw [← eq]
    calc
      _ ≤ Real.exp K * ((K^2)^n/(n.factorial:ℝ)) * K := by
        unfold f
        gcongr
      _ < _ := by linarith
  have positive : (0:ℤ) < a := by exact_mod_cast pa
  have less : a < (1:ℤ) := by exact_mod_cast pb
  omega

lemma midpoint_int (k : ℕ) (h : 1 < k) : ∃ m : ℤ, midpoint k = (m:ℝ) := by
  let x := Real.exp (k:ℝ)
  let A := {p : ℕ | p.Prime ∧ (p:ℝ) < x}
  let B := {p : ℕ | p.Prime ∧ x < (p:ℝ)}
  have lower : 3 < x := by
    have h₁ := Real.add_one_lt_exp (show (k:ℝ) ≠ 0 by positivity)
    have h₂ : (2:ℝ) ≤ k := by exact_mod_cast h
    unfold x
    linarith
  have mem : 3 ∈ A := ⟨by decide,by norm_num;exact lower⟩
  obtain ⟨N,hN⟩ := exists_nat_gt x
  have bd : BddAbove A := by
    refine ⟨N,?_⟩
    intro p hp
    exact_mod_cast (show (p:ℝ) ≤ N from (hp.2.trans hN).le)
  have la : 3 ≤ sSup A := le_csSup bd mem
  have lp : Nat.Prime (sSup A) := (Nat.sSup_mem ⟨_,mem⟩ bd).1
  obtain ⟨q,nq,pq⟩ := Nat.exists_infinite_primes N
  have ub : sInf B ∈ B := Nat.sInf_mem ⟨q,pq,
    hN.trans_le (by exact_mod_cast nq)⟩
  have hi : 3 < sInf B := by exact_mod_cast (lower.trans ub.2)
  obtain ⟨a,ea⟩ := lp.odd_of_ne_two (by omega)
  obtain ⟨b,eb⟩ := ub.1.odd_of_ne_two (by omega)
  refine ⟨((a+b+1:ℕ):ℤ),?_⟩
  change (((sSup A:ℕ):ℝ)+((sInf B:ℕ):ℝ))/2 = _
  rw [ea,eb]
  push_cast
  ring

theorem H3_holds : H3 := by
  intro k
  by_cases h : inSequence k
  · obtain ⟨m,hm⟩ := midpoint_int k h.1
    have ne : midpoint k ≠ Real.exp k :=
      fun e => exp_not_int k (by have := h.1;omega) m (e.symm.trans hm)
    have b := abs_lt.mp h.2
    refine ⟨⟨fun t => ⟨h,lt_of_le_of_ne (t.2.le.trans (Int.floor_le _)) ne⟩,?_⟩,
      ⟨fun t => ⟨h,lt_of_le_of_ne ((Int.le_ceil _).trans t.2.ge) ne.symm⟩,?_⟩,
      fun _ => ne⟩
    · rintro ⟨_,t⟩
      have z : ⌊Real.exp k⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
      exact ⟨h,by rw [z,hm]⟩
    · rintro ⟨_,t⟩
      have z : ⌈Real.exp k⌉ = m := Int.ceil_eq_iff.mpr ⟨by linarith,by linarith⟩
      exact ⟨h,by rw [z,hm]⟩
  · simp [floorPart,ceilPart,h]


lemma logTop : Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (2^b)] with n hn
  exact Nat.le_log_of_pow_le (by decide) hn

lemma interpolate (P : ℕ → Prop) {d : ℝ}
    (h : Tendsto (fun n : ℕ => (count P (2^n):ℝ)/n) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (count P n:ℝ)/Nat.log 2 n) atTop (𝓝 d) := by
  have mono : Monotone (count P) := by
    intro n m le
    exact card_le_card (filter_subset_filter P (range_mono (Nat.succ_le_succ le)))
  have u : Tendsto (fun n : ℕ => (count P (2^(n+1)):ℝ)/n) atTop (𝓝 d) := by
    have s := (tendsto_add_atTop_iff_nat 1).mpr h
    have t := s.mul ((tendsto_const_nhds (x:=(1:ℝ))).add
      (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop)
    rw [add_zero,mul_one] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Pi.inv_apply,Nat.cast_add,Nat.cast_one]
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h.comp logTop) (u.comp logTop)
  · filter_upwards [eventually_gt_atTop 0] with m hm
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (mono (Nat.pow_log_le_self 2 hm.ne'))) (by positivity)
  · filter_upwards with m
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (mono (Nat.lt_pow_succ_log_self (by decide : 1<2) m).le)) (by positivity)

lemma ratio (P : ℕ → Prop) {d : ℝ} (hd : 0 < d)
    (h : Tendsto (fun n : ℕ => (count inSequence n:ℝ)/Nat.log 2 n) atTop (𝓝 d))
    (p : Tendsto (fun n : ℕ => (count P (2^n):ℝ)/n) atTop (𝓝 (d/2))) :
    Tendsto (fun n : ℕ => (count P n:ℝ)/count inSequence n) atTop (𝓝 (1/2)) := by
  have t := (interpolate P p).div h hd.ne'
  rw [show d/2/d = 1/2 by field_simp] at t
  apply t.congr'
  filter_upwards [logTop.eventually (eventually_gt_atTop 0)] with n hn
  apply div_div_div_cancel_right₀
  positivity

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a370305.main := by
  rintro ⟨d,hd,h⟩ bias part
  have balance (n) : count floorPart n + count ceilPart n = count inSequence n := by
    have left : ((range (n+1)).filter inSequence).filter (fun k => midpoint k < Real.exp k) =
        (range (n+1)).filter floorPart := by
      ext k
      simp only [mem_filter,(part k).1,and_assoc]
    have right : ((range (n+1)).filter inSequence).filter
        (fun k => ¬ midpoint k < Real.exp k) = (range (n+1)).filter ceilPart := by
      ext k
      simp only [mem_filter,(part k).2.1,and_assoc]
      exact and_congr_right fun _ => and_congr_right fun e =>
        ⟨fun z => lt_of_le_of_ne (not_lt.mp z) ((part k).2.2 e).symm,fun w => not_lt.mpr w.le⟩
    unfold count
    rw [← left,← right]
    exact card_filter_add_card_filter_not _
  have diff : Tendsto (fun n : ℕ =>
      ((count floorPart (2^n):ℝ) - count ceilPart (2^n))/n) atTop (𝓝 0) := by
    rw [show floorPart = (fun k => inSequence k ∧ midpoint k < Real.exp k) from
      funext fun k => propext (part k).1,
      show ceilPart = (fun k => inSequence k ∧ Real.exp k < midpoint k) from
      funext fun k => propext (part k).2.1]
    exact bias
  have total := interpolate _ h
  refine ⟨?_,ratio floorPart hd total ?_,ratio ceilPart hd total ?_⟩
  · intro fin
    have unb := total.pos_mul_atTop hd ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp logTop)
    obtain ⟨n,hn,too⟩ := ((logTop.eventually (eventually_gt_atTop 0)).and
      (unb.eventually (eventually_gt_atTop (fin.toFinset.card:ℝ)))).exists
    change _ < (count inSequence n:ℝ)/Nat.log 2 n * Nat.log 2 n at too
    rw [div_mul_cancel₀ _ (by positivity)] at too
    have up : count inSequence n ≤ fin.toFinset.card := by
      unfold count
      exact card_le_card fun k hk => fin.mem_toFinset.mpr (mem_filter.mp hk).2
    exact too.not_ge (by exact_mod_cast up)
  · have t := (h.add diff).div_const 2
    rw [add_zero] at t
    apply t.congr'
    filter_upwards with n
    rw [← balance]
    push_cast
    ring
  · have t := (h.sub diff).div_const 2
    rw [sub_zero] at t
    apply t.congr'
    filter_upwards with n
    rw [← balance]
    push_cast
    ring

end
end OMA.R_oeis_a370305_R1
