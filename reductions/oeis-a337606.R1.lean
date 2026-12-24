import OMAStatements.S_oeis_a337606
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A337606 (Shanks). One-sided moment estimates suffice.
namespace OMA.R_oeis_a337606_R1
open OMA.S_oeis_a337606 Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section

/-- Averaged lower estimate, using cutoffs 3 through N+2. -/
def H1 : Prop :=
  let R (k : ℕ) := (count (k+3):ℝ) /
    (∫ t in (2:ℝ)..((k:ℝ)+3), 1 / Real.log t ^ 2)
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (c-ε)*N ≤ ∑ k ∈ range N, R k

/-- Averaged upper estimate on pairs, with the same cutoff for both. -/
def H2 : Prop :=
  let R (k : ℕ) := (count (k+3):ℝ) /
    (∫ t in (2:ℝ)..((k:ℝ)+3), 1 / Real.log t ^ 2)
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (∑ k ∈ range N, R k ^ 2) ≤ (c^2+ε)*N

/-- Positivity, including convergence to a nonzero product. Proved below. -/
def H3 : Prop := 0 < c

theorem H3_holds : H3 := by
  let S := {p : ℕ // p.Prime ∧ p%4=1}
  let u (p : S) : ℝ := (8*p.val+4) / ((p.val:ℝ)*((p.val:ℝ)-1)^2)
  let v (p : S) : ℝ := (1-4/(p.val:ℝ))*(((p.val:ℝ)+1)/((p.val:ℝ)-1))^2
  have hp (p : S) : 4 < p.val := by
    have := p.property.1.two_le
    have := p.property.2
    omega
  have large (p : S) : (4:ℝ) < p.val := by exact_mod_cast hp p
  have inj : Function.Injective (fun p : S => p.val-1) := by
    intro p q e
    have := hp p
    have := hp q
    apply Subtype.ext
    dsimp at e
    omega
  have sum : Summable (fun p : S => 1 / ((p.val:ℝ)-1)^2) := by
    refine ((Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).comp_injective inj).congr ?_
    intro p
    have := hp p
    simp [Nat.cast_sub (show 1 ≤ p.val by omega)]
  have su : Summable u := by
    apply Summable.of_nonneg_of_le _ _ (sum.mul_left 12)
    · intro p
      have := large p
      unfold u
      positivity
    · intro p
      have := large p
      have h : 0 < (p.val:ℝ)-1 := by linarith
      unfold u
      field_simp
      linarith
  have eq (p : S) : v p = 1 + (-u p) := by
    have := large p
    have h : 0 < (p.val:ℝ)-1 := by linarith
    unfold u v
    field_simp
    ring
  have pos (p : S) : 0 < v p := by
    have := large p
    have q : 0 < 1 - 4/(p.val:ℝ) :=
      sub_pos.mpr ((div_lt_one (by linarith)).mpr this)
    have h : 0 < (p.val:ℝ)-1 := by linarith
    unfold v
    positivity
  have sm : Summable (fun p : S => Real.log (v p)) := by
    simp_rw [eq]
    exact Real.summable_log_one_add_of_summable su.neg
  have prod : 0 < ∏' p : S, v p := by
    rw [← Real.rexp_tsum_eq_tprod pos sm]
    exact Real.exp_pos _
  exact mul_pos (by positivity : 0 < Real.pi^2/8) prod

lemma integral_facts :
    let L (k : ℕ) := ∫ t in (2:ℝ)..((k:ℝ)+3), 1 / Real.log t ^ 2
    (∀ n, 0 < L n) ∧
    ∀ m n : ℕ, m ≤ n → L n * (m+1:ℝ) ≤ L m * (n+1:ℝ) := by
  intro L
  let f (x : ℝ) := 1 / Real.log x ^ 2
  have good (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    intro t ht
    have tt : 1 < t := by linarith [ht.1]
    have h := Real.log_pos tt
    have z : t ≠ 0 := by linarith
    exact (show ContinuousAt f t by unfold f;fun_prop (disch:=positivity)).continuousWithinAt
  have dec (x y : ℝ) (hx : 2 ≤ x) (le : x ≤ y) : f y ≤ f x := by
    have : 0 < Real.log x := Real.log_pos (by linarith)
    unfold f
    gcongr
  have below (m : ℕ) : ((m:ℝ)+1)*f (m+3) ≤ L m := by
    have h : (2:ℝ) ≤ m+3 := by linarith [(show (0:ℝ) ≤ m by positivity)]
    have u := intervalIntegral.integral_mono_on h
      (intervalIntegrable_const (c:=f (m+3))) (good 2 _ le_rfl h)
      (fun t ht => dec t _ ht.1 ht.2)
    rw [intervalIntegral.integral_const,smul_eq_mul,show (m:ℝ)+3-2=m+1 by ring] at u
    exact u
  constructor
  · intro m
    have pos : 0 < Real.log ((m:ℝ)+3) := Real.log_pos
      (by linarith [show (0:ℝ) ≤ m by positivity])
    apply lt_of_lt_of_le _ (below m)
    unfold f
    positivity
  · intro m n le
    have s : (2:ℝ) ≤ m+3 := by linarith [show (0:ℝ) ≤ m by positivity]
    have d : (m:ℝ) ≤ n := by exact_mod_cast le
    have e : (m:ℝ)+3 ≤ n+3 := by linarith
    have u := intervalIntegral.integral_mono_on e (good _ _ s e)
      (intervalIntegrable_const (c:=f (m+3))) (fun t ht => dec _ t s ht.1)
    rw [intervalIntegral.integral_const,smul_eq_mul] at u
    have eq : L m + (∫ t in ((m:ℝ)+3)..((n:ℝ)+3), f t) = L n :=
      intervalIntegral.integral_add_adjacent_intervals (good 2 _ le_rfl s) (good _ _ s e)
    have v : L n - L m ≤ ((n:ℝ)-m)*f (m+3) := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left (below m) (sub_nonneg.mpr d),
      mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ (m:ℝ)+1)]

lemma deviation (R : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (c-ε)*n ≤ ∑ k ∈ range n, R k)
    (q : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (∑ k ∈ range n, R k ^ 2) ≤ (c^2+ε)*n)
    (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, (∑ k ∈ range n, (R k-c)^2) ≤ e*n := by
  let δ := e/(1+2*c)
  have hd : 0 < δ := by unfold δ;positivity
  have eq : δ*(1+2*c)=e := div_mul_cancel₀ _ (by positivity)
  filter_upwards [h δ hd,q δ hd] with n hn qn
  simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum]
  rw [sum_const,card_range,nsmul_eq_mul]
  nlinarith only [congrArg (fun t => t*(n:ℝ)) eq,qn,mul_le_mul_of_nonneg_left hn hc.le]

lemma nearby (R : ℕ → ℝ) (c δ : ℝ) (hd : 0 < δ) (d1 : δ < 1)
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop, (∑ k ∈ range n, (R k-c)^2) ≤ e*n) :
    ∀ᶠ n : ℕ in atTop, ∃ l r : ℕ, l ≤ n ∧ n ≤ r ∧
      (1-δ)*((n:ℝ)+1) ≤ l+1 ∧ (r:ℝ)+1 ≤ (1+δ)*(n+1) ∧
      c-δ < R l ∧ R r < c+δ := by
  obtain ⟨N,t⟩ := eventually_atTop.1 (h (δ^3/2) (by positivity))
  filter_upwards [eventually_ge_atTop N] with n hn
  let L := ⌊δ*((n:ℝ)+1)⌋₊
  have le : (L:ℝ) ≤ δ*(n+1) := Nat.floor_le (by positivity)
  have lt : δ*((n:ℝ)+1) < L+1 := Nat.lt_floor_add_one _
  have ln : L ≤ n := by
    have u : (L:ℝ) < ((n+1:ℕ):ℝ) := by push_cast; nlinarith [show (0:ℝ) ≤ n by positivity]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast u)
  have near (a : ℕ) (an : a ≤ n) : ∃ k ∈ Icc a (a+L), |R k-c| < δ := by
    by_contra! far
    have sub : Icc a (a+L) ⊆ range (2*(n+1)) := by
      intro k hk
      obtain ⟨_,v⟩ := mem_Icc.mp hk
      exact mem_range.mpr (by omega)
    have u : ((L:ℝ)+1)*δ^2 ≤ δ^3/2*((2*(n+1):ℕ):ℝ) := by
      calc
        _ = ∑ _k ∈ Icc a (a+L), δ^2 := by
          rw [sum_const,Nat.card_Icc,show a+L+1-a=L+1 by omega,nsmul_eq_mul]
          push_cast
          rfl
        _ ≤ ∑ k ∈ Icc a (a+L), (R k-c)^2 := by
          refine sum_le_sum fun k hk => ?_
          rw [← sq_abs (R k-c)]
          gcongr
          exact far k hk
        _ ≤ ∑ k ∈ range (2*(n+1)), (R k-c)^2 :=
          sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
        _ ≤ _ := t _ (by omega)
    push_cast at u
    nlinarith only [u,mul_lt_mul_of_pos_right lt (sq_pos_of_pos hd)]
  obtain ⟨l,hl,lv⟩ := near (n-L) (by omega)
  obtain ⟨r,hr,rv⟩ := near n le_rfl
  obtain ⟨l₁,l₂⟩ := mem_Icc.mp hl
  obtain ⟨r₁,r₂⟩ := mem_Icc.mp hr
  have q : (n:ℝ) ≤ l+L := by exact_mod_cast (show n ≤ l+L by omega)
  have w : (r:ℝ) ≤ n+L := by exact_mod_cast r₂
  exact ⟨l,r,by omega,r₁,by linarith,by linarith,by linarith [(abs_lt.mp lv).1],
    by linarith [(abs_lt.mp rv).2]⟩

lemma recover (A L : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (am : Monotone A) (lp : ∀ n, 0 < L n)
    (dec : ∀ m n : ℕ, m ≤ n → L n * (m+1:ℝ) ≤ L m * (n+1:ℝ))
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop, (∑ k ∈ range n, (A k/L k-c)^2) ≤ e*n) :
    Tendsto (fun k => A k/L k) atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,hd,dc,d1,eps⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < c ∧ δ < 1 ∧ δ*(c+2) < ε := by
    obtain ⟨d,p,q⟩ := exists_between (show 0 < min c (min 1 (ε/(c+2))) by positivity)
    exact ⟨d,p,(lt_min_iff.mp q).1,(lt_min_iff.mp (lt_min_iff.mp q).2).1,
      (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp (lt_min_iff.mp q).2).2⟩
  filter_upwards [nearby (fun k => A k/L k) c δ hd d1 h] with n aux
  obtain ⟨l,r,ln,nr,nearL,nearR,vl,vr⟩ := aux
  have low : (1-δ)*L n ≤ L l := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < n+1 by positivity)
    nlinarith only [dec l n ln,mul_le_mul_of_nonneg_right nearL (lp n).le]
  have high : L r ≤ (1+δ)*L n := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < n+1 by positivity)
    nlinarith only [dec n r nr,mul_le_mul_of_nonneg_right nearR (lp n).le]
  have u : (c-δ)*(1-δ) < A n/L n := by
    rw [lt_div_iff₀ (lp n),mul_assoc]
    exact (mul_le_mul_of_nonneg_left low (sub_nonneg.mpr dc.le)).trans_lt
      (((lt_div_iff₀ (lp l)).mp vl).trans_le (am ln))
  have v : A n/L n < (c+δ)*(1+δ) := by
    rw [div_lt_iff₀ (lp n),mul_assoc]
    exact (am nr).trans_lt (((div_lt_iff₀ (lp r)).mp vr).trans_le
      (mul_le_mul_of_nonneg_left high (by positivity)))
  rw [Real.dist_eq,abs_lt]
  constructor <;> nlinarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a337606.main := by
  intro lower upper pos
  unfold H3 at pos
  let L (k : ℕ) := ∫ t in (2:ℝ)..((k:ℝ)+3), 1 / Real.log t ^ 2
  let A (k : ℕ) : ℝ := count (k+3)
  have am : Monotone A := by
    intro m n h
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _
      (Icc_subset_Icc le_rfl (Nat.add_le_add_right h 3))))
  obtain ⟨lp,dec⟩ := integral_facts
  have q := deviation (fun k => A k/L k) c pos lower upper
  have t := (recover A L c pos am lp dec q).div_const c
  rw [div_self pos.ne'] at t
  apply (tendsto_add_atTop_iff_nat 3).mp
  apply t.congr'
  filter_upwards with n
  simp only [A,L,Nat.cast_add,Nat.cast_ofNat,div_eq_mul_inv,mul_inv_rev]
  ring

end
end OMA.R_oeis_a337606_R1
