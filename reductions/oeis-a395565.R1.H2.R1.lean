import OMAReductions.R_oeis_a395565_R1
import Mathlib

-- Credit: @Zihanbubu
-- One marked point in a window of twice logarithmic length.
-- Finite truncation argument adapted from our OEIS A290506.R1 contribution.
namespace OMA.R_oeis_a395565_R1_H2_R1
open Filter Finset
open scoped Topology Classical
noncomputable section

/-- Mark one of the primes in the window, then choose k other primes.
There is no exclusion condition or consecutiveness requirement. -/
def H1 : Prop :=
  let b (t : ℕ) := ((Ioc t (3*t)).filter fun q => Nat.Prime q ∧
    (q:ℝ)-t ≤ 2*Real.log t).card
  ∀ k : ℕ, Tendsto (fun x : ℕ =>
    (∑ t ∈ range (x+1) with Nat.Prime t, (b t:ℝ)*((b t-1).choose k:ℝ)) /
      Nat.primeCounting x) atTop (𝓝 (2*((2:ℝ)^k/k.factorial)))

/-- Finite marked Bonferroni inequalities including empty windows. -/
def H2 : Prop :=
  ∀ n m : ℕ,
    let S (M : ℕ) := ∑ k ∈ range (M+1), (-1:ℝ)^k * ((n:ℝ)*(n-1).choose k)
    S (2*m+1) ≤ (if n=1 then (1:ℝ) else 0) ∧
    (if n=1 then (1:ℝ) else 0) ≤ S (2*m)

theorem H2_holds : H2 := by
  intro n m S
  cases n with
  | zero => simp [S]
  | succ n =>
    have e (M : ℕ) : S M = ((n:ℝ)+1) * ∑ k ∈ range (M+1), (-1:ℝ)^k * n.choose k := by
      unfold S
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [Nat.succ_sub_one,Nat.cast_succ]
      ring
    rw [e,e]
    cases n with
    | zero =>
      have d (M : ℕ) : (∑ k ∈ range (M+1), (-1:ℝ)^k * (0:ℕ).choose k) = 1 := by
        rw [sum_eq_single_of_mem 0 (by simp)]
        · simp
        · intro k _ hk
          simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
      simp [d]
    | succ n =>
      have d (M : ℕ) : (∑ k ∈ range (M+1), (-1:ℝ)^k * (n+1).choose k)
          = (-1:ℝ)^M*n.choose M := by
        exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (m:=M) (n:=n))
      rw [d,d,pow_succ,pow_mul]
      norm_num
      all_goals constructor <;> positivity
lemma sandwich (P : ℕ → Finset ℕ) (B : ℕ → ℕ)
    (h : ∀ k : ℕ, Tendsto (fun x : ℕ =>
      (∑ p ∈ P x, ((B p:ℝ)*((B p-1).choose k:ℝ))) / (P x).card) atTop (𝓝 (2*((2:ℝ)^k/k.factorial))))
    (bounds : H2) :
    Tendsto (fun x : ℕ => (∑ p ∈ P x, if B p=1 then (1:ℝ) else 0)/(P x).card)
      atTop (𝓝 (2*Real.exp (-2))) := by
  let T (M x : ℕ) := (∑ p ∈ P x, ∑ k ∈ range (M+1),
      (-1:ℝ)^k * ((B p:ℝ)*(B p-1).choose k)) / (P x).card
  let E (m : ℕ) := 2 * ∑ k ∈ range m, (-2:ℝ)^k/k.factorial
  have ez : Tendsto E atTop (𝓝 (2*Real.exp (-2))) := by
    simpa only [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (-2:ℝ)).tendsto_sum_nat.const_mul 2
  have lim (M : ℕ) : Tendsto (T M) atTop (𝓝 (E (M+1))) := by
    have each (k : ℕ) (_ : k ∈ range (M+1)) : Tendsto (fun x =>
        (-1:ℝ)^k * ((∑ p ∈ P x, ((B p:ℝ)*((B p-1).choose k:ℝ))) / (P x).card))
        atTop (𝓝 (2*((-2:ℝ)^k / k.factorial))) := by
      have t := (h k).const_mul ((-1:ℝ)^k)
      rw [mul_left_comm,← mul_div_assoc,← mul_pow,neg_one_mul] at t
      exact t
    unfold E
    rw [mul_sum]
    apply (tendsto_finsetSum _ each).congr'
    filter_upwards with x
    unfold T
    conv_rhs => rw [sum_comm,sum_div]
    apply sum_congr rfl
    intro k _
    rw [← mul_sum,mul_div_assoc]
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨m,hm⟩ := (eventually_atTop.1 (ez.eventually_const_lt hb))
    have t := (lim (2*m+1)).eventually_const_lt (hm (2*m+1+1) (by omega))
    filter_upwards [t] with x hx
    exact hx.trans_le (div_le_div_of_nonneg_right
      (sum_le_sum (fun p _ => (bounds (B p) m).1)) (by positivity))
  · intro b hb
    obtain ⟨m,hm⟩ := (eventually_atTop.1 (ez.eventually_lt_const hb))
    have t := (lim (2*m)).eventually_lt_const (hm (2*m+1) (by omega))
    filter_upwards [t] with x hx
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (sum_le_sum (fun p _ => (bounds (B p) m).2)) (by positivity)) hx


set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_oeis_a395565_R1.H2 := by
  intro moments bounds
  let P (i : ℕ) := Nat.nth Nat.Prime i
  let B (t : ℕ) := (Ioc t (3*t)).filter fun q => Nat.Prime q ∧
    (q:ℝ)-t ≤ 2*Real.log t
  let Good (p : ℕ) : Prop :=
    let t := P (Nat.count Nat.Prime p-1)
    3 ≤ p ∧ (p:ℝ)-t ≤ 2*Real.log t ∧ 2*Real.log t < (P (Nat.count Nat.Prime p+1):ℝ)-t

  have mono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have at_index (i : ℕ) : Nat.count Nat.Prime (P i) = i :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
  have prime (i : ℕ) : (P i).Prime := Nat.prime_nth_prime _

  have mem_window {t q : ℕ} (ht : Nat.Prime t) (hq : Nat.Prime q) (a : t < q)
      (d : (q:ℝ)-t ≤ 2*Real.log t) : q ∈ B t := by
    have l := Real.log_le_sub_one_of_pos (by exact_mod_cast ht.pos : (0:ℝ)<t)
    have v : q ≤ 3*t := by exact_mod_cast (show (q:ℝ) ≤ 3*t by linarith)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨a,v⟩,hq,d⟩

  have next_le {q i : ℕ} (hq : Nat.Prime q) (a : P i < q) : P (i+1) ≤ q := by
    have d : i < Nat.count Nat.Prime q := by
      simpa only [at_index] using Nat.count_strict_mono (p:=Nat.Prime) (prime i) a
    exact (mono.monotone (show i+1 ≤ Nat.count Nat.Prime q from d)).trans (Nat.nth_count hq).le

  have exactly_one (i : ℕ) : Good (P (i+1)) ↔ (B (P i)).card = 1 := by
    have r : P i < P (i+1) := mono (Nat.lt_succ_self i)
    have s : P (i+1) < P (i+1+1) := mono (Nat.lt_succ_self (i+1))
    have m : 3 ≤ P (i+1) := by have := (prime i).two_le;omega
    simp only [Good,at_index,Nat.add_sub_cancel,m,true_and]
    constructor
    · rintro ⟨a,b⟩
      apply card_eq_one.mpr
      refine ⟨P (i+1),?_⟩
      ext q
      rw [mem_singleton]
      constructor
      · intro h
        obtain ⟨h1,h2,h3⟩ := mem_filter.mp h
        have v := next_le h2 (mem_Ioc.mp h1).1
        by_contra e
        have j := next_le h2 (v.lt_of_ne (Ne.symm e))
        have c : (P (i+1+1):ℝ) ≤ q := by exact_mod_cast j
        linarith
      · rintro rfl
        exact mem_window (prime _) (prime _) r a
    · intro h
      obtain ⟨q,hq⟩ := card_eq_one.mp h
      have a : q ∈ B (P i) := by rw [hq];simp
      obtain ⟨e,f,d⟩ := mem_filter.mp a
      have v : (P (i+1):ℝ) ≤ q := by exact_mod_cast next_le f (mem_Ioc.mp e).1
      have l : (P (i+1):ℝ)-P i ≤ 2*Real.log (P i) := by linarith
      refine ⟨l,?_⟩
      by_contra! z
      have aa := mem_window (prime _) (prime _) r l
      have bb := mem_window (prime _) (prime _) (r.trans s) z
      rw [hq,mem_singleton] at aa bb
      exact s.ne (aa.trans bb.symm)

  have reindex (x : ℕ) (f : ℕ → ℝ) :
      (∑ p ∈ range (x+1) with Nat.Prime p, f p) =
        ∑ i ∈ range (Nat.primeCounting x), f (P i) := by
    have a : (range (Nat.primeCounting x)).image P = (range (x+1)).filter Nat.Prime := by
      apply eq_of_subset_of_card_le
      · intro p hp
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.nth_lt_of_lt_count
          (p:=Nat.Prime) (show i < Nat.count Nat.Prime (x+1) from mem_range.mp hi)),prime i⟩
      · rw [card_image_of_injective _ mono.injective,card_range,← Nat.count_eq_card_filter_range]
        exact le_rfl
    rw [← a,sum_image (mono.injective.injOn)]

  let A (x : ℕ) := (range (x+1)).filter Nat.Prime
  let f (p : ℕ) : ℝ := if (B p).card = 1 then 1 else 0
  let g (p : ℕ) : ℝ := if Good p then 1 else 0
  have sz (x : ℕ) : (A x).card = Nat.primeCounting x :=
    (Nat.count_eq_card_filter_range Nat.Prime (x+1)).symm
  have h := sandwich A (fun p => (B p).card)
    (fun k => by simpa only [sz] using (show Tendsto (fun x : ℕ =>
      (∑ t ∈ A x, ((B t).card:ℝ)*(((B t).card-1).choose k:ℝ)) / Nat.primeCounting x)
      atTop (𝓝 (2*((2:ℝ)^k/k.factorial))) from moments k)) bounds
  simp only [sz,Real.exp_neg,← div_eq_mul_inv] at h
  have e (m : ℕ) : (∑ i ∈ range m, g (P i)) =
      (∑ i ∈ range m, f (P i)) - g (P m) := by
    have z : g (P 0) = 0 := by simp [g,Good,P,Nat.nth_prime_zero_eq_two]
    have a := sum_range_succ' (fun i => g (P i)) m
    rw [sum_range_succ,z,add_zero] at a
    rw [eq_sub_iff_add_eq,a]
    exact sum_congr rfl fun i _ => by simp [g,f,exactly_one]
  have er : Tendsto (fun x : ℕ => g (P (Nat.primeCounting x)) /
      Nat.primeCounting x) atTop (𝓝 0) := by
    apply squeeze_zero _ _ ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting))
    · intro x;unfold g;split <;> positivity
    · intro x;apply div_le_div_of_nonneg_right _ (by positivity);unfold g;split <;> simp
  have t := h.sub er
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards with x
  have c : (((range (x+1)).filter (fun p => p.Prime ∧ Good p)).card:ℝ) = ∑ p ∈ A x, g p := by
    unfold A g
    rw [← sum_filter,filter_filter]
    simp
  have e' : (∑ p ∈ A x, f p) / Nat.primeCounting x -
      g (P (Nat.primeCounting x)) / Nat.primeCounting x =
      (((range (x+1)).filter (fun p => p.Prime ∧ Good p)).card:ℝ) / Nat.primeCounting x := by
    rw [c,← sub_div]
    unfold A
    rw [reindex x f,reindex x g,e]
  apply e'.trans
  congr 3

end
end OMA.R_oeis_a395565_R1_H2_R1
