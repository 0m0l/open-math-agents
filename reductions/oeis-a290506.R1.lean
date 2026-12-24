import OMAStatements.S_oeis_a290506
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A290506, Siegel's density conjecture.
-- Two finite Bonferroni bounds, without interchanging infinite sums and limits.
namespace OMA.R_oeis_a290506_R1
open OMA.S_oeis_a290506 Filter Finset
open scoped Topology Classical
noncomputable section

/-- Fixed order joint incidence counts over primes. Each summand counts
unordered k-element sets of distinct admissible Bernoulli indices. -/
def H1 : Prop :=
  let B (p : ℕ) := (range p).filter (fun j =>
    Even j ∧ 2 ≤ j ∧ j+3 ≤ p ∧ (p:ℤ) ∣ (bernoulli j).num)
  ∀ k : ℕ, 0 < k → Tendsto (fun x : ℕ =>
    (∑ p ∈ range (x+1) with Nat.Prime p, (((B p).powersetCard k).card:ℝ)) /
      Nat.primeCounting x) atTop (𝓝 ((1/2:ℝ)^k/k.factorial))

/-- A finite pair of bounds for every possible index of irregularity,
including zero. Proved below. -/
def H2 : Prop :=
  ∀ n m : ℕ,
    let S (M : ℕ) := ∑ k ∈ range (M+1), (-1:ℝ)^k * n.choose k
    S (2*m+1) ≤ (if n=0 then (1:ℝ) else 0) ∧
    (if n=0 then (1:ℝ) else 0) ≤ S (2*m)

theorem H2_holds : H2 := by
  intro n m S
  cases n with
  | zero =>
    have e (M : ℕ) : (∑ k ∈ range (M+1), (-1:ℝ)^k * (0:ℕ).choose k) = 1 := by
      rw [sum_eq_single_of_mem 0 (by simp)]
      · simp
      · intro k _ hk
        simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
    simp [S,e]
  | succ n =>
    have e (M : ℕ) : (∑ k ∈ range (M+1), (-1:ℝ)^k * (n+1).choose k)
        = (-1:ℝ)^M*n.choose M := by
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (m:=M) (n:=n))
    dsimp [S]
    rw [e,e,pow_succ,pow_mul]
    norm_num

lemma sandwich (P : ℕ → Finset ℕ) (B : ℕ → ℕ)
    (h : ∀ k : ℕ, Tendsto (fun x : ℕ =>
      (∑ p ∈ P x, ((B p).choose k:ℝ)) / (P x).card) atTop (𝓝 ((1/2:ℝ)^k/k.factorial)))
    (bounds : H2) :
    Tendsto (fun x : ℕ => (∑ p ∈ P x, if B p=0 then (1:ℝ) else 0)/(P x).card)
      atTop (𝓝 (Real.exp (-(1/2)))) := by
  let T (M x : ℕ) := (∑ p ∈ P x, ∑ k ∈ range (M+1),
      (-1:ℝ)^k * (B p).choose k) / (P x).card
  let E (m : ℕ) := ∑ k ∈ range m, (-(1/2):ℝ)^k/k.factorial
  have ez : Tendsto E atTop (𝓝 (Real.exp (-(1/2)))) := by
    simpa only [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (-(1/2):ℝ)).tendsto_sum_nat
  have lim (M : ℕ) : Tendsto (T M) atTop (𝓝 (E (M+1))) := by
    have each (k : ℕ) (_ : k ∈ range (M+1)) : Tendsto (fun x =>
        (-1:ℝ)^k * ((∑ p ∈ P x, ((B p).choose k:ℝ)) / (P x).card))
        atTop (𝓝 ((-(1/2):ℝ)^k / k.factorial)) := by
      have t := (h k).const_mul ((-1:ℝ)^k)
      rw [← mul_div_assoc,← mul_pow,neg_one_mul] at t
      exact t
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

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290506.main := by
  intro joint bound
  let P (x : ℕ) := (range (x+1)).filter Nat.Prime
  let B (p : ℕ) := (range p).filter (fun j =>
    Even j ∧ 2 ≤ j ∧ j+3 ≤ p ∧ (p:ℤ) ∣ (bernoulli j).num)
  have size (x : ℕ) : (P x).card = Nat.primeCounting x :=
    (Nat.count_eq_card_filter_range Nat.Prime (x+1)).symm
  have pos (x : ℕ) (hx : 2 ≤ x) : 0 < ((P x).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (P x).Nonempty from
      ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩⟩)
  have moments (k : ℕ) : Tendsto (fun x : ℕ =>
      (∑ p ∈ P x, ((B p).card.choose k:ℝ)) / (P x).card) atTop (𝓝 ((1/2:ℝ)^k/k.factorial)) := by
    by_cases hk : k=0
    · subst k
      simp only [Nat.choose_zero_right,Nat.cast_one,sum_const,nsmul_eq_mul,mul_one,
        pow_zero,Nat.factorial_zero,div_one]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop 2] with x hx
      exact (div_self (pos x hx).ne').symm
    · simpa only [B,P,card_powersetCard,← size] using joint k (Nat.pos_of_ne_zero hk)
  have lim := sandwich P (fun p => (B p).card) moments bound
  have t := (tendsto_const_nhds (x:=(1:ℝ))).sub lim
  rw [Real.exp_neg,← one_div] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 2] with x hx
  have eq : {p : ℕ | p ≤ x ∧ IsIrregular p} =
      (↑((P x).filter fun p => ¬ (B p).card = 0) : Set ℕ) := by
    ext p
    simp only [Set.mem_ofPred_eq,mem_coe,mem_filter,P,mem_range,Nat.lt_succ_iff,IsIrregular]
    constructor
    · rintro ⟨le,hp,_,j,hj,a,b,d⟩
      exact ⟨⟨le,hp⟩,(card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),hj,a,b,d⟩⟩).ne'⟩
    · rintro ⟨⟨le,hp⟩,ne⟩
      obtain ⟨j,q⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
      obtain ⟨_,hj,a,b,d⟩ := mem_filter.mp q
      exact ⟨le,hp,by omega,j,hj,a,b,d⟩
  rw [eq,Set.ncard_coe_finset,← size]
  have parts : (∑ p ∈ P x, if (B p).card = 0 then (1:ℝ) else 0) +
      (((P x).filter fun p => ¬ (B p).card = 0).card:ℝ) = (P x).card := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← Nat.cast_add,card_filter_add_card_filter_not]
  have nz := (pos x hx).ne'
  field_simp
  linarith

end
end OMA.R_oeis_a290506_R1
