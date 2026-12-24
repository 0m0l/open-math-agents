import OMAStatements.S_oeis_a156874
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A156874. Compare the prime--Mangoldt correlation to the
-- unweighted pair count, removing proper prime powers unconditionally.
namespace OMA.R_oeis_a156874_R1
open OMA.S_oeis_a156874 Filter Finset ArithmeticFunction Asymptotics
open scoped Topology Classical
noncomputable section

/-- A one-sided von Mangoldt correlation. No primality test on 2p+1. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ =>
    (∑ p ∈ Icc 1 n with Nat.Prime p, Real.log p * vonMangoldt (2*p+1)) / n)
    atTop (𝓝 (2*C2))

/-- Nonvanishing of the specific Euler product. Proved below. -/
def H2 : Prop := 0 < C2

theorem H2_holds : H2 := by
  let S := {p : ℕ // p.Prime ∧ 2 < p}
  let u (p : S) : ℝ := 1 / ((p.val:ℝ)-1)^2
  have inj : Function.Injective (fun p : S => p.val-1) := by
    intro p q h
    have := p.property.2
    have := q.property.2
    apply Subtype.ext
    dsimp at h
    omega
  have s : Summable u := by
    refine ((Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).comp_injective inj).congr ?_
    intro p
    have h := p.property.2
    simp [u,Nat.cast_sub (show 1 ≤ p.val by omega)]
  have pos (p : S) : 0 < 1 - u p := by
    have hp : (2:ℝ) < p.val := by exact_mod_cast p.property.2
    have e : (1:ℝ) < (p.val:ℝ)-1 := by linarith
    unfold u
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith))
  have sm : Summable (fun p : S => Real.log (1-u p)) := by
    simpa only [Pi.neg_apply,sub_eq_add_neg] using Real.summable_log_one_add_of_summable s.neg
  unfold H2 C2
  rw [← Real.rexp_tsum_eq_tprod pos sm]
  exact Real.exp_pos _

lemma powers (n : ℕ) (hn : 3 ≤ n) (S : Finset ℕ) (hs : S ⊆ Icc 1 n)
    (hbad : ∀ p ∈ S, ¬ Nat.Prime (2*p+1)) :
    (∑ p ∈ S, Real.log p * vonMangoldt (2*p+1)) ≤
      8 * Real.sqrt n * (Real.log n)^2 := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have a : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  let f (p : ℕ) := 2*p+1
  have sub : S.image f ⊆ (Ioc 0 ⌊(3:ℝ)*n⌋₊).filter (fun m => ¬ Nat.Prime m) := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by unfold f;omega,?_⟩,hbad p hp⟩
    apply Nat.le_floor
    have v := (mem_Icc.mp (hs hp)).2
    exact_mod_cast (show f p ≤ 3*n by unfold f;omega)
  have c : (∑ p ∈ S, vonMangoldt (f p)) ≤ 2*Real.sqrt (3*n)*Real.log (3*n) := by
    apply le_trans _ (Chebyshev.psi_sub_theta_le (show (1:ℝ) ≤ 3*n by linarith))
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
    rw [← sum_image (f:=vonMangoldt) (g:=f) (by
      intro x _ y _ u
      unfold f at u
      omega)]
    exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)
  have s : Real.sqrt (3*n) ≤ 2*Real.sqrt n := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3*n by positivity),Real.sq_sqrt
      (show (0:ℝ) ≤ n by positivity),Real.sqrt_nonneg (n:ℝ)]
  have l : Real.log (3*n) ≤ 2*Real.log n := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_log (by norm_num) h]
  calc
    _ ≤ ∑ p ∈ S, Real.log n * vonMangoldt (f p) := by
      refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ vonMangoldt_nonneg
      obtain ⟨m,M⟩ := mem_Icc.mp (hs hp)
      exact Real.log_le_log (by positivity) (by exact_mod_cast M)
    _ = Real.log n * ∑ p ∈ S, vonMangoldt (f p) := (mul_sum _ _ _).symm
    _ ≤ Real.log n * (2*Real.sqrt (3*n)*Real.log (3*n)) :=
      mul_le_mul_of_nonneg_left c a
    _ ≤ Real.log n * (2*(2*Real.sqrt n)*(2*Real.log n)) := by
      have : 0 ≤ Real.log (3*n) := Real.log_nonneg (by linarith)
      gcongr
    _ = _ := by ring

set_option maxHeartbeats 500000 in
lemma compare (n : ℕ) (hn : 3 ≤ n) (δ : ℝ) (hd : 0 < δ) (hd1 : δ < 1) :
    let W := ∑ p ∈ Icc 1 n with Nat.Prime p, Real.log p * vonMangoldt (2*p+1)
    let L := Real.log n
    W ≤ a n * (L * (L + Real.log 3)) + 8*Real.sqrt n*L^2 ∧
    a n * L^2 ≤ W / (1-δ)^2 + (n:ℝ)/((n:ℝ)^δ) * L^2 := by
  intro W L
  let P := (Icc 1 n).filter Nat.Prime
  let Q (p : ℕ) := Nat.Prime (2*p+1)
  let S := P.filter Q
  let T := P.filter (fun p => ¬ Q p)
  let w (p : ℕ) := Real.log p * vonMangoldt (2*p+1)
  have car : a n = S.card := by simp [a,S,P,Q,filter_filter]
  have sp : (∑ p ∈ S, w p) + ∑ p ∈ T, w p = W :=
    sum_filter_add_sum_filter_not P Q w
  have nl : 0 < (n:ℝ) := by positivity
  have ll : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have aux {p : ℕ} (hp : p ∈ P) : 0 < (p:ℝ) ∧ (p:ℝ) ≤ n ∧ 0 ≤ Real.log p := by
    obtain ⟨m,M⟩ := mem_Icc.mp (mem_filter.mp hp).1
    exact ⟨by positivity,by exact_mod_cast M,Real.log_nonneg (by exact_mod_cast m)⟩
  rw [car]
  constructor
  · rw [← sp]
    refine add_le_add ?_ (powers n hn T
      (fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1) (fun _ hp => (mem_filter.mp hp).2))
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨m,M,l⟩ := aux (mem_filter.mp hp).1
    unfold w
    rw [vonMangoldt_apply_prime (mem_filter.mp hp).2]
    refine mul_le_mul (Real.log_le_log m M) ?_
      (Real.log_nonneg (by push_cast;linarith)) ll
    unfold L
    rw [← Real.log_mul nl.ne' (by norm_num : (3:ℝ) ≠ 0)]
    have t : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact Real.log_le_log (by positivity) (by push_cast;linarith)
  · let B := (n:ℝ)/((n:ℝ)^δ)
    let U := S.filter (fun p : ℕ => (p:ℝ)<B)
    let V := S.filter (fun p : ℕ => ¬ (p:ℝ)<B)
    have size : (U.card:ℝ) ≤ B := by
      have sub : U ⊆ Icc 1 ⌊B⌋₊ := by
        intro p hp
        obtain ⟨s,t⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp s).1).1).1,
          Nat.le_floor (le_of_lt t)⟩
      have q : U.card ≤ ⌊B⌋₊ := by simpa [Nat.card_Icc] using card_le_card sub
      exact (Nat.cast_le.mpr q).trans (Nat.floor_le (by unfold B;positivity))
    have lower : (V.card:ℝ) * (((1-δ)*L)^2) ≤ W := by
      rw [← nsmul_eq_mul,← sum_const]
      apply le_trans (b:=∑ p ∈ V, w p)
      · apply sum_le_sum
        intro p hp
        obtain ⟨s,t⟩ := mem_filter.mp hp
        obtain ⟨m,M,l⟩ := aux (mem_filter.mp s).1
        unfold w
        rw [vonMangoldt_apply_prime (mem_filter.mp s).2,sq]
        have lp : (1-δ)*L ≤ Real.log p := by
          have v := Real.log_le_log (by unfold B;positivity : 0<B) (not_lt.mp t)
          unfold B at v
          rw [Real.log_div nl.ne' (by positivity),Real.log_rpow nl] at v
          unfold L
          linarith
        exact mul_le_mul lp (lp.trans (Real.log_le_log m (by push_cast;linarith)))
          (mul_nonneg (by linarith) ll) l
      · exact sum_le_sum_of_subset_of_nonneg
          (show V ⊆ P from fun _ h => (mem_filter.mp (mem_filter.mp h).1).1)
          (fun p hp _ => mul_nonneg (aux hp).2.2 vonMangoldt_nonneg)
    have v : (V.card:ℝ)*L^2 ≤ W/(1-δ)^2 := by
      rw [le_div_iff₀ (by have : 0 < 1-δ := by linarith
                          positivity)]
      exact le_trans (le_of_eq (by ring : (V.card:ℝ)*L^2*(1-δ)^2 = (V.card:ℝ)*((1-δ)*L)^2)) lower
    have parts : (U.card:ℝ)+V.card = S.card := by
      exact_mod_cast (show U.card + V.card = S.card from card_filter_add_card_filter_not _)
    rw [← parts,add_mul,add_comm]
    exact add_le_add v (mul_le_mul_of_nonneg_right size (sq_nonneg _))

lemma decay {δ : ℝ} (h : 0 < δ) :
    Tendsto (fun n : ℕ => (Real.log n)^2 / (n:ℝ)^δ) atTop (𝓝 0) := by
  have v : Tendsto (fun x : ℝ => (Real.log x)^2 / x^δ) atTop (𝓝 0) := by
    simpa only [Pi.div_apply,Real.rpow_two] using
      (isLittleO_log_rpow_rpow_atTop 2 h).tendsto_div_nhds_zero
  exact v.comp tendsto_natCast_atTop_atTop

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a156874.main := by
  intro h c
  unfold H2 at c
  let W (n : ℕ) := ∑ p ∈ Icc 1 n with Nat.Prime p, Real.log p * vonMangoldt (2*p+1)
  change Tendsto (fun n : ℕ => W n / n) atTop (𝓝 (2*C2)) at h
  have limit : Tendsto (fun n : ℕ => (a n:ℝ)*(Real.log n)^2 / n) atTop (𝓝 (2*C2)) := by
    apply tendsto_order.2
    constructor
    · intro b hb
      have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
      have e : Tendsto (fun n : ℕ => 8*((Real.log n)^2 / Real.sqrt n)) atTop (𝓝 0) := by
        simpa only [Real.sqrt_eq_rpow,mul_zero] using
          (decay (show (0:ℝ)<1/2 by norm_num)).const_mul 8
      have d : Tendsto (fun n : ℕ => 1+Real.log 3/Real.log n) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x:=Real.log 3)).div_atTop l).const_add 1
      have t := (h.sub e).div d one_ne_zero
      rw [sub_zero,div_one] at t
      filter_upwards [t.eventually_const_lt hb,eventually_ge_atTop 3] with n ht hn
      apply lt_of_lt_of_le ht
      have lp : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
      have lg : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have sn : 0 < Real.sqrt n := by positivity
      have np : 0 < (n:ℝ) := by positivity
      have up := (compare n hn (1/2) (by norm_num) (by norm_num)).1
      change W n ≤ _ at up
      have eq : 8*((Real.log n)^2 / Real.sqrt n) = 8*Real.sqrt n*(Real.log n)^2/n := by
        field_simp
        rw [Real.sq_sqrt np.le]
      dsimp
      rw [eq,← sub_div,div_le_iff₀ (by positivity),div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ np.le
      rw [show (a n:ℝ)*Real.log n^2*(1+Real.log 3/Real.log n) =
        a n*(Real.log n*(Real.log n+Real.log 3)) by field_simp]
      exact sub_le_iff_le_add.mpr up
    · intro b hb
      have t : Tendsto (fun r : ℝ => 2*C2/(1-r)^2) (𝓝[>] 0) (𝓝 (2*C2)) := by
        have q : ContinuousAt (fun r : ℝ => 2*C2/(1-r)^2) 0 := by fun_prop (disch:=norm_num)
        simpa using q.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
      obtain ⟨δ,v,d,u⟩ := ((t.eventually_lt_const hb).and
        (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
          (gt_mem_nhds (show (0:ℝ)<1 by norm_num))))).exists
      change 0 < δ at d
      change δ < 1 at u
      have j := (h.div_const ((1-δ)^2)).add (decay d)
      rw [add_zero] at j
      filter_upwards [j.eventually_lt_const v,eventually_ge_atTop 3] with n ht hn
      apply lt_of_le_of_lt _ ht
      have up := (compare n hn δ d u).2
      change _ ≤ W n / _ + _ at up
      refine (div_le_div_of_nonneg_right up (show (0:ℝ) ≤ n by positivity)).trans_eq ?_
      have : 0 < 1-δ := by linarith
      field_simp
  have t := limit.div_const (2*C2)
  rw [div_self (by positivity : 2*C2 ≠ 0)] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have lp : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  field_simp

end
end OMA.R_oeis_a156874_R1
