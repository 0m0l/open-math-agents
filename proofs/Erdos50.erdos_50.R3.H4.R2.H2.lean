import OMAReductions.R_Erdos50_erdos_50_R3_H4_R2
import Mathlib

-- Step Erdos50.erdos_50.R3.H4.R2.H2: hypothesis H2 of reduction Erdos50.erdos_50.R3.H4.R2 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Filter Set Topology
open scoped BigOperators
open Real Set Filter
open scoped Classical
open Finset Set Real
open scoped BigOperators Classical


-- Adapted from @granaria, https://github.com/lefttosolve2/open-math-agents/pull/316795
/- Transfer from the totient distribution to finite logarithmic cuts. -/
-- Step Erdos50.erdos_50.R3.H4.R2.H2
-- Credit: @granaria
-- Source: proofs/Erdos50.erdos_50_schoenberg.lean by @Genbox (phi_eq and density counting)
-- Source: reductions/Erdos50.erdos_50.R3.H4.R2.lean (log_derivative and finite averages)

namespace OMA.AuxStep
open Finset Real Filter Topology OMA.R_Erdos50_erdos_50_R3_H4_R2
open scoped Classical
noncomputable section

def Pr (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p
def l (p : ℕ) := -log (1-1/(p:ℝ))
def A (P : Finset ℕ) (n : ℕ) := ∑ p ∈ P, if p ∣ n then l p else 0
def I (u x : ℝ) : ℝ := if x ≤ u then 1 else 0
def E (P : Finset ℕ) (f : ℝ → ℝ) :=
  ∑ D ∈ P.powerset, ((∏ p ∈ P, (1-1/(p:ℝ)))/(∏ p ∈ D, ((p:ℝ)-1))) *
    f (∑ p ∈ D, l p)
def M (P : Finset ℕ) (u : ℝ) := E P (I u)

lemma step (P : Finset ℕ) (p : ℕ) (h : p ∉ P) (hp : p.Prime) (u : ℝ) :
    M (insert p P) u = (1-1/(p:ℝ))*M P u + (1/(p:ℝ))*M P (u-l p) := by
  have e := insert_prime P p h hp (I u)
  have he : (fun x => I u (x+l p)) = I (u-l p) := by
    ext x
    simp [I, le_sub_iff_add_le]
  exact e.trans (congrArg (fun f => (1-1/(p:ℝ))*M P u + (1/(p:ℝ))*E P f) he)

lemma multiples (N p : ℕ) (hp : 0 < p) (g : ℕ → ℝ) :
    (∑ n ∈ Finset.Ioc 0 N, if p ∣ n then g n else 0) =
      ∑ n ∈ Finset.Ioc 0 (N/p), g (p*n) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun n _ => p*n)
  · intro n hn
    obtain ⟨a,b⟩ := Finset.mem_Ioc.mp hn
    exact mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hp a, by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp b⟩, dvd_mul_right _ _⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hp hab
  · intro n hn
    obtain ⟨hn,k,rfl⟩ := mem_filter.mp hn
    obtain ⟨a,b⟩ := Finset.mem_Ioc.mp hn
    exact ⟨k,Finset.mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left a,
      (Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm])⟩,rfl⟩
  · intros; rfl

lemma count (P : Finset ℕ) (h : Pr P) (N : ℕ) (hd : (∏ p ∈ P, p) ∣ N) (u : ℝ) :
    (∑ n ∈ Finset.Ioc 0 N, I u (A P n)) = N * M P u := by
  induction P using Finset.induction_on generalizing N u with
  | empty => simp [M,E,A]
  | @insert p P fresh ih =>
    have hp := h p (mem_insert_self _ _)
    have hP : Pr P := fun q hq => h q (mem_insert_of_mem hq)
    rw [prod_insert fresh] at hd
    have d := dvd_of_mul_right_dvd hd
    have d' := (Nat.dvd_div_iff_mul_dvd d).mpr hd
    have eq (n : ℕ) : A P (p*n) = A P n := by
      apply sum_congr rfl
      intro q hq
      have ne : ¬ q ∣ p := fun e => fresh ((Nat.prime_dvd_prime_iff_eq (hP q hq) hp).mp e ▸ hq)
      simp [(hP q hq).dvd_mul,ne]
    let g (n : ℕ) := I (u-l p) (A P n) - I u (A P n)
    have dec (n : ℕ) : I u (A (insert p P) n) =
        I u (A P n) + (if p ∣ n then g n else 0) := by
      unfold g A
      rw [sum_insert fresh]
      by_cases a : p ∣ n
      · rw [if_pos a,if_pos a,add_sub_cancel,add_comm]
        simp [I,le_sub_iff_add_le]
      · simp [a]
    have div : ((N/p:ℕ):ℝ) = N/(p:ℝ) := by
      rw [eq_div_iff (by exact_mod_cast hp.ne_zero : (p:ℝ) ≠ 0)]
      exact_mod_cast Nat.div_mul_cancel d
    rw [sum_congr rfl (fun n _ => dec n),sum_add_distrib,multiples _ _ hp.pos,
      ih hP N (dvd_of_mul_left_dvd hd),step _ _ fresh hp]
    simp only [g,eq,sum_sub_distrib,ih hP _ d',div]
    ring

lemma lp {p : ℕ} (hp : p.Prime) : 0 < 1-1/(p:ℝ) := by
  have a : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < p)).mpr a)

lemma ln {p : ℕ} (hp : p.Prime) : 0 ≤ l p :=
  neg_nonneg.mpr (log_nonpos (lp hp).le (sub_le_self _ (by positivity)))

lemma tail (P : Finset ℕ) (h : Pr P) (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, A P n) ≤ N * ∑ p ∈ P, l p / (p:ℝ) := by
  unfold A
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro p hp
  rw [multiples N p (h p hp).pos (fun _ => l p),sum_const,nsmul_eq_mul,Nat.card_Ioc,
    Nat.sub_zero]
  exact (mul_le_mul_of_nonneg_right Nat.cast_div_le (ln (h p hp))).trans_eq (by ring)

def X (n : ℕ) := ∑ p ∈ n.primeFactors, l p

lemma full {n N : ℕ} (hn : n ∈ Finset.Ioc 0 N) : X n = A N.primesLE n := by
  unfold X A
  rw [← sum_filter]
  congr 1
  obtain ⟨a,b⟩ := Finset.mem_Ioc.mp hn
  ext p
  simp only [Nat.mem_primeFactors,mem_filter,Nat.mem_primesLE]
  exact ⟨fun h => ⟨⟨(Nat.le_of_dvd a h.2.1).trans b,h.1⟩,h.2.1⟩,
    fun h => ⟨h.1.2,h.2,a.ne'⟩⟩

lemma phi (n : ℕ) : (n.totient : ℝ) = n * exp (-X n) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  unfold X
  rw [h,← sum_neg_distrib,exp_sum]
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [l,neg_neg,exp_log (lp (Nat.mem_primeFactors.mp hp).1),one_div]

def F (f : ℝ → ℝ) (s : ℝ) := 1 - f (exp (-s))

lemma densityLimit {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Ioc 0 N, I u (X n))/(N:ℝ)) atTop (𝓝 (F f u)) := by
  let c := exp (-u)
  let S := {n : ℕ | (n.totient : ℝ) < c*n}
  have hd : S.HasDensity (f c) := hf c ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith)⟩
  have eq (N : ℕ) : S.partialDensity Set.univ (N+1) =
      (∑ n ∈ Finset.Ioc 0 N, (1-I u (X n)))/((N:ℝ)+1) := by
    have e : S ∩ Set.Iio (N+1) = ↑((Finset.Ioc 0 N).filter (· ∈ S)) := by
      ext n
      simp only [Set.mem_inter_iff,Set.mem_Iio,mem_coe,mem_filter,Finset.mem_Ioc]
      have h : n ∈ S → 0 < n := by
        contrapose!
        intro hn
        simp [S,show n = 0 by omega]
      constructor
      · exact fun g => ⟨⟨h g.1,by omega⟩,g.1⟩
      · exact fun g => ⟨g.2,by omega⟩
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter,e,Set.ncard_coe_finset,
      Nat.ncard_Iio,Nat.cast_add,Nat.cast_one]
    congr 1
    rw [← sum_boole]
    apply sum_congr rfl
    intro n hn
    have a : (0:ℝ) < n := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
    have b : n ∈ S ↔ u < X n := by
      simp only [S,c,Set.mem_ofPred_eq,phi,mul_comm (n:ℝ),mul_lt_mul_iff_left₀ a,exp_lt_exp,neg_lt_neg_iff]
    by_cases h : X n ≤ u <;> simp [I,b,h,show u < X n ↔ ¬ X n ≤ u from not_le.symm]
  unfold Set.HasDensity at hd
  have t := (hd.comp (tendsto_add_atTop_nat 1)).div
    (tendsto_natCast_div_add_atTop (1:ℝ)) one_ne_zero
  rw [div_one] at t
  refine (t.const_sub 1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  change 1-S.partialDensity Set.univ (N+1)/((N:ℝ)/(N+1)) = _
  simp only [eq,sum_sub_distrib,sum_const,Nat.card_Ioc,
    Nat.sub_zero,nsmul_eq_mul]
  have a : (0:ℝ) < N := by exact_mod_cast hN
  field_simp
  ring

lemma ps (K : ℕ) : Pr K.primesLE := fun _ h => Nat.prime_of_mem_primesLE h

lemma compare {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f) {u : ℝ} (hu : 0 ≤ u)
    (K : ℕ) (hk : 0 < K) {r : ℝ} (hr : 0 < r) :
    F f u ≤ M K.primesLE u ∧ r * (M K.primesLE (u-r) - F f u) ≤ 1/(K:ℝ) := by
  let P := K.primesLE
  let Q := ∏ p ∈ P, p
  have hQ : 0 < Q := prod_pos fun p hp => (ps K p hp).pos
  let B (N : ℕ) := (∑ n ∈ Finset.Ioc 0 N, I u (X n))/(N:ℝ)
  have lim : Tendsto (fun j => B (Q*j)) atTop (𝓝 (F f u)) :=
    (densityLimit hf hu).comp (tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left j hQ) tendsto_id)
  have aux : ∀ᶠ j : ℕ in atTop, B (Q*j) ≤ M P u ∧
      r * (M P (u-r) - B (Q*j)) ≤ 1/(K:ℝ) := by
    filter_upwards [eventually_ge_atTop K] with j hj
    let N := Q*j
    have kn : K ≤ N := hj.trans (Nat.le_mul_of_pos_left j hQ)
    have np : (0:ℝ) < N := by exact_mod_cast hk.trans_le kn
    let T := N.primesLE \ P
    have pt : Pr T := fun p hp => ps N _ (mem_sdiff.mp hp).1
    have d : (∏ p ∈ P,p) ∣ N := dvd_mul_right Q j
    have e (n : ℕ) (hn : n ∈ Finset.Ioc 0 N) : X n = A T n + A P n := by
      rw [full hn]
      exact (sum_sdiff (f:=fun p => if p ∣ n then l p else 0) (Nat.primesLE_mono kn)).symm
    have nn (n : ℕ) : 0 ≤ A T n := sum_nonneg fun p hp => by
      split
      · exact ln (pt p hp)
      · exact le_rfl
    change B N ≤ _ ∧ r * (_ - B N) ≤ _
    unfold B
    constructor
    · rw [div_le_iff₀ np,mul_comm,← count P (ps K) N d]
      apply sum_le_sum
      intro n hn
      rw [e n hn]
      unfold I
      split_ifs <;> linarith [nn n]
    · rw [← mul_le_mul_iff_right₀ np,← mul_assoc, mul_right_comm, mul_sub,
        mul_div_cancel₀ _ np.ne',← count P (ps K) N d,← sum_sub_distrib,
        Finset.sum_mul]
      have ht : (∑ p ∈ T,l p / (p:ℝ)) ≤ 1/(K:ℝ) :=
        tail_cutoff K hk T pt (fun p hp => lt_of_not_ge fun a =>
          (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨a,pt p hp⟩))
      refine le_trans ?_ ((tail T pt N).trans (mul_le_mul_of_nonneg_left ht np.le))
      apply sum_le_sum
      intro n hn
      rw [e n hn]
      unfold I
      split_ifs <;> linarith [nn n]
  exact ⟨le_of_tendsto lim (aux.mono fun _ h => h.1),
    le_of_tendsto ((lim.const_sub _).const_mul _) (aux.mono fun _ h => h.2)⟩

lemma inc {p : ℕ} (hp : p.Prime) {z : ℝ} (hz : 2 ≤ z) (h : z < p) :
    l p / (p:ℝ) ≤ 2/z^2 := by
  have a : (0:ℝ) < p := by linarith
  have b : 0 < (p:ℝ)-1 := by linarith
  have d := Real.one_sub_inv_le_log_of_pos (lp hp)
  have e : (1-1/(p:ℝ))⁻¹-1 = 1/((p:ℝ)-1) := by
    field_simp
    ring
  have i : l p ≤ 1/((p:ℝ)-1) := by unfold l; linarith
  refine (div_le_div_of_nonneg_right i a.le).trans ?_
  have zp : 0 < z := by linarith
  field_simp
  nlinarith [sq_nonneg ((p:ℝ)-z), mul_pos zp (sub_pos.mpr h)]

lemma saving {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ T : Finset ℕ, Pr T → (∀ p ∈ T, z < (p:ℝ)) →
      (∑ p ∈ T, l p / (p:ℝ)) ≤ ε / z := by
  let a := 4/ε
  have ha : 0 < a := by unfold a; positivity
  have lim : Tendsto (fun z : ℝ => a*z) atTop atTop := tendsto_id.const_mul_atTop ha
  have c := Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℝ),lim.eventually c,
    lim.eventually (eventually_ge_atTop 2),
    (tendsto_log_atTop.comp lim).eventually (eventually_ge_atTop (4*(log 4+1)*a/ε))]
    with z hz hc hz' hl
  change 4*(log 4+1)*a/ε ≤ log (a*z) at hl
  have zp : 0 < z := by linarith
  have lpos : 0 < log (a*z) := log_pos (by linarith)
  let K := ⌊a*z⌋₊
  have kl : a*z < (K:ℝ)+1 := Nat.lt_floor_add_one _
  have kp : 0 < (K:ℝ) := by linarith
  intro T ht high
  rw [← sum_filter_add_sum_filter_not T (fun p => p ≤ K)]
  have sub : T.filter (fun p => p ≤ K) ⊆ K.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2,ht _ (mem_filter.mp hp).1⟩
  have first : (∑ p ∈ T.filter (fun p => p ≤ K), l p / (p:ℝ)) ≤ ε/z/2 := by
    calc
      _ ≤ ∑ _p ∈ T.filter (fun p => p ≤ K), 2/z^2 :=
        sum_le_sum fun p hp => inc (ht _ (mem_filter.mp hp).1) hz (high _ (mem_filter.mp hp).1)
      _ ≤ (K.primeCounting:ℝ)*(2/z^2) := by
        rw [sum_const,nsmul_eq_mul,← Nat.primesLE_card_eq_primeCounting]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card sub) (by positivity)
      _ ≤ ((log 4+1)*(a*z)/log (a*z))*(2/z^2) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ _ := by
        rw [div_le_iff₀ he] at hl
        field_simp
        linarith
  have last : (∑ p ∈ T.filter (fun p => ¬ p ≤ K), l p / (p:ℝ)) ≤ 1/(K:ℝ) :=
    tail_cutoff K (by exact_mod_cast kp) _ (fun p h => ht _ (mem_filter.mp h).1)
      (fun p h => lt_of_not_ge (mem_filter.mp h).2)
  have b : 1/(K:ℝ) ≤ ε/z/2 := by
    have d : 4*z = ε*(a*z) := by unfold a; field_simp
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (show a*z ≤ 2*(K:ℝ) by linarith) he.le]
  linarith

-- A linear lower bound survives every new prime, with exactly the mean cost.
lemma propagate (P T : Finset ℕ) (ht : Pr T) (sep : Disjoint P T) (w B C : ℝ)
    (base : ∀ t : ℝ, 0 ≤ t → B-C*t ≤ M P (w-t)) :
    ∀ t : ℝ, 0 ≤ t → B-C*(t+∑ p ∈ T, l p/(p:ℝ)) ≤ M (P ∪ T) (w-t) := by
  induction T using Finset.induction_on with
  | empty => simpa using base
  | @insert p T fresh ih =>
    have hp := ht p (mem_insert_self _ _)
    have h : p ∉ P ∪ T := fun a => (mem_union.mp a).elim
      (fun b => disjoint_left.mp sep b (mem_insert_self _ _)) fresh
    have old := ih (fun q hq => ht q (mem_insert_of_mem hq))
      (disjoint_left.mpr fun _ a b => disjoint_left.mp sep a (mem_insert_of_mem b))
    intro t ht0
    rw [show P ∪ insert p T = insert p (P ∪ T) by ext; simp,step _ _ h hp,
      sub_sub, sum_insert fresh]
    refine le_trans (le_of_eq ?_) (add_le_add
      (mul_le_mul_of_nonneg_left (old t ht0) (lp hp).le)
      (mul_le_mul_of_nonneg_left (old (t+l p) (add_nonneg ht0 (ln hp))) (by positivity)))
    ring

lemma barrier {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f)
    {w r B C e z : ℝ} (hw : 0 ≤ w+r) (hr : 0 < r) (hc : 0 < C) (he : 0 < e)
    (hz : 1 ≤ z) (cost : ∀ T : Finset ℕ, Pr T → (∀ p ∈ T, z < (p:ℝ)) →
      (∑ p ∈ T, l p/(p:ℝ)) ≤ e/C)
    (base : ∀ t : ℝ, 0 ≤ t → B-C*t ≤ M (Nat.primesLE ⌊z⌋₊) (w-t)) :
    B ≤ F f (w+r) + 2*e := by
  obtain ⟨j,hj⟩ := exists_nat_gt (1/(r*e))
  let K := max j ⌊z⌋₊
  have kj : 1/(r*e) < (K:ℝ) := hj.trans_le (by exact_mod_cast le_max_left j ⌊z⌋₊)
  have kp : (0:ℝ) < K := lt_trans (by positivity) kj
  have small : 1/(K:ℝ) ≤ r*e := by
    rw [div_le_iff₀ kp]
    rw [div_lt_iff₀ (by positivity)] at kj
    linarith
  let P := Nat.primesLE ⌊z⌋₊
  let T := K.primesLE \ P
  have pt : Pr T := fun p hp => ps K _ (mem_sdiff.mp hp).1
  have sub : P ⊆ K.primesLE := Nat.primesLE_mono (le_max_right _ _)
  have h := propagate P T pt (disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a) w B C base 0 le_rfl
  rw [zero_add,sub_zero,show P ∪ T = K.primesLE from union_sdiff_of_subset sub] at h
  have c := cost T pt fun p hp => (Nat.floor_lt (by linarith : 0 ≤ z)).mp
    (lt_of_not_ge fun a => (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨a,pt p hp⟩))
  rw [le_div_iff₀ hc] at c
  have d := (compare hf hw K (by exact_mod_cast kp) hr).2.trans small
  rw [add_sub_cancel_right] at d
  linarith [(mul_le_mul_iff_right₀ hr).mp d]

lemma bounds (K : ℕ) {s t : ℝ} (st : s ≤ t) :
    0 ≤ M K.primesLE s ∧ M K.primesLE s ≤ M K.primesLE t ∧ M K.primesLE t ≤ 1 := by
  let P := K.primesLE
  let Q := ∏ p ∈ P, p
  have h : 0 < Q := prod_pos fun p hp => (ps K p hp).pos
  have q : (0:ℝ) < Q := by exact_mod_cast h
  have eq (w : ℝ) := count P (ps K) Q (dvd_refl Q) w
  change 0 ≤ M P s ∧ M P s ≤ M P t ∧ M P t ≤ 1
  constructor
  · rw [← mul_le_mul_iff_right₀ q,mul_zero,← eq]
    exact sum_nonneg fun n _ => by unfold I; split <;> norm_num
  constructor
  · rw [← mul_le_mul_iff_right₀ q,← eq,← eq]
    apply sum_le_sum
    intro n _
    unfold I
    split_ifs <;> linarith
  · rw [← mul_le_mul_iff_right₀ q,← eq,mul_one]
    calc
      _ ≤ ∑ _n ∈ Finset.Ioc 0 Q, (1:ℝ) := sum_le_sum fun n _ => by unfold I; split <;> norm_num
      _ = _ := by simp

-- The two displaced cuts bracket both conventions, including any atom at u.
lemma localBound {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f)
    {y L a δ C v u : ℝ} (lp' : 0 < L) (ap : 0 < a) (a1 : a ≤ 1)
    (dy : δ ≤ y) (cl : 4*L+120 ≤ C) (cd : 2 ≤ C*δ)
    (lin : ∀ s : ℝ, |s-y| < δ → |F f s-F f y-L*(s-y)| ≤ a*|s-y|)
    (vp : 0 < v) (vs : 60*v < δ) (near : |u-y| ≤ 24*v)
    (hz : 1 ≤ v⁻¹)
    (cost : ∀ T : Finset ℕ, Pr T → (∀ p ∈ T, v⁻¹ < (p:ℝ)) →
      (∑ p ∈ T, l p/(p:ℝ)) ≤ a*v/C) :
    let P := Nat.primesLE ⌊v⁻¹⌋₊
    F f u - (2*L+60)*(a*v) ≤ M P (u-a*v) ∧ M P u ≤ F f u + (2*L+60)*(a*v) := by
  let P := Nat.primesLE ⌊v⁻¹⌋₊
  let r := a*v
  have rp : 0 < r := mul_pos ap vp
  have rv : r ≤ v := mul_le_of_le_one_left vp.le a1
  have cp : 0 < C := by linarith
  have kn : 0 < ⌊v⁻¹⌋₊ := (Nat.one_le_floor_iff _).mpr hz
  obtain ⟨lo,hi⟩ := abs_le.mp near
  have approx (s d : ℝ) (sd : |s-y| ≤ d) (ds : d < δ) :
      |F f s-F f y-L*(s-y)| ≤ a*d :=
    (lin s (sd.trans_lt ds)).trans (mul_le_mul_of_nonneg_left sd ap.le)
  have eu := abs_le.mp (approx u _ near (by linarith))
  change F f u - (2*L+60)*r ≤ M P (u-r) ∧ M P u ≤ F f u + (2*L+60)*r
  constructor
  · refine le_trans ?_ (compare hf (show 0 ≤ u-r by linarith) _ kn rp).1
    have ed := abs_le.mp (approx (u-r) (25*v) (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith))
    linarith only [eu.2,ed.1,mul_pos lp' rp,rp,show r = a*v from rfl]
  by_contra! h
  let B := F f u + (2*L+60)*r
  have b : B ≤ M P u := h.le
  have base : ∀ t : ℝ, 0 ≤ t → B-C*t ≤ M P (u+r-t) := by
    intro t ht
    rcases le_total t r with small | big
    · exact (sub_le_self B (mul_nonneg cp.le ht)).trans
        (b.trans (bounds _ (show u ≤ u+r-t by linarith)).2.1)
    rcases le_total (δ/2) t with far | close
    · have b1 := b.trans (bounds _ (le_refl u)).2.2
      refine le_trans ?_ (bounds _ (le_refl (u+r-t))).1
      linarith [mul_le_mul_of_nonneg_left far cp.le]
    have et := abs_le.mp (approx (u+r-t) (25*v+t)
      (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith))
    refine le_trans ?_ (compare hf (show 0 ≤ u+r-t by linarith) _ kn rp).1
    unfold B
    linarith only [et.1,eu.2,mul_le_mul_of_nonneg_right cl ht,
      mul_le_mul_of_nonneg_left big lp'.le,mul_le_of_le_one_left ht a1,
      big,ht,mul_nonneg lp'.le ht,show r = a*v from rfl]
  have out := barrier hf (show 0 ≤ u+r+r by linarith) rp cp rp hz cost base
  have e2 := abs_le.mp (approx (u+r+r) (26*v)
    (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith))
  unfold B at out
  linarith only [out,e2.2,eu.1,rp,show r = a*v from rfl]

def H (b : Bool) (u : ℝ) (z : ℝ) :=
  E (Nat.primesLE ⌊z⌋₊) (fun x => if x ∈ (if b then Set.Iic u else Set.Iio u) then 1 else 0)

lemma mono (K : ℕ) {g h : ℝ → ℝ} (le : ∀ x, g x ≤ h x) :
    E K.primesLE g ≤ E K.primesLE h := by
  apply sum_le_sum
  intro D hd
  refine mul_le_mul_of_nonneg_left (le _) (div_nonneg
    (prod_nonneg fun p hp => (lp (ps K _ hp)).le) (prod_nonneg ?_))
  intro p hp
  exact sub_nonneg.mpr (by exact_mod_cast (ps K _ (mem_powerset.mp hd hp)).one_lt.le)

lemma transfer {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f)
    {y L : ℝ} (yp : 0 < y) (lp' : 0 < L) (der : HasDerivAt (F f) L y)
    (k : ℝ) (kp : 0 < k) :
    ∃ v₀ > 0, ∀ v : ℝ, 0 < v → v < v₀ → ∀ u : ℝ, |u-y| ≤ 24*v → ∀ b,
      |H b u v⁻¹ - F f u| ≤ k*v := by
  let a := min 1 (k/(2*L+60))
  have ap : 0 < a := by unfold a; positivity
  have a1 : a ≤ 1 := min_le_left _ _
  have ak : a*(2*L+60) ≤ k := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff.mp (der.isLittleO.bound ap)
  let δ := min d y
  have dp : 0 < δ := lt_min hd yp
  have lin (s : ℝ) (hs : |s-y| < δ) : |F f s-F f y-L*(s-y)| ≤ a*|s-y| := by
    have e := h (show dist s y < d by rw [Real.dist_eq]; exact hs.trans_le (min_le_left _ _))
    simpa only [Real.norm_eq_abs,smul_eq_mul,mul_comm L] using e
  let C := max (4*L+120) (2/δ)
  have cp : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have cd : 2 ≤ C*δ := (div_le_iff₀ dp).mp (le_max_right _ _)
  have ev := tendsto_inv_nhdsGT_zero.eventually
    ((eventually_ge_atTop (1:ℝ)).and (saving (show 0 < a/C by positivity)))
  obtain ⟨v₀,hv₀,hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ev
  refine ⟨min v₀ (δ/60),lt_min hv₀ (by positivity),?_⟩
  intro v vp vs u near b
  obtain ⟨v1,v2⟩ := lt_min_iff.mp vs
  obtain ⟨hz,cost⟩ := hv (show v ∈ Set.Ioo 0 v₀ from ⟨vp,v1⟩)
  have bd := localBound hf lp' ap a1 (min_le_right _ _) (le_max_left _ _) cd lin vp
    (by linarith) near hz (by
      intro T pt ht
      exact (cost T pt ht).trans_eq (by rw [div_inv_eq_mul]; unfold C; ring))
  have lo : M (Nat.primesLE ⌊v⁻¹⌋₊) (u-a*v) ≤ H b u v⁻¹ := by
    apply mono
    intro x
    have r := mul_pos ap vp
    cases b <;> simp only [I,Bool.false_eq_true,if_false,if_true,Set.mem_Iic,Set.mem_Iio] <;>
      split_ifs <;> linarith
  have hi : H b u v⁻¹ ≤ M (Nat.primesLE ⌊v⁻¹⌋₊) u := by
    apply mono
    intro x
    cases b <;> simp only [I,Bool.false_eq_true,if_false,if_true,Set.mem_Iic,Set.mem_Iio] <;>
      split_ifs <;> linarith
  apply abs_le.mpr
  constructor <;> linarith only [bd.1.trans lo,hi.trans bd.2,mul_le_mul_of_nonneg_right ak vp.le]

open Set

private theorem log_derivative_phi {f : ℝ → ℝ} {x D : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (h : HasDerivWithinAt f D (Icc (0:ℝ) 1) x) :
    HasDerivAt (fun s : ℝ => -f (Real.exp (-s))) (x*D) (-Real.log x) := by
  let y := -Real.log x
  have e : Real.exp (-y)=x := by dsimp [y]; rw [neg_neg,Real.exp_log hx.1]
  have linear : HasDerivAt (fun s : ℝ => -s) (-1) y := (hasDerivAt_id y).neg
  have slope := (Real.hasDerivAt_exp (-y)).comp y linear
  have deriv : HasDerivAt f D (Real.exp (-y)) := by rw [e]; exact h.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have eqSlope : -(D*(Real.exp (-y)*(-1)))=x*D := by rw [e]; ring
  rw [←eqSlope]
  exact (deriv.comp y slope).neg


end
end OMA.AuxStep

open OMA.AuxStep Real OMA.R_Erdos50_erdos_50_R3_H4_R2 in
theorem OMA.solution : OMA.R_Erdos50_erdos_50_R3_H4_R2.H2 := by
  intro f hf x D hx dp fd k kp
  let y := -log x
  have yp : 0 < y := neg_pos.mpr (log_neg hx.1 hx.2)
  have der : HasDerivAt (F f) (x*D) y := by
    change HasDerivAt (fun s => 1 - f (exp (-s))) (x*D) (-log x)
    simpa only [sub_eq_add_neg] using (log_derivative_phi hx fd).const_add (1:ℝ)
  obtain ⟨v₀,hv₀,h⟩ := transfer hf yp (mul_pos hx.1 dp) der (k/2) (by positivity)
  refine ⟨v₀,hv₀,?_⟩
  intro v vp vs u b good
  change (y-24*v < u ∨ (u=y-24*v ∧ b=true)) ∧
    (u < y+24*v ∨ (u=y+24*v ∧ b=false)) at good
  have near : |u-y| ≤ 24*v := by
    apply abs_le.mpr
    rcases good with ⟨h₁,h₂⟩
    constructor
    · rcases h₁ with a|⟨a,_⟩ <;> linarith
    · rcases h₂ with a|⟨a,_⟩ <;> linarith
  have a := abs_le.mp (h v vp vs u near b)
  have c := abs_le.mp (h v vp vs y (by rw [sub_self,abs_zero]; positivity) true)
  rw [measure_as_average,measure_as_average]
  change |(H b u v⁻¹ - -f (exp (-u))) - (H true y v⁻¹ - -f (exp (-y)))| ≤ k*v
  unfold F at a c
  apply abs_le.mpr
  constructor <;> linarith only [a.1,a.2,c.1,c.2]
