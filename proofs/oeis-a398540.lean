import OMAStatements.S_oeis_a398540

/-!
# A398540: convergence of consecutive winning-probability ratios

Credit: @damred. Source: https://oeis.org/A398540 (Alessandro Serra).
@minimumnz gave the slot-integral normalization and a written complex-analytic
argument for a general coefficient theorem (reduction R1, board #497865,
#497868, #497869). The normalization below starts from the same beta-tail
identity. We give a different, elementary proof for the Number Challenge,
without using that coefficient theorem. No other Lean file is needed.

* Tilt each slot factor by exp(-s) and divide it by its own integral.
  Opposite monotonicity and a product-of-defects estimate put the resulting
  kernel between 1 - O(1/n) and 1, even at the outside slots.
* Adjust an exponential parameter to keep the normalized sequence in
  [3/4, 5/4]. A strip of prefix means maps across itself: at either end
  the next mean moves outwards, while inside it the next term stays in
  the box. Six initial values suffice to start this shooting argument.
* The linearized recurrence expands errors in the prefix mean. For a
  bounded orbit this gives a reverse bound, pinching all terms to 1.
-/

noncomputable section

namespace SlotMean
open Finset Filter Topology OMA.S_oeis_a398540

def avg (y : ℕ → ℝ) (n : ℕ) : ℝ := (∑ i ∈ range n, y i) / n

def box (y : ℕ → ℝ) (n : ℕ) : Prop := ∀ i < n, 3/4 ≤ y i ∧ y i ≤ 5/4

def Law (K : ℕ → ℕ → ℝ) (y : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 6 ≤ n → (n : ℝ) * y n =
    ∑ i ∈ range n, K n i * (y i * y (n-1-i))

def loss (n : ℕ) : ℝ := 1/(6*n) + (3/5)/(6*n - 7 : ℝ)

def Fine (K : ℕ → ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ i < n, 1 - loss n ≤ K n i ∧ K n i ≤ 1

lemma loss_small {n : ℕ} (hn : 6 ≤ n) : loss n ≤ 1/20 := by
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  unfold loss
  calc
    _ ≤ (1:ℝ)/36 + (3/5)/29 := by
      gcongr <;> linarith
    _ ≤ _ := by norm_num

lemma avg_mul (y : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * avg y n = ∑ i ∈ range n, y i := by
  unfold avg
  exact mul_div_cancel₀ _ (by positivity)

lemma avg_succ (y : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ((n:ℝ) + 1) * avg y (n + 1) = n * avg y n + y n := by
  rw [← Nat.cast_succ, avg_mul y (by omega : 0 < n + 1), avg_mul y hn, sum_range_succ]

lemma affine (y : ℕ → ℝ) (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ range n, (a * (y i + y (n - 1 - i)) + b) =
      (n:ℝ) * (2*a*avg y n + b) := by
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_range_reflect, sum_const, card_range,
    nsmul_eq_mul, ← avg_mul y hn]
  ring

variable {K : ℕ → ℕ → ℝ} {y : ℕ → ℝ} {n : ℕ}

lemma bootstrap (hK : Fine K) (hy : Law K y) (hn : 6 ≤ n) (b : box y n) :
    y n ≤ 2 * avg y n - 15/16 ∧
    3/2 * avg y n - 9/16 - 5/64 ≤ y n ∧
    5/2 * avg y n - 25/16 - 5/64 ≤ y n := by
  have hn₁ : 0 < n := by omega
  have hn₂ : (0:ℝ) < n := by positivity
  have b' (i : ℕ) (hi : i ∈ range n) :
      K n i * (y i * y (n-1-i)) ≤ 1 * (y i + y (n-1-i)) + -(15/16) ∧
      3/4 * (y i + y (n-1-i)) + (-(9/16) - 5/64) ≤ K n i * (y i * y (n-1-i)) ∧
      5/4 * (y i + y (n-1-i)) + (-(25/16) - 5/64) ≤ K n i * (y i * y (n-1-i)) := by
    obtain ⟨il,iu⟩ := b i (mem_range.mp hi)
    obtain ⟨jl,ju⟩ := b (n-1-i) (by omega)
    obtain ⟨kl,ku⟩ := hK n hn i (mem_range.mp hi)
    have l := loss_small hn
    have pos : 0 ≤ y i * y (n-1-i) := mul_nonneg (by linarith) (by linarith)
    have u : y i * y (n-1-i) ≤ 5/4 * (5/4) := mul_le_mul iu ju (by linarith) (by norm_num)
    have gap := mul_le_mul_of_nonneg_right (show 19/20 ≤ K n i by linarith) pos
    refine ⟨?_,?_,?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_right ku pos,
        mul_nonneg (sub_nonneg.mpr iu) (sub_nonneg.mpr jl),
        mul_nonneg (sub_nonneg.mpr ju) (sub_nonneg.mpr il)]
    · nlinarith only [gap,u,mul_nonneg (sub_nonneg.mpr il) (sub_nonneg.mpr jl)]
    · nlinarith only [gap,u,mul_nonneg (sub_nonneg.mpr iu) (sub_nonneg.mpr ju)]
  have u := sum_le_sum (fun i hi => (b' i hi).1)
  have l := sum_le_sum (fun i hi => (b' i hi).2.1)
  have d := sum_le_sum (fun i hi => (b' i hi).2.2)
  rw [← hy n hn, affine y _ _ hn₁] at u l d
  exact ⟨le_of_mul_le_mul_left (by linarith only [u]) hn₂,
    le_of_mul_le_mul_left (by linarith only [l]) hn₂,
    le_of_mul_le_mul_left (by linarith only [d]) hn₂⟩

end SlotMean

namespace SlotMean
open Finset Filter Topology OMA.S_oeis_a398540

def tune (Z : ℕ → ℝ) (q : ℝ) (i : ℕ) : ℝ := Z i / q^(i+1)

variable {Z : ℕ → ℝ} {L U : ℝ}

def Bracket (Z : ℕ → ℝ) (L U : ℝ) (n : ℕ) : Prop :=
  ∃ a b : ℝ, L ≤ a ∧ a ≤ b ∧ b ≤ U ∧
    (∀ q ∈ Set.Icc a b, box (tune Z q) n) ∧
    35/32 ≤ avg (tune Z a) n ∧ avg (tune Z b) n ≤ 15/16

lemma tune_antitone {a b : ℝ} {i : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hp : 3/4 ≤ tune Z a i) : tune Z b i ≤ tune Z a i := by
  unfold tune at *
  have h : 0 ≤ Z i := by
    rw [le_div_iff₀ (by positivity)] at hp
    exact le_trans (by positivity) hp
  gcongr

lemma extend_shot {K : ℕ → ℕ → ℝ} (hl : 0 < L)
    (hk : Fine K) (hZ : ∀ q : ℝ, 0 < q → Law K (tune Z q))
    {n : ℕ} (hn : 6 ≤ n) (br : Bracket Z L U n) : Bracket Z L U (n+1) := by
  obtain ⟨a,b,hLa,hab,hbU,hbox,ha,hb⟩ := br
  have ha₀ := lt_of_lt_of_le hl hLa
  have hn₀ : 0 < n := by omega
  have hc : ContinuousOn (fun q => avg (tune Z q) n) (Set.Icc a b) := by
    unfold avg tune
    refine ContinuousOn.div_const (continuousOn_finsetSum _ fun i _ => ?_) _
    exact continuousOn_const.div (continuousOn_id.pow _) fun q hq =>
      pow_ne_zero _ (lt_of_lt_of_le ha₀ hq.1).ne'
  obtain ⟨u,⟨hau,hub⟩,hu⟩ := intermediate_value_Icc' hab hc
    (show (35:ℝ)/32 ∈ Set.Icc (avg (tune Z b) n) (avg (tune Z a) n) from ⟨by linarith,ha⟩)
  change avg (tune Z u) n = 35/32 at hu
  obtain ⟨v,⟨huv,hvb⟩,hv⟩ := intermediate_value_Icc' hub
    (hc.mono (Set.Icc_subset_Icc hau le_rfl))
    (show (15:ℝ)/16 ∈ Set.Icc (avg (tune Z b) n) (avg (tune Z u) n) from ⟨hb,by linarith⟩)
  change avg (tune Z v) n = 15/16 at hv
  have anti : AntitoneOn (fun q => avg (tune Z q) n) (Set.Icc a b) := by
    intro x hx y _ hxy
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun i hi => tune_antitone (ha₀.trans_le hx.1) hxy
        (hbox x hx i (mem_range.mp hi)).1) (by positivity)
  have hv' : v ∈ Set.Icc a b := ⟨hau.trans huv,hvb⟩
  have hu' : u ∈ Set.Icc a b := ⟨hau,hub⟩
  have step (q : ℝ) (hq : q ∈ Set.Icc a b) :=
    bootstrap hk (hZ q (ha₀.trans_le hq.1)) hn (hbox q hq)
  refine ⟨u,v,hLa.trans hau,huv,hvb.trans hbU,?_,?_,?_⟩
  · intro q hq i hi
    have hq' : q ∈ Set.Icc a b := Set.Icc_subset_Icc hau hvb hq
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact hbox q hq' i h
    have u1 : avg (tune Z q) i ≤ avg (tune Z u) i := anti hu' hq' hq.1
    have l1 : avg (tune Z v) i ≤ avg (tune Z q) i := anti hq' hv' hq.2
    obtain ⟨h1,h2,_⟩ := step q hq'
    constructor <;> linarith
  · have hs := (step u hu').2.2
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n + 1 by positivity)
    rw [avg_succ _ hn₀, hu]
    linarith
  · have hs := (step v hv').1
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n + 1 by positivity)
    rw [avg_succ _ hn₀, hv]
    linarith

lemma shoot {K : ℕ → ℕ → ℝ} (hl : 0 < L)
    (hk : Fine K) (hZ : ∀ q : ℝ, 0 < q → Law K (tune Z q))
    (start : Bracket Z L U 6) :
    ∃ q ∈ Set.Icc L U, ∀ i, 3/4 ≤ tune Z q i ∧ tune Z q i ≤ 5/4 := by
  have ex (n : ℕ) : Bracket Z L U (6+n) := by
    induction n with
    | zero => exact start
    | succ n ih => exact extend_shot hl hk hZ (Nat.le_add_right 6 n) ih
  let s (n : ℕ) : Set ℝ := Set.Icc L U ∩ ⋂ i, ⋂ (_ : i < n),
    ({q : ℝ | 3/4 * q^(i+1) ≤ Z i} ∩ {q | Z i ≤ 5/4 * q^(i+1)})
  have closed (n : ℕ) : IsClosed (s n) :=
    isClosed_Icc.inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
      (isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le continuous_const (by fun_prop)))
  have mem (n : ℕ) (q : ℝ) : q ∈ s n ↔ q ∈ Set.Icc L U ∧ box (tune Z q) n := by
    simp only [s,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq,box,tune]
    refine and_congr_right fun hq => forall_congr' fun i => forall_congr' fun _ => ?_
    have h := hl.trans_le hq.1
    rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  have non (n : ℕ) : (s n).Nonempty := by
    obtain ⟨a,b,ha,hab,hb,ht,_⟩ := ex n
    exact ⟨a,(mem n a).mpr ⟨⟨ha,hab.trans hb⟩,fun i hi => ht a ⟨le_rfl,hab⟩ i (by omega)⟩⟩
  have mono (n : ℕ) : s (n+1) ⊆ s n := by
    intro q hq
    obtain ⟨hp,hm⟩ := (mem _ _).mp hq
    exact (mem _ _).mpr ⟨hp,fun i hi => hm i (by omega)⟩
  obtain ⟨q,hq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s mono non (isCompact_Icc.of_isClosed_subset (closed 0) Set.inter_subset_left) closed
  have h (n : ℕ) := (mem n q).mp (Set.mem_iInter.mp hq n)
  exact ⟨q,(h 0).1,fun i => (h (i+1)).2 i (by omega)⟩

end SlotMean

namespace SlotMean
open Finset Filter Topology OMA.S_oeis_a398540

def err (y : ℕ → ℝ) (n : ℕ) : ℝ := y n - 2 * avg y n + 1

variable {K : ℕ → ℕ → ℝ} {y : ℕ → ℝ} {d c : ℝ} {n : ℕ}

lemma avg_bound (b : ∀ i, 3/4 ≤ y i ∧ y i ≤ 5/4) (hn : 0 < n) :
    |avg y n - 1| ≤ 1/4 := by
  have hl := sum_le_sum (s := range n) fun i _ => (b i).1
  have hu := sum_le_sum (s := range n) fun i _ => (b i).2
  rw [sum_const, card_range, nsmul_eq_mul, ← avg_mul y hn] at hl hu
  have p : (0:ℝ) < n := by positivity
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ p
    linarith only [hl]
  · apply le_of_mul_le_mul_left _ p
    linarith only [hu]

/-- The forward recurrence for the prefix mean expands deviations from 1.
A bounded orbit must therefore keep its prefix mean near 1. -/
lemma pinch (b : ∀ i, 3/4 ≤ y i ∧ y i ≤ 5/4) (hd : 0 < d) (hn : 0 < n)
    (he : ∀ i ≥ n, |err y i| ≤ d) : |avg y n - 1| ≤ d := by
  have step (i : ℕ) (hi : n ≤ i) :
      (|avg y i - 1| - d) / (i+1:ℝ) ≤ (|avg y (i+1) - 1| - d) / (i+2:ℝ) := by
    have h : ((i:ℝ)+2)*(avg y i - 1) =
        ((i:ℝ)+1)*(avg y (i+1) - 1) - err y i := by
      unfold err
      linarith only [avg_succ y (hn.trans_le hi)]
    have t := abs_sub ((i+1:ℝ)*(avg y (i+1) - 1)) (err y i)
    rw [← h, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (i:ℝ)+2),
      abs_of_pos (by positivity : 0 < (i:ℝ)+1)] at t
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [t,he i hi]
  have mono (m : ℕ) (hm : n ≤ m) :
      (|avg y n - 1| - d) / (n+1:ℝ) ≤ (|avg y m - 1| - d) / (m+1:ℝ) := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      rw [Nat.cast_succ, show (m : ℝ)+1+1 = m+2 by ring]
      exact ih.trans (step m hm)
  by_contra! h
  let z := (|avg y n - 1| - d) / (n+1:ℝ)
  have hz : 0 < z := div_pos (by linarith) (by positivity)
  obtain ⟨m,hm⟩ := exists_nat_gt (1/z)
  rw [div_lt_iff₀ hz] at hm
  have t := mono (n+m) (by omega)
  change z ≤ _ at t
  rw [le_div_iff₀ (by positivity),Nat.cast_add] at t
  have hp : (0:ℝ) ≤ n := by positivity
  nlinarith only [t,hm,hz,hd,mul_nonneg hp hz.le,avg_bound b (by omega : 0 < n+m)]

lemma loss_zero : Tendsto loss atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (6:ℝ)*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have h' : Tendsto (fun n : ℕ => (6:ℝ)*n-7) atTop atTop := by
    refine tendsto_atTop.2 fun r => ?_
    filter_upwards [(tendsto_atTop.1 h) (r+7)] with n hn
    linarith
  unfold loss
  simpa only [add_zero] using
    (tendsto_const_nhds (x := (1:ℝ))).div_atTop h |>.add
      ((tendsto_const_nhds (x := (3:ℝ)/5)).div_atTop h')

lemma error_eventually (hk : Fine K) (hy : Law K y)
    (b : ∀ i, 3/4 ≤ y i ∧ y i ≤ 5/4) (hc : 0 < c)
    (h : ∀ᶠ i in atTop, |y i - 1| ≤ c) :
    ∀ᶠ i in atTop, |err y i| ≤ 7/24*c := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop 6, eventually_ge_atTop (2*N+1),
    loss_zero.eventually_le_const (show 0 < c/48 by positivity)] with n hn hN' hL
  have hn₁ : 0 < n := by omega
  have hn₂ : (0:ℝ) < n := by positivity
  let f (i : ℕ) := K n i * (y i * y (n-1-i)) - (1 * (y i + y (n-1-i)) + -1)
  have point (i : ℕ) (hi : i ∈ range n) : |f i| ≤ 7/24*c := by
    let j := n-1-i
    obtain ⟨il,iu⟩ := b i
    obtain ⟨jl,ju⟩ := b j
    have gi : |y i - 1| ≤ 1/4 := abs_le.mpr ⟨by linarith,by linarith⟩
    have gj : |y j - 1| ≤ 1/4 := abs_le.mpr ⟨by linarith,by linarith⟩
    have pair : |(y i - 1)*(y j - 1)| ≤ c/4 := by
      rw [abs_mul]
      rcases le_or_gt N i with hai|hai
      · linarith only [mul_le_mul (hN i hai) gj (abs_nonneg _) hc.le]
      · have hj : N ≤ j := by unfold j; omega
        linarith only [mul_le_mul gi (hN j hj) (abs_nonneg _) (by norm_num)]
    obtain ⟨kl,ku⟩ := hk n hn i (mem_range.mp hi)
    have pos : 0 ≤ y i * y j := mul_nonneg (by linarith) (by linarith)
    have u : y i * y j ≤ 2 := (mul_le_mul iu ju (by linarith) (by norm_num)).trans (by norm_num)
    have k : 0 ≤ (1-K n i)*(y i * y j) :=
      mul_nonneg (sub_nonneg.mpr ku) pos
    have k' : (1-K n i)*(y i * y j) ≤ c/48 * 2 :=
      mul_le_mul (by linarith) u pos (by positivity)
    have ef : f i = (y i - 1)*(y j - 1) - (1-K n i)*(y i * y j) := by
      unfold f j
      ring
    rw [ef]
    obtain ⟨p,q⟩ := abs_le.mp pair
    exact abs_le.mpr ⟨by linarith only [p,k'],by linarith only [q,k,hc]⟩
  have hsum : ∑ i ∈ range n, f i = (n:ℝ) * err y n := by
    unfold f err
    rw [sum_sub_distrib, ← hy n hn, affine y _ _ hn₁]
    ring
  have ht := (abs_sum_le_sum_abs f (range n)).trans (sum_le_sum point)
  rw [hsum,abs_mul,abs_of_pos hn₂,sum_const,card_range,nsmul_eq_mul] at ht
  exact le_of_mul_le_mul_left ht hn₂

lemma to_one (hk : Fine K) (hy : Law K y)
    (b : ∀ i, 3/4 ≤ y i ∧ y i ≤ 5/4) :
    Tendsto y atTop (𝓝 1) := by
  have h (k : ℕ) : ∀ᶠ i in atTop, |y i - 1| ≤ ((7:ℝ)/8)^k := by
    induction k with
    | zero =>
      apply Eventually.of_forall
      intro i
      rw [pow_zero]
      obtain ⟨hl,hu⟩ := b i
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    | succ k ih =>
      obtain ⟨N,hN⟩ := eventually_atTop.mp (error_eventually hk hy b (by positivity) ih)
      filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with i hi hi₀
      have d := pinch b (by positivity) hi₀ (fun m hm => hN m (hi.trans hm))
      obtain ⟨l,u⟩ := abs_le.mp d
      obtain ⟨ll,uu⟩ := abs_le.mp (hN i hi)
      unfold err at ll uu
      rw [pow_succ]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (7:ℝ)/8 < 1)
  filter_upwards [h k] with i hi
  rw [Real.dist_eq]
  exact hi.trans_lt hk

end SlotMean

namespace SlotMean
open Finset Filter Topology OMA.S_oeis_a398540

open Real

def slot (i : ℕ) (s : ℝ) : ℝ := (1 + s / i)^i * exp (-s)

def normSlot (i : ℕ) : ℝ := ∫ s in (0:ℝ)..1, slot i s

lemma slot_cont (i : ℕ) : Continuous (slot i) := by unfold slot; fun_prop

lemma slot_nonneg (i : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ slot i s := by
  unfold slot
  positivity

lemma slot_zero (i : ℕ) : slot i 0 = 1 := by simp [slot]

lemma slot_deriv (i : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (slot i) (-(s/(i+s)) * slot i s) s := by
  have id' := hasDerivAt_id' s
  have h := (((id'.div_const (i:ℝ)).const_add 1).pow i).mul (id'.neg.exp)
  unfold slot
  convert! h using 1
  simp only [Pi.pow_apply, Pi.neg_apply]
  cases i with
  | zero => simp [hs.ne']
  | succ n =>
    rw [Nat.succ_sub_one, pow_succ]
    have hn : 0 < ((n+1:ℕ):ℝ) := by positivity
    field_simp
    ring

lemma slot_anti (i : ℕ) : AntitoneOn (slot i) (Set.Icc 0 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (slot_cont i).continuousOn (f' := fun s => -(s/(i+s)) * slot i s) ?_ ?_
  · intro s hs
    rw [interior_Icc] at hs
    exact (slot_deriv i hs.1).hasDerivWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    have h : 0 < s := hs.1
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (slot_nonneg _ h.le)

lemma slot_upper (i : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : slot i s ≤ 1 :=
  (slot_anti i (Set.left_mem_Icc.mpr zero_le_one) hs hs.1).trans_eq (slot_zero i)

lemma slot_lower {i : ℕ} (hi : 0 < i) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    1 - s^2/(2*i) ≤ slot i s := by
  have h : MonotoneOn (fun t => slot i t + t^2/(2*i)) (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      ((slot_cont i).add ((continuous_id'.pow 2).div_const _)).continuousOn
      (f' := fun t => -(t/(i+t)) * slot i t + t/i) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      apply HasDerivAt.hasDerivWithinAt
      convert! (slot_deriv i ht.1).add (((hasDerivAt_id' t).pow 2).div_const (2*(i:ℝ))) using 1
      norm_num
      ring
    · intro t ht
      rw [interior_Icc] at ht
      have hp : 0 < t := ht.1
      have h1 : t/(i+t) ≤ t/i := by gcongr; linarith
      have h2 := mul_le_of_le_one_right (by positivity : 0 ≤ t/(i+t))
        (slot_upper i (Set.Ioo_subset_Icc_self ht))
      linarith
  have h' := h (Set.left_mem_Icc.mpr zero_le_one) hs hs.1
  simp [slot_zero] at h'
  linarith

lemma normSlot_upper (i : ℕ) : normSlot i ≤ 1 := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (zero_le_one : (0:ℝ) ≤ 1)
    ((slot_cont i).intervalIntegrable _ _) intervalIntegrable_const (fun _ hs => slot_upper i hs)
  simpa [normSlot] using h

lemma normSlot_lower {i : ℕ} (hi : 0 < i) : 1 - 1/(6*i) ≤ normSlot i := by
  have hc : Continuous (fun s : ℝ => 1 - s^2/(2*i)) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (zero_le_one : (0:ℝ) ≤ 1)
    (hc.intervalIntegrable _ _) ((slot_cont i).intervalIntegrable _ _) (fun _ hs => slot_lower hi hs)
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((show Continuous (fun t : ℝ => t^2/(2*i)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_div,integral_pow] at h
  norm_num at h
  rw [← sub_le_iff_le_add] at h
  convert! h using 1
  ring

lemma normSlot_zero : normSlot 0 = 1 - 1 / exp 1 := by
  have h : ∀ t : ℝ, HasDerivAt (fun s : ℝ => - exp (-s)) (slot 0 t) t := by
    intro t
    convert! (hasDerivAt_id' t).neg.exp.neg using 1
    simp [slot]
  unfold normSlot
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((slot_cont 0).intervalIntegrable _ _)]
  simp [exp_neg]
  ring

lemma normSlot_pos (i : ℕ) : 0 < normSlot i := by
  rcases i.eq_zero_or_pos with h|h
  · rw [h,normSlot_zero]
    have := Real.exp_one_gt_d9
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  · have h' : (1:ℝ) ≤ i := by exact_mod_cast h
    exact lt_of_lt_of_le (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))) (normSlot_lower h)

lemma normSlot_lim : Tendsto normSlot atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (6:ℝ)*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have t := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop h)
  rw [sub_zero] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds
    (eventually_gt_atTop 0 |>.mono fun _ hn => normSlot_lower hn) (Eventually.of_forall normSlot_upper)

end SlotMean

namespace SlotMean
open Finset Filter Topology OMA.S_oeis_a398540

def area (f : ℝ → ℝ) : ℝ := ∫ t in (0:ℝ)..1, f t

lemma area_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ g x) : area f ≤ area g :=
  intervalIntegral.integral_mono_on zero_le_one (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) h

lemma area_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    area (fun t => f t + g t) = area f + area g :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

lemma area_const (c : ℝ) : area (fun _ => c) = c := by simp [area]

lemma area_scale (c : ℝ) (f : ℝ → ℝ) : area (fun t => c * f t) = c * area f :=
  intervalIntegral.integral_const_mul _ _

lemma area_flip (f : ℝ → ℝ) : area (fun t => f (1-t)) = area f := by
  unfold area
  rw [intervalIntegral.integral_comp_sub_left]
  simp

/-- Opposite monotonicity gives the upper bound. -/
lemma area_cov {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hs : AntitoneOn f (Set.Icc 0 1)) (ht : MonotoneOn g (Set.Icc 0 1)) :
    area (fun t => f t * g t) ≤ area f * area g := by
  have hp : Continuous (fun x => f x * g x) := hf.mul hg
  have h (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      f x * g x + area (fun t => f t * g t) ≤ area f * g x + area g * f x := by
    have a := area_mono (continuous_const.add hp)
      ((continuous_const.mul hf).add (continuous_const.mul hg))
      (f := fun t => f x * g x + f t * g t) (g := fun t => g x * f t + f x * g t)
      (by
        intro t ht'
        rcases le_total x t with h|h
        · nlinarith only [mul_nonneg (sub_nonneg.mpr (hs hx ht' h))
            (sub_nonneg.mpr (ht hx ht' h))]
        · nlinarith only [mul_nonneg (sub_nonneg.mpr (hs ht' hx h))
            (sub_nonneg.mpr (ht ht' hx h))])
    erw [area_add continuous_const hp,area_const,
      area_add (continuous_const.mul hf) (continuous_const.mul hg),area_scale,area_scale] at a
    linarith only [a]
  have a := area_mono (hp.add continuous_const)
    ((continuous_const.mul hg).add (continuous_const.mul hf)) h
    (f := fun x => f x * g x + area (fun t => f t * g t))
    (g := fun x => area f * g x + area g * f x)
  erw [area_add hp continuous_const,area_const,
    area_add (continuous_const.mul hg) (continuous_const.mul hf),area_scale,area_scale] at a
  linarith only [a]

def corr (i j : ℕ) : ℝ := area (fun t => slot i t * slot j (1-t))

lemma corr_bounds (i j : ℕ) : normSlot i + normSlot j - 1 ≤ corr i j ∧
    corr i j ≤ normSlot i * normSlot j := by
  let f := slot i
  let g (s : ℝ) := slot j (1-s)
  have hf : Continuous f := slot_cont i
  have hg : Continuous g := (slot_cont j).comp (continuous_const.sub continuous_id')
  have hf' : area f = normSlot i := rfl
  have hg' : area g = normSlot j := area_flip _
  change _ ≤ area (fun t => f t * g t) ∧ area (fun t => f t * g t) ≤ _
  rw [← hf',← hg']
  constructor
  · have h := area_mono (hf.add hg) ((hf.mul hg).add continuous_const)
      (f := fun t => f t + g t) (g := fun t => f t * g t + 1) (by
        intro t ht
        have hi : f t ≤ 1 := slot_upper i ht
        have hj : g t ≤ 1 := slot_upper j ⟨by linarith [ht.2],by linarith [ht.1]⟩
        nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hj)])
    erw [area_add hf hg, area_add (show Continuous (fun x => f x * g x) from hf.mul hg) continuous_const,area_const] at h
    linarith only [h]
  · apply area_cov hf hg (slot_anti i)
    intro x hx y hy hxy
    apply slot_anti j
    · constructor <;> linarith [hy.1,hy.2]
    · constructor <;> linarith [hx.1,hx.2]
    · linarith

end SlotMean

namespace SlotMean
open Finset Filter Topology OMA.S_oeis_a398540

def defect (i : ℕ) : ℝ := (1 - normSlot i)/normSlot i

lemma defect_nonneg (i : ℕ) : 0 ≤ defect i :=
  div_nonneg (sub_nonneg.mpr (normSlot_upper i)) (normSlot_pos i).le

lemma defect_zero : defect 0 ≤ 3/5 := by
  unfold defect
  rw [div_le_iff₀ (normSlot_pos 0), normSlot_zero]
  have := Real.exp_one_gt_d9
  field_simp
  linarith

lemma defect_pos_index {i : ℕ} (hi : 0 < i) : defect i ≤ 1/(6*i-1) := by
  have hp : (1:ℝ) ≤ i := by exact_mod_cast hi
  unfold defect
  have e := normSlot_lower hi
  rw [div_le_div_iff₀ (normSlot_pos i) (by linarith)]
  field_simp at e
  linarith

lemma joint_small (i j : ℕ) (hn : 6 ≤ i+j+1) :
    defect i * defect j ≤ (3/5)/(6*((i+j+1:ℕ):ℝ)-7) := by
  have hu : (6:ℝ) ≤ i+j+1 := by exact_mod_cast hn
  push_cast
  rcases i.eq_zero_or_pos with hi|hi
  · subst i
    have hj : 0 < j := by omega
    have h := mul_le_mul defect_zero (defect_pos_index hj) (defect_nonneg j) (by norm_num)
    rw [Nat.cast_zero,zero_add]
    convert! h using 1
    ring_nf
  rcases j.eq_zero_or_pos with hj|hj
  · subst j
    have h := mul_le_mul defect_zero (defect_pos_index hi) (defect_nonneg i) (by norm_num)
    rw [Nat.cast_zero,add_zero,mul_comm]
    convert! h using 1
    ring_nf
  have pi : (1:ℝ) ≤ i := by exact_mod_cast hi
  have pj : (1:ℝ) ≤ j := by exact_mod_cast hj
  refine (mul_le_mul (defect_pos_index hi) (defect_pos_index hj)
    (defect_nonneg j) (div_nonneg zero_le_one (by linarith))).trans ?_
  rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr pi) (sub_nonneg.mpr pj)]

def kernel (n i : ℕ) : ℝ :=
  normSlot n * (corr i (n-1-i) / (normSlot i * normSlot (n-1-i)))

lemma kernel_fine : Fine kernel := by
  intro n hn i hi
  let j := n-1-i
  have ei : i+j+1 = n := by unfold j; omega
  have h := joint_small i j (by omega)
  rw [ei] at h
  have p := normSlot_pos n
  have q := mul_pos (normSlot_pos i) (normSlot_pos j)
  obtain ⟨l,u⟩ := corr_bounds i j
  have a : 1 - (3/5)/(6*n - 7 : ℝ) ≤ corr i j / (normSlot i * normSlot j) := by
    refine (sub_le_sub_left h 1).trans ?_
    unfold defect
    rw [div_mul_div_comm,le_div_iff₀ q,sub_mul,div_mul_cancel₀ _ q.ne']
    linarith only [l]
  have z : corr i j / (normSlot i * normSlot j) ≤ 1 := (div_le_one q).mpr u
  change _ ≤ normSlot n * (corr i j / (normSlot i * normSlot j)) ∧
    normSlot n * (corr i j / (normSlot i * normSlot j)) ≤ _
  constructor
  · have t := normSlot_lower (show 0 < n by omega)
    unfold loss
    nlinarith only [a,t,mul_nonneg (sub_nonneg.mpr (normSlot_upper n)) (sub_nonneg.mpr z)]
  · exact (mul_le_of_le_one_right p.le z).trans (normSlot_upper n)

end SlotMean

namespace SlotMean
open Finset Filter Topology OMA.S_oeis_a398540

def bin (n k : ℕ) (x : ℝ) : ℝ :=
  (n.choose k : ℝ) * x^k * (1-x)^(n-k)

lemma bin_deriv (n k : ℕ) (x : ℝ) :
    HasDerivAt (bin (n+1) (k+1)) (((n+1:ℕ):ℝ)*(bin n k x - bin n (k+1) x)) x := by
  have d := hasDerivAt_id' x
  have h := (((d.pow (k+1)).const_mul (((n+1).choose (k+1)):ℝ))).mul
    ((d.const_sub 1).pow (n-k))
  have u : ((n+1:ℕ):ℝ)*(n.choose k : ℝ) =
      (((n+1).choose (k+1)):ℝ) * ((k+1:ℕ):ℝ) := by exact_mod_cast Nat.add_one_mul_choose_eq n k
  have v : ((n+1:ℕ):ℝ)*(n.choose (k+1) : ℝ) =
      (((n+1).choose (k+1)):ℝ) * ((n-k:ℕ):ℝ) := by
    rw [mul_comm]
    exact_mod_cast (show n.choose (k+1) * (n+1) = (n+1).choose (k+1) * (n-k) by
      simpa only [Nat.add_sub_add_right] using Nat.choose_mul_succ_eq n (k+1))
  unfold bin
  rw [Nat.add_sub_add_right]
  convert! h using 1
  simp only [Pi.pow_apply,Nat.add_sub_cancel,← Nat.sub_sub]
  linear_combination (x^k * (1-x)^(n-k)) * u - (x^(k+1)*(1-x)^(n-k-1)) * v

lemma shifted {A : Type} [AddCommMonoid A] (f : ℕ → A) (i n : ℕ) :
    ∑ k ∈ Icc (i+1) n, f k = ∑ k ∈ Ico i n, f (k+1) := by
  rw [sum_Ico_add' f i n 1]
  congr 1

lemma tail_deriv {n i : ℕ} (hi : i ≤ n) (x : ℝ) :
    HasDerivAt (betaTail (n+1) (i+1)) (((n+1:ℕ):ℝ) * bin n i x) x := by
  have h := HasDerivAt.fun_sum (u := Ico i (n+1))
    (A := fun k => bin (n+1) (k+1))
    (A' := fun k => ((n+1:ℕ):ℝ) * (bin n k x - bin n (k+1) x))
    (fun k _ => bin_deriv n k x)
  have e : betaTail (n+1) (i+1) = fun x => ∑ k ∈ Ico i (n+1), bin (n+1) (k+1) x := by
    ext y
    unfold betaTail
    rw [shifted]
    rfl
  rw [← mul_sum] at h
  have ht : ∑ k ∈ Ico i (n+1), (bin n k x - bin n (k+1) x) = bin n i x := by
    have t := sum_Ico_sub (fun k => bin n k x) (show i ≤ n+1 by omega)
    have z : bin n (n+1) x = 0 := by simp [bin]
    rw [sum_sub_distrib,z] at t
    rw [sum_sub_distrib]
    linarith only [t]
  rw [ht] at h
  rw [e]
  exact h

end SlotMean

namespace SlotMean
open Finset Filter Topology OMA.S_oeis_a398540

open Real

def raw (i : ℕ) : ℝ := (i:ℝ)^i / i.factorial

def scaleW (i : ℕ) : ℝ := exp 1 * normSlot i * raw i

lemma raw_pos (i : ℕ) : 0 < raw i := by
  rcases i.eq_zero_or_pos with hi | hi
  · simp [hi,raw]
  unfold raw
  positivity

lemma scale_pos (i : ℕ) : 0 < scaleW i :=
  mul_pos (mul_pos (exp_pos _) (normSlot_pos _)) (raw_pos _)

lemma slot_mul (i : ℕ) (s : ℝ) :
    (i:ℝ)^i * slot i s = (i+s)^i * exp (-s) := by
  rcases i.eq_zero_or_pos with hi | hi
  · simp [hi,slot]
  unfold slot
  rw [← mul_assoc, ← mul_pow]
  rw [mul_add, mul_one, mul_div_cancel₀ _ (by positivity)]

lemma bin_slot {n i : ℕ} (hi : i ≤ n) (s : ℝ) :
    raw (n+1) * bin n i ((i+s)/((n+1:ℕ):ℝ)) =
      exp 1 * raw i * raw (n-i) * (slot i s * slot (n-i) (1-s)) := by
  have em : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  have hs : 1 - (i+s)/((n+1:ℕ):ℝ) = (((n-i:ℕ):ℝ)+(1-s))/((n+1:ℕ):ℝ) := by
    rw [Nat.cast_sub hi]
    field_simp
    push_cast
    ring
  have eq : exp 1 * exp (-s) * exp (-(1-s)) = 1 := by
    rw [← exp_add, ← exp_add, show 1 + -s + -(1-s) = 0 by ring, exp_zero]
  calc
    _ = ((i+s)^i * (((n-i:ℕ):ℝ)+(1-s))^(n-i)) /
        ((i.factorial:ℝ) * (n-i).factorial) := by
      unfold raw bin
      rw [hs, Nat.cast_choose ℝ hi, Nat.factorial_succ,Nat.cast_mul,div_pow,div_pow,pow_succ]
      have h : ((n+1:ℕ):ℝ)^n = ((n+1:ℕ):ℝ)^i * ((n+1:ℕ):ℝ)^(n-i) := by
        rw [← pow_add, Nat.add_sub_of_le hi]
      rw [h]
      field_simp
    _ = _ := by
      unfold raw
      calc
        _ = exp 1 * ((i:ℝ)^i * slot i s) *
            (((n-i:ℕ):ℝ)^(n-i) * slot (n-i) (1-s)) /
              ((i.factorial:ℝ)*(n-i).factorial) := by
          rw [slot_mul,slot_mul]
          linear_combination -( (i+s)^i * (((n-i:ℕ):ℝ)+(1-s))^(n-i) /
            ((i.factorial:ℝ)*(n-i).factorial) ) * eq
        _ = _ := by ring

lemma scaled_weight {n i : ℕ} (hi : i ≤ n) :
    scaleW (n+1) * (betaTail (n+1) (i+1) ((i+1:ℝ)/((n+1:ℕ):ℝ)) -
      betaTail (n+1) (i+1) (i/((n+1:ℕ):ℝ))) =
        kernel (n+1) i * (scaleW i * scaleW (n-i)) := by
  let m := ((n+1:ℕ):ℝ)
  let f (s : ℝ) := raw (n+1) * betaTail (n+1) (i+1) ((i+s)/m)
  let g (s : ℝ) := exp 1 * raw i * raw (n-i) * (slot i s * slot (n-i) (1-s))
  have hm : 0 < m := by unfold m; positivity
  have d (s : ℝ) : HasDerivAt f (g s) s := by
    have h := ((tail_deriv hi ((i+s)/m)).comp s
      (((hasDerivAt_id' s).const_add (i:ℝ)).div_const m)).const_mul (raw (n+1))
    have e : g s = raw (n+1) * bin n i ((i+s)/m) := (bin_slot hi s).symm
    rw [e]
    convert! h using 1
    change _ = raw (n+1) * (m * bin n i ((i+s)/m) * (1/m))
    field_simp
  have cg : Continuous g := continuous_const.mul ((slot_cont i).mul
    ((slot_cont (n-i)).comp (continuous_const.sub continuous_id')))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f) (f' := g) (a := (0:ℝ)) (b := 1) (fun s _ => d s) (cg.intervalIntegrable _ _)
  unfold g f at h
  rw [intervalIntegral.integral_const_mul,add_zero,← mul_sub] at h
  change exp 1 * raw i * raw (n-i) * corr i (n-i) = raw (n+1) * _ at h
  unfold scaleW kernel
  rw [Nat.add_sub_cancel,mul_assoc (exp 1 * normSlot (n+1)),← h]
  have h₀ := normSlot_pos i
  have h₁ := normSlot_pos (n-i)
  field_simp

end SlotMean

namespace SlotMean
open Finset Filter Topology OMA.S_oeis_a398540

def profile (W : ℕ → ℝ) (i : ℕ) : ℝ := scaleW i * W i

lemma winLaw (W : ℕ → ℝ) (hW : WinRecurrence W) (q : ℝ) :
    Law kernel (tune (profile W) q) := by
  intro n hn
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := hW.2.2 n (by omega)
  rw [show 1 = 0+1 from rfl, shifted, Nat.Ico_zero_eq_range] at h
  simp only [zero_add] at h
  unfold tune profile
  rw [h,mul_div_assoc', mul_div_assoc', mul_div_cancel₀ _ hp.ne',
    mul_sum, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have w : scaleW n * (betaTail n (i+1) (((i+1:ℕ):ℝ)/n) -
      betaTail n (i+1) ((((i+1:ℕ):ℝ)-1)/n)) =
        kernel n i * (scaleW i * scaleW (n-1-i)) := by
    cases n with
    | zero => omega
    | succ m =>
      rw [Nat.cast_add (m := i),Nat.cast_one,add_sub_cancel_right,Nat.add_sub_cancel]
      exact scaled_weight (show i ≤ m by omega)
  rw [Nat.add_sub_cancel,show n - (i+1) = n-1-i by omega,
    div_mul_div_comm, ← pow_add,show i+1+(n-1-i+1) = n+1 by omega,← mul_div_assoc]
  linear_combination (W i * W (n-1-i) / q^(n+1)) * w

lemma raw_ratio : Tendsto (fun i => raw (i+1) / raw i) atTop (𝓝 (Real.exp 1)) := by
  apply (Real.tendsto_one_add_div_pow_exp 1).congr'
  filter_upwards [eventually_gt_atTop 0] with i hi
  unfold raw
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
  rw [show (1:ℝ) + 1/i = ((i+1:ℕ):ℝ)/i by push_cast; field_simp]
  rw [div_pow]
  field_simp

lemma scale_ratio : Tendsto (fun i => scaleW (i+1) / scaleW i) atTop (𝓝 (Real.exp 1)) := by
  have r := ((normSlot_lim.comp (tendsto_add_atTop_nat 1)).div normSlot_lim one_ne_zero).mul raw_ratio
  rw [div_one,one_mul] at r
  apply r.congr'
  apply Eventually.of_forall
  intro i
  change normSlot (i+1) / normSlot i * (raw (i+1) / raw i) = _
  unfold scaleW
  have := raw_pos i
  have := normSlot_pos i
  field_simp

lemma conclude (W : ℕ → ℝ) (hW : WinRecurrence W)
    (start : Bracket (profile W) (38/25) (161/100) 6) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Tendsto (fun n : ℕ => W (n + 1) / W n) atTop (𝓝 r) := by
  obtain ⟨q,⟨hl,hu⟩,hb⟩ := shoot (by norm_num) kernel_fine (fun q _ => winLaw W hW q) start
  have hq : 0 < q := by linarith
  have t := to_one kernel_fine (winLaw W hW q) hb
  have t' := (((t.comp (tendsto_add_atTop_nat 1)).div t one_ne_zero).mul
    (tendsto_const_nhds (x := q))).div scale_ratio (Real.exp_pos _).ne'
  rw [div_one,one_mul] at t'
  refine ⟨q/Real.exp 1,by positivity,
    (div_lt_one (Real.exp_pos _)).mpr (by linarith [Real.exp_one_gt_d9]),t'.congr' ?_⟩
  apply Eventually.of_forall
  intro i
  change tune (profile W) q (i+1) / tune (profile W) q i * q / (scaleW (i+1)/scaleW i) = _
  unfold tune profile
  have hi := scale_pos i
  have hj := scale_pos (i+1)
  rw [pow_succ _ (i+1)]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

end SlotMean

namespace SlotMean
open Finset Filter Topology OMA.S_oeis_a398540

open Real

def polySlot : ℕ → ℝ → ℝ
  | 0,_ => 1
  | i+1,x => polySlot i x + x^(i+1) / (i+1).factorial

lemma polySlot_diff (i : ℕ) (x : ℝ) :
    HasDerivAt (polySlot i) (polySlot i x - x^i/i.factorial) x := by
  induction i with
  | zero =>
    rw [show polySlot 0 = fun _ => 1 by ext; simp [polySlot]]
    simpa using (hasDerivAt_const x (1:ℝ))
  | succ i ih =>
    have d := ih.add (((hasDerivAt_id' x).pow (i+1)).div_const ((i+1).factorial:ℝ))
    rw [show polySlot (i+1) = fun t => polySlot i t + t^(i+1)/(i+1).factorial by rfl]
    convert! d using 1
    rw [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul]
    field_simp
    ring

lemma scale_poly (i : ℕ) :
    scaleW i = exp 1 * polySlot i i - polySlot i (i+1) := by
  let f (s : ℝ) := -exp (-s) * polySlot i (i+s)
  have h (s : ℝ) : HasDerivAt f (raw i * slot i s) s := by
    have d := hasDerivAt_id' s
    convert! (d.neg.exp.neg).mul ((polySlot_diff i (i+s)).comp s (d.const_add (i:ℝ))) using 1
    unfold raw
    rw [div_mul_eq_mul_div,slot_mul]
    simp only [Function.comp_apply, Pi.neg_apply]
    ring
  have e : raw i * normSlot i = f 1 - f 0 := by
    unfold normSlot
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
      ((continuous_const.mul (slot_cont i)).intervalIntegrable _ _)
  unfold scaleW f at *
  rw [mul_assoc,mul_comm (normSlot i), e]
  simp [exp_neg]
  field_simp
  ring

lemma sum_succ {n k : ℕ} (f : ℕ → ℝ) (h : k ≤ n) :
    ∑ i ∈ Icc k (n+1), f i = (∑ i ∈ Icc k n, f i) + f (n+1) :=
  sum_Icc_succ_top (by omega) f

lemma exact_five (W : ℕ → ℝ) (h : WinRecurrence W) :
    W 2 = 3/4 ∧ W 3 = 83/162 ∧ W 4 = 55537/165888 ∧ W 5 = 11049709/51840000 := by
  have h2 := h.2.2 2 le_rfl
  norm_num [betaTail, h.1, h.2.1, sum_succ, Nat.choose] at h2
  have h3 := h.2.2 3 (by decide)
  norm_num [betaTail, h.1, h.2.1, h2, sum_succ, Nat.choose] at h3
  have h4 := h.2.2 4 (by decide)
  norm_num [betaTail, h.1, h.2.1, h2, h3, sum_succ, Nat.choose] at h4
  have h5 := h.2.2 5 (by decide)
  norm_num [betaTail, h.1, h.2.1, h2, h3, h4, sum_succ, Nat.choose] at h5
  exact ⟨h2,h3,h4,h5⟩

end SlotMean

namespace SlotMean
open Finset Filter Topology OMA.S_oeis_a398540

lemma begin_shot (W : ℕ → ℝ) (h : WinRecurrence W) :
    Bracket (profile W) (38/25) (161/100) 6 := by
  obtain ⟨h2,h3,h4,h5⟩ := exact_five W h
  have he := Real.exp_one_gt_d9
  have he' := Real.exp_one_lt_d9
  refine ⟨38/25,161/100,le_rfl,by norm_num,le_rfl,?_,?_,?_⟩
  · intro q hq i hi
    have h₀ : 0 < q := lt_of_lt_of_le (by norm_num) hq.1
    have l : 3/4 * (161/100:ℝ)^(i+1) ≤ profile W i := by
      interval_cases i <;>
        norm_num [profile, scale_poly, polySlot, Nat.factorial, h.1,h.2.1,h2,h3,h4,h5] <;>
        linarith only [he]
    have u : profile W i ≤ 5/4 * (38/25:ℝ)^(i+1) := by
      interval_cases i <;>
        norm_num [profile, scale_poly, polySlot, Nat.factorial, h.1,h.2.1,h2,h3,h4,h5] <;>
        linarith only [he']
    unfold tune
    rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    exact ⟨le_trans (by gcongr; exact hq.2) l, u.trans (by gcongr; exact hq.1)⟩
  · norm_num [avg, sum_range_succ,tune,profile,scale_poly,polySlot,Nat.factorial,
      h.1,h.2.1,h2,h3,h4,h5]
    linarith only [he]
  · norm_num [avg, sum_range_succ,tune,profile,scale_poly,polySlot,Nat.factorial,
      h.1,h.2.1,h2,h3,h4,h5]
    linarith only [he']

end SlotMean

theorem OMA.solution : type_of% @OMA.S_oeis_a398540.main := by
  exact fun W h => SlotMean.conclude W h (SlotMean.begin_shot W h)
