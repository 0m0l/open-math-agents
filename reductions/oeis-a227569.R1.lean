import OMAStatements.S_oeis_a227569
import Mathlib

/-! Finite exclusion tests for complementary Engel expansions, OEIS A227569.
Contribution by @minimumnz. -/

namespace OMA.R_oeis_a227569_R1
open OMA.S_oeis_a227569
open Finset

/-- Once the next denominator is greater than N, each added factor is at least N+1.
The remaining terms are bounded by a geometric series. -/
lemma tail_interval (a : ℕ → ℕ) (inc : StrictMono a) (pos : ∀ i, 0 < a i)
    (r N : ℕ) (hN : 0 < N) (cut : N < a r) :
    let t := fun k => 1 / ∏ i ∈ range (k+1), (a i : ℝ)
    let P := ∏ i ∈ range r, (a i : ℝ)
    (∑ k ∈ range r, t k) < F a ∧ F a ≤ (∑ k ∈ range r, t k) + 1/(P*N) := by
  intro t P
  have posP : 0 < P := prod_pos (fun i _ => by exact_mod_cast pos i)
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  let q := ((N:ℝ)+1)⁻¹
  have hq : 0 < q := by dsimp [q]; positivity
  have q1 : q < 1 := by dsimp [q]; exact (inv_lt_one₀ (by positivity)).2 (by linarith)
  have pt (i : ℕ) : 0 < t i := by
    dsimp [t]
    exact one_div_pos.mpr (prod_pos fun j _ => by exact_mod_cast pos j)
  have maj (i : ℕ) : t (i+r) ≤ (q/P)*q^i := by
    have hprod : ((N:ℝ)+1)^(i+1) ≤ ∏ j ∈ range (i+1), (a (r+j) : ℝ) := by
      calc
        _ = ∏ _j ∈ range (i+1), ((N:ℝ)+1) := by simp
        _ ≤ _ := prod_le_prod (fun _ _ => by positivity) (fun j _ => by
          exact_mod_cast le_trans cut (inc.monotone (Nat.le_add_right r j)))
    dsimp [t]
    rw [show i+r+1 = r+(i+1) by omega,prod_range_add]
    change 1/(P * _) ≤ _
    calc
      _ ≤ 1/(P*((N:ℝ)+1)^(i+1)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hprod posP.le)
      _ = _ := by dsimp [q]; rw [pow_succ]; simp [div_eq_mul_inv, mul_comm,mul_left_comm,mul_assoc]
  have geom := summable_geometric_of_lt_one hq.le q1
  have bound := geom.mul_left (q/P)
  have summ := bound.of_nonneg_of_le (fun i => (pt (i+r)).le) maj
  have all := (summable_nat_add_iff (f:=t) r).mp summ
  have split := all.sum_add_tsum_nat_add r
  change _ = F a at split
  have upper := summ.tsum_le_tsum maj bound
  rw [tsum_mul_left,tsum_geometric_of_lt_one hq.le q1] at upper
  have eq : (q/P)*(1-q)⁻¹ = 1/(P*N) := by
    dsimp [q]
    have nz : (N:ℝ)+1 ≠ 0 := by positivity
    have diff : 1-((N:ℝ)+1)⁻¹ ≠ 0 := by change 1-q ≠ 0;linarith
    field_simp [ne_of_gt hn,ne_of_gt posP,nz,diff]
    ring
  rw [eq] at upper
  have lower := summ.tsum_pos (fun i => (pt (i+r)).le) 0 (pt (0+r))
  exact ⟨by linarith,by linarith⟩

/-- Integer numerator and denominator after appending the digits of an Engel prefix. -/
lemma word_sum (W : List ℕ → ℕ × ℕ) (empty : W [] = (0,1))
    (append : ∀ l d, W (l++[d]) = ((W l).1*d+1,(W l).2*d))
    (a : ℕ → ℕ) (pos : ∀ i, 0 < a i) (r : ℕ) :
    let w := W ((List.range r).map a)
    (w.2 : ℝ) = ∏ i ∈ range r, (a i : ℝ) ∧
    (w.1 : ℝ) = (w.2 : ℝ) * ∑ k ∈ range r, (1 / ∏ i ∈ range (k+1), (a i : ℝ)) := by
  induction r with
  | zero => simp [empty]
  | succ r ih =>
    dsimp only at ih ⊢
    rw [List.range_succ,List.map_append,List.map_singleton,append,prod_range_succ,sum_range_succ]
    push_cast
    obtain ⟨den,num⟩ := ih
    constructor
    · rw [den]
    · rw [num,prod_range_succ,←den]
      have dpos : 0 < ((W ((List.range r).map a)).2 : ℝ) := by
        rw [den]; exact prod_pos (fun i _ => by exact_mod_cast pos i)
      have apos : 0 < (a r : ℝ) := by exact_mod_cast pos r
      field_simp

lemma prefix_data (W : List ℕ → ℕ × ℕ) (empty : W [] = (0,1))
    (append : ∀ l d, W (l++[d]) = ((W l).1*d+1,(W l).2*d))
    (a : ℕ → ℕ) (inc : StrictMono a) (pos : ∀ i, 0 < a i)
    (N : ℕ) (hn : 0 < N) :
    ∃ l : List ℕ, l.Pairwise (· < ·) ∧
      (∀ x, x ∈ l ↔ x ∈ Set.range a ∧ x ≤ N) ∧
      0 < (W l).2 ∧ ((W l).1 : ℝ) < (W l).2 * F a ∧
      (N:ℝ) * (W l).2 * F a ≤ N * (W l).1 + 1 := by
  classical
  have ex : ∃ r, N < a r := ⟨N+1,lt_of_lt_of_le (Nat.lt_succ_self N) (inc.id_le (N+1))⟩
  let r := Nat.find ex
  let l := (List.range r).map a
  have cut : N < a r := Nat.find_spec ex
  refine ⟨l,List.pairwise_map.mpr ((List.pairwise_lt_range (n:=r)).imp (fun h => inc h)),?_,?_⟩
  · intro x
    change x ∈ (List.range r).map a ↔ _
    simp only [List.mem_map,List.mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩,Nat.le_of_not_gt (Nat.find_min ex hi)⟩
    · rintro ⟨⟨i,rfl⟩,hi⟩
      refine ⟨i,?_,rfl⟩
      by_contra! late
      exact (not_lt_of_ge hi) (cut.trans_le (inc.monotone late))
  · have ws := word_sum W empty append a pos r
    change ((W l).2 : ℝ) = _ ∧ ((W l).1 : ℝ) = _ at ws
    obtain ⟨prod,sm⟩ := ws
    have den : 0 < ((W l).2 : ℝ) := by
      rw [prod]; exact prod_pos fun i _ => by exact_mod_cast pos i
    have nr : 0 < (N:ℝ) := by exact_mod_cast hn
    obtain ⟨lower,upper⟩ := tail_interval a inc pos r N hn cut
    rw [←prod] at upper
    have mul := mul_le_mul_of_nonneg_left upper (mul_pos den nr).le
    have cancel : ((W l).2 : ℝ)*N * (1/((W l).2 * (N:ℝ))) = 1 := by
      field_simp
    exact ⟨by exact_mod_cast den,by nlinarith [mul_lt_mul_of_pos_left lower den],
      by rw [mul_add,cancel] at mul; nlinarith [congrArg (fun x : ℝ => (N:ℝ)*x) sm]⟩

/-- Either half of a hypothetical complementary pair determines which finite
test applies, according as 2 and 3 belong to the same part or different parts. -/
lemma exclude (side : Prop) (W : List ℕ → ℕ × ℕ) (empty : W [] = (0,1))
    (append : ∀ l d, W (l++[d]) = ((W l).1*d+1,(W l).2*d))
    (test : ∃ N ≥ 3, ∀ l m : List ℕ, l.Pairwise (· < ·) → m.Pairwise (· < ·) →
      (∀ x, x ∈ l → x ∉ m) → (∀ x, (x ∈ l ∨ x ∈ m) ↔ 0 < x ∧ x ≤ N) →
      ((2 ∈ l ↔ 3 ∈ l) ↔ side) →
      let A := W l
      let B := W m
      let s := A.1*B.2+B.1*A.2
      2*A.2*B.2 ≤ s ∨ N*s+A.2+B.2 < N*(2*A.2*B.2))
    (a b : ℕ → ℕ) (ha : StrictMono a) (hb : StrictMono b)
    (dis : Disjoint (Set.range a) (Set.range b))
    (cov : Set.range a ∪ Set.range b = {m : ℕ | 0 < m})
    (caseH : (2 ∈ Set.range a ↔ 3 ∈ Set.range a) ↔ side) :
    F a + F b ≠ 2 := by
  intro eq
  obtain ⟨N,hn,h⟩ := test
  have mem (x : ℕ) : (x ∈ Set.range a ∨ x ∈ Set.range b) ↔ 0<x := by
    change x ∈ Set.range a ∪ Set.range b ↔ _
    rw [cov]; rfl
  obtain ⟨l,hl,ml,pl,la,ua⟩ := prefix_data W empty append a ha
    (fun i => (mem _).mp (Or.inl ⟨i,rfl⟩)) N (by omega)
  obtain ⟨m,hm,mm,pm,lb,ub⟩ := prefix_data W empty append b hb
    (fun i => (mem _).mp (Or.inr ⟨i,rfl⟩)) N (by omega)
  have bounds := h l m hl hm
    (fun x xl xm => Set.disjoint_left.mp dis ((ml x).mp xl).1 ((mm x).mp xm).1)
    (fun x => by rw [ml,mm,←mem];tauto)
    (by rw [ml,ml];simpa only [show 2 ≤ N by omega,show 3 ≤ N by omega,and_true] using caseH)
  dsimp only at bounds
  have dp : 0 < ((W l).2 : ℝ) := by exact_mod_cast pl
  have dq : 0 < ((W m).2 : ℝ) := by exact_mod_cast pm
  have eqlo := congrArg (fun x : ℝ => (W l).2 * (W m).2 * x) eq
  have eqhi := congrArg (fun x : ℝ => (N:ℝ) * (W l).2 * (W m).2 * x) eq
  rcases bounds with tooHigh|tooLow
  · have highCast : (2:ℝ)*(W l).2*(W m).2 ≤ (W l).1*(W m).2+(W m).1*(W l).2 := by exact_mod_cast tooHigh
    nlinarith only [highCast,eqlo,mul_lt_mul_of_pos_right la dq,mul_lt_mul_of_pos_right lb dp]
  · have lowCast : (N:ℝ)*((W l).1*(W m).2+(W m).1*(W l).2)+(W l).2+(W m).2 <
        N*(2*(W l).2*(W m).2) := by exact_mod_cast tooLow
    nlinarith only [lowCast,eqhi,mul_le_mul_of_nonneg_right ua dq.le,mul_le_mul_of_nonneg_right ub dp.le]

/-- A finite exclusion certificate when 2 and 3 belong to the same part. -/
def H1 : Prop :=
  let W := fun (l : List ℕ) => l.foldl
    (fun (z : ℕ × ℕ) d => (z.1*d+1,z.2*d)) (0,1)
  ∃ N ≥ 3, ∀ l m : List ℕ, l.Pairwise (· < ·) → m.Pairwise (· < ·) →
    (∀ x, x ∈ l → x ∉ m) → (∀ x, (x ∈ l ∨ x ∈ m) ↔ 0 < x ∧ x ≤ N) →
    (2 ∈ l ↔ 3 ∈ l) →
    let A := W l
    let B := W m
    let s := A.1*B.2+B.1*A.2
    2*A.2*B.2 ≤ s ∨ N*s+A.2+B.2 < N*(2*A.2*B.2)

/-- A finite exclusion certificate when 2 and 3 belong to different parts. -/
def H2 : Prop :=
  let W := fun (l : List ℕ) => l.foldl
    (fun (z : ℕ × ℕ) d => (z.1*d+1,z.2*d)) (0,1)
  ∃ N ≥ 3, ∀ l m : List ℕ, l.Pairwise (· < ·) → m.Pairwise (· < ·) →
    (∀ x, x ∈ l → x ∉ m) → (∀ x, (x ∈ l ∨ x ∈ m) ↔ 0 < x ∧ x ≤ N) →
    ¬ (2 ∈ l ↔ 3 ∈ l) →
    let A := W l
    let B := W m
    let s := A.1*B.2+B.1*A.2
    2*A.2*B.2 ≤ s ∨ N*s+A.2+B.2 < N*(2*A.2*B.2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227569.main := by
  intro same different
  rintro ⟨a,b,ha,hb,dis,cov,eq⟩
  let W := fun (l : List ℕ) => l.foldl (fun (z : ℕ × ℕ) d => (z.1*d+1,z.2*d)) (0,1)
  have append (l : List ℕ) (d : ℕ) : W (l++[d]) = ((W l).1*d+1,(W l).2*d) := by
    simp [W,List.foldl_append]
  by_cases h : 2 ∈ Set.range a ↔ 3 ∈ Set.range a
  · apply exclude True W rfl append _ a b ha hb dis cov (by simp only [iff_true];exact h) eq
    simpa only [H1,W,iff_true] using same
  · apply exclude False W rfl append _ a b ha hb dis cov (by simp only [iff_false];exact h) eq
    simpa only [H2,W,iff_false] using different

/-- An infinite surviving branch cannot eventually put every digit in one part.
In that situation u (the fixed other product) stays constant, v is multiplied
by n+1, and the positive integer residual e is multiplied by n+1 and reduced
by u. Eventually e outgrows the permitted interval. -/
lemma no_constant_tail (B u : ℕ) (v e : ℕ → ℕ)
    (positive : ∀ n ≥ B, 0 < e n)
    (upper : ∀ n ≥ B, n*e n ≤ u+v n)
    (weight : ∀ n ≥ B, v (n+1) = (n+1)*v n)
    (residual : ∀ n ≥ B, e (n+1)+u = (n+1)*e n) : False := by
  let k := B+2*u+2
  have bk : B ≤ k := by dsimp [k];omega
  have first : u+1 ≤ e (k+1) := by
    have h := residual k bk
    have lo := Nat.mul_le_mul_left (k+1) (positive k bk)
    dsimp [k] at *
    omega
  let t := k+1
  have inv (n : ℕ) (h : t ≤ n) : v n + v t*u ≤ v t*e n := by
    induction n, h using Nat.le_induction with
    | base =>
      have h := Nat.mul_le_mul_left (v t) first
      change v t + v t*u ≤ v t*e (k+1)
      nlinarith only [h]
    | succ n hn ih =>
      have b : B ≤ n := by dsimp [t] at hn;omega
      have h := Nat.mul_le_mul_left (n+1) ih
      have j := congrArg (fun x => v t*x) (residual n b)
      have two := Nat.mul_le_mul_right (v t*u) (show 2 ≤ n+1 by dsimp [t,k] at hn;omega)
      rw [weight n b]
      nlinarith only [h,j,two]
  let z := t+v t+u+2
  have tz : t ≤ z := by dsimp [z];omega
  have bz : B ≤ z := by dsimp [t] at tz;omega
  have lim := upper z bz
  have i := inv z tz
  have gap := Nat.mul_le_mul_right (e z) (show v t+u+1 ≤ z by dsimp [z];omega)
  have tail := Nat.mul_le_mul_left (u+1) (positive z bz)
  nlinarith only [lim,i,gap,tail,Nat.zero_le (v t*u)]

/-- Appending one digit changes the scaled deficit by a single multiplication
and subtraction. Interchanging the two parts gives the other transition. -/
lemma deficit_step (p q u v k : ℤ) :
    2*(k*p)*q - ((k*u+1)*q+v*(k*p)) = k*(2*p*q-(u*q+v*p))-q := by ring

/-- A child which survives the upper and lower tests has a surviving parent. -/
lemma parent_survives {e e' u v n : ℕ} (pos : 0 < e')
    (step : e'+u=(n+1)*e) (upper : (n+1)*e' ≤ u+(n+1)*v) :
    0 < e ∧ n*e ≤ u+v := by
  constructor
  · by_contra! zero
    simp [Nat.eq_zero_of_le_zero zero] at step
    omega
  · by_contra! miss
    have scaled := Nat.mul_le_mul_left (n+1) (show u+v+1 ≤ n*e from miss)
    have link := congrArg (fun x => (n+1)*x) step
    nlinarith only [scaled,link,upper,step,Nat.zero_le (n*e'),Nat.zero_le e']

/-- There are 24 surviving labeled partitions through level 64. The two
labels are distinguished and the placement of 1 is counted. The filter
computes the two integer inequalities of the finite tests above. -/
theorem count_at_64 :
    let kids := fun (n : ℕ) (s : ℕ × ℕ × ℕ) =>
      let (u,v,e) := s
      [(u,n*v,n*e-u),(n*u,v,n*e-v)].filter
        (fun (x,y,r) => decide (0 < r ∧ n*r ≤ x+y))
    let states := (List.range' 1 64).foldl
      (fun l n => l.flatMap (kids n)) [(1,1,2)]
    states.length = 24 := by decide

/-- For a fixed pair of infinite increasing sequences, survival at every
cutoff suffices for equality. Both the actual total and the tested total
lie in the same interval of width at most 2/N. -/
lemma survival_forces_equality (W : List ℕ → ℕ × ℕ) (empty : W [] = (0,1))
    (append : ∀ l d, W (l++[d]) = ((W l).1*d+1,(W l).2*d))
    (a b : ℕ → ℕ) (ha : StrictMono a) (hb : StrictMono b)
    (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i)
    (survives : ∀ N ≥ 1, ∀ l m : List ℕ, l.Pairwise (· < ·) → m.Pairwise (· < ·) →
      (∀ x, x ∈ l ↔ x ∈ Set.range a ∧ x ≤ N) →
      (∀ x, x ∈ m ↔ x ∈ Set.range b ∧ x ≤ N) →
      let A := W l
      let B := W m
      let s := A.1*B.2+B.1*A.2
      s < 2*A.2*B.2 ∧ N*(2*A.2*B.2) ≤ N*s+A.2+B.2) :
    F a + F b = 2 := by
  by_contra ne
  let gap := |F a + F b - 2|
  have gp : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨k,hk⟩ := exists_nat_gt (2/gap)
  have large := (div_lt_iff₀ gp).mp hk
  have hk' : 0 < k := by
    by_contra! zero
    have : k=0 := by omega
    simp [this] at large
    linarith
  obtain ⟨l,hl,ml,pl,la,ua⟩ := prefix_data W empty append a ha pa k hk'
  obtain ⟨m,hm,mm,pm,lb,ub⟩ := prefix_data W empty append b hb pb k hk'
  obtain ⟨low,up⟩ := survives k hk' l m hl hm ml mm
  let p : ℝ := (W l).2
  let q : ℝ := (W m).2
  let s : ℝ := (W l).1*q+(W m).1*p
  have op : 1 ≤ p := by dsimp [p]; exact_mod_cast (show 1 ≤ (W l).2 by omega)
  have oq : 1 ≤ q := by dsimp [q]; exact_mod_cast (show 1 ≤ (W m).2 by omega)
  have pp : 0 < p := by linarith
  have pq : 0 < q := by linarith
  have lo : s < 2*p*q := by dsimp [s,p,q];exact_mod_cast low
  have hi : (k:ℝ)*(2*p*q) ≤ k*s+p+q := by dsimp [s,p,q];exact_mod_cast up
  have realLo : s < p*q*(F a+F b) := by
    change _ < p*F a at la
    change _ < q*F b at lb
    dsimp [s]
    nlinarith only [mul_lt_mul_of_pos_right la pq,mul_lt_mul_of_pos_right lb pp]
  have realHi : (k:ℝ)*(p*q*(F a+F b)) ≤ k*s+p+q := by
    change (k:ℝ)*p*F a ≤ _ at ua
    change (k:ℝ)*q*F b ≤ _ at ub
    dsimp [s]
    nlinarith only [mul_le_mul_of_nonneg_right ua pq.le,mul_le_mul_of_nonneg_right ub pp.le]
  have kpos : 0 < (k:ℝ) := by exact_mod_cast hk'
  have wt : p+q ≤ 2*(p*q) := by
    nlinarith only [mul_le_mul_of_nonneg_left oq pp.le,mul_le_mul_of_nonneg_right op pq.le]
  have incompat := mul_lt_mul_of_pos_right large (mul_pos pp pq)
  dsimp [gap] at incompat
  rcases le_or_gt 0 (F a+F b-2) with h|h
  · rw [abs_of_nonneg h] at incompat
    nlinarith only [incompat,realHi,mul_lt_mul_of_pos_left lo kpos,wt]
  · rw [abs_of_neg h] at incompat
    nlinarith only [incompat,hi,mul_lt_mul_of_pos_left realLo kpos,wt]

/-- A prefix-closed binary search has an infinite surviving coloring whenever
there is a surviving coloring at each finite level. -/
lemma compact_path (P : ℕ → (ℕ → Bool) → Prop)
    (finite_test : ∀ n f g, (∀ i ≤ n, f i = g i) → P n f → P n g)
    (shorten : ∀ n f, P (n+1) f → P n f)
    (nonempty : ∀ n, ∃ f, P n f) : ∃ f, ∀ n, P n f := by
  classical
  choose words good using nonempty
  obtain ⟨f,φ,inc,lim⟩ := CompactSpace.tendsto_subseq words
  refine ⟨f,fun n => ?_⟩
  have cut (i : ℕ) : ∀ᶠ k in Filter.atTop, words (φ k) i = f i := by
    have h := lim.apply_nhds i
    rw [nhds_discrete] at h
    exact h.eventually (p := fun x => x = f i) (Filter.eventually_pure.mpr rfl)
  have agree := (Filter.eventually_all_finset (Finset.range (n+1))).mpr (fun i _ => cut i)
  obtain ⟨k,hk,h⟩ := ((Filter.eventually_ge_atTop n).and agree).exists
  have shorter (j : ℕ) (hj : n ≤ j) : ∀ g, P j g → P n g := by
    induction j, hj using Nat.le_induction with
    | base => exact fun _ p => p
    | succ j _ ih => exact fun g p => ih g (shorten j g p)
  exact finite_test n (words (φ k)) f (fun i hi => h i (Finset.mem_range.mpr (by omega)))
    (shorter (φ k) (le_trans hk (inc.id_le k)) _ (good _))

/-- Recover the two complementary sequences from a coloring with both colors
unbounded. If all of its prefixes survive, their Engel sums total exactly 2. -/
lemma realize_coloring (f : ℕ → Bool)
    (both : ∀ c : Bool, Set.Infinite {x : ℕ | 0<x ∧ f x = c})
    (W : List ℕ → ℕ × ℕ) (empty : W [] = (0,1))
    (append : ∀ l d, W (l++[d]) = ((W l).1*d+1,(W l).2*d))
    (survives : ∀ N ≥ 1,
      let nums := List.range' 1 N
      let A := W (nums.filter f)
      let B := W (nums.filter (fun i => !(f i)))
      let s := A.1*B.2+B.1*A.2
      s < 2*A.2*B.2 ∧ N*(2*A.2*B.2) ≤ N*s+A.2+B.2) :
    ¬ (type_of% @OMA.S_oeis_a227569.main) := by
  classical
  let seq := fun c : Bool => Nat.nth (fun x : ℕ => 0<x ∧ f x = c)
  have inc (c : Bool) : StrictMono (seq c) := Nat.nth_strictMono (both c)
  have spec (c : Bool) (x : ℕ) : x ∈ Set.range (seq c) ↔ 0<x ∧ f x=c := by
    rw [show Set.range (seq c) = _ from Nat.range_nth_of_infinite (both c)];rfl
  have pos (c : Bool) (i : ℕ) : 0 < seq c i := ((spec c _).mp ⟨i,rfl⟩).1
  intro no
  apply no
  refine ⟨seq true,seq false,inc true,inc false,?_,?_,?_⟩
  · apply Set.disjoint_left.mpr
    intro x h j
    have t := ((spec _ x).mp h).2
    have b := ((spec _ x).mp j).2
    simp_all
  · ext x
    change (x ∈ Set.range (seq true) ∨ x ∈ Set.range (seq false)) ↔ 0<x
    rw [spec,spec];cases f x <;> simp
  · apply survival_forces_equality W empty append _ _ (inc true) (inc false) (pos true) (pos false)
    intro N hn l m hl hm ml mm
    have ids (c : Bool) (xs : List ℕ) (sorted : xs.Pairwise (· < ·))
        (mem : ∀ x, x ∈ xs ↔ x ∈ Set.range (seq c) ∧ x ≤ N) :
        xs = (List.range' 1 N).filter (fun i => decide (f i=c)) := by
      apply sorted.eq_of_mem_iff ((List.pairwise_lt_range' (s:=1) (n:=N) 1).filter _)
      intro x
      rw [mem,spec]
      simp only [List.mem_filter,decide_eq_true_eq,List.mem_range'_1]
      constructor <;> rintro ⟨⟨h1,h2⟩,h3⟩ <;> exact ⟨⟨by omega,by first | assumption | omega⟩,by first | assumption | omega⟩
    have el := ids true l hl ml
    have em := ids false m hm mm
    simp only [Bool.decide_eq_true,Bool.decide_eq_false] at el em
    rw [el,em]
    exact survives N hn

lemma shorter_words (n p q u v : ℕ)
    (child : (u*(n+1)+1)*q+v*(p*(n+1)) < 2*(p*(n+1))*q ∧
      (n+1)*(2*(p*(n+1))*q) ≤
        (n+1)*((u*(n+1)+1)*q+v*(p*(n+1)))+p*(n+1)+q) :
    u*q+v*p < 2*p*q ∧ n*(2*p*q) ≤ n*(u*q+v*p)+p+q := by
  let a := u*q+v*p
  let b := 2*p*q
  have one : (n+1)*a+q < (n+1)*b := by dsimp [a,b];nlinarith only [child.1]
  have two : (n+1)*((n+1)*b) ≤ (n+1)*((n+1)*a+q)+(n+1)*p+q := by
    dsimp [a,b];nlinarith only [child.2]
  have lt : a < b := by
    by_contra! h
    have := Nat.mul_le_mul_left (n+1) h
    omega
  let e := b-a
  let c := (n+1)*b-((n+1)*a+q)
  have old : e+a=b := Nat.sub_add_cancel lt.le
  have newE : c+((n+1)*a+q)=(n+1)*b := Nat.sub_add_cancel one.le
  have cp : 0<c := Nat.sub_pos_of_lt one
  have stepE : c+q=(n+1)*e := by
    nlinarith only [newE,congrArg (fun z => (n+1)*z) old]
  have test : (n+1)*c ≤ q+(n+1)*p := by
    nlinarith only [two,congrArg (fun z => (n+1)*z) newE]
  have parent := (parent_survives cp stepE test).2
  exact ⟨lt,by change n*b ≤ n*a+p+q; nlinarith only [parent,congrArg (fun z => n*z) old]⟩

private lemma frozen_part (B : ℕ) (a b : ℕ → ℕ × ℕ)
    (run : ∀ n ≥ B, a (n+1) = ((a n).1*(n+1)+1,(a n).2*(n+1)) ∧ b (n+1)=b n)
    (live : ∀ n ≥ B, let s := (a n).1*(b n).2+(b n).1*(a n).2
      s < 2*(a n).2*(b n).2 ∧ n*(2*(a n).2*(b n).2) ≤ n*s+(a n).2+(b n).2) : False := by
  let d (n : ℕ) := 2*(a n).2*(b n).2
  let s (n : ℕ) := (a n).1*(b n).2+(b n).1*(a n).2
  let e (n : ℕ) := d n-s n
  have same (n : ℕ) (h : B ≤ n) : b n = b B := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (run n hn).2.trans ih
  have eq (n : ℕ) (h : B ≤ n) : e n + s n = d n := Nat.sub_add_cancel (live n h).1.le
  apply no_constant_tail B (b B).2 (fun n => (a n).2) e
  · exact fun n h => Nat.sub_pos_of_lt (live n h).1
  · intro n h
    have ub : n*d n ≤ n*s n+(a n).2+(b n).2 := (live n h).2
    rw [same n h] at ub
    nlinarith only [ub,congrArg (fun z => n*z) (eq n h)]
  · intro n h
    rw [(run n h).1];simp [mul_comm]
  · intro n h
    have cur := congrArg (fun z => (n+1)*z) (eq n h)
    have nxt := eq (n+1) (by omega)
    dsimp only [s,d] at cur nxt
    rw [(run n h).1,(run n h).2] at nxt
    rw [←same n h]
    dsimp only at nxt cur
    nlinarith only [nxt,cur]

/-- Cofinal survival of finite levels produces an actual counterexample. -/
lemma survivor_from_levels (W : List ℕ → ℕ × ℕ) (empty : W [] = (0,1))
    (append : ∀ l d, W (l++[d]) = ((W l).1*d+1,(W l).2*d))
    (levels : ∀ k : ℕ, ∃ N ≥ k, ∃ f : ℕ → Bool,
      let nums := List.range' 1 N
      let A := W (nums.filter f)
      let B := W (nums.filter (fun i => !(f i)))
      let s := A.1*B.2+B.1*A.2
      s < 2*A.2*B.2 ∧ N*(2*A.2*B.2) ≤ N*s+A.2+B.2) :
    ¬ (type_of% @OMA.S_oeis_a227569.main) := by
  classical
  let word (f : ℕ → Bool) (n : ℕ) := W ((List.range' 1 n).filter f)
  let flip (f : ℕ → Bool) := fun i => !(f i)
  let good (n : ℕ) (A B : ℕ × ℕ) := A.1*B.2+B.1*A.2 < 2*A.2*B.2 ∧
    n*(2*A.2*B.2) ≤ n*(A.1*B.2+B.1*A.2)+A.2+B.2
  let P := fun n f => good n (word f n) (word (flip f) n)
  have symm (n A B) : good n A B → good n B A := by
    dsimp [good]
    rcases A with ⟨u,p⟩
    rcases B with ⟨v,q⟩
    simp only
    rintro ⟨lo,hi⟩
    exact ⟨by nlinarith only [lo],by nlinarith only [hi]⟩
  have upd (f : ℕ → Bool) (n : ℕ) : word f (n+1) =
      if f (n+1) then ((word f n).1*(n+1)+1,(word f n).2*(n+1)) else word f n := by
    dsimp only [word]
    rw [List.range'_concat,List.filter_append]
    simp only [one_mul,Nat.add_comm 1 n]
    cases h : f (n+1) <;> simp [h,append]
  have shorten (n f) : P (n+1) f → P n f := by
    dsimp only [P]
    rw [upd f,upd (flip f)]
    cases h : f (n+1) with
    | false =>
      simp only [flip,h,Bool.not_false,Bool.false_eq_true,if_false,if_true]
      intro child
      exact symm n _ _ (shorter_words n _ _ _ _ (symm (n+1) _ _ child))
    | true =>
      simp only [flip,h,Bool.not_true,Bool.false_eq_true,if_false,if_true]
      exact shorter_words n _ _ _ _
  have loc (n f g) (eq : ∀ i ≤ n, f i = g i) : word f n = word g n := by
    apply congrArg W
    apply List.filter_congr
    intro i hi
    obtain ⟨_,lt⟩ := List.mem_range'_1.mp hi
    exact eq _ (by omega)
  obtain ⟨f,path⟩ := compact_path P (fun n f g e h => by
    change good n _ _ at h ⊢
    rwa [←loc n f g e,←loc n (flip f) (flip g) (fun i hi => congrArg Bool.not (e i hi))])
    shorten (fun k => by
      obtain ⟨n,kn,g,h⟩ := levels k
      refine ⟨g,?_⟩
      change P n g at h
      induction n, kn using Nat.le_induction with
      | base => exact h
      | succ n _ ih => exact ih (shorten n g h))
  apply realize_coloring f _ W empty append (fun n _ => path n)
  intro c
  by_contra fin
  obtain ⟨B,bound⟩ := (Set.not_infinite.mp fin).bddAbove
  have absent (n : ℕ) (hn : B ≤ n) : f (n+1) ≠ c := by
    intro eq
    have h := bound (show n+1 ∈ {x : ℕ | 0<x ∧ f x=c} from ⟨by omega,eq⟩)
    omega
  cases c with
  | false =>
    apply frozen_part B (word f) (word (flip f)) _ (fun n _ => path n)
    intro n hn
    have h : f (n+1) = true := by simpa using absent n hn
    rw [upd f,upd (flip f)]
    simp [flip,h]
  | true =>
    apply frozen_part B (word (flip f)) (word f) _ (fun n _ => symm n _ _ (path n))
    intro n hn
    have h : f (n+1) = false := by simpa using absent n hn
    rw [upd f,upd (flip f)]
    simp [flip,h]

/-- If the conjecture holds, a single finite level excludes every partition.
In particular the two finite exclusions in this reduction are necessary. -/
lemma uniform_certificate (W : List ℕ → ℕ × ℕ) (empty : W [] = (0,1))
    (append : ∀ l d, W (l++[d]) = ((W l).1*d+1,(W l).2*d))
    (no : type_of% @OMA.S_oeis_a227569.main) :
    ∃ N ≥ 3, ∀ l m : List ℕ, l.Pairwise (· < ·) → m.Pairwise (· < ·) →
      (∀ x, x ∈ l → x ∉ m) → (∀ x, (x ∈ l ∨ x ∈ m) ↔ 0 < x ∧ x ≤ N) →
      let A := W l
      let B := W m
      let s := A.1*B.2+B.1*A.2
      2*A.2*B.2 ≤ s ∨ N*s+A.2+B.2 < N*(2*A.2*B.2) := by
  classical
  by_contra! all
  apply survivor_from_levels W empty append _ no
  intro k
  let N := max k 3
  obtain ⟨l,m,hl,hm,dis,cov,h⟩ := all N (le_max_right ..)
  let f (i : ℕ) := decide (i ∈ l)
  let nums := List.range' 1 N
  have rng (x : ℕ) : x ∈ nums ↔ 0 < x ∧ x ≤ N := by
    rw [List.mem_range'_1];omega
  have srt : nums.Pairwise (· < ·) := List.pairwise_lt_range' 1
  have left : l = nums.filter f := by
    apply hl.eq_of_mem_iff (srt.filter f)
    intro x
    simp only [List.mem_filter,rng,f,decide_eq_true_eq]
    exact ⟨fun h => ⟨(cov x).mp (Or.inl h),h⟩,fun h => h.2⟩
  have right : m = nums.filter (fun i => !(f i)) := by
    apply hm.eq_of_mem_iff (srt.filter _)
    intro x
    simp only [List.mem_filter,rng,f,Bool.not_eq_true',decide_eq_false_iff_not]
    constructor
    · intro xm
      exact ⟨(cov x).mp (Or.inr xm),fun xl => dis x xl xm⟩
    · rintro ⟨hx,xl⟩
      exact ((cov x).mpr hx).resolve_left xl
  refine ⟨N,le_max_left ..,f,?_⟩
  dsimp only at h ⊢
  push Not at h
  rw [left,right] at h
  exact h

theorem converse (no : type_of% @OMA.S_oeis_a227569.main) : H1 ∧ H2 := by
  let W := fun (l : List ℕ) => l.foldl (fun (z : ℕ × ℕ) d => (z.1*d+1,z.2*d)) (0,1)
  have app (l : List ℕ) (d : ℕ) : W (l++[d]) = ((W l).1*d+1,(W l).2*d) := by
    simp [W,List.foldl_append]
  obtain ⟨N,hn,test⟩ := uniform_certificate W rfl app no
  exact ⟨⟨N,hn,fun l m hl hm dis cov _ => test l m hl hm dis cov⟩,
    ⟨N,hn,fun l m hl hm dis cov _ => test l m hl hm dis cov⟩⟩

/-- The original conjecture is equivalent to the two finite exclusion tests. -/
theorem finite_criterion : (type_of% @OMA.S_oeis_a227569.main) ↔ H1 ∧ H2 :=
  ⟨converse, fun ⟨h₁,h₂⟩ => main h₁ h₂⟩

end OMA.R_oeis_a227569_R1
