import OMAStatements.S_mo_342213
import Mathlib

/-!
The counterexample is a central extension of the plane by the dyadic solenoid.
Its proper left-invariant metric comes from an explicit gauge. Every loop is
null-homotopic, but the first circle coordinate has no continuous real lift.
Uniformly continuous circle maps do lift because horizontal commutators bound
the growth of a real lift along the dense central line. A compact factor would
make its circle maps uniformly continuous, which is incompatible with these
two lifting properties.
-/

open Set Filter Metric Topology TopologicalSpace

namespace SolenoidalGroup

noncomputable section

abbrev Circle := AddCircle (1 : ℝ)

abbrev Coordinates := ℕ → Circle

def weight (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ i

lemma weight_pos (i : ℕ) : 0 < weight i := by unfold weight; positivity

lemma weight_le_one (i : ℕ) : weight i ≤ 1 := by
  unfold weight
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma weight_antitone : Antitone weight :=
  pow_right_anti₀ (by norm_num) (by norm_num)

lemma exists_small_weight {ε : ℝ} (h : 0 < ε) : ∃ n, weight n < ε :=
  exists_pow_lt_of_lt_one h (by norm_num)

lemma circle_dist_le_one (z w : Circle) : dist z w ≤ 1 := by
  rw [dist_eq_norm]
  exact (AddCircle.norm_le_half_period 1 (by norm_num)).trans (by norm_num)

def coordinateDist (x y : Coordinates) : ℝ :=
  ⨆ i : ℕ, weight i * dist (x i) (y i)

private lemma bounded_terms (x y : Coordinates) :
    BddAbove (range fun i ↦ weight i * dist (x i) (y i)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (mul_le_mul_of_nonneg_left (circle_dist_le_one _ _) (weight_pos i).le).trans
    (by simpa using weight_le_one i)

lemma term_le (x y : Coordinates) (i : ℕ) : weight i * dist (x i) (y i) ≤ coordinateDist x y :=
  le_ciSup (bounded_terms x y) i

private lemma coordinateDist_self (x : Coordinates) : coordinateDist x x = 0 := by
  simp [coordinateDist]

private lemma coordinateDist_comm (x y : Coordinates) : coordinateDist x y = coordinateDist y x := by
  unfold coordinateDist
  congr 1
  funext i
  rw [dist_comm]

private lemma coordinateDist_triangle (x y z : Coordinates) :
    coordinateDist x z ≤ coordinateDist x y + coordinateDist y z := by
  refine ciSup_le fun i ↦ ?_
  calc
    _ ≤ weight i * (dist (x i) (y i) + dist (y i) (z i)) :=
      mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (weight_pos i).le
    _ ≤ _ := by rw [mul_add]; exact add_le_add (term_le _ _ _) (term_le _ _ _)

private lemma coordinateDist_separates (x y : Coordinates) (h : coordinateDist x y = 0) : x = y := by
  funext i
  apply eq_of_dist_eq_zero
  have hh := term_le x y i
  rw [h] at hh
  by_contra hn
  exact (not_lt_of_ge hh) (mul_pos (weight_pos i) (lt_of_le_of_ne dist_nonneg (Ne.symm hn)))

private lemma coordinateDist_add (a x y : Coordinates) :
    coordinateDist (x + a) (y + a) = coordinateDist x y := by
  simp [coordinateDist, dist_add_right]

private lemma tail_term (x y : Coordinates) {i N : ℕ} (hi : N ≤ i) :
    weight i * dist (x i) (y i) ≤ weight N := by
  calc
    _ ≤ weight i * 1 := mul_le_mul_of_nonneg_left (circle_dist_le_one _ _) (weight_pos i).le
    _ ≤ _ := by rw [mul_one]; exact weight_antitone hi

private lemma coordinateBall_open (x : Coordinates) (ε : ℝ) :
    IsOpen {y | coordinateDist x y < ε} := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  change coordinateDist x y < ε at hy
  let δ := (ε - coordinateDist x y) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨N, hN⟩ := exists_small_weight hδ
  let U (i : ℕ) := Metric.ball (y i) δ
  let L := (↑(Finset.range N) : Set ℕ).pi U
  have hopen : IsOpen L := isOpen_set_pi (Finset.range N).finite_toSet (fun _ _ ↦ isOpen_ball)
  have hmem : y ∈ L := fun _ _ ↦ mem_ball_self hδ
  refine Filter.mem_of_superset (hopen.mem_nhds hmem) fun z hz ↦ ?_
  have hzy : coordinateDist y z ≤ δ := by
    refine ciSup_le fun i ↦ ?_
    by_cases hi : i < N
    · have H : dist (z i) (y i) < δ := hz i (Finset.mem_range.mpr hi)
      calc
        _ ≤ 1 * dist (y i) (z i) := mul_le_mul_of_nonneg_right (weight_le_one i) dist_nonneg
        _ ≤ _ := by rw [one_mul, dist_comm]; exact H.le
    · exact (tail_term _ _ (Nat.le_of_not_gt hi)).trans hN.le
  change coordinateDist x z < ε
  have htri := coordinateDist_triangle x y z
  dsimp [δ] at hzy
  linarith

private theorem coordinate_open_iff (s : Set Coordinates) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, coordinateDist x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨v, ⟨U, F, hU, rfl⟩, hxU, hVs⟩ :
        ∃ v ∈ {S : Set Coordinates | ∃ (U : ℕ → Set Circle) (F : Finset ℕ),
          (∀ i ∈ F, IsOpen (U i)) ∧ S = (F : Set ℕ).pi U}, x ∈ v ∧ v ⊆ s :=
      (isTopologicalBasis_pi fun _ : ℕ ↦ isTopologicalBasis_opens).exists_subset_of_mem_open hx hs
    have each (i : ℕ) : ∃ r > 0, i ∈ F → ball (x i) r ⊆ U i := by
      by_cases h : i ∈ F
      · obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.mp (hU i h) _ (hxU i h)
        exact ⟨r, hr, fun _ ↦ hr'⟩
      · exact ⟨1, by norm_num, fun k ↦ (h k).elim⟩
    choose r hr hxball using each
    have minimum (E : Finset ℕ) : ∃ a > 0, ∀ i ∈ E, a ≤ weight i * r i := by
      induction E using Finset.induction_on with
      | empty => exact ⟨1, by norm_num, by simp⟩
      | @insert i E hi ih =>
        obtain ⟨a, ha, ha'⟩ := ih
        refine ⟨min (weight i * r i) a, lt_min (mul_pos (weight_pos i) (hr i)) ha, ?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ha' k hk)
    obtain ⟨ε, hε, hε'⟩ := minimum F
    refine ⟨ε, hε, fun y hy ↦ hVs ?_⟩
    intro i hi
    apply hxball i hi
    rw [mem_ball, dist_comm]
    apply (mul_lt_mul_iff_right₀ (weight_pos i)).mp
    simpa only [mul_comm] using (term_le x y i).trans_lt (hy.trans_le (hε' i hi))
  · intro h
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨ε, hε, hε'⟩ := h x hx
    exact mem_of_superset ((coordinateBall_open x ε).mem_nhds (by simpa [coordinateDist_self] using hε))
      fun y hy ↦ hε' y hy

abbrev coordinateMetric : MetricSpace Coordinates :=
  let U : UniformSpace Coordinates := inferInstance
  let M := MetricSpace.ofDistTopology coordinateDist coordinateDist_self coordinateDist_comm
    coordinateDist_triangle coordinate_open_iff coordinateDist_separates
  have hC : @CompactSpace Coordinates U.toTopologicalSpace := inferInstance
  @MetricSpace.replaceUniformity Coordinates U M
    ((@nhdsSet_diagonal_eq_uniformity Coordinates U hC).symm.trans
      (@nhdsSet_diagonal_eq_uniformity Coordinates M.toUniformSpace hC))

def dyadic : AddSubgroup Coordinates where
  carrier := {x | ∀ i, x (i + 1) + x (i + 1) = x i}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i
    have hx' : x (i + 1) + x (i + 1) = x i := hx i
    have hy' : y (i + 1) + y (i + 1) = y i := hy i
    change (x (i + 1) + y (i + 1)) + (x (i + 1) + y (i + 1)) = x i + y i
    rw [add_add_add_comm, hx', hy']
  neg_mem' := by
    intro x hx i
    change -(x (i + 1)) + -(x (i + 1)) = -(x i)
    rw [← neg_add, show x (i + 1) + x (i + 1) = x i from hx i]

abbrev Solenoid := dyadic

private instance : MetricSpace Solenoid :=
  @MetricSpace.induced Solenoid Coordinates _ Subtype.val_injective coordinateMetric

lemma solenoid_dist (x y : Solenoid) : dist x y = coordinateDist x.val y.val := rfl

lemma solenoid_dist_add (a x y : Solenoid) : dist (x + a) (y + a) = dist x y :=
  coordinateDist_add a.val x.val y.val

theorem solenoid_closed : IsClosed (dyadic : Set Coordinates) := by
  have eq : (dyadic : Set Coordinates) = ⋂ i : ℕ, {x | x (i + 1) + x (i + 1) = x i} := by
    ext x
    simp [dyadic]
  rw [eq]
  exact isClosed_iInter fun i ↦ isClosed_eq ((continuous_apply _).add (continuous_apply _)) (continuous_apply i)

private instance : CompactSpace Solenoid :=
  isCompact_iff_compactSpace.mp solenoid_closed.isCompact

def centralLine : ℝ →+ Solenoid where
  toFun t := ⟨fun i ↦ ↑(t / (2 : ℝ) ^ i), by
    intro i
    change (↑(t / (2 : ℝ) ^ (i + 1)) : Circle) + ↑(t / (2 : ℝ) ^ (i + 1)) = ↑(t / (2 : ℝ) ^ i)
    rw [← AddCircle.coe_add]
    congr 1
    rw [pow_succ]
    field_simp
    ring⟩
  map_zero' := by ext i; simp
  map_add' := by intro t u; ext i; simp [add_div]

theorem centralLine_apply (t : ℝ) (i : ℕ) : (centralLine t).val i = ↑(t / (2 : ℝ) ^ i) := rfl

theorem centralLine_continuous : Continuous centralLine := by
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ ?_)
  change Continuous (fun t : ℝ ↦ (↑(t / (2 : ℝ) ^ i) : Circle))
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_id.div_const _)

lemma dyadic_levels (x : Solenoid) (i k : ℕ) : (2 ^ k : ℕ) • x.val (i + k) = x.val i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_smul, Nat.add_succ]
    have hh : (2 : ℕ) • x.val (i + k + 1) = x.val (i + k) := by
      rw [two_nsmul]
      exact x.property (i + k)
    rw [hh, ih]

lemma centralLine_injective : Function.Injective centralLine := by
  suffices noKernel : ∀ t, centralLine t = 0 → t = 0 by
    intro t u h
    have hz : centralLine (t - u) = 0 := by rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (noKernel _ hz)
  intro t ht
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (2 * |t|) (by norm_num : (1 : ℝ) < 2)
  have hp : 0 < (2 : ℝ) ^ i := by positivity
  have hsmall : |t / (2 : ℝ) ^ i| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_div, abs_of_pos hp, abs_one, div_le_iff₀ hp]
    linarith
  have hh : (↑(t / (2 : ℝ) ^ i) : Circle) = 0 := by
    simpa [centralLine_apply] using congrArg (fun x : Solenoid ↦ x.val i) ht
  have habs := (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr hsmall
  rw [hh, norm_zero, eq_comm, abs_eq_zero, div_eq_zero_iff] at habs
  exact habs.resolve_right hp.ne'

lemma centralLine_dist_le (t : ℝ) : dist (centralLine t) 0 ≤ |t| := by
  rw [solenoid_dist]
  refine ciSup_le fun i ↦ ?_
  change weight i * dist ((centralLine t).val i) 0 ≤ |t|
  rw [centralLine_apply, dist_zero_right]
  have hquot : ‖(↑(t / (2 : ℝ) ^ i) : Circle)‖ ≤ |t / (2 : ℝ) ^ i| := by
    simpa only [Real.norm_eq_abs] using
      (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ))
        (m := t / (2 : ℝ) ^ i))
  calc
    _ ≤ 1 * ‖(↑(t / (2 : ℝ) ^ i) : Circle)‖ := mul_le_mul_of_nonneg_right (weight_le_one i) (norm_nonneg _)
    _ ≤ _ := by
      rw [one_mul]
      refine hquot.trans ?_
      have den : 1 ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
      rw [abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ i)]
      exact div_le_self (abs_nonneg _) den

theorem centralLine_dense : DenseRange centralLine := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := exists_small_weight hε
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (x.val N)
  let t := (2 : ℝ) ^ N * a
  have hN' : (centralLine t).val N = x.val N := by
    rw [centralLine_apply, show t / (2 : ℝ) ^ N = a by dsimp [t]; field_simp]
    exact ha
  have hmatches (i : ℕ) (hi : i ≤ N) : (centralLine t).val i = x.val i := by
    have hiN : i + (N - i) = N := by omega
    have hleft := dyadic_levels (centralLine t) i (N-i)
    have hright := dyadic_levels x i (N-i)
    rw [hiN, hN'] at hleft
    rw [hiN] at hright
    exact hleft.symm.trans hright
  refine ⟨centralLine t, ⟨t, rfl⟩, ?_⟩
  rw [solenoid_dist]
  refine (ciSup_le (fun i ↦ ?_)).trans_lt hN
  by_cases h : i ≤ N
  · rw [hmatches i h, dist_self, mul_zero]
    exact (weight_pos _).le
  · apply tail_term
    omega

private instance : ConnectedSpace Solenoid := by
  rw [connectedSpace_iff_univ, ← centralLine_dense.closure_range]
  exact (isConnected_range centralLine_continuous).closure

abbrev Vector := ℝ × ℝ

def cross (p q : Vector) : ℝ := (p.1 * q.2 - p.2 * q.1) / 2

@[simp] lemma cross_zero_left (q : Vector) : cross 0 q = 0 := by simp [cross]

@[simp] lemma cross_zero_right (p : Vector) : cross p 0 = 0 := by simp [cross]

@[simp] lemma cross_self (p : Vector) : cross p p = 0 := by simp [cross, mul_comm]

lemma cross_swap (p q : Vector) : cross q p = -cross p q := by simp [cross]; ring

lemma cross_add_left (p q r : Vector) : cross (p + q) r = cross p r + cross q r := by
  simp [cross]; ring

lemma cross_add_right (p q r : Vector) : cross p (q + r) = cross p q + cross p r := by
  simp [cross]; ring

@[simp] lemma cross_neg_left (p q : Vector) : cross (-p) q = -cross p q := by
  simp [cross]; ring

@[simp] lemma cross_neg_right (p q : Vector) : cross p (-q) = -cross p q := by
  simp [cross]; ring

def twist {A : Type*} [AddCommGroup A] (j : ℝ →+ A) (p q : Vector × A) : Vector × A :=
  (p.1 + q.1, p.2 + q.2 + j (cross p.1 q.1))

lemma twist_assoc {A : Type*} [AddCommGroup A] (j : ℝ →+ A) (p q r : Vector × A) :
    twist j (twist j p q) r = twist j p (twist j q r) := by
  apply Prod.ext
  · change (p.1 + q.1) + r.1 = p.1 + (q.1 + r.1)
    exact add_assoc _ _ _
  · simp only [twist, cross_add_left, cross_add_right, map_add]
    abel

@[simp] lemma twist_zero_left {A : Type*} [AddCommGroup A] (j : ℝ →+ A) (p : Vector × A) :
    twist j 0 p = p := by simp [twist]

@[simp] lemma twist_zero_right {A : Type*} [AddCommGroup A] (j : ℝ →+ A) (p : Vector × A) :
    twist j p 0 = p := by simp [twist]

@[simp] lemma twist_neg_left {A : Type*} [AddCommGroup A] (j : ℝ →+ A) (p : Vector × A) :
    twist j (-p) p = 0 := by simp [twist]

@[simp] lemma twist_neg_right {A : Type*} [AddCommGroup A] (j : ℝ →+ A) (p : Vector × A) :
    twist j p (-p) = 0 := by simp [twist]

lemma neg_twist {A : Type*} [AddCommGroup A] (j : ℝ →+ A) (p q : Vector × A) :
    -(twist j p q) = twist j (-q) (-p) := by
  apply Prod.ext
  · change -(p.1 + q.1) = -q.1 + -p.1
    abel
  · simp only [twist, Prod.fst_neg, Prod.snd_neg, cross_neg_left, cross_neg_right, neg_neg,
      cross_swap q.1 p.1, map_neg]
    abel

lemma twist_continuous {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    (j : ℝ →+ A) (hj : Continuous j) : Continuous (fun p : (Vector × A) × (Vector × A) ↦ twist j p.1 p.2) := by
  unfold twist cross
  fun_prop

def horizontal (p : Vector) : ℝ := |p.1| + |p.2|

lemma horizontal_nonneg (p : Vector) : 0 ≤ horizontal p := by unfold horizontal; positivity

lemma horizontal_add (p q : Vector) : horizontal (p + q) ≤ horizontal p + horizontal q := by
  have h₁ := abs_add_le p.1 q.1
  have h₂ := abs_add_le p.2 q.2
  change |p.1 + q.1| + |p.2 + q.2| ≤ horizontal p + horizontal q
  unfold horizontal
  linarith

lemma cross_bound (p q : Vector) : |cross p q| ≤ horizontal p * horizontal q / 2 := by
  unfold cross
  rw [abs_div, abs_two, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
  refine (abs_sub _ _).trans ?_
  simp only [horizontal, abs_mul]
  nlinarith [mul_nonneg (abs_nonneg p.1) (abs_nonneg q.1),
    mul_nonneg (abs_nonneg p.2) (abs_nonneg q.2)]

lemma central_add (a b : Solenoid) : dist (a + b) 0 ≤ dist a 0 + dist b 0 := by
  calc
    _ ≤ dist (a + b) b + dist b 0 := dist_triangle _ _ _
    _ = _ := by congr 1; simpa only [zero_add] using solenoid_dist_add b a 0

abbrev Total := Vector × Solenoid

def gauge (p : Total) : ℝ := max (horizontal p.1) (Real.sqrt (dist p.2 0))

lemma gauge_nonneg (p : Total) : 0 ≤ gauge p := (horizontal_nonneg _).trans (le_max_left _ _)

@[simp] lemma gauge_zero : gauge 0 = 0 := by simp [gauge, horizontal]

lemma gauge_neg (p : Total) : gauge (-p) = gauge p := by
  have h : dist (-p.2) 0 = dist p.2 0 := by
    have h' := solenoid_dist_add p.2 (-p.2) 0
    simpa [dist_comm] using h'.symm
  simp [gauge, horizontal, h]

lemma gauge_separates (p : Total) (hp : gauge p = 0) : p = 0 := by
  have h₁ : horizontal p.1 ≤ 0 := hp ▸ le_max_left _ _
  have h₂ : Real.sqrt (dist p.2 0) ≤ 0 := hp ▸ le_max_right _ _
  have h₃ := Real.sq_sqrt (show 0 ≤ dist p.2 0 by positivity)
  have h₄ := abs_nonneg p.1.1
  have h₅ := abs_nonneg p.1.2
  unfold horizontal at h₁
  apply Prod.ext
  · apply Prod.ext
    · exact abs_eq_zero.mp (by linarith)
    · exact abs_eq_zero.mp (by linarith)
  · apply eq_of_dist_eq_zero
    change dist p.2 (0 : Solenoid) = 0
    have : Real.sqrt (dist p.2 0) = 0 := le_antisymm h₂ (Real.sqrt_nonneg _)
    rw [this] at h₃
    simpa using h₃.symm

private lemma vertical_bound (p q x y z a b w : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxp : Real.sqrt x ≤ p) (hyq : Real.sqrt y ≤ q)
    (hz : z ≤ a * b / 2) (ha : a ≤ p) (hb : b ≤ q) (hb₀ : 0 ≤ b)
    (hw : w ≤ x + y + z) : Real.sqrt w ≤ p + q := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg hp hq, ?_⟩
  have hx' : x ≤ p ^ 2 := by
    rw [← Real.sq_sqrt hx]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hxp _
  have hy' : y ≤ q ^ 2 := by
    rw [← Real.sq_sqrt hy]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hyq _
  have hz' : z ≤ p * q / 2 := hz.trans
    (div_le_div_of_nonneg_right (mul_le_mul ha hb hb₀ hp) (by norm_num))
  exact hw.trans ((add_le_add (add_le_add hx' hy') hz').trans
    (by nlinarith only [mul_nonneg hp hq]))

set_option maxHeartbeats 3000000 in
lemma gauge_triangle (p q : Total) : gauge (twist centralLine p q) ≤ gauge p + gauge q := by
  have hp : horizontal p.1 ≤ gauge p := le_max_left _ _
  have hq : horizontal q.1 ≤ gauge q := le_max_left _ _
  have hp' : (Real.sqrt (dist p.2 0)) ≤ gauge p := le_max_right _ _
  have hq' : (Real.sqrt (dist q.2 0)) ≤ gauge q := le_max_right _ _
  change max (horizontal (p.1 + q.1)) (Real.sqrt (dist (p.2 + q.2 + centralLine (cross p.1 q.1)) 0)) ≤ _
  refine max_le (le_trans (horizontal_add _ _) (add_le_add hp hq)) ?_
  let c : Solenoid := centralLine (cross p.1 q.1)
  have hcentral : dist (p.2 + q.2 + c) 0 ≤ dist p.2 0 + dist q.2 0 + dist c 0 :=
    (central_add (p.2 + q.2) c).trans (add_le_add (central_add p.2 q.2) le_rfl)
  apply vertical_bound (gauge p) (gauge q) (dist p.2 0) (dist q.2 0) (dist c 0)
    (horizontal p.1) (horizontal q.1) (dist (p.2 + q.2 + c) 0)
  exacts [gauge_nonneg p, gauge_nonneg q, dist_nonneg, dist_nonneg, hp', hq',
    (centralLine_dist_le (cross p.1 q.1)).trans (cross_bound p.1 q.1), hp, hq,
    horizontal_nonneg q.1, hcentral]

def twistedDist (p q : Total) : ℝ := gauge (twist centralLine (-p) q)

@[simp] lemma twistedDist_self (p : Total) : twistedDist p p = 0 := by simp [twistedDist]

lemma twistedDist_comm (p q : Total) : twistedDist p q = twistedDist q p := by
  unfold twistedDist
  rw [← gauge_neg (twist centralLine (-p) q), neg_twist, neg_neg]

lemma twistedDist_triangle (p q r : Total) : twistedDist p r ≤ twistedDist p q + twistedDist q r := by
  have h : twist centralLine (twist centralLine (-p) q) (twist centralLine (-q) r) =
      twist centralLine (-p) r := by
    rw [twist_assoc, ← twist_assoc centralLine q (-q) r, twist_neg_right, twist_zero_left]
  simpa [twistedDist, h] using gauge_triangle (twist centralLine (-p) q) (twist centralLine (-q) r)

lemma twistedDist_separates (p q : Total) (h : twistedDist p q = 0) : p = q := by
  have h' := congrArg (twist centralLine p) (gauge_separates _ h)
  simpa only [← twist_assoc, twist_neg_right, twist_zero_left, twist_zero_right] using h'.symm

lemma twistedDist_left (a p q : Total) :
    twistedDist (twist centralLine a p) (twist centralLine a q) = twistedDist p q := by
  unfold twistedDist
  rw [neg_twist, twist_assoc, ← twist_assoc centralLine (-a) a q, twist_neg_left, twist_zero_left]

lemma gauge_continuous : Continuous gauge := by
  unfold gauge horizontal
  fun_prop

private lemma oldDist_le_gauge (p : Total) (hp : gauge p ≤ 1) : dist p 0 ≤ gauge p := by
  simp only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero, max_le_iff]
  have h₁ : horizontal p.1 ≤ gauge p := le_max_left _ _
  have h₂ : Real.sqrt (dist p.2 0) ≤ gauge p := le_max_right _ _
  have h₃ : dist p.2 0 ≤ Real.sqrt (dist p.2 0) := by
    have hsq := Real.sq_sqrt (show 0 ≤ dist p.2 0 by positivity)
    nlinarith [Real.sqrt_nonneg (dist p.2 0), h₂.trans hp]
  exact ⟨⟨(le_add_of_nonneg_right (abs_nonneg _)).trans h₁,
      (le_add_of_nonneg_left (abs_nonneg _)).trans h₁⟩, h₃.trans h₂⟩

private lemma twistedBall_open (p : Total) (ε : ℝ) : IsOpen {q | twistedDist p q < ε} := by
  change IsOpen {q | gauge (twist centralLine (-p) q) < ε}
  have h := twist_continuous centralLine centralLine_continuous
  exact isOpen_lt (gauge_continuous.comp (h.comp (continuous_const.prodMk continuous_id))) continuous_const

private theorem twisted_open_iff (U : Set Total) :
    IsOpen U ↔ ∀ p ∈ U, ∃ ε > 0, ∀ q, twistedDist p q < ε → q ∈ U := by
  constructor
  · intro hU p hp
    let V := {q | twist centralLine p q ∈ U}
    have hV : IsOpen V := hU.preimage ((twist_continuous centralLine centralLine_continuous).comp
      (continuous_const.prodMk continuous_id))
    have hzero : 0 ∈ V := by simpa [V] using hp
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hV 0 hzero
    refine ⟨min δ 1, lt_min hδ (by norm_num), fun q hq ↦ ?_⟩
    let r := twist centralLine (-p) q
    have hr : dist r 0 < δ :=
      (oldDist_le_gauge r (hq.le.trans (min_le_right _ _))).trans_lt (hq.trans_le (min_le_left _ _))
    have hqr : twist centralLine p r ∈ U := hb hr
    simpa [r, ← twist_assoc] using hqr
  · intro h
    rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨ε, hε, hε'⟩ := h p hp
    exact mem_of_superset ((twistedBall_open p ε).mem_nhds (by simpa using hε)) (fun q hq ↦ hε' q hq)

abbrev twistedMetric : MetricSpace Total :=
  MetricSpace.ofDistTopology twistedDist twistedDist_self twistedDist_comm twistedDist_triangle
    twisted_open_iff twistedDist_separates

def G := Total

instance : MetricSpace G := twistedMetric

instance : LocallyCompactSpace G := inferInstanceAs (LocallyCompactSpace Total)

instance : ConnectedSpace G := inferInstanceAs (ConnectedSpace Total)

def pack (p : Total) : G := p

def raw (p : G) : Total := p

lemma continuous_raw : Continuous raw := continuous_id

lemma continuous_pack : Continuous pack := continuous_id

@[simp] lemma raw_pack (p : Total) : raw (pack p) = p := rfl

@[simp] lemma pack_raw (g : G) : pack (raw g) = g := rfl

lemma gdist (p q : G) : dist p q = twistedDist (raw p) (raw q) := rfl

def translate (a : Total) : G ≃ G where
  toFun p := pack (twist centralLine a (raw p))
  invFun p := pack (twist centralLine (-a) (raw p))
  left_inv p := by simp [← twist_assoc]
  right_inv p := by simp [← twist_assoc]

lemma translate_isometry (a : Total) : Isometry (translate a) := by
  apply Isometry.of_dist_eq
  intro p q
  exact twistedDist_left a (raw p) (raw q)

theorem translate_exists (p q : G) : ∃ e : G ≃ G, Isometry e ∧ e p = q := by
  let a := twist centralLine (raw q) (-(raw p))
  refine ⟨translate a, translate_isometry a, ?_⟩
  change pack (twist centralLine (twist centralLine (raw q) (-(raw p))) (raw p)) = q
  rw [twist_assoc, twist_neg_left, twist_zero_right, pack_raw]

theorem circleCover : IsCoveringMap ((↑) : ℝ → Circle) := AddCircle.isCoveringMap_coe 1

def HasRealLift {Y : Type*} [TopologicalSpace Y] (f : Y → Circle) : Prop :=
  ∃ F : C(Y, ℝ), ∀ y, (↑(F y) : Circle) = f y

def circleCoordinate (i : ℕ) (g : G) : Circle := (raw g).2.val i

lemma continuous_circleCoordinate (i : ℕ) : Continuous (circleCoordinate i) :=
  (continuous_apply i).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_raw))

theorem projection_not_liftable : ¬ HasRealLift (circleCoordinate 0) := by
  rintro ⟨F, hF⟩
  let c : C(Solenoid, ℝ) := ⟨fun z ↦ F (pack (0, z)), F.continuous.comp
    (continuous_pack.comp (continuous_const.prodMk continuous_id))⟩
  let lineLift : ℝ → ℝ := fun t ↦ c (centralLine t)
  have hline : ∀ t : ℝ, (↑(lineLift t) : Circle) = ↑t := by
    intro t
    simpa [lineLift, c, circleCoordinate, centralLine_apply] using hF (pack (0, centralLine t))
  have shift (t : ℝ) : lineLift t = t + lineLift 0 := by
    have hsame : ((↑) : ℝ → Circle) ∘ lineLift = ((↑) : ℝ → Circle) ∘ fun t ↦ t + lineLift 0 := by
      funext z
      simp only [Function.comp_apply, hline, AddCircle.coe_add, AddCircle.coe_zero, add_zero]
    have h := circleCover.eq_of_comp_eq (c.continuous.comp centralLine_continuous)
      (continuous_id.add continuous_const) hsame 0 (by simp)
    exact congrFun h t
  obtain ⟨B, hB⟩ := (isCompact_univ.image c.continuous).bddAbove
  have he : lineLift (B - lineLift 0 + 1) ∈ c '' univ := ⟨_, trivial, rfl⟩
  have hh := hB he
  rw [shift] at hh
  linarith

abbrev RealHeisenberg := Vector × ℝ

def realToG (p : RealHeisenberg) : G := pack (p.1, centralLine p.2)

theorem realToG_continuous : Continuous realToG :=
  continuous_pack.comp (continuous_fst.prodMk (centralLine_continuous.comp continuous_snd))

def realAddId : ℝ →+ ℝ := AddMonoidHom.id ℝ

lemma realToG_twist (p q : RealHeisenberg) :
    raw (realToG (twist realAddId p q)) = twist centralLine (raw (realToG p)) (raw (realToG q)) := by
  simp [realToG, twist, realAddId, map_add]

lemma realToG_horizontal_dist (p : RealHeisenberg) (v : Vector) :
    dist (realToG p) (realToG (twist realAddId p (v, 0))) = horizontal v := by
  rw [gdist, realToG_twist, twistedDist, ← twist_assoc, twist_neg_left, twist_zero_left]
  simp [realToG, gauge, max_eq_left (horizontal_nonneg v)]

theorem real_lift_on_heisenberg (f : C(G, Circle)) :
    HasRealLift (f ∘ realToG) := by
  let h : C(RealHeisenberg, Circle) := f.comp ⟨realToG, realToG_continuous⟩
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (h 0)
  obtain ⟨F, ⟨_, hF⟩, _⟩ := circleCover.existsUnique_continuousMap_lifts h 0 t ht
  exact ⟨F, fun p ↦ congrFun hF p⟩

theorem loops_nullhomotopic (p : G) (γ : Path p p) : γ.Homotopic (Path.refl p) := by
  let z (i : ℕ) : C(unitInterval, Circle) :=
    ⟨fun t ↦ circleCoordinate i (γ t) - circleCoordinate i p,
      ((continuous_circleCoordinate i).comp γ.continuous).sub continuous_const⟩
  have z₀ (i : ℕ) : z i 0 = (↑(0 : ℝ) : Circle) := by simp [z]
  let L (i : ℕ) := circleCover.liftPath (z i) 0 (z₀ i)
  have lift_zero (i : ℕ) : L i 0 = 0 := circleCover.liftPath_zero _ _ _
  have lifts (i : ℕ) (t : unitInterval) : (↑(L i t) : Circle) = z i t :=
    congrFun (circleCover.liftPath_lifts _ _ _) t
  have twice (i : ℕ) (t : unitInterval) : 2 * L (i + 1) t = L i t := by
    have heq : ((↑) : ℝ → Circle) ∘ (fun s : unitInterval ↦ 2 * L (i + 1) s) =
        ((↑) : ℝ → Circle) ∘ L i := by
      funext s
      change (↑(2 * L (i + 1) s) : Circle) = ↑(L i s)
      simp only [two_mul, AddCircle.coe_add, lifts]
      change ((raw (γ s)).2.val (i + 1) - (raw p).2.val (i + 1)) +
        ((raw (γ s)).2.val (i + 1) - (raw p).2.val (i + 1)) =
        (raw (γ s)).2.val i - (raw p).2.val i
      rw [sub_add_sub_comm, (raw (γ s)).2.property i, (raw p).2.property i]
    have eqLift := circleCover.eq_of_comp_eq (continuous_const.mul (L (i + 1)).continuous)
      (L i).continuous heq (0 : unitInterval) (by simp [lift_zero])
    exact congrFun eqLift t
  have lift_scaled (i : ℕ) (t : unitInterval) : L 0 t = (2 : ℝ) ^ i * L i t := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mul_assoc, twice, ih]
  have reconstruct (t : unitInterval) : centralLine (L 0 t) = (raw (γ t)).2 - (raw p).2 := by
    apply Subtype.val_injective
    funext i
    rw [centralLine_apply, lift_scaled i t]
    have hp : (2 : ℝ) ^ i ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hp, lifts]
    rfl
  have lift_one : L 0 1 = 0 := by
    apply centralLine_injective
    rw [reconstruct, γ.target, sub_self, map_zero]
  let p₀ : RealHeisenberg := ((raw p).1, 0)
  let γ₀ : Path p₀ p₀ :=
    ⟨⟨fun t ↦ ((raw (γ t)).1, L 0 t),
      (continuous_fst.comp (continuous_raw.comp γ.continuous)).prodMk (L 0).continuous⟩,
      by simp [p₀, lift_zero], by simp [p₀, lift_one]⟩
  let F : C(RealHeisenberg, G) :=
    ⟨fun q ↦ pack (q.1, (raw p).2 + centralLine q.2), continuous_pack.comp
      (continuous_fst.prodMk (continuous_const.add (centralLine_continuous.comp continuous_snd)))⟩
  have hFp : F p₀ = p := by simp [F, p₀]
  have hγ (t : unitInterval) : F (γ₀ t) = γ t := by
    change pack ((raw (γ t)).1, (raw p).2 + centralLine (L 0 t)) = γ t
    rw [reconstruct, add_comm (raw p).2, sub_add_cancel]
    exact pack_raw (γ t)
  have h := (SimplyConnectedSpace.paths_homotopic γ₀ (Path.refl p₀)).map F
  obtain ⟨H⟩ := h
  exact ⟨{
    toHomotopy := ⟨H.toContinuousMap, fun t ↦ (H.apply_zero t).trans (hγ t),
      fun t ↦ (H.apply_one t).trans hFp⟩
    prop' := by intro t s hs; simpa [hFp, hγ] using H.prop t s hs }⟩

lemma horizontal_smul (r : ℝ) (v : Vector) : horizontal (r • v) = |r| * horizontal v := by
  simp [horizontal, abs_mul, mul_add]

lemma collinear_twist (v : Vector) (r s : ℝ) :
    twist realAddId (r • v, 0) (s • v, 0) = ((r + s) • v, 0) := by
  apply Prod.ext
  · exact (add_smul _ _ _).symm
  · simp [twist, cross, realAddId]
    ring

private lemma short_horizontal_step (f : C(G, Circle)) (F : C(RealHeisenberg, ℝ))
    (hF : ∀ p, (↑(F p) : Circle) = f (realToG p)) {δ : ℝ}
    (hf : ∀ p q : G, dist p q < δ → dist (f p) (f q) < 1/4)
    (p : RealHeisenberg) (v : Vector) (hv : horizontal v < δ) :
    dist (F (twist realAddId p (v, 0))) (F p) ≤ 1/4 := by
  let diff (r : ℝ) := F (twist realAddId p (r • v, 0)) - F p
  have diff_cont : Continuous diff := F.continuous.comp
    ((twist_continuous realAddId continuous_id).comp
      (continuous_const.prodMk ((continuous_id.smul continuous_const).prodMk continuous_const))) |>.sub continuous_const
  have hzero : diff 0 = 0 := by
    simp only [diff, zero_smul]
    change F (twist realAddId p 0) - F p = 0
    rw [twist_zero_right, sub_self]
  have hone : diff 1 = F (twist realAddId p (v, 0)) - F p := by simp [diff]
  have small (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ‖(↑(diff r) : Circle)‖ < 1/4 := by
    rw [show (↑(diff r) : Circle) = f (realToG (twist realAddId p (r • v, 0))) - f (realToG p) by
      simp [diff, hF], ← dist_eq_norm, dist_comm]
    apply hf
    rw [realToG_horizontal_dist, horizontal_smul, abs_of_nonneg hr.1]
    calc
      _ ≤ 1 * horizontal v := mul_le_mul_of_nonneg_right hr.2 (horizontal_nonneg _)
      _ < _ := by simpa using hv
  have norm_interior (r : ℝ) (hr : |r| = 1/4) : ‖(↑r : Circle)‖ = 1/4 := by
    rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by rw [hr]; norm_num), hr]
  rw [Real.dist_eq, ← hone, abs_le]
  constructor
  · by_contra! h
    have hmem : (-1/4 : ℝ) ∈ Icc (diff 1) (diff 0) := by rw [hzero]; constructor <;> linarith
    obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) diff_cont.continuousOn hmem
    have contradict := small r hr
    rw [hr', norm_interior _ (by norm_num)] at contradict
    exact (lt_irrefl _) contradict
  · by_contra! h
    have hmem : (1/4 : ℝ) ∈ Icc (diff 0) (diff 1) := by rw [hzero]; constructor <;> linarith
    obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) diff_cont.continuousOn hmem
    have contradict := small r hr
    rw [hr', norm_interior _ (by norm_num)] at contradict
    exact (lt_irrefl _) contradict

lemma horizontal_iterate (F : RealHeisenberg → ℝ) (v : Vector) (B : ℝ)
    (hB : ∀ p, dist (F (twist realAddId p (v, 0))) (F p) ≤ B)
    (p : RealHeisenberg) (n : ℕ) :
    dist (F (twist realAddId p ((n : ℝ) • v, 0))) (F p) ≤ (n : ℝ) * B := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_smul, zero_mul]
    change dist (F (twist realAddId p 0)) (F p) ≤ 0
    rw [twist_zero_right, dist_self]
  | succ n ih =>
    let q := twist realAddId p ((n : ℝ) • v, 0)
    have hq : twist realAddId q (v, 0) = twist realAddId p ((n.succ : ℝ) • v, 0) := by
      calc
        _ = twist realAddId q ((1 : ℝ) • v, 0) := by rw [one_smul]
        _ = _ := by unfold q; rw [twist_assoc, collinear_twist, Nat.cast_succ]
    have h := (dist_triangle (F (twist realAddId q (v, 0))) (F q) (F p)).trans
      (add_le_add (hB q) ih)
    rw [hq] at h
    simpa [Nat.cast_succ, add_mul, add_comm] using h

private theorem fixed_horizontal_bound (f : C(G, Circle)) (hf : UniformContinuous f)
    (F : C(RealHeisenberg, ℝ)) (hF : ∀ p, (↑(F p) : Circle) = f (realToG p)) (v : Vector) :
    ∃ B ≥ 0, ∀ p, dist (F (twist realAddId p (v, 0))) (F p) ≤ B := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hf (1/4) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (horizontal v / δ + 1)
  have hN₀ : 0 < (N : ℝ) := by
    have hn := div_nonneg (horizontal_nonneg v) hδ.le
    linarith
  let w : Vector := ((N : ℝ)⁻¹) • v
  have hw : horizontal w < δ := by
    rw [horizontal_smul, abs_of_pos (inv_pos.mpr hN₀), ← div_eq_inv_mul, div_lt_iff₀ hN₀]
    have hh : horizontal v / δ < (N : ℝ) := by linarith
    have hmul := (div_lt_iff₀ hδ).mp hh
    linarith
  have hstep (p : RealHeisenberg) := short_horizontal_step f F hF (fun _ _ hdist ↦ h hdist) p w hw
  refine ⟨(N : ℝ) / 4, by positivity, fun p ↦ ?_⟩
  have hiter := horizontal_iterate F w (1/4) hstep p N
  have heq : (N : ℝ) • w = v := by simp [w, smul_smul, hN₀.ne']
  rw [heq] at hiter
  simpa [div_eq_mul_inv] using hiter

theorem central_growth (f : C(G, Circle)) (hf : UniformContinuous f) (F : C(RealHeisenberg, ℝ))
    (hF : ∀ p, (↑(F p) : Circle) = f (realToG p)) (a : ℝ) :
    ∃ B ≥ 0, ∀ n : ℕ, |F (0, (n : ℝ)^2 * a) - F 0| ≤ (n : ℝ) * B := by
  let v : Vector := (1, 0)
  let w : Vector := (0, a)
  obtain ⟨A, hA, hA'⟩ := fixed_horizontal_bound f hf F hF v
  obtain ⟨B, hB, hB'⟩ := fixed_horizontal_bound f hf F hF w
  obtain ⟨C, hC, hC'⟩ := fixed_horizontal_bound f hf F hF (-v)
  obtain ⟨D, hD, hD'⟩ := fixed_horizontal_bound f hf F hF (-w)
  refine ⟨A+B+C+D, by positivity, fun n ↦ ?_⟩
  let p₁ := twist realAddId 0 ((n : ℝ) • v, 0)
  let p₂ := twist realAddId p₁ ((n : ℝ) • w, 0)
  let p₃ := twist realAddId p₂ ((n : ℝ) • (-v), 0)
  let p₄ := twist realAddId p₃ ((n : ℝ) • (-w), 0)
  have commutator : p₄ = (0, (n : ℝ)^2 * a) := by
    ext <;> simp [p₄, p₃, p₂, p₁, twist, realAddId, cross, v, w]
    all_goals ring
  have k₁ : dist (F p₁) (F 0) ≤ (n : ℝ) * A := horizontal_iterate F v A hA' 0 n
  have k₂ : dist (F p₂) (F p₁) ≤ (n : ℝ) * B := horizontal_iterate F w B hB' p₁ n
  have k₃ : dist (F p₃) (F p₂) ≤ (n : ℝ) * C := horizontal_iterate F (-v) C hC' p₂ n
  have k₄ : dist (F p₄) (F p₃) ≤ (n : ℝ) * D := horizontal_iterate F (-w) D hD' p₃ n
  rw [← Real.dist_eq, ← commutator]
  calc
    _ ≤ dist (F p₄) (F p₃) + dist (F p₃) (F 0) := dist_triangle _ _ _
    _ ≤ dist (F p₄) (F p₃) + (dist (F p₃) (F p₂) + (dist (F p₂) (F p₁) + dist (F p₁) (F 0))) :=
      add_le_add le_rfl ((dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _)))
    _ ≤ (n : ℝ) * (A+B+C+D) := by linarith only [k₁,k₂,k₃,k₄]

private lemma small_lift_step (L : ℝ → ℝ) (hL : Continuous L) (a B ε : ℝ)
    (hB : 0 ≤ B) (hε : 0 < ε) (hsmall : ε ≤ 1/4)
    (growth : ∀ n : ℕ, |L ((n : ℝ)^2 * a) - L 0| ≤ (n : ℝ) * B)
    (step : ∀ t : ℝ, ‖(↑(L (t+a) - L t) : Circle)‖ < ε) :
    ∀ t, |L (t+a) - L t| < ε := by
  let diff (t : ℝ) := L (t+a) - L t
  have diff_cont : Continuous diff := (hL.comp (continuous_id.add continuous_const)).sub hL
  have near (t : ℝ) : |diff t - (round (diff t) : ℝ)| < ε := by
    simpa only [diff, AddCircle.norm_eq, inv_one, one_mul, mul_one] using step t
  have round_loc : IsLocallyConstant (fun t ↦ round (diff t)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    have h := abs_lt.mp (near t)
    have hw : diff t ∈ Ioo ((round (diff t) : ℝ) - 1/2) ((round (diff t) : ℝ) + 1/2) :=
      ⟨by linarith [h.1], by linarith [h.2]⟩
    filter_upwards [diff_cont.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hw)] with s hs
    exact round_eq_iff.mpr ⟨hs.1.le, hs.2⟩
  let k := round (diff 0)
  have near_k (t : ℝ) : |diff t - (k : ℝ)| < ε := by
    have h : round (diff t) = k := round_loc.apply_eq_of_preconnectedSpace t 0
    simpa only [h] using near t
  have accumulate (n : ℕ) :
      |L ((n : ℝ) * a) - L 0 - (n : ℝ) * k| ≤ (n : ℝ) * ε := by
    induction n with
    | zero => simp
    | succ n ih =>
      have same : L ((n.succ : ℝ) * a) - L 0 - (n.succ : ℝ) * k =
          (L ((n : ℝ)*a) - L 0 - (n : ℝ)*k) + (diff ((n : ℝ) * a) - k) := by
        rw [Nat.cast_succ, add_mul, one_mul]
        unfold diff
        ring
      rw [same]
      calc
        _ ≤ |L ((n : ℝ)*a) - L 0 - (n : ℝ)*k| + |diff ((n : ℝ)*a) - k| := abs_add_le _ _
        _ ≤ (n : ℝ) * ε + ε := add_le_add ih (near_k _).le
        _ = _ := by rw [Nat.cast_succ, add_mul, one_mul]
  have hk₀ : k = 0 := by
    by_contra hk
    have hk₁ : (1 : ℝ) ≤ |(k : ℝ)| := by
      have aux : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      exact_mod_cast aux
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * B + 1)
    have hn₀ : 0 < (n : ℝ) := by linarith
    have err := accumulate (n * n)
    rw [Nat.cast_mul, ← pow_two] at err
    let x := L ((n : ℝ)^2 * a) - L 0
    let y := (n : ℝ)^2 * (k : ℝ)
    have htri : |y| ≤ |x| + |x - y| := by
      calc
        _ = |x - (x - y)| := by rw [sub_sub_cancel]
        _ ≤ _ := abs_sub _ _
    have habs : (n : ℝ)^2 ≤ |y| := by
      rw [show |y| = (n : ℝ)^2 * |(k : ℝ)| by
        dsimp [y]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]]
      simpa using mul_le_mul_of_nonneg_left hk₁ (sq_nonneg (n : ℝ))
    have hbound := habs.trans (htri.trans (add_le_add (growth n) err))
    have hm := mul_pos hn₀ (show 0 < (n : ℝ)/2 - B by linarith)
    have he := mul_nonneg (show 0 ≤ (1/2 : ℝ) - ε by linarith) (sq_nonneg (n : ℝ))
    nlinarith only [hbound, hm, he]
  intro t
  simpa [diff, hk₀] using near_k t

-- The central line has a second metric induced from the compact solenoid.
def CentralDomain := ℝ

def parameter (t : CentralDomain) : ℝ := t

def fromDomain (t : CentralDomain) : Solenoid := centralLine (parameter t)

instance : MetricSpace CentralDomain :=
  MetricSpace.induced fromDomain centralLine_injective (inferInstanceAs (MetricSpace Solenoid))

lemma domain_dense : DenseRange fromDomain := centralLine_dense

lemma domain_uniformInducing : IsUniformInducing fromDomain := ⟨rfl⟩

private theorem central_map_lift (f : C(G, Circle)) (hf : UniformContinuous f) :
    HasRealLift (fun s : Solenoid ↦ f (pack (0, s))) := by
  obtain ⟨F, hF⟩ := real_lift_on_heisenberg f
  let L (t : ℝ) := F (0, t)
  have L_cont : Continuous L := F.continuous.comp (continuous_const.prodMk continuous_id)
  let u : C(Solenoid, Circle) := ⟨fun s ↦ f (pack (0, s)), f.continuous.comp
    (continuous_pack.comp (continuous_const.prodMk continuous_id))⟩
  have u_uniform : UniformContinuous u := CompactSpace.uniformContinuous_of_continuous u.continuous
  have from_line (t : ℝ) : (↑(L t) : Circle) = u (centralLine t) := hF (0, t)
  let T (s : CentralDomain) := L (parameter s)
  have hT : UniformContinuous T := by
    refine (Metric.uniformContinuous_iff (f := T)).mpr fun ε hε ↦ ?_
    let ε' := min ε (1/4 : ℝ)
    have he' : 0 < ε' := lt_min hε (by norm_num)
    obtain ⟨η, hη, huη⟩ := Metric.uniformContinuous_iff.mp u_uniform ε' he'
    refine ⟨η, hη, fun x y hxy ↦ ?_⟩
    let a := parameter x - parameter y
    have hclose : dist (centralLine a) 0 < η := by
      have eq : dist (centralLine a) 0 = dist (centralLine (parameter x)) (centralLine (parameter y)) := by
        calc
          _ = dist (centralLine a + centralLine (parameter y)) (0 + centralLine (parameter y)) :=
            (solenoid_dist_add (centralLine (parameter y)) (centralLine a) 0).symm
          _ = _ := by simp [a]
      rw [eq]
      exact hxy
    have step (t : ℝ) : ‖(↑(L (t+a) - L t) : Circle)‖ < ε' := by
      rw [AddCircle.coe_sub, from_line, from_line, ← dist_eq_norm]
      apply huη
      rw [add_comm t a, map_add]
      have h : dist (centralLine a + centralLine t) (centralLine t) = dist (centralLine a) 0 := by
        simpa only [zero_add] using solenoid_dist_add (centralLine t) (centralLine a) 0
      rw [h]
      exact hclose
    obtain ⟨B, hB, grow⟩ := central_growth f hf F hF a
    have hreal (t : ℝ) := small_lift_step L L_cont a B ε' hB he' (min_le_right _ _) grow step t
    have hh := hreal (parameter y)
    have ha : parameter y + a = parameter x := by dsimp [a]; abel
    rw [ha] at hh
    exact hh.trans_le (min_le_left _ _)
  let dense := domain_uniformInducing.isDenseInducing domain_dense
  let S : Solenoid → ℝ := dense.extend T
  have S_cont : Continuous S :=
    (uniformContinuous_uniformly_extend domain_uniformInducing domain_dense hT).continuous
  have hS (t : ℝ) : S (centralLine t) = L t := by
    exact dense.extend_eq hT.continuous (t : CentralDomain)
  refine ⟨⟨S, S_cont⟩, fun s ↦ ?_⟩
  have eq : (fun s : Solenoid ↦ (↑(S s) : Circle)) = u :=
    centralLine_dense.equalizer ((AddCircle.continuous_mk' (1 : ℝ)).comp S_cont) u.continuous
      (funext fun t ↦ by simp [hS, from_line])
  exact congrFun eq s

private theorem uniform_circle_lift (f : C(G, Circle)) (hf : UniformContinuous f) : HasRealLift f := by
  obtain ⟨L, hL⟩ := central_map_lift f hf
  let H : C(unitInterval × G, Circle) :=
    f.comp ⟨fun t ↦ pack (t.1.val • (raw t.2).1, (raw t.2).2), by
      apply continuous_pack.comp
      have hc : Continuous (fun t : unitInterval × G ↦ raw t.2) := continuous_raw.comp continuous_snd
      exact ((continuous_subtype_val.comp continuous_fst).smul (continuous_fst.comp hc)).prodMk
        (continuous_snd.comp hc)⟩
  let init : C(G, ℝ) := L.comp ⟨fun g ↦ (raw g).2, continuous_snd.comp continuous_raw⟩
  have H₀ (g : G) : H (0, g) = (↑(init g) : Circle) := by
    simpa [H, init] using (hL (raw g).2).symm
  let F := circleCover.liftHomotopy H init H₀
  refine ⟨F.comp ((ContinuousMap.const G 1).prodMk (.id G)), fun g ↦ ?_⟩
  have h := congrFun (circleCover.liftHomotopy_lifts H init H₀) (1, g)
  simpa [H, F] using h

private lemma homotopy_lift_agrees {Y : Type*} [TopologicalSpace Y] (H : C(unitInterval × Y, Circle))
    (g : C(Y, ℝ)) (h₀ : ∀ y, H (0, y) = (↑(g y) : Circle)) (y : Y)
    (p : C(unitInterval, ℝ)) (hp : ∀ t, (↑(p t) : Circle) = H (t, y)) (hp₀ : p 0 = g y) (t : unitInterval) :
    circleCover.liftHomotopy H g h₀ (t, y) = p t := by
  let A := circleCover.liftHomotopy H g h₀
  have Acont : Continuous (fun s : unitInterval ↦ A (s, y)) :=
    A.continuous.comp (continuous_id.prodMk continuous_const)
  have same : ((↑) : ℝ → Circle) ∘ (fun s : unitInterval ↦ A (s, y)) = ((↑) : ℝ → Circle) ∘ p := by
    funext s
    exact (congrFun (circleCover.liftHomotopy_lifts H g h₀) (s, y)).trans (hp s).symm
  have initial : A (0, y) = p 0 := (circleCover.liftHomotopy_zero H g h₀ y).trans hp₀.symm
  exact congrFun (circleCover.eq_of_comp_eq Acont p.continuous same 0 initial) t

private theorem lift_from_compact_factor {M K : Type*} [TopologicalSpace M] [TopologicalSpace K]
    [SimplyConnectedSpace M] [StronglyLocallyContractibleSpace M] (f : C(M × K, Circle)) (m₀ : M)
    (h : HasRealLift (fun k : K ↦ f (m₀, k))) : HasRealLift f := by
  obtain ⟨g, hg⟩ := h
  have each (k : K) : ∃ e : C(M, ℝ), e m₀ = g k ∧ ∀ m, (↑(e m) : Circle) = f (m, k) := by
    let fₖ := f.comp ((ContinuousMap.id M).prodMk (.const M k))
    obtain ⟨e, ⟨he, he'⟩, _⟩ := circleCover.existsUnique_continuousMap_lifts fₖ m₀ (g k) (hg k)
    exact ⟨e, he, fun m ↦ congrFun he' m⟩
  choose L L₀ L_lifts using each
  have slice_cont (m : M) : Continuous (fun k : K ↦ L k m) := by
    let p := PathConnectedSpace.somePath m₀ m
    let H : C(unitInterval × K, Circle) := f.comp ⟨fun s ↦ (p s.1, s.2),
      (p.continuous.comp continuous_fst).prodMk continuous_snd⟩
    have H₀ (k : K) : H (0, k) = (↑(g k) : Circle) := by simpa [H] using (hg k).symm
    let lift := circleCover.liftHomotopy H g H₀
    have formula (k : K) : lift (1, k) = L k m := by
      have eq := homotopy_lift_agrees H g H₀ k ((L k).comp p.toContinuousMap)
        (fun t ↦ L_lifts k (p t)) (by simp [L₀]) 1
      simpa [lift] using eq
    have hh : Continuous (fun k : K ↦ lift (1,k)) :=
      lift.continuous.comp (continuous_const.prodMk continuous_id)
    simpa only [formula] using hh
  let candidate (s : M × K) := L s.2 s.1
  refine ⟨⟨candidate, ?_⟩, fun s ↦ L_lifts s.2 s.1⟩
  apply continuous_iff_continuousAt.mpr
  rintro ⟨m, k⟩
  obtain ⟨U, ⟨hU, hCon⟩, _⟩ := (contractible_basis m).mem_iff.mp Filter.univ_mem
  let : ContractibleSpace U := hCon
  obtain ⟨u₀, ⟨contract⟩⟩ := id_nullhomotopic U
  let F : C(unitInterval × (U × K), Circle) := f.comp ⟨
    fun s ↦ ((contract.symm (s.1, s.2.1)).val, s.2.2),
    (continuous_subtype_val.comp (contract.symm.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
      (continuous_snd.comp continuous_snd)⟩
  let B : C(U × K, ℝ) := ⟨fun s ↦ L s.2 u₀.val, (slice_cont u₀.val).comp continuous_snd⟩
  have F₀ (s : U × K) : F (0, s) = (↑(B s) : Circle) := by
    simpa [F, B] using (L_lifts s.2 u₀.val).symm
  let lifted := circleCover.liftHomotopy F B F₀
  have formula (s : U × K) : lifted (1, s) = candidate (s.1.val, s.2) := by
    let p : C(unitInterval, ℝ) := (L s.2).comp ⟨fun t ↦ (contract.symm (t, s.1)).val,
      continuous_subtype_val.comp (contract.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩
    have eq := homotopy_lift_agrees F B F₀ s p
      (fun _ ↦ L_lifts _ _) (by simp [p, B]) 1
    simpa [lifted, p, candidate] using eq
  let inc : U × K → M × K := fun s ↦ (s.1.val, s.2)
  have local_cont : Continuous (candidate ∘ inc) := by
    have hh : Continuous (fun s : U × K ↦ lifted (1,s)) :=
      lifted.continuous.comp (continuous_const.prodMk continuous_id)
    change Continuous (fun s : U × K ↦ candidate (s.1.val, s.2))
    simpa only [formula] using hh
  let base : U × K := (⟨m, mem_of_mem_nhds hU⟩, k)
  have base_eq : 𝓝 (m, k) = Filter.map inc (𝓝 base) := by
    change 𝓝 (m, k) = Filter.map (fun p : U × K ↦ (p.1.val, id p.2)) (𝓝 base)
    rw [nhds_prod_eq, nhds_prod_eq, ← Filter.prod_map_map_eq, Filter.map_id, map_nhds_subtype_val,
      nhdsWithin_eq_nhds.mpr hU]
  change Filter.Tendsto candidate (𝓝 (m, k)) (𝓝 (candidate (m, k)))
  rw [base_eq, Filter.tendsto_map'_iff]
  exact local_cont.continuousAt

private theorem manifold_strongly_locally_contractible {M : Type*} [MetricSpace M] (n : ℕ)
    (hM : ∀ x : M, ∃ (U : Set M) (V : Set (Fin n → ℝ)),
      IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ ∃ e : U ≃ V, Continuous e ∧ Continuous e.symm) :
    StronglyLocallyContractibleSpace M := by
  refine ⟨fun m ↦ ?_⟩
  rw [Filter.hasBasis_self]
  intro S hS
  obtain ⟨U, V, hU, hm, hV, e, he, he'⟩ := hM m
  let E : U ≃ₜ V := ⟨e, he, he'⟩
  let : StronglyLocallyContractibleSpace (Fin n → ℝ) :=
    StronglyLocallyContractibleSpace.of_bases (fun _ ↦ Metric.nhds_basis_ball)
      (fun _ _ hr ↦ contractibleSpace_ball hr)
  let : StronglyLocallyContractibleSpace V := hV.stronglyLocallyContractibleSpace
  let : StronglyLocallyContractibleSpace U := E.isOpenEmbedding.stronglyLocallyContractibleSpace
  have pre : (Subtype.val ⁻¹' S : Set U) ∈ 𝓝 (⟨m,hm⟩ : U) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hS
  obtain ⟨W, ⟨hW, hWc⟩, hsubs⟩ := (contractible_basis (⟨m,hm⟩ : U)).mem_iff.mp pre
  refine ⟨Subtype.val '' W, hU.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hW, ?_, ?_⟩
  · exact (Topology.IsEmbedding.subtypeVal.homeomorphImage W).contractibleSpace_iff.mp hWc
  · exact image_subset_iff.mpr hsubs

private lemma manifold_factor_simply_connected {M K : Type*} [TopologicalSpace M] [TopologicalSpace K]
    [ConnectedSpace M] [LocallyPathConnectedSpace M] (h : M × K ≃ₜ G) (k : K) : SimplyConnectedSpace M := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨PathConnectedSpace.of_locallyPathConnectedSpace, ?_⟩
  intro m γ
  let inc : C(M, G) := ⟨fun x ↦ h (x,k), h.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let ret : C(G, M) := ⟨fun g ↦ (h.symm g).1, continuous_fst.comp h.symm.continuous⟩
  have retract (x : M) : ret (inc x) = x := by simp [inc, ret]
  obtain ⟨H⟩ := (loops_nullhomotopic (inc m) (γ.map inc.continuous)).map ret
  exact ⟨{
    toHomotopy := ⟨H.toContinuousMap, fun t ↦ (H.apply_zero t).trans (retract (γ t)),
      fun t ↦ (H.apply_one t).trans (retract m)⟩
    prop' := by intro t s hs; simpa [retract] using H.prop t s hs }⟩

theorem no_uniform_product {M K : Type*} [MetricSpace M] [MetricSpace K]
    [ConnectedSpace M] [CompactSpace K] [Nonempty K] [StronglyLocallyContractibleSpace M]
    (g : (M × K) ≃ G) (hg : UniformContinuous g) (hg' : UniformContinuous g.symm) : False := by
  let h : (M × K) ≃ₜ G := ⟨g, hg.continuous, hg'.continuous⟩
  let k₀ : K := Classical.choice inferInstance
  let m₀ : M := Classical.choice inferInstance
  let : SimplyConnectedSpace M := manifold_factor_simply_connected h k₀
  let f : C(M × K, Circle) :=
    ⟨fun p ↦ circleCoordinate 0 (g p), (continuous_circleCoordinate 0).comp hg.continuous⟩
  let f₀ : C(K, Circle) := f.comp ((ContinuousMap.const K m₀).prodMk (.id K))
  let folding : C(G, K) := ⟨fun x ↦ (g.symm x).2, continuous_snd.comp hg'.continuous⟩
  have uni : UniformContinuous folding := uniformContinuous_snd.comp hg'
  have uni₀ : UniformContinuous f₀ := CompactSpace.uniformContinuous_of_continuous f₀.continuous
  obtain ⟨H, hH⟩ := uniform_circle_lift (f₀.comp folding) (uni₀.comp uni)
  have lift_K : HasRealLift (fun k : K ↦ f (m₀,k)) := by
    let curve : C(K, G) := ⟨fun k ↦ g (m₀,k), hg.continuous.comp (continuous_const.prodMk continuous_id)⟩
    exact ⟨H.comp curve, fun k ↦ by simpa [curve, folding, f₀] using hH (g (m₀,k))⟩
  obtain ⟨L, hL⟩ := lift_from_compact_factor f m₀ lift_K
  apply projection_not_liftable
  exact ⟨L.comp ⟨g.symm,hg'.continuous⟩, fun x ↦ by simpa [f] using hL (g.symm x)⟩

end

end SolenoidalGroup
open SolenoidalGroup

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342213.main) := by
  intro h
  have hom : OMA.S_mo_342213.IsHomogeneousMetric G := by
    intro x y
    obtain ⟨e, he, hey⟩ := translate_exists x y
    exact ⟨e, he.dist_eq, hey⟩
  obtain ⟨n, M, K, metricM, metricK, conM, charts, compK, conK, g, hg, hg'⟩ := h G hom
  let := metricM
  let := metricK
  let : ConnectedSpace M := conM
  let : CompactSpace K := compK
  let : ConnectedSpace K := conK
  let : StronglyLocallyContractibleSpace M := manifold_strongly_locally_contractible n charts
  exact no_uniform_product g hg hg'
