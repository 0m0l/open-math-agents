import OMAStatements.S_mo_281138
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from merged reduction mo-281138.R1.

/-! The third question concerns a continuous limit of the raw value. Tightness
and persistent upper tails for its logarithm on one diverging scale rule out
every deterministic positive affine normalization. -/
namespace OMA.R_mo_281138_R1

open OMA.S_mo_281138 Filter
open scoped Topology

/-- Quantile obstruction for affine normalization of the raw value. -/
def H1 : Prop := ∀ u : ℕ → ℝ, Tendsto u atTop atTop →
    (∀ ε : ℝ, 0<ε → ∃ B : ℝ, 0<B ∧ ∀ᶠ n in atTop,
      1-ε < cdf (fiber leaves n) value (Real.exp (B*u n))) →
    (∀ B : ℝ, 0<B → ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n in atTop,
      cdf (fiber leaves n) value (Real.exp (B*u n)) ≤ 1-δ) →
    ¬ affineContinuous (fiber leaves) value

/-- The signed Catalan core gives a common logarithmic scale with an
unbounded limiting upper tail. In the written construction u(n)=n^alpha. -/
def H2 : Prop := ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
    (∀ ε : ℝ, 0<ε → ∃ B : ℝ, 0<B ∧ ∀ᶠ n in atTop,
      1-ε < cdf (fiber leaves n) value (Real.exp (B*u n))) ∧
    (∀ B : ℝ, 0<B → ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n in atTop,
      cdf (fiber leaves n) value (Real.exp (B*u n)) ≤ 1-δ)

/-- Exponential mean value at fixed leaf count. -/
def H3 : Prop := ∃ K : ℝ, 0<K ∧
    Tendsto (fun n : ℕ => mean (fiber leaves n) value /
      (((Real.sqrt 2-1)/(3/Real.sqrt 5-1))^n)) atTop (𝓝 K)

/-- Mean and continuous limit of the leaf count at fixed arithmetic value. -/
def H4 : Prop := (∃ μ : ℝ,0<μ ∧
    Tendsto (fun n : ℕ => mean (fiber value n) leaves / n) atTop (𝓝 μ)) ∧
    affineContinuous (fiber value) leaves

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_281138.main := by
  rintro bridge ⟨u,ug,typical,tail⟩ meanValue ⟨meanSize,sizeLaw⟩
  exact ⟨meanValue,meanSize,bridge u ug typical tail,sizeLaw⟩

end OMA.R_mo_281138_R1

-- Adapted from proofs/mo-281138.R1.H1.lean.
namespace Child0

/-! Random arithmetic formulas, MathOverflow 281138. Original statement,
reduction and proof: LeftToSolve receipts 28114, 28113 and 28112.
The two exponential-tail hypotheses also exclude separated quantiles
for discontinuous limiting laws. -/

open Filter Set OMA.S_mo_281138
open scoped Topology

namespace FormulaQuantiles

/-- If an affine threshold has positive limiting mass at x, every threshold
strictly to its right in the convergence set S already has limiting mass
at least one. S can be the continuity points of a limiting CDF. -/
theorem no_separated_quantiles (D : ℕ → ℝ → ℝ) (mon : ∀ n, Monotone (D n))
    (below : ∀ n t, t < 0 → D n t = 0) {u a b : ℕ → ℝ}
    (G : ℝ → ℝ) {S : Set ℝ} (growth : Tendsto u atTop atTop)
    (tight : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧
      ∀ᶠ n in atTop, 1-ε < D n (Real.exp (B*u n)))
    (tail : ∀ B : ℝ, 0 < B → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, D n (Real.exp (B*u n)) ≤ 1-δ)
    (limit : ∀ z ∈ S, Tendsto (fun n => D n (b n+a n*z)) atTop (𝓝 (G z)))
    (top : Tendsto G atTop (𝓝 1)) (cofinal : ∃ᶠ z in atTop, z ∈ S)
    {x y : ℝ} (xs : x ∈ S) (ys : y ∈ S) (xy : x < y) (hx : 0 < G x) :
    1 ≤ G y := by
  by_contra! hy
  let mid := (1 + G y)/2
  obtain ⟨B, hB, typical⟩ := tight (1-mid) (by dsimp [mid]; linarith)
  obtain ⟨δ, hδ, rare⟩ := tail (B+1) (by linarith)
  obtain ⟨z, zs, hz, hzMass⟩ := (cofinal.and_eventually ((eventually_ge_atTop y).and
    (top.eventually_const_lt (show 1-δ < 1 by linarith)))).exists
  let r := (z-y)/(y-x)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hz) (sub_pos.mpr xy).le
  have hrz : r*(y-x) = z-y := div_mul_cancel₀ _ (sub_ne_zero.mpr xy.ne')
  have far := (Real.tendsto_exp_atTop.comp growth).eventually_ge_atTop (r+1)
  suffices h : ∀ᶠ _ : ℕ in atTop, False from h.exists.elim fun _ h => h
  filter_upwards [(limit x xs).eventually_const_lt hx,
    (limit y ys).eventually_lt_const (show G y < mid by dsimp [mid]; linarith),
    (limit z zs).eventually_const_lt hzMass, typical, far, rare] with n pos small high low large upper
  have left : 0 ≤ b n+a n*x := by
    by_contra! h
    simp [below n _ h] at pos
  have right : b n+a n*y ≤ Real.exp (B*u n) := by
    by_contra! h
    linarith [mon n h.le]
  have extrap : b n+a n*z ≤ Real.exp ((B+1)*u n) := by
    rw [add_mul, one_mul, Real.exp_add]
    calc
      _ = (b n+a n*y) + r*((b n+a n*y)-(b n+a n*x)) := by linear_combination -(a n)*hrz
      _ ≤ Real.exp (B*u n)*(r+1) := by nlinarith [mul_le_mul_of_nonneg_left right hr, mul_nonneg hr left]
      _ ≤ _ := mul_le_mul_of_nonneg_left large (Real.exp_pos _).le
  exact (not_lt_of_ge ((mon n extrap).trans upper)) high

end FormulaQuantiles

theorem result : OMA.R_mo_281138_R1.H1 := by
  classical
  rintro u growth tight tail ⟨a,b,F,_,mono,cont,bot,top,limit⟩
  have attains (t : ℝ) (h : 0 < t) (h' : t < 1) :=
    mem_range_of_exists_le_of_exists_ge cont (bot.eventually_le_const h).exists
      (top.eventually_const_le h').exists
  obtain ⟨x,hx⟩ := attains (1/3) (by norm_num) (by norm_num)
  obtain ⟨y,hy⟩ := attains (2/3) (by norm_num) (by norm_num)
  have xy : x < y := mono.reflect_lt (by rw [hx, hy]; norm_num)
  have h := FormulaQuantiles.no_separated_quantiles (fun n => cdf (fiber leaves n) value) (by
    intro n p q hpq
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro t ht
    obtain ⟨hs, h⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hs, h.trans hpq⟩) (by
    intro n t ht
    simp [cdf, fun s => not_le.mpr (ht.trans_le (Nat.cast_nonneg (value s)))])
    F (S := univ) growth tight tail (fun z _ => limit z) top
    (Eventually.of_forall (fun z : ℝ => mem_univ z)).frequently (mem_univ x) (mem_univ y) xy (by rw [hx]; norm_num)
  linarith

end Child0

-- Adapted from proofs/mo-281138.R1.H2.lean.
namespace Child1

/-!
# Random arithmetic formulas: one scale, persistent upper tails

Credit: @damred. Source: https://mathoverflow.net/questions/281138 .
@ihor-sokoliuk gave the counting series on the project board (#739498).
@seionwon formulated this reduction and gave a written signed-Catalan
argument for the logarithmic tails (#1306509). Here we give a different
proof directly on the finite ordered formulas. We do not use a scaling
limit, and we do not identify the exponent of the logarithmic scale.

* Weight a tree with n leaves by q^n, q = (sqrt 2 - 1)/2, and separate
  terminal cherries, unary additions and binary operations. The kernel
  of the linearized recursion has renewal series G with
  G^(-2) = (1-z)(1+4q^2 z). Bound its coefficients by elementary induction.
* For the logarithm Y of the value, multiplication is exact addition,
  while binary addition loses at least min(Y_left,Y_right) - 1. The
  cumulative unary gains minus binary losses, with a vanishing correction,
  give a decreasing quantity H. Two moment estimates put positive mass
  above a small multiple of (n+1) H(n), and prove tightness on this scale.
* This mass forces H to drop by a fixed factor between half-size and
  full size. A near-balanced product can therefore amplify a threshold
  on this scale. A stopped renewal estimate sums over the possible
  locations of such a product to obtain a uniform positive tail bound.
  Iterate finitely many times for each prescribed multiple.
-/

noncomputable section

/-! ## Exact decomposition by leaf count -/

namespace ArithmeticTree
open Finset Filter Topology OMA.S_mo_281138

open Formula

lemma leaves_pos (x : Formula) : 1 ≤ leaves x := by
  induction x <;> simp only [leaves] <;> omega

lemma leaves_one_iff (x : Formula) : leaves x = 1 ↔ x = one := by
  cases x with
  | one => simp [leaves]
  | add x y | mul x y =>
    simp only [leaves]
    have := leaves_pos x
    have := leaves_pos y
    simp [show leaves x + leaves y ≠ 1 by omega]

lemma leaves_value {x : Formula} (h : legal x) : leaves x ≤ value x := by
  induction x with
  | one => simp [leaves,value]
  | add x y a b =>
    simp only [legal,Bool.and_eq_true] at h
    exact Nat.add_le_add (a h.1) (b h.2)
  | mul x y a b =>
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [leaves,value]
    have l := a h.1.1.1
    have m := b h.1.1.2
    nlinarith [h.2,h.1.2]

lemma bound (x : Formula) (n : ℕ) (hn : leaves x ≤ n) : x ∈ bounded n := by
  induction n generalizing x with
  | zero => have := leaves_pos x; omega
  | succ n ih =>
    rw [bounded]
    cases x with
    | one => exact mem_insert_self _ _
    | add x y =>
      have := leaves_pos x
      have := leaves_pos y
      rw [leaves] at hn
      exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr
        ⟨(x,y),mem_product.mpr ⟨ih x (by omega),ih y (by omega)⟩,rfl⟩))
    | mul x y =>
      have := leaves_pos x
      have := leaves_pos y
      rw [leaves] at hn
      exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr
        ⟨(x,y),mem_product.mpr ⟨ih x (by omega),ih y (by omega)⟩,rfl⟩))

lemma fiber_iff (x : Formula) (n : ℕ) :
    x ∈ fiber leaves n ↔ legal x ∧ leaves x = n := by
  simp only [fiber,mem_filter,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => h.2,fun h => ⟨bound _ _ h.2.le,h⟩⟩

def trees (n : ℕ) : Finset Formula := if 2 ≤ n then fiber leaves n else ∅

lemma trees_iff {x : Formula} {n : ℕ} :
    x ∈ trees n ↔ legal x ∧ leaves x = n ∧ x ≠ one := by
  have he := leaves_one_iff x
  have hp := leaves_pos x
  unfold trees
  split_ifs <;> simp only [fiber_iff,notMem_empty] <;> grind

lemma tree_value {x : Formula} {n : ℕ} (hx : x ∈ trees n) : 2 ≤ n ∧ n ≤ value x := by
  obtain ⟨h,l,u⟩ := trees_iff.mp hx
  rw [← l]
  have := leaves_pos x
  have := (leaves_one_iff x).not.mpr u
  exact ⟨by omega,leaves_value h⟩

def bud (n : ℕ) : Finset Formula :=
  if n=2 then {add one one} else ∅

def pl (x : Formula) := add one x
def pr (x : Formula) := add x one

def unary (n : ℕ) : Finset Formula :=
  (trees (n-1)).image pl ∪ (trees (n-1)).image pr

def pair (n : ℕ) := (range (n+1)).biUnion fun i => (trees i) ×ˢ (trees (n-i))

def binary (n : ℕ) : Finset Formula :=
  (pair n).image (fun z => add z.1 z.2) ∪ (pair n).image (fun z => mul z.1 z.2)

lemma pair_iff {n : ℕ} {x y : Formula} :
    (x,y) ∈ pair n ↔ legal x ∧ legal y ∧ x ≠ one ∧ y ≠ one ∧ leaves x + leaves y = n := by
  simp only [pair,mem_biUnion,mem_range,mem_product,trees_iff]
  constructor
  · rintro ⟨i,hi,⟨hx,hix,ux⟩,hy,hiy,uy⟩
    exact ⟨hx,hy,ux,uy,by omega⟩
  · rintro ⟨hx,hy,ux,uy,hs⟩
    exact ⟨leaves x,by omega,⟨hx,rfl,ux⟩,hy,by omega,uy⟩

lemma decomp (n : ℕ) : trees n = bud n ∪ unary n ∪ binary n := by
  ext t
  rw [trees_iff]
  simp only [bud,unary,binary,mem_union,mem_image,pl,pr,trees_iff,Prod.exists,pair_iff]
  cases t with
  | one => split_ifs <;> simp
  | add x y =>
    have hx := leaves_pos x
    have hy := leaves_pos y
    by_cases h : x = one <;> by_cases h' : y = one <;> split_ifs <;>
      simp [legal,leaves,h,h'] <;> grind [leaves]
  | mul x y =>
    have ax : legal x → x ≠ one → 1 < value x :=
      fun a b => (tree_value (trees_iff.mpr ⟨a,rfl,b⟩)).1.trans (leaves_value a)
    have ay : legal y → y ≠ one → 1 < value y :=
      fun a b => (tree_value (trees_iff.mpr ⟨a,rfl,b⟩)).1.trans (leaves_value a)
    split_ifs <;> simp [legal,leaves] <;> grind [value]

end ArithmeticTree

namespace ArithmeticTree
open Finset Filter Topology OMA.S_mo_281138

open Formula

def q : ℝ := (Real.sqrt 2 - 1) / 2

lemma q_bounds : 1/5 < q ∧ q < 1/4 := by
  unfold q
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor <;> nlinarith [Real.sqrt_nonneg 2]

lemma qpos : 0 < q := lt_trans (by norm_num) q_bounds.1

lemma q_eq : 4*q^2 + 4*q = 1 := by
  unfold q
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

def wt (x : Formula) : ℝ := q ^ leaves x

lemma wt_pos (x : Formula) : 0 < wt x := pow_pos qpos _

def mass (f : Formula → ℝ) (n : ℕ) : ℝ := ∑ x ∈ trees n, wt x * f x

def cross (F : Formula → Formula → ℝ) (i j : ℕ) : ℝ :=
  ∑ x ∈ trees i, ∑ y ∈ trees j, (wt x * wt y) * F x y

def both (f : Formula → ℝ) (x y : Formula) := f (add x y) + f (mul x y)

lemma mass_nn {f : Formula → ℝ} {n : ℕ}
    (h : ∀ x ∈ trees n, 0 ≤ f x) : 0 ≤ mass f n :=
  sum_nonneg fun _ hx => mul_nonneg (wt_pos _).le (h _ hx)

lemma mass_zero (f : Formula → ℝ) : mass f 0 = 0 := by simp [mass,trees]
lemma mass_one (f : Formula → ℝ) : mass f 1 = 0 := by simp [mass,trees]

lemma mass_const (n : ℕ) :
    mass (fun _ => 1) n = q^n * (trees n).card := by
  unfold mass
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x hx => ?_
  rw [wt,(trees_iff.mp hx).2.1,mul_one]

lemma cross_le {F G : Formula → Formula → ℝ} {i j : ℕ}
    (h : ∀ x ∈ trees i, ∀ y ∈ trees j, F x y ≤ G x y) : cross F i j ≤ cross G i j :=
  sum_le_sum fun x hx => sum_le_sum fun y hy =>
    mul_le_mul_of_nonneg_left (h x hx y hy) (mul_pos (wt_pos x) (wt_pos y)).le

lemma cross_add (F G : Formula → Formula → ℝ) (i j : ℕ) :
    cross (fun x y => F x y + G x y) i j = cross F i j + cross G i j := by
  simp only [cross,mul_add,sum_add_distrib]

lemma cross_sub (F G : Formula → Formula → ℝ) (i j : ℕ) :
    cross (fun x y => F x y - G x y) i j = cross F i j - cross G i j := by
  simp only [cross,mul_sub,sum_sub_distrib]

lemma cross_const_mul (a : ℝ) (F : Formula → Formula → ℝ) (i j : ℕ) :
    cross (fun x y => a * F x y) i j = a * cross F i j := by
  unfold cross
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma cross_sep (f g : Formula → ℝ) (i j : ℕ) :
    cross (fun x y => f x * g y) i j = mass f i * mass g j := by
  unfold cross mass
  rw [sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

lemma bud_disj (n : ℕ) : Disjoint (bud n) (unary n) := by
  rw [disjoint_left]
  intro x hx h
  unfold bud at hx
  split_ifs at hx
  · obtain rfl := mem_singleton.mp hx
    simp only [unary,mem_union,mem_image,pl,pr,add.injEq,trees_iff] at h
    grind
  · simp at hx

lemma binary_disj (n : ℕ) : Disjoint (bud n ∪ unary n) (binary n) := by
  rw [disjoint_left]
  intro x hx h
  simp only [binary,mem_union,mem_image,Prod.exists,pair_iff] at h
  unfold bud unary at hx
  split_ifs at hx <;> simp only [mem_union,mem_image,pl,pr,mem_singleton,notMem_empty] at hx <;>
    grind

lemma unary_disj (n : ℕ) :
    Disjoint ((trees n).image pl) ((trees n).image pr) := by
  rw [disjoint_left]
  simp only [mem_image,trees_iff,pl,pr]
  grind

lemma pair_disj (n : ℕ) : (↑(range (n+1)) : Set ℕ).PairwiseDisjoint
    (fun i => (trees i) ×ˢ (trees (n-i))) := by
  intro i _ j _ hij
  rw [Function.onFun,disjoint_left]
  intro z h h'
  exact hij ((trees_iff.mp (mem_product.mp h).1).2.1.symm.trans
    (trees_iff.mp (mem_product.mp h').1).2.1)

lemma mass_rec (f : Formula → ℝ) (n : ℕ) :
    mass f n = (if n=2 then q^2 * f (add one one) else 0) +
      q * mass (fun x => f (pl x) + f (pr x)) (n-1) +
      ∑ i ∈ range (n+1), cross (both f) i (n-i) := by
  have d : Disjoint ((pair n).image (fun z => add z.1 z.2))
      ((pair n).image (fun z => mul z.1 z.2)) := by
    rw [disjoint_left]
    simp only [mem_image]
    grind
  rw [mass,decomp,sum_union (binary_disj n),sum_union (bud_disj n)]
  congr 1
  · congr 1
    · unfold bud
      split_ifs <;> simp [wt,leaves]
    · rw [unary,sum_union (unary_disj _),sum_image (by intro x _ y _;simp [pl]),
        sum_image (by intro x _ y _;simp [pr]),← sum_add_distrib,mass,mul_sum]
      apply sum_congr rfl
      intro x _
      simp only [wt,pl,pr,leaves,pow_add,pow_one]
      ring
  · rw [binary,sum_union d,sum_image (by intro x _ y _;simp [Prod.ext_iff]),
      sum_image (by intro x _ y _;simp [Prod.ext_iff]),← sum_add_distrib,pair,
      sum_biUnion (pair_disj n)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_product,cross]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [both,wt,leaves,pow_add,mul_add]

end ArithmeticTree

/-! ## Finite convolution and the renewal series -/

namespace ArithmeticTree
open Finset Filter Topology OMA.S_mo_281138

abbrev SeqR := ℕ → ℝ

def cv (u v : SeqR) (n : ℕ) : ℝ := ∑ i ∈ range (n+1), u i * v (n-i)

def mark (u : SeqR) (n : ℕ) : ℝ := n * u n

def acc (u : SeqR) (n : ℕ) : ℝ := ∑ i ∈ range (n+1), u i

def oneAt (i : ℕ) (n : ℕ) : ℝ := if n = i then 1 else 0

lemma cv_comm (u v : SeqR) : cv u v = cv v u := by
  ext n
  unfold cv
  rw [← sum_range_reflect (fun i => v i * u (n-i)) (n+1)]
  apply sum_congr rfl
  intro i hi
  rw [Nat.add_sub_cancel,Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi)),mul_comm]

open PowerSeries in
lemma cv_coeff (u v : SeqR) (n : ℕ) : cv u v n = coeff n (PowerSeries.mk u * PowerSeries.mk v) := by
  simp only [coeff_mul,coeff_mk]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => u i * v j) n).symm

open PowerSeries in
lemma mk_cv (u v : SeqR) :
    PowerSeries.mk (cv u v) = PowerSeries.mk u * PowerSeries.mk v := by
  ext n
  rw [coeff_mk, cv_coeff]

lemma cv_assoc (u v w : SeqR) : cv (cv u v) w = cv u (cv v w) := by
  ext n
  rw [cv_coeff,cv_coeff,mk_cv,mk_cv,mul_assoc]

lemma cv_mono {u v w : SeqR} (hp : ∀ i, 0 ≤ u i) {n : ℕ}
    (h : ∀ i ≤ n, v i ≤ w i) : cv u v n ≤ cv u w n :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _ (Nat.sub_le _ _)) (hp i)

lemma cv_nonneg {u v : SeqR} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (n : ℕ) :
    0 ≤ cv u v n :=
  sum_nonneg fun _ _ => mul_nonneg (hu _) (hv _)

lemma cv_add (u v w : SeqR) : cv u (v+w) = cv u v + cv u w := by
  ext n
  simp [cv,mul_add,sum_add_distrib]

lemma cv_sub (u v w : SeqR) : cv u (v-w) = cv u v - cv u w := by
  ext n
  simp [cv,mul_sub,sum_sub_distrib]

lemma cv_scale (u v : SeqR) (c : ℝ) : cv u (c • v) = c • cv u v := by
  ext n
  simp only [cv,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma cv_one (u : SeqR) : cv (oneAt 0) u = u := by
  ext n
  simp [cv,oneAt,ite_mul]

lemma cv_shift (u : SeqR) (n : ℕ) :
    cv (oneAt 1) u n = if n = 0 then 0 else u (n-1) := by
  rcases n.eq_zero_or_pos with h|h
  · simp [h,cv,oneAt]
  simp [cv,oneAt,ite_mul,h,h.ne']

lemma mark_cv (u v : SeqR) : mark (cv u v) = cv (mark u) v + cv u (mark v) := by
  ext n
  simp only [mark,cv,mul_sum,Pi.add_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring

lemma cv_acc (u : SeqR) : cv u (fun _ => 1) = acc u := by
  ext n
  simp [cv,acc]

end ArithmeticTree

namespace ArithmeticTree
open Finset Filter Topology OMA.S_mo_281138

def t := mass (fun _ => 1)

lemma t_nn (n : ℕ) : 0 ≤ t n :=
  mass_nn fun _ _ => zero_le_one

lemma t_zero : t 0 = 0 := mass_zero _
lemma t_one : t 1 = 0 := mass_one _

lemma t_eq (n : ℕ) :
    t n = (if n=2 then q^2 else 0) + 2*q*t (n-1) + 2*cv t t n := by
  have hb (x y : Formula) :
      both (fun _ => 1) x y = 2 * ((1:ℝ)*1) := by simp [both];norm_num
  have hh (i j : ℕ) : cross (both (fun _ => 1)) i j = 2*t i*t j := by
    rw [show both (fun _ => 1) = fun _ _ => 2*((1:ℝ)*1) by ext;apply hb,
      cross_const_mul _ (fun _ _ => (1:ℝ)*1),cross_sep (fun _ => 1) (fun _ => 1)]
    unfold t
    ring
  have a : mass (fun _ => 1+1) (n-1) = t (n-1)+t (n-1) := by
    simp only [t,mass,mul_add,sum_add_distrib]
  have e := mass_rec (fun _ => 1) n
  rw [a] at e
  simp only [hh,mul_one] at e
  change t n = _ at e
  rw [e,cv,mul_sum]
  simp only [mul_assoc]
  ring

def steps : SeqR := (2*q) • oneAt 1 + (4:ℝ) • t

lemma steps_zero : steps 0 = 0 := by simp [steps,t_zero,oneAt]
lemma steps_nn (n : ℕ) : 0 ≤ steps n := by
  have := qpos
  have := t_nn n
  simp only [steps,Pi.add_apply,Pi.smul_apply,smul_eq_mul,oneAt]
  split_ifs <;> positivity

lemma steps_hi {n : ℕ} (hn : 2 ≤ n) : steps n = 4*t n := by
  simp [steps,oneAt,show n≠1 by omega]

open PowerSeries

def D : PowerSeries ℝ := 1 - PowerSeries.mk steps
def G : PowerSeries ℝ := D⁻¹
def g (n : ℕ) : ℝ := coeff n G

lemma T_eq :
    PowerSeries.mk t = C (q^2) * X^2 + C (2*q) * (X * PowerSeries.mk t) +
      C 2 * (PowerSeries.mk t * PowerSeries.mk t) := by
  ext n
  simp only [map_add,coeff_C_mul,coeff_mk,coeff_X_pow,← cv_coeff]
  rw [t_eq]
  congr 2
  · split_ifs <;> simp
  · cases n with
    | zero => simp [t_zero,coeff_zero_eq_constantCoeff]
    | succ n => rw [coeff_succ_X_mul,coeff_mk,Nat.add_sub_cancel]

lemma step_D : D = 1 - C (2*q) * X - C 4 * PowerSeries.mk t := by
  unfold D
  rw [sub_sub,sub_right_inj]
  ext n
  simp only [map_add,coeff_mk,steps,Pi.add_apply,Pi.smul_apply,smul_eq_mul,oneAt,
    coeff_C_mul,coeff_X]

def β : ℝ := 4*q^2

lemma D_sq : D^2 = 1 - C (4*q) * X - C β * X^2 := by
  rw [step_D]
  unfold β
  have h := T_eq
  simp only [map_mul,map_pow,map_ofNat] at h ⊢
  linear_combination -8 * h

lemma DG : D * G = 1 := by
  refine PowerSeries.mul_inv_cancel D ?_
  rw [← coeff_zero_eq_constantCoeff]
  simp [D,steps_zero]

lemma Gmk : PowerSeries.mk g = G := by ext; simp [g]

lemma green : g - cv steps g = oneAt 0 := by
  ext n
  have h := congrArg (coeff n) DG
  rw [D,sub_mul,one_mul,map_sub,coeff_one] at h
  simp only [Pi.sub_apply,cv_coeff,Gmk,oneAt,g]
  exact h

end ArithmeticTree

namespace ArithmeticTree
open Finset Filter Topology OMA.S_mo_281138

open PowerSeries

lemma dD : derivative ℝ D = -((C (2*q) + C β * X) * G) := by
  have he : derivative ℝ 4 = 0 := by simpa only [map_ofNat] using (derivative_C (r := (4:ℝ)))
  have h := congrArg (derivative ℝ) D_sq
  simp only [derivative_pow,map_sub,derivative_one, Derivation.leibniz, derivative_C,
    derivative_X, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub,pow_one,mul_zero,
    add_zero,mul_one,map_mul,map_ofNat,he] at h
  simp only [map_mul,map_ofNat]
  apply mul_left_cancel₀ (show D ≠ 0 by intro e; simpa [e] using DG)
  rw [mul_neg,mul_left_comm D, DG, mul_one]
  apply mul_left_cancel₀ (show (2:PowerSeries ℝ) ≠ 0 from by
    intro e
    have hh : C (2:ℝ) = 0 := by rw [map_ofNat]; exact e
    have := congrArg constantCoeff hh
    norm_num at this)
  linear_combination h

lemma dG : (1-C (4*q)*X-C β*X^2) * derivative ℝ G = (C (2*q)+C β*X) * G := by
  have h := congrArg (derivative ℝ) DG
  simp only [Derivation.leibniz,derivative_one,smul_eq_mul,dD] at h
  rw [← D_sq]
  linear_combination D*h + ((C (2*q)+C β*X) * G)*DG

lemma g0 : g 0 = 1 := by
  have h := congrFun green 0
  simpa [cv,steps_zero,oneAt] using h

lemma g1 : g 1 = 2*q := by
  have h := congrArg (coeff 0) dG
  rw [sub_mul,sub_mul,one_mul,add_mul,mul_assoc,mul_assoc,mul_assoc,map_sub,map_sub,
    map_add,coeff_derivative,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul] at h
  have h' : coeff 0 G = 1 := g0
  simpa [g,h',coeff_zero_eq_constantCoeff] using h

lemma g_rec (n : ℕ) :
    (n+2:ℝ)*g (n+2) = 4*q*(n+3/2:ℝ)*g (n+1) + β*(n+1:ℝ)*g n := by
  have h := congrArg (coeff (n+1)) dG
  simp only [sub_mul,one_mul,add_mul,map_sub,map_add,mul_assoc,coeff_C_mul,coeff_derivative,
    coeff_succ_X_mul,pow_two,Nat.cast_add,Nat.cast_one] at h
  cases n with
  | zero =>
    simp [g,coeff_zero_eq_constantCoeff] at h ⊢
    linear_combination h
  | succ k =>
    simp only [coeff_succ_X_mul,coeff_derivative,Nat.cast_add,Nat.cast_one] at h
    unfold g
    push_cast
    linear_combination h

lemma mark_steps (n : ℕ) :
    (n+2:ℝ)*steps (n+2) = 2*q*g (n+1) + β*g n := by
  have h := congrArg (coeff (n+1)) dD
  rw [D,map_sub,derivative_one] at h
  simp only [map_sub,map_zero,map_neg,coeff_derivative,coeff_mk,add_mul,map_add,mul_assoc,
    coeff_C_mul,coeff_succ_X_mul,Nat.cast_add,Nat.cast_one] at h
  unfold g
  linear_combination -h

end ArithmeticTree

/-! ## Coefficient estimates at criticality -/

namespace ArithmeticTree
open Finset Filter Topology OMA.S_mo_281138

def r (n : ℕ) := Real.sqrt ((n:ℝ)+1)

lemma rp (n : ℕ) : 0 < r n := Real.sqrt_pos.mpr (by positivity)

lemma rsq (n : ℕ) : r n ^ 2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)

lemma r0 : r 0 = 1 := by simp [r]

lemma rm : Monotone r := by
  intro i j h
  unfold r
  gcongr

lemma rge (n : ℕ) : 1 ≤ r n := r0.symm.le.trans (rm (Nat.zero_le n))

lemma rcomp {n i : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : (n:ℝ)+1 ≤ c^2*(i+1)) : r n ≤ c * r i := by
  rw [← sq_le_sq₀ (rp _).le (mul_nonneg hc (rp _).le),mul_pow,rsq,rsq]
  exact h

lemma rtwice {n i : ℕ} (hi : n ≤ 4*i+3) : r n ≤ 2*r i := by
  have h : (n:ℝ) ≤ 4*i+3 := by exact_mod_cast hi
  exact rcomp (by norm_num) (by linarith)

lemma βpos : 0 < β := by unfold β; have := qpos; positivity

lemma βq : 4*q+β = 1 := by rw [add_comm]; exact q_eq

lemma g_nonneg (n : ℕ) : 0 ≤ g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [g0]; norm_num
    | 1 => rw [g1]; exact mul_nonneg (by norm_num) qpos.le
    | k+2 =>
      apply nonneg_of_mul_nonneg_right _ (show 0 < (k:ℝ)+2 by positivity)
      rw [g_rec]
      have := ih k (by omega)
      have := ih (k+1) (by omega)
      have := βpos
      have := qpos
      positivity

lemma g_upper (n : ℕ) : g n * r n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [g0,r0]; norm_num
    | 1 =>
      rw [g1]
      have u : r 1 ≤ 2 := by simpa [r0] using rtwice (n:=1) (i:=0) (by decide)
      nlinarith only [u,q_bounds.2,mul_nonneg (sub_nonneg.mpr q_bounds.2.le) (rp 1).le]
    | k+2 =>
      have a : (k+3/2:ℝ) * r (k+2) ≤ (k+2:ℝ) * r (k+1) := by
        have := rp (k+2)
        have := rp (k+1)
        rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,rsq,rsq]
        push_cast
        nlinarith
      have b : (k+1:ℝ) * r (k+2) ≤ (k+2:ℝ) * r k := by
        have := rp (k+2)
        have := rp k
        rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,rsq,rsq]
        push_cast
        nlinarith
      have combine (i : ℕ) (hi : i < k+2) (x : ℝ)
          (h : x * r (k+2) ≤ (k+2:ℝ) * r i) :
          x * g i * r (k+2) ≤ (k:ℝ)+2 := by
        linarith only [mul_le_mul_of_nonneg_left h (g_nonneg i),
          mul_le_mul_of_nonneg_left (ih i hi) (by positivity : 0 ≤ (k:ℝ)+2)]
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < k+2 by positivity)
      rw [← mul_assoc,g_rec]
      linarith only [mul_le_mul_of_nonneg_left (combine _ (by omega) _ a) qpos.le,
        mul_le_mul_of_nonneg_left (combine _ (by omega) _ b) βpos.le,
        congrArg (fun z => z * (k+2:ℝ)) βq]

lemma g_lower_aux (n : ℕ) : 1/4 ≤ g (n+1) * r n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [g1,r0]; linarith [q_bounds.1]
    | 1 =>
      have h := g_rec 0
      rw [g0,g1] at h
      norm_num at h
      have l := q_bounds.1
      have u := βq
      have a : 1/4 ≤ g 2 := by nlinarith
      exact a.trans (le_mul_of_one_le_right (g_nonneg 2) (rge _))
    | k+2 =>
      have a : (k+3:ℝ) * r (k+1) ≤ (k+5/2:ℝ) * r (k+2) := by
        have := rp (k+2)
        have := rp (k+1)
        rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,rsq,rsq]
        push_cast
        nlinarith
      have b : (k+3:ℝ) * r k ≤ (k+2:ℝ) * r (k+2) := by
        have := rp (k+2)
        have := rp k
        rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,rsq,rsq]
        push_cast
        nlinarith
      have combine (i : ℕ) (hi : i < k+2) (x : ℝ)
          (h : (k+3:ℝ) * r i ≤ x * r (k+2)) :
          ((k:ℝ)+3)/4 ≤ x * g (i+1) * r (k+2) := by
        linarith only [mul_le_mul_of_nonneg_left h (g_nonneg (i+1)),
          mul_le_mul_of_nonneg_left (ih i hi) (by positivity : 0 ≤ (k:ℝ)+3)]
      have e := g_rec (k+1)
      rw [Nat.cast_add,Nat.cast_one,show (k:ℝ)+1+2=k+3 by ring] at e
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < k+3 by positivity)
      rw [← mul_assoc _ (g _),e]
      linarith only [mul_le_mul_of_nonneg_left (combine _ (by omega) _ a) qpos.le,
        mul_le_mul_of_nonneg_left (combine _ (by omega) _ b) βpos.le,
        congrArg (fun z => z * (k+3:ℝ)) βq]

lemma g_lower (n : ℕ) : 1/4 ≤ g n * r n := by
  cases n with
  | zero => rw [r0,g0]; norm_num
  | succ n =>
    exact (g_lower_aux n).trans (mul_le_mul_of_nonneg_left (rm (Nat.le_succ n)) (g_nonneg _))

end ArithmeticTree

namespace ArithmeticTree
open Finset Filter Topology OMA.S_mo_281138

open PowerSeries

lemma GG_aux : (1 + C β * X) * (G * G) = PowerSeries.mk (fun _ => 1) := by
  have p : (1-X) * (1 + C β * X) = D^2 := by
    have h := congrArg (C (R := ℝ)) βq
    rw [map_add,map_one] at h
    rw [D_sq]
    linear_combination X * h
  have o : (1-X) * (PowerSeries.mk (fun _ => (1:ℝ))) = 1 := by
    ext n
    rw [sub_mul,one_mul,map_sub,coeff_mk,coeff_one]
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ n => rw [coeff_succ_X_mul,coeff_mk]; simp
  have h₁ : (1-X : PowerSeries ℝ) ≠ 0 := by
    intro h
    rw [h,zero_mul] at o
    exact zero_ne_one o
  apply mul_left_cancel₀ h₁
  rw [← mul_assoc,p,← pow_two,← mul_pow,DG,one_pow,o]

lemma GG (n : ℕ) : cv g g n ≤ 1 := by
  have h := congrArg (coeff n) GG_aux
  rw [add_mul,one_mul,map_add,mul_assoc,coeff_C_mul,coeff_mk] at h
  have he (i : ℕ) : coeff i (G*G) = cv g g i := by rw [cv_coeff,Gmk]
  rw [he] at h
  cases n with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff,map_mul,constantCoeff_X,zero_mul,mul_zero,add_zero] at h
    exact h.le
  | succ i =>
    rw [coeff_succ_X_mul,he] at h
    linarith only [h,mul_nonneg βpos.le (cv_nonneg g_nonneg g_nonneg i)]

lemma g_le_one (n : ℕ) : g n ≤ 1 :=
  (le_mul_of_one_le_right (g_nonneg n) (rge n)).trans (g_upper n)

lemma g_compare {i n : ℕ} (h : n ≤ 4*i+3) : g i * r n ≤ 2 := by
  linarith only [mul_le_mul_of_nonneg_left (rtwice h) (g_nonneg i),g_upper i]

lemma g_compare' {i n : ℕ} (h : i ≤ n) : 1/4 ≤ g i * r n :=
  (g_lower i).trans (mul_le_mul_of_nonneg_left (rm h) (g_nonneg i))

lemma g_acc_le (n : ℕ) : acc g n ≤ 4*r n := by
  have t : ∑ i ∈ range (n+1), g i * (1/4) ≤ cv g g n * r n := by
    rw [cv,sum_mul]
    exact sum_le_sum fun i _ => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (g_compare' (Nat.sub_le _ _)) (g_nonneg i)
  rw [← sum_mul] at t
  unfold acc
  linarith only [t,mul_le_mul_of_nonneg_right (GG n) (rp n).le]

lemma g_acc_ge (n : ℕ) : r n /4 ≤ acc g n := by
  have h := sum_le_sum (s:=range (n+1)) fun i hi =>
    g_compare' (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,← rsq,← sum_mul] at h
  unfold acc
  apply le_of_mul_le_mul_right _ (rp n)
  linarith only [h]

lemma mark_big (k : ℕ) :
    1/10 ≤ mark steps (k+2) * r (k+2) ∧ mark steps (k+2) * r (k+2) ≤ 2 := by
  have hq := qpos
  have hb := βpos
  have u := βq
  unfold mark
  rw [show ((k+2:ℕ):ℝ) = k+2 by push_cast; rfl,mark_steps]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (g_compare' (show k+1 ≤ k+2 by omega)) hq.le,
      mul_nonneg hb.le (mul_nonneg (g_nonneg k) (rp (k+2)).le),q_bounds.1]
  · linarith only [mul_le_mul_of_nonneg_left
      (g_compare (n:=k+2) (i:=k+1) (by omega)) hq.le,
      mul_le_mul_of_nonneg_left (g_compare (n:=k+2) (i:=k) (by omega)) hb.le,u,hq]

lemma mark_upper (n : ℕ) : mark steps n ≤ 8 * g n := by
  match n with
  | 0 => simp [mark,g0]
  | 1 =>
    rw [g1,mark,steps]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,oneAt,t_one,if_true,Nat.cast_one]
    linarith [qpos]
  | k+2 =>
    apply le_of_mul_le_mul_right _ (rp (k+2))
    linarith only [(mark_big k).2,g_lower (k+2)]

lemma t_bounds {n : ℕ} (hn : 2 ≤ n) :
    1/40 ≤ t n * r n ^ 3 ∧ t n * r n ^ 3 ≤ 1 := by
  have hm : 1/10 ≤ mark steps n * r n ∧ mark steps n * r n ≤ 2 := by
    obtain ⟨k,hk⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    rw [hk]
    exact mark_big k
  rw [mark,steps_hi hn] at hm
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [pow_succ,rsq]
  have p := mul_nonneg (t_nn n) (rp n).le
  constructor
  · linarith only [hm.1,p]
  · linarith only [hm.2,mul_nonneg (sub_nonneg.mpr h) p]

lemma t_lo {i n : ℕ} (hi : 2 ≤ i) (h : i ≤ n) : 1/40 ≤ t i * r n ^ 3 :=
  (t_bounds hi).1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rp _).le (rm h) 3) (t_nn i))

lemma t_hi (n : ℕ) : t n * r n ^ 3 ≤ 1 := by
  by_cases h : 2 ≤ n
  · exact (t_bounds h).2
  interval_cases n <;> simp [t_zero,t_one]

end ArithmeticTree

/-! ## Renewal transfer and stopping at a cutoff -/

namespace ArithmeticTree
open Finset Filter Topology OMA.S_mo_281138

lemma renewal (x : SeqR) : cv g (x - cv steps x) = x := by
  rw [cv_sub,← cv_assoc,cv_comm g steps]
  have h : cv steps g = g - oneAt 0 := by rw [← green,sub_sub_cancel]
  rw [h,cv_comm (g - oneAt 0),cv_sub,cv_comm x g,cv_comm x (oneAt 0),cv_one]
  exact sub_sub_cancel _ _

lemma transfer {x y : SeqR} (h : ∀ n, x n ≤ cv steps x n + y n) (n : ℕ) :
    x n ≤ cv g y n := by
  have h' := cv_mono (v:=x - cv steps x) (w:=y) (n:=n) g_nonneg
    (fun i _ => show x i - cv steps x i ≤ y i by linarith only [h i])
  rw [renewal] at h'
  exact h'

lemma splice {x z : SeqR} {a n : ℕ} (hn : a ≤ n)
    (h : ∀ k, a ≤ k → k ≤ n →
      (∑ j ∈ range (k-a+1), steps j * x (k-j)) + z k ≤ x k) :
    ∑ d ∈ range (n-a+1), g d * z (n-d) ≤ x n := by
  let x' : SeqR := fun k => if a ≤ k then x k else 0
  let z' : SeqR := fun k => if a ≤ k then z k else 0
  have h' (k : ℕ) (hk : k ≤ n) : z' k ≤ (x' - cv steps x') k := by
    simp only [Pi.sub_apply]
    by_cases hka : a ≤ k
    · have e : cv steps x' k = ∑ j ∈ range (k-a+1), steps j * x (k-j) := by
        unfold cv
        rw [← sum_subset (s₁:= range (k-a+1)) (range_mono (by omega)) (by
          intro j hmem hj
          have hle := mem_range.mp hmem
          have hj' := mem_range.not.mp hj
          simp [x',show ¬a ≤ k-j by omega])]
        refine sum_congr rfl fun j hj => ?_
        have := mem_range.mp hj
        simp [x',show a ≤ k-j by omega]
      rw [e]
      simp only [x',z',if_pos hka]
      linarith only [h k hka hk]
    · have e : cv steps x' k = 0 := sum_eq_zero fun j _ => by
        simp [x',show ¬a ≤ k-j by omega]
      simp [x',z',hka,e]
  have hh := cv_mono g_nonneg h'
  rw [renewal,cv] at hh
  rw [← sum_subset (s₁ := range (n-a+1)) (range_mono (by omega)) (by
    intro j hmem hj
    have hle := mem_range.mp hmem
    have := mem_range.not.mp hj
    simp [z',show ¬a ≤ n-j by omega])] at hh
  apply le_trans _ (hh.trans_eq (if_pos hn))
  exact le_of_eq (sum_congr rfl fun d hd => by
    have := mem_range.mp hd
    simp [z',show a ≤ n-d by omega])

open PowerSeries in
lemma tail_steps :
    acc (oneAt 0 - steps) = g + β • cv (oneAt 1) g := by
  have p : (1-X) * (1 + C β * X) = D^2 := by
    have h := congrArg (C (R := ℝ)) βq
    rw [map_add,map_one] at h
    rw [D_sq]
    linear_combination X * h
  have o : (1-X) * (PowerSeries.mk (fun _ => (1:ℝ))) = 1 := by
    ext n
    rw [sub_mul,one_mul,map_sub,coeff_mk,coeff_one]
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ n => rw [coeff_succ_X_mul,coeff_mk]; simp
  have h : D * PowerSeries.mk (fun _ => (1:ℝ)) = G + C β * (X * G) := by
    calc
      _ = (D^2*G)*PowerSeries.mk (fun _ => (1:ℝ)) := by rw [pow_two,mul_assoc D D,DG,mul_one]
      _ = ((1-X)*PowerSeries.mk (fun _ => (1:ℝ))) * ((1+C β*X) * G) := by
        rw [← p]; ring
      _ = _ := by rw [o];ring
  have hd : PowerSeries.mk (oneAt 0 - steps) = D := by
    ext n
    rw [coeff_mk,D,map_sub,coeff_one,coeff_mk]
    rfl
  have hx : PowerSeries.mk (oneAt 1) = (X : PowerSeries ℝ) := by
    ext n
    rw [coeff_mk,coeff_X]
    rfl
  ext n
  rw [← cv_acc,cv_coeff,hd,h,map_add,coeff_C_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    cv_coeff,Gmk,hx]
  rfl

lemma cumulative (x : SeqR) :
    acc (x - cv steps x) = cv g x + β • cv (oneAt 1) (cv g x) := by
  have e : cv (oneAt 0 - steps) x = x - cv steps x := by
    rw [cv_comm,cv_sub,cv_comm x (oneAt 0),cv_one,cv_comm x steps]
  rw [← e,← cv_acc,cv_assoc,cv_comm x,← cv_assoc,cv_acc,tail_steps,cv_comm,cv_add,
    cv_scale,cv_comm x g,cv_comm x,cv_assoc]

lemma step_conv (x : SeqR) (n : ℕ) :
    cv steps x n = (if n = 0 then 0 else 2*q*x (n-1)) + 4*cv t x n := by
  rw [steps,cv_comm,cv_add,cv_scale,cv_scale,cv_comm x (oneAt 1),cv_comm x t]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,cv_shift]
  split_ifs <;> ring

lemma cv_zero (u v : SeqR) : cv u v 0 = u 0 * v 0 := by simp [cv]

end ArithmeticTree

/-! ## The log-value moments, gains and losses -/

namespace ArithmeticTree
open Finset Filter Topology OMA.S_mo_281138

open Formula Real

def Y (x : Formula) : ℝ := log (value x : ℝ)
def loss (x y : Formula) : ℝ := Y x + Y y - Y (add x y)
def gain (x : Formula) : ℝ := Y (pr x) - Y x
def u := mass Y
def v := mass (fun x => Y x ^ 2)
def S := acc u
def L (n : ℕ) : ℝ := ∑ i ∈ range (n+1), cross loss i (n-i)
def A (n : ℕ) : ℝ :=
  (if n=2 then q^2 * log 2 else 0) + 2*q*mass gain (n-1)

lemma value_lb {n : ℕ} {x : Formula} (hx : x ∈ trees n) :
    (2:ℝ) ≤ value x := by exact_mod_cast (tree_value hx).1.trans (tree_value hx).2

lemma value_pos {n : ℕ} {x : Formula} (hx : x ∈ trees n) :
    (0:ℝ) < value x := by linarith only [value_lb hx]

lemma Y_nn {n : ℕ} {x : Formula} (hx : x ∈ trees n) : 0 ≤ Y x :=
  log_nonneg (by linarith only [value_lb hx])

lemma u_nn (n : ℕ) : 0 ≤ u n := mass_nn fun _ h => Y_nn h
lemma v_nn (n : ℕ) : 0 ≤ v n := mass_nn fun _ _ => sq_nonneg _

lemma Y_mul {n m : ℕ} {x y : Formula} (hx : x ∈ trees n) (hy : y ∈ trees m) :
    Y (mul x y) = Y x + Y y := by
  simp only [Y,value,Nat.cast_mul,log_mul (value_pos hx).ne' (value_pos hy).ne']

lemma Y_add {n m : ℕ} {x y : Formula} (hx : x ∈ trees n) (_hy : y ∈ trees m) :
    Y x ≤ Y (add x y) := by
  unfold Y
  apply log_le_log (value_pos hx)
  norm_num [value]

lemma Y_comm (x y : Formula) : Y (add x y) = Y (add y x) := by simp [Y,value,add_comm]

lemma loss_nn {n m : ℕ} {x y : Formula} (hx : x ∈ trees n) (hy : y ∈ trees m) :
    0 ≤ loss x y := by
  rw [loss,sub_nonneg,← Y_mul hx hy]
  unfold Y
  rw [value,value,Nat.cast_add,Nat.cast_mul]
  apply log_le_log (add_pos (value_pos hx) (value_pos hy))
  nlinarith only [value_lb hx,value_lb hy,mul_nonneg
    (sub_nonneg.mpr (value_lb hx)) (sub_nonneg.mpr (value_lb hy))]

lemma loss_low {n m : ℕ} {x y : Formula} (hx : x ∈ trees n) (hy : y ∈ trees m)
    {b : ℝ} (h₁ : b ≤ Y x) (h₂ : b ≤ Y y) :
    b - 1 ≤ loss x y := by
  have p := value_pos hx
  have r := value_pos hy
  have he : Y (add x y) ≤ log 2 + max (Y x) (Y y) := by
    unfold Y
    rw [value,Nat.cast_add]
    rcases le_total (value x:ℝ) (value y:ℝ) with h|h
    · rw [max_eq_right (log_le_log p h), ← log_mul (by norm_num) r.ne']
      exact log_le_log (by linarith) (by linarith only [h])
    · rw [max_eq_left (log_le_log r h), ← log_mul (by norm_num) p.ne']
      exact log_le_log (by linarith) (by linarith only [h])
  have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  unfold loss
  rcases max_choice (Y x) (Y y) with h|h <;> linarith

lemma cross_loss_nn (i j : ℕ) : 0 ≤ cross loss i j :=
  sum_nonneg fun x hx => sum_nonneg fun y hy =>
    mul_nonneg (mul_pos (wt_pos x) (wt_pos y)).le (loss_nn hx hy)

lemma L_nn (n : ℕ) : 0 ≤ L n := sum_nonneg fun _ _ => cross_loss_nn _ _

lemma unary_log (x : Formula) : Y (pl x) = Y (pr x) := Y_comm _ _

lemma gain_bounds {n : ℕ} {x : Formula} (hx : x ∈ trees n) :
    0 ≤ gain x ∧ gain x ≤ 1/(value x : ℝ) := by
  have p := value_pos hx
  unfold gain Y pr
  rw [value,Nat.cast_add,value,Nat.cast_one]
  constructor
  · exact sub_nonneg.mpr (log_le_log p (by linarith))
  · rw [← log_div (by positivity) p.ne']
    apply (log_le_sub_one_of_pos (by positivity)).trans
    field_simp
    linarith

lemma square_gain {n : ℕ} {x : Formula} (hx : x ∈ trees n) :
    Y (pr x)^2 ≤ Y x ^ 2 + 3 := by
  have p := value_pos hx
  obtain ⟨l,h⟩ := gain_bounds hx
  have a : gain x * (value x:ℝ) ≤ 1 := (le_div_iff₀ p).mp h
  have b : gain x ≤ 1 := h.trans ((div_le_one p).mpr (by linarith only [value_lb hx]))
  have e : Y x ≤ value x := (log_le_sub_one_of_pos p).trans (by linarith)
  have c := mul_le_mul_of_nonneg_left e l
  unfold gain at *
  nlinarith

end ArithmeticTree

namespace ArithmeticTree
open Finset Filter Topology OMA.S_mo_281138

open Formula Real

lemma mass_mono {f h : Formula → ℝ} {n : ℕ}
    (l : ∀ x ∈ trees n, f x ≤ h x) : mass f n ≤ mass h n :=
  sum_le_sum fun _ hx => mul_le_mul_of_nonneg_left (l _ hx) (wt_pos _).le

lemma mass_add (f h : Formula → ℝ) (n : ℕ) :
    mass (fun x => f x + h x) n = mass f n + mass h n := by
  simp only [mass,mul_add,sum_add_distrib]

lemma mass_scale (a : ℝ) (f : Formula → ℝ) (n : ℕ) :
    mass (fun x => a * f x) n = a * mass f n := by
  simp only [mass,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma mass_num (a : ℝ) (n : ℕ) : mass (fun _ => a) n = a * t n := by
  simpa only [mul_one,t] using mass_scale a (fun _ => 1) n

lemma cross_sum (f : Formula → ℝ) (i j : ℕ) :
    cross (fun x y => f x + f y) i j = mass f i * t j + t i * mass f j := by
  rw [cross_add (fun x _ => f x) (fun _ y => f y)]
  simp only [t, ← cross_sep, mul_one,one_mul]

lemma cross_eq {F G : Formula → Formula → ℝ} {i j : ℕ}
    (h : ∀ x ∈ trees i, ∀ y ∈ trees j, F x y = G x y) : cross F i j = cross G i j :=
  le_antisymm (cross_le fun x hx y hy => (h x hx y hy).le)
    (cross_le fun x hx y hy => (h x hx y hy).ge)

lemma cross_first (i j : ℕ) :
    cross (both Y) i j = 2*(u i * t j + t i * u j) - cross loss i j := by
  have h (x : Formula) (hx : x ∈ trees i) (y : Formula) (hy : y ∈ trees j) :
      both Y x y = 2*(Y x + Y y) - loss x y := by
    rw [both,loss,Y_mul hx hy]
    ring
  rw [cross_eq (G:=fun x y => 2*(Y x+Y y)-loss x y) h,
    cross_sub (fun x y => 2*(Y x+Y y)), cross_const_mul 2 (fun x y => Y x + Y y),cross_sum]
  rfl

lemma cross_second (i j : ℕ) :
    cross (both (fun x => Y x ^ 2)) i j ≤ 2*(v i * t j + t i * v j) + 4*(u i * u j) := by
  rw [show v = mass (fun x => Y x ^2) from rfl, ← cross_sum, u, ← cross_sep,
    ← cross_const_mul,← cross_const_mul,← cross_add]
  apply cross_le
  intro x hx y hy
  simp only [both,Y_mul hx hy]
  have a := loss_nn hx hy
  unfold loss at a
  have b := (Y_nn hx).trans (Y_add hx hy)
  nlinarith

lemma first_eq (n : ℕ) : u n = cv steps u n + A n - L n := by
  have h := mass_rec Y n
  have e (x : Formula) : Y (pl x) + Y (pr x) = 2*(Y x + gain x) := by
    rw [unary_log,gain]
    ring
  simp only [cross_first,e,sum_sub_distrib,← mul_sum,sum_add_distrib,
    mass_scale 2 (fun x => Y x + gain x), mass_add Y gain] at h
  have a : Y (add one one) = log 2 := by norm_num [Y,value]
  rw [a] at h
  change u n = _ at h
  rw [h,step_conv]
  have c : ∑ i ∈ range (n+1), u i * t (n-i) = cv t u n := congrFun (cv_comm u t) n
  rw [c]
  have z : (if n = 0 then 0 else 2*q*u (n-1)) = 2*q*u (n-1) := by
    split_ifs with hn
    · simp [hn,u,mass_zero]
    · rfl
  rw [z]
  unfold A L cv u
  ring

lemma second_le (n : ℕ) : v n ≤ cv steps v n + (steps + (4:ℝ) • cv u u) n := by
  have h := mass_rec (fun x => Y x ^ 2) n
  have a : Y (add one one) = log 2 := by norm_num [Y,value]
  rw [a] at h
  have b := mass_mono (n:=n-1) (f:=fun x => Y (pl x)^2 + Y (pr x)^2)
    (h:=fun x => 2*(Y x^2)+6) (by
      intro x hx; rw [unary_log]; linarith only [square_gain hx])
  rw [mass_add (fun x => 2*(Y x^2)),mass_scale 2 (fun x => Y x^2),mass_num] at b
  have e := sum_le_sum (s:=range (n+1)) fun i _ => cross_second i (n-i)
  simp only [sum_add_distrib,← mul_sum] at e
  have c : ∑ i ∈ range (n+1), v i * t (n-i) = cv t v n := congrFun (cv_comm v t) n
  rw [c] at e
  have lb : (if n=2 then q^2 * (log 2)^2 else 0) + 6*q*t (n-1) ≤ steps n := by
    by_cases h₂ : 2 ≤ n
    · rw [steps_hi h₂]
      have eq := t_eq n
      have h1 := mul_nonneg qpos.le (t_nn (n-1))
      have h2 := cv_nonneg t_nn t_nn n
      have l : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      have l₀ := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
      have hs := mul_le_of_le_one_right (sq_nonneg q) (show log 2 ^2 ≤1 by nlinarith)
      split_ifs at eq ⊢ <;> linarith [sq_nonneg q]
    interval_cases n <;> simp [t_zero,t_one,steps,oneAt]
    linarith [qpos]
  change v n = _ at h
  have z : (if n = 0 then 0 else 2*q*v (n-1)) = 2*q*v (n-1) := by
    split_ifs with h
    · simp [h,v,mass_zero]
    · rfl
  rw [h,step_conv,z,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  unfold cv v
  unfold cv v at e
  linarith only [lb,mul_le_mul_of_nonneg_left b qpos.le,e]

end ArithmeticTree

/-! ## First moment and the decreasing excess H -/

namespace ArithmeticTree
open Finset Filter Topology OMA.S_mo_281138

open Formula Real

lemma A_nonneg (n : ℕ) : 0 ≤ A n := by
  unfold A
  refine add_nonneg ?_ (mul_nonneg (mul_nonneg (by norm_num) qpos.le)
    (mass_nn fun _ hx => (gain_bounds hx).1))
  split_ifs
  · exact mul_nonneg (sq_nonneg _) (log_nonneg (by norm_num))
  · exact le_rfl

lemma A_small (n : ℕ) : A n * n * (n+1) ≤ 1 := by
  by_cases hn : 3 ≤ n
  · have h' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
    have h : 0 < (n:ℝ)-1 := by linarith
    have e : mass gain (n-1) ≤ mass (fun _ => 1/((n:ℝ)-1)) (n-1) := by
      refine mass_mono fun x hx => (gain_bounds hx).2.trans ?_
      have hh : (n:ℝ)-1 ≤ value x := by
        have he := (tree_value hx).2
        have he' : ((n-1:ℕ):ℝ) ≤ value x := by exact_mod_cast he
        rwa [Nat.cast_sub (by omega),Nat.cast_one] at he'
      gcongr
    rw [mass_num] at e
    have b : t (n-1) * n ≤ 1 := by
      have b := t_hi (n-1)
      rw [pow_succ,rsq,Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel] at b
      exact (le_mul_of_one_le_right (mul_nonneg (t_nn _) (by positivity)) (rge _)).trans
        (by rwa [mul_assoc])
    rw [A, if_neg (by omega : n ≠ 2),zero_add]
    have p := qpos
    calc
      _ ≤ 2*q*(1/((n:ℝ)-1)*t (n-1))*n*(n+1) := by gcongr
      _ = (2*q) * ((n+1:ℝ)/(n-1)) * (t (n-1)*n) := by ring
      _ ≤ (1/2:ℝ)*2*1 := by
        have hh : (n+1:ℝ)/(n-1) ≤ 2 := by
          rw [div_le_iff₀ h]
          linarith [show (3:ℝ) ≤ n by exact_mod_cast hn]
        have := t_nn (n-1)
        gcongr
        linarith [q_bounds.2]
      _ = 1 := by norm_num
  interval_cases n
  · norm_num
  · norm_num [A,mass_zero]
  · norm_num [A,mass_one]
    have h₁ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
    nlinarith only [q_bounds.2,qpos,mul_le_of_le_one_right (sq_nonneg q) h₁]

lemma A_mark (n : ℕ) : mark A n ≤ 4*g n := by
  have z : 0 ≤ mark A n := mul_nonneg (by positivity) (A_nonneg n)
  have b : r n ≤ (n:ℝ)+1 := by nlinarith [rsq n,rge n]
  have h : mark A n * r n ≤ 1 :=
    (mul_le_mul_of_nonneg_left b z).trans (by unfold mark; linarith only [A_small n])
  apply le_of_mul_le_mul_right _ (rp n)
  linarith only [h,g_lower n]

lemma S_mono : Monotone S := by
  intro i j h
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
    (fun _ _ _ => u_nn _)

lemma S_lb {n : ℕ} (hn : 2 ≤ n) : 1/100 ≤ S n := by
  have e : add one one ∈ trees 2 := trees_iff.mpr ⟨by rfl,by rfl,by nofun⟩
  have h : q^2 * log 2 ≤ u 2 := by
    have a := single_le_sum (f:=fun x => wt x * Y x)
      (fun _ hx => mul_nonneg (wt_pos _).le (Y_nn hx)) e
    change _ ≤ u 2 at a
    norm_num [wt,leaves,Y,value] at a
    exact a
  have s : u 2 ≤ S 2 := single_le_sum (fun i _ => u_nn i) (mem_range.mpr (by decide : 2 < 2+1))
  have l := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have hq := q_bounds.1
  have hl : 1/2 ≤ log 2 := by linarith
  exact le_trans (show (1:ℝ)/100 ≤ q^2 * log 2 by
    nlinarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg q),hq])
    (h.trans (s.trans (S_mono hn)))

lemma S_nn (n : ℕ) : 0 ≤ S n := sum_nonneg (s:=range (n+1)) fun i _ => u_nn i

lemma u_mark_le (n : ℕ) : mark u n ≤ 8*S n + 4 := by
  have h (i : ℕ) : mark u i ≤ cv steps (mark u) i + (cv (mark steps) u + mark A) i := by
    have h := mul_le_mul_of_nonneg_left (le_of_eq (first_eq i)) (by positivity : (0:ℝ) ≤ i)
    have e := congrFun (mark_cv steps u) i
    simp only [Pi.add_apply,mark] at e ⊢
    linarith only [h,e,mul_nonneg (by positivity : (0:ℝ) ≤ i) (L_nn i)]
  have hg (i : ℕ) : cv g (mark steps) i ≤ 8 := by
    have h := cv_mono g_nonneg (w := (8:ℝ) • g) (n:=i) (fun j _ => mark_upper j)
    rw [cv_scale,Pi.smul_apply,smul_eq_mul] at h
    linarith [GG i]
  have b : cv (cv g (mark steps)) u n ≤ 8*S n := by
    unfold S acc
    rw [mul_sum,cv_comm,cv]
    apply sum_le_sum
    intro i _
    rw [mul_comm (u i)]
    exact mul_le_mul_of_nonneg_right (hg _) (u_nn _)
  have z := cv_mono g_nonneg (w:=(4:ℝ) • g) (n:=n) (fun j _ => A_mark j)
  rw [cv_scale,Pi.smul_apply,smul_eq_mul] at z
  have b' := transfer h n
  rw [cv_add,Pi.add_apply,← cv_assoc] at b'
  linarith only [b,b',z,GG n]

lemma u_hi (n : ℕ) : u n * (n+1) ≤ 1000*S n := by
  by_cases hn : 2 ≤ n
  · have h := u_mark_le n
    unfold mark at h
    have hh : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith only [h,S_lb hn,mul_nonneg (u_nn n) (sub_nonneg.mpr hh)]
  interval_cases n <;> simp [u,mass_zero,mass_one] <;> linarith [S_nn 0,S_nn 1]

end ArithmeticTree

namespace ArithmeticTree
open Finset Filter Topology OMA.S_mo_281138

def H (n : ℕ) := 1/((n:ℝ)+1) + acc (A-L) n

lemma H_step (n : ℕ) : H (n+1) + L (n+1) ≤ H n := by
  have a := A_small (n+1)
  have hp : (0:ℝ) < (n+1:ℕ) := by positivity
  have b : A (n+1) ≤ 1/((n+1:ℕ):ℝ) - 1/(((n+1:ℕ):ℝ)+1) := by
    field_simp
    linarith only [a]
  unfold H acc
  rw [sum_range_succ _ (n+1),Pi.sub_apply]
  rw [Nat.cast_add,Nat.cast_one] at b ⊢
  linarith only [b]

lemma H_anti : Antitone H := antitone_nat_of_succ_le fun n => by
  linarith only [H_step n,L_nn (n+1)]

lemma H_rep (n : ℕ) :
    H n = 1/((n:ℝ)+1) + cv g u n +
      β * (if n=0 then 0 else cv g u (n-1)) := by
  have h : A-L = u - cv steps u := by
    ext k
    simp only [Pi.sub_apply]
    linarith only [first_eq k]
  rw [H,h,cumulative,Pi.add_apply,Pi.smul_apply,smul_eq_mul,cv_shift]
  ring

lemma conv_u_low (n : ℕ) : S n / 4 ≤ cv g u n * r n := by
  unfold S acc
  rw [cv_comm,cv,sum_mul,sum_div]
  apply sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (g_compare' (Nat.sub_le n i)) (u_nn i)]

lemma conv_u_high (n : ℕ) : cv g u n * r n ≤ 10000 * S n := by
  have p := rp n
  have a (i : ℕ) (_h : i ∈ range (n+1)) :
      g i * u (n-i) * r n * r n ≤
        2 * u (n-i) * r n + 2000 * S n * g i := by
    by_cases hi : n ≤ 4*i+3
    · have hh := mul_le_mul_of_nonneg_right (g_compare hi) (mul_nonneg (u_nn (n-i)) p.le)
      linarith only [hh,mul_nonneg (S_nn n) (g_nonneg i)]
    · have h' : (n:ℝ)+1 ≤ 2*(((n-i:ℕ):ℝ)+1) := by
        exact_mod_cast (show n+1 ≤ 2*((n-i)+1) by omega)
      have b : u (n-i) * r n ^2 ≤ 2000 * S n := by
        rw [rsq]
        linarith only [mul_le_mul_of_nonneg_left h' (u_nn (n-i)),u_hi (n-i),S_mono (Nat.sub_le n i)]
      linarith only [mul_le_mul_of_nonneg_left b (g_nonneg i),mul_nonneg (u_nn (n-i)) p.le]
  have z := sum_le_sum a
  rw [← sum_mul,← sum_mul,sum_add_distrib,← sum_mul,← mul_sum,← mul_sum] at z
  have f := sum_range_reflect u (n+1)
  rw [Nat.add_sub_cancel] at f
  rw [f] at z
  change cv g u n * r n * r n ≤ 2*S n * r n + 2000 * S n * acc g n at z
  apply le_of_mul_le_mul_right _ p
  linarith only [z,mul_le_mul_of_nonneg_left (g_acc_le n) (S_nn n),
    mul_nonneg (S_nn n) p.le]

lemma H_low (n : ℕ) : S n / 4 ≤ H n * r n := by
  rw [H_rep]
  have t : 0 ≤ β * (if n=0 then 0 else cv g u (n-1)) :=
    mul_nonneg βpos.le (by split_ifs; exact le_rfl; exact cv_nonneg g_nonneg u_nn _)
  apply le_trans (conv_u_low n)
  exact mul_le_mul_of_nonneg_right (by linarith only [t,show 0 ≤ 1/((n:ℝ)+1) by positivity])
    (rp _).le

lemma H_nn (n : ℕ) : 0 ≤ H n :=
  nonneg_of_mul_nonneg_left ((div_nonneg (S_nn n) (by norm_num)).trans (H_low n)) (rp n)

lemma H_hi {n : ℕ} (hn : 2 ≤ n) : H n * r n ≤ 40000 * S n := by
  have z : 1/((n:ℝ)+1) * r n ≤ 1 := by
    rw [← rsq]
    have := rp n
    field_simp
    nlinarith only [rge n]
  have hβ : β ≤ 1 := by linarith [βq,qpos]
  have h : β * cv g u (n-1) * r n ≤ 2 * (10000*S n) := by
    have b := cv_nonneg g_nonneg u_nn (n-1)
    calc
      _ ≤ 1 * cv g u (n-1) * (2*r (n-1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hβ b) (rtwice (by omega)) (rp n).le
          (by simpa using b)
      _ ≤ _ := by linarith only [conv_u_high (n-1),S_mono (Nat.sub_le n 1)]
  rw [H_rep,if_neg (by omega)]
  linarith only [z,conv_u_high n,h,S_lb hn]

lemma S_quad {n i : ℕ} (hi : 2 ≤ i) (h : i ≤ n) (h' : n ≤ 4*i+3) :
    S n ≤ 400000 * S i := by
  have t := mul_le_mul (H_anti h) (rtwice h') (rp _).le (H_nn _)
  linarith only [t,H_low n,H_hi hi,S_nn i]

end ArithmeticTree

/-! ## Disjoint end splits and lower moment estimates -/

namespace ArithmeticTree
open Finset Filter Topology OMA.S_mo_281138

open Formula

lemma both_symm {f : Formula → ℝ} (hf : ∀ x y, value x = value y → f x = f y)
    (i j : ℕ) : cross (both f) i j = cross (both f) j i := by
  unfold cross
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [mul_comm (wt y),both,both,
    hf (add y x) (add x y) (by simp [value,add_comm]),
    hf (mul y x) (mul x y) (by simp [value,mul_comm])]

lemma lobes {n b : ℕ} (hb : 2*b < n) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hs : ∀ i ≤ b, f (n-i) = f i)
    {C : Finset ℕ} (hc : ∀ i ∈ C, b < i ∧ i+b < n) :
    2*(∑ i ∈ range (b+1), f i) + ∑ i ∈ C, f i ≤ ∑ i ∈ range (n+1), f i := by
  let T := range (b+1)
  let R := T.image (n-·)
  have hT {i : ℕ} (h : i ∈ T) : i ≤ b := Nat.le_of_lt_succ (mem_range.mp h)
  have hR {i : ℕ} (h : i ∈ R) : n-b ≤ i ∧ i ≤ n := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := hT hj
    omega
  have h₁ : Disjoint T R := by
    rw [disjoint_left]
    intro i hi hj
    have := hT hi
    have := hR hj
    omega
  have h₂ : Disjoint (T ∪ R) C := by
    rw [disjoint_left]
    intro i hi hj
    have := hc _ hj
    rcases mem_union.mp hi with h|h
    · have := hT h;omega
    · have := hR h;omega
  have h₃ : (T ∪ R) ∪ C ⊆ range (n+1) := by
    intro i hi
    rw [mem_range]
    rcases mem_union.mp hi with h|h
    · rcases mem_union.mp h with h|h
      · have := hT h;omega
      · have := hR h;omega
    · have := hc _ h;omega
  have h₄ : ∑ i ∈ R, f i = ∑ i ∈ T, f i := by
    unfold R
    rw [sum_image]
    · exact sum_congr rfl fun i hi => hs i (hT hi)
    intro i hi j hj h
    have := hT hi
    have := hT hj
    dsimp at h
    omega
  have a := sum_le_sum_of_subset_of_nonneg h₃ (f:=f) (fun i _ _ => hf i)
  rw [sum_union h₂,sum_union h₁,h₄,← two_mul] at a
  exact a

lemma split_lower {f : Formula → ℝ} (hnn : ∀ i x, x ∈ trees i → 0 ≤ f x)
    (hs : ∀ x y, value x = value y → f x = f y)
    (hu : ∀ i x, x ∈ trees i → 2 * f x ≤ f (pl x) + f (pr x))
    {b n : ℕ} (hb : 2*b < n) {C : Finset ℕ} (hc : ∀ i ∈ C, b < i ∧ i+b < n)
    {z : SeqR} (hz : ∀ i ≤ b, 2*(t i * mass f (n-i)) + z i ≤ cross (both f) i (n-i)) :
    (∑ i ∈ range (b+1), steps i * mass f (n-i)) +
      2*(∑ i ∈ range (b+1), z i) + ∑ i ∈ C, cross (both f) i (n-i) ≤ mass f n := by
  have nn (i : ℕ) : 0 ≤ cross (both f) i (n-i) := by
    apply sum_nonneg
    intro x hx
    apply sum_nonneg
    intro y hy
    apply mul_nonneg (mul_pos (wt_pos x) (wt_pos y)).le
    apply add_nonneg
    · apply hnn n
      obtain ⟨lx,vx,_⟩ := trees_iff.mp hx
      obtain ⟨ly,vy,_⟩ := trees_iff.mp hy
      exact trees_iff.mpr ⟨by simp [legal,lx,ly],by
        rw [leaves,vx,vy]
        have := (tree_value hy).1
        omega, by nofun⟩
    · apply hnn n
      have px := (tree_value hx).1.trans (tree_value hx).2
      have py := (tree_value hy).1.trans (tree_value hy).2
      obtain ⟨lx,vx,_⟩ := trees_iff.mp hx
      obtain ⟨ly,vy,_⟩ := trees_iff.mp hy
      exact trees_iff.mpr ⟨by simp [legal,lx,ly,show 1 < value x from px,show 1 < value y from py],by
        rw [leaves,vx,vy]
        have := (tree_value hy).1
        omega,by nofun⟩
  have a := lobes hb nn (fun i hi => by
    rw [Nat.sub_sub_self (by omega : i ≤ n),both_symm hs]) hc
  have e := sum_le_sum (s:=range (b+1)) fun i hi =>
    hz i (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [sum_add_distrib,← mul_sum] at e
  have hu' := mass_mono (n:=n-1) (f:=fun x => 2*f x) (h:=fun x => f (pl x)+f (pr x)) (hu _)
  rw [mass_scale] at hu'
  have start : 0 ≤ (if n=2 then q^2*f (add one one) else 0) := by
    split_ifs
    · exact mul_nonneg (sq_nonneg _) (hnn 2 _ (trees_iff.mpr ⟨rfl,rfl,by nofun⟩))
    exact le_rfl
  have ht : ∑ i ∈ range (b+1), oneAt 1 i * mass f (n-i) ≤ mass f (n-1) := by
    simp only [oneAt,ite_mul,one_mul,zero_mul,sum_ite_eq']
    split_ifs
    · exact le_rfl
    exact mass_nn (hnn _)
  have shift : ∑ i ∈ range (b+1), steps i * mass f (n-i) =
      2*q*(∑ i ∈ range (b+1), oneAt 1 i * mass f (n-i)) +
      4*(∑ i ∈ range (b+1), t i * mass f (n-i)) := by
    simp only [steps,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,mul_sum]
  rw [shift]
  linarith only [start,a,e,mul_le_mul_of_nonneg_left hu' qpos.le,
    mul_le_mul_of_nonneg_left ht qpos.le,mass_rec f n]

end ArithmeticTree

namespace ArithmeticTree
open Finset Filter Topology OMA.S_mo_281138

open Formula

lemma y_split (i j : ℕ) : 2*(t i * u j) + u i * t j ≤ cross (both Y) i j := by
  have h := cross_le (F:=fun x y => 2*(1*Y y)+Y x*1) (G:=both Y) (i:=i) (j:=j) (by
    intro x hx y hy
    rw [both,Y_mul hx hy,Y_comm x y]
    linarith only [Y_add hy hx])
  rw [cross_add (fun _ y => 2*(1*Y y)) (fun x _ => Y x*1),
    cross_const_mul 2 (fun _ y => 1*Y y),cross_sep (fun _ => 1) Y,cross_sep Y (fun _ => 1)] at h
  exact h

lemma lower_u_step {n b : ℕ} (h : 2*b < n) :
    (∑ i ∈ range (b+1), steps i * u (n-i)) +
      2*(∑ i ∈ range (b+1), u i * t (n-i)) ≤ u n := by
  have hu (i : ℕ) (x : Formula) (hx : x ∈ trees i) :
      2*Y x ≤ Y (pl x) + Y (pr x) := by
    rw [unary_log]
    have e := (gain_bounds hx).1
    unfold gain at e
    linarith only [e]
  have he := split_lower (f:=Y) (fun _ _ hx => Y_nn hx) (by intro x y e;rw [Y,Y,e])
    hu h (C:=∅) (by simp) (z:=fun i => u i * t (n-i)) (fun i _ => y_split i _)
  rw [sum_empty,add_zero] at he
  exact he

lemma lower_u {n : ℕ} (hn : 8 ≤ n) : S n ≤ 100000000 * (u n * (n+1)) := by
  let b := n/4
  let a := n-b
  have hb : 4*b ≤ n := by unfold b;omega
  have hb' : n ≤ 4*b+3 := by unfold b;omega
  have ha : a ≤ n := Nat.sub_le _ _
  have ea : n-a = b := by unfold a;omega
  have hr := rp n
  have hs := S_quad (i:=b) (n:=n) (by omega) (by omega) hb'
  let z := S n / (10000000 * r n ^ 3)
  have pt (k : ℕ) (hk : a ≤ k) (hk' : k ≤ n) :
      (∑ i ∈ range (k-a+1), steps i * u (k-i)) + z ≤ u k := by
    have hkb : 2*b < k := by omega
    refine le_trans (add_le_add ?_ ?_) (lower_u_step hkb)
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun i _ _ => mul_nonneg (steps_nn i) (u_nn _))
    · have t0 : ∑ i ∈ range (b+1), u i * (1/40) ≤ (∑ i ∈ range (b+1), u i * t (k-i)) * r n^3 := by
        rw [sum_mul]
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (t_lo (by omega) (by omega)) (u_nn i)
      rw [← sum_mul] at t0
      change S b * (1/40) ≤ _ at t0
      unfold z
      rw [div_le_iff₀ (by positivity)]
      linarith only [hs,t0,S_nn b]
  have low := splice (x:=u) (z:=fun _ => z) ha pt
  rw [ea,← sum_mul] at low
  change acc g b * z ≤ u n at low
  have hgr : r n / 8 ≤ acc g b := by linarith only [rtwice hb',g_acc_ge b]
  have hzn : 0 ≤ z := div_nonneg (S_nn n) (by positivity)
  have e := (mul_le_mul_of_nonneg_right hgr hzn).trans low
  rw [← rsq]
  have ef : r n / 8 * z = S n / (80000000 * r n ^ 2) := by
    unfold z
    field_simp
    ring
  rw [ef,div_le_iff₀ (by positivity)] at e
  linarith only [e,mul_nonneg (u_nn n) (sq_nonneg (r n))]

lemma upper_v {n : ℕ} (hn : 2 ≤ n) : v n * r n ≤ 10000000000 * S n ^ 2 := by
  have h := transfer second_le n
  rw [cv_add,cv_scale,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← cv_assoc, cv_comm g steps] at h
  have gm : cv steps g n ≤ g n := by
    have h' := congrFun green n
    rw [Pi.sub_apply,oneAt,if_neg (by omega)] at h'
    linarith
  have e (i : ℕ) (hi : i ≤ n) : cv g u i ≤ 40000 * S n * g i := by
    apply le_of_mul_le_mul_right _ (rp i)
    linarith only [conv_u_high i,S_mono hi,mul_le_mul_of_nonneg_left (g_lower i) (S_nn n)]
  have h₂ := cv_mono (n:=n) u_nn (v:=cv g u) (w:=(40000*S n) • g) e
  rw [cv_scale,Pi.smul_apply,smul_eq_mul,cv_comm u g,cv_comm u (cv g u)] at h₂
  have t : v n ≤ g n + 4*(40000*S n)*cv g u n := by linarith only [h,h₂,gm]
  have b : (1:ℝ)/10000 ≤ S n ^ 2 := by nlinarith only [S_lb hn]
  linarith only [mul_le_mul_of_nonneg_right t (rp n).le,g_upper n,b,
    mul_le_mul_of_nonneg_left (conv_u_high n) (S_nn n)]

end ArithmeticTree

/-! ## A starting threshold for persistent tails -/

namespace ArithmeticTree
open Finset Filter Topology OMA.S_mo_281138

def level (n : ℕ) : ℝ := ((n:ℝ)+1)*H n

def hit (y : ℝ) (x : Formula) : ℝ := if y < Y x then 1 else 0

def good (y : ℝ) := mass (hit y)

def Persistent (a : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ good (a*level n) n * r n ^3

lemma level_nn (n : ℕ) : 0 ≤ level n := mul_nonneg (by positivity) (H_nn n)

lemma level_pos {n : ℕ} (hn : 2 ≤ n) : 0 < level n := by
  have z := H_low n
  have h := S_lb hn
  have t : 0 < H n * r n := by linarith
  exact mul_pos (by positivity) (pos_of_mul_pos_left t (rp n).le)

lemma level_inf : Tendsto level atTop atTop := by
  have tr : Tendsto r atTop atTop := Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop.2 (fun b => by
      filter_upwards [(tendsto_atTop.1 tendsto_natCast_atTop_atTop) b] with i hi
      change b ≤ (i:ℝ)+1
      linarith))
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop 2,tendsto_atTop.1 tr (400*b)] with n hn hr
  rw [level,← rsq]
  have h : 1/400 ≤ H n * r n := by linarith only [S_lb hn,H_low n]
  linarith only [hr,mul_le_mul_of_nonneg_left h (rp n).le]

lemma hit_nn (y : ℝ) (x : Formula) : 0 ≤ hit y x := by unfold hit;split_ifs <;> norm_num

lemma good_nn (y : ℝ) (n : ℕ) : 0 ≤ good y n :=
  mass_nn fun _ _ => hit_nn _ _

lemma good_anti (n : ℕ) {y z : ℝ} (h : y ≤ z) : good z n ≤ good y n := by
  apply mass_mono
  intro x _
  unfold hit
  split_ifs <;> linarith

lemma hit_mono (h : ℝ) {x y : Formula} (hy : Y x ≤ Y y) : hit h x ≤ hit h y := by
  unfold hit
  split_ifs <;> linarith

lemma pers_mono {a b : ℝ} (h : Persistent a) (hba : b ≤ a) : Persistent b := by
  obtain ⟨δ,hδ,ht⟩ := h
  refine ⟨δ,hδ,?_⟩
  filter_upwards [ht] with n hn
  exact hn.trans (mul_le_mul_of_nonneg_right (good_anti n
    (mul_le_mul_of_nonneg_right hba (level_nn n))) (pow_nonneg (rp n).le 3))

lemma tail_aux (n : ℕ) {y B : ℝ} (hy : 0 ≤ y) (hB : 0 ≤ B) :
    B * u n ≤ B*y*t n + v n + B^2 * good y n := by
  have h := mass_mono (n:=n) (f:=fun x => B*Y x)
    (h:=fun x => B*y + Y x^2 + B^2 * hit y x) (by
      intro x _
      unfold hit
      split_ifs with h
      · nlinarith only [sq_nonneg (B-Y x),sq_nonneg B,sq_nonneg (Y x),mul_nonneg hB hy]
      · linarith only [sq_nonneg (Y x),mul_le_mul_of_nonneg_left (le_of_not_gt h) hB])
  rw [mass_scale B Y,mass_add (fun x => B*y + Y x^2),mass_add (fun _ => B*y),
    mass_num,mass_scale (B^2) (hit y)] at h
  exact h

def a₀ : ℝ := 1/10^14

lemma a₀pos : 0 < a₀ := by unfold a₀;norm_num

lemma start_pers : Persistent a₀ := by
  refine ⟨1/10^30, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 8] with n hn
  have hn' : 2 ≤ n := by omega
  have hs : 0 < S n := lt_of_lt_of_le (by norm_num) (S_lb hn')
  have hr := rp n
  let B := 10^20 * r n * S n
  have hB : 0 ≤ B := by unfold B;positivity
  have h := mul_le_mul_of_nonneg_right
    (tail_aux n (mul_nonneg a₀pos.le (level_nn n)) hB) hr.le
  have hu : (10:ℝ)^12 * S n ^2 ≤ B * u n * r n := by
    have l := lower_u hn
    rw [← rsq] at l
    unfold B
    linarith only [mul_le_mul_of_nonneg_right l hs.le]
  have h₁ : B * (a₀*level n) * t n * r n ≤ (10:ℝ)^6 * 40000 * S n ^2 := by
    have b := mul_le_mul (t_hi n) (H_hi hn') (mul_nonneg (H_nn n) hr.le) zero_le_one
    unfold B a₀ level
    rw [← rsq]
    linarith only [mul_le_mul_of_nonneg_left b hs.le]
  apply le_of_mul_le_mul_right _ (pow_pos hs 2)
  unfold B at h h₁ hu
  linarith only [h,h₁,hu,upper_v hn',sq_nonneg (S n)]

end ArithmeticTree

/-! ## Strict drop from accumulated balanced losses -/

namespace ArithmeticTree
open Finset Filter Topology OMA.S_mo_281138

def band (n : ℕ) := Icc (n/3) (n/2)

lemma band_lb (n : ℕ) : (n:ℝ)+1 ≤ 12*(band n).card := by
  unfold band
  rw [Nat.card_Icc]
  exact_mod_cast (show n+1 ≤ 12*(n/2+1-n/3) by omega)

lemma drop_sum {n : ℕ} (hn : 24 ≤ n) :
    (∑ i ∈ band n, ∑ j ∈ band n, cross loss i j) ≤ H (n/2) - H n := by
  let p := (band n) ×ˢ (band n)
  let w : ℕ × ℕ → Σ _ : ℕ, ℕ := fun x => ⟨x.1+x.2,x.1⟩
  let f : (Σ _ : ℕ, ℕ) → ℝ := fun x => cross loss x.2 (x.1-x.2)
  let s := Ico (n/2+1) (n+1)
  let v := fun k => range (k+1)
  have h₀ : Set.InjOn w (↑p : Set (ℕ × ℕ)) := by
    rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ h
    have a : i+j = i'+j' := congrArg Sigma.fst h
    have b : i=i' := congrArg (fun z : Σ _ : ℕ, ℕ => z.snd) h
    exact Prod.ext b (show j=j' by omega)
  have h₁ : p.image w ⊆ s.sigma v := by
    intro x hx
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hx
    simp only [p,mem_product,band,mem_Icc] at hij
    simp only [w,s,v,mem_sigma,mem_range,mem_Ico]
    omega
  have h₂ : ∑ i ∈ band n, ∑ j ∈ band n, cross loss i j = ∑ x ∈ p.image w, f x := by
    rw [sum_image h₀]
    unfold p
    rw [sum_product]
    simp [f,w]
  have h₃ : ∑ x ∈ s.sigma v, f x = ∑ k ∈ Ico (n/2+1) (n+1), L k := by
    rw [sum_sigma]
    rfl
  rw [h₂]
  apply le_trans (sum_le_sum_of_subset_of_nonneg h₁ (fun _ _ _ => cross_loss_nn _ _))
  rw [h₃,← sum_Ico_add' L (n/2) n 1]
  have h := sum_le_sum (s:=Ico (n/2) n) fun i _ => H_step i
  have t := sum_Ico_sub H (show n/2 ≤ n by omega)
  rw [sum_add_distrib] at h
  rw [sum_sub_distrib] at t
  linarith only [h,t]

lemma band_level {n i : ℕ} (hi : i ∈ band n) : level n / 3 ≤ level i := by
  obtain ⟨a,b⟩ := mem_Icc.mp hi
  have h : (n:ℝ)+1 ≤ 3*((i:ℝ)+1) := by exact_mod_cast (show n+1 ≤ 3*(i+1) by omega)
  unfold level
  linarith only [mul_le_mul h (H_anti (show i ≤ n by omega)) (H_nn n)
    (by positivity)]

lemma good_scale {n i : ℕ} (hi : i ≤ n) (a : ℝ) :
    good a i * r i ^3 ≤ good a i * r n ^3 :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rp i).le (rm hi) 3) (good_nn _ _)

lemma cross_drop {n i j : ℕ} (hi : i ∈ band n) (hj : j ∈ band n)
    (hl : 6 ≤ a₀ * level n) :
    a₀*level n/6 * (good (a₀*level i) i * good (a₀*level j) j) ≤ cross loss i j := by
  unfold good
  rw [← cross_sep,← cross_const_mul]
  apply cross_le
  intro x hx y hy
  unfold hit
  split_ifs with fx fy
  · have l : a₀*level n/3 ≤ Y x := by
      linarith only [fx,mul_le_mul_of_nonneg_left (band_level hi) a₀pos.le]
    have p : a₀*level n/3 ≤ Y y := by
      linarith only [fy,mul_le_mul_of_nonneg_left (band_level hj) a₀pos.le]
    linarith only [loss_low hx hy l p,hl]
  all_goals simp only [zero_mul,mul_zero];exact loss_nn hx hy

lemma strict_drop : ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, (1+η)*H n ≤ H (n/2) := by
  obtain ⟨δ,hδ,hg⟩ := start_pers
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  refine ⟨a₀*δ^2/864, by have := a₀pos; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 24,eventually_ge_atTop (3*N),
    tendsto_atTop.1 level_inf (6/a₀)] with n hn h₀ ht
  have h₁ : 6 ≤ a₀*level n := by rw [div_le_iff₀ a₀pos] at ht; linarith only [ht]
  have fixed (i : ℕ) (hi : i ∈ band n) : δ ≤ good (a₀ * level i) i * r n ^ 3 := by
    obtain ⟨l,h⟩ := mem_Icc.mp hi
    exact (hN i (by omega)).trans (good_scale (by omega) _)
  let a := a₀ * level n / 6 * δ^2
  have pair (i : ℕ) (hi : i ∈ band n) (j : ℕ) (hj : j ∈ band n) :
      a ≤ cross loss i j * r n ^ 6 := by
    have e := mul_le_mul (fixed i hi) (fixed j hj) hδ.le (hδ.le.trans (fixed i hi))
    unfold a
    linarith only [mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ a₀ * level n / 6),
      mul_le_mul_of_nonneg_right (cross_drop hi hj h₁) (pow_nonneg (rp n).le 6)]
  have s := sum_le_sum fun i hi => sum_le_sum (pair i hi)
  simp only [sum_const,nsmul_eq_mul,← sum_mul] at s
  have t := mul_le_mul_of_nonneg_right (drop_sum hn) (pow_nonneg (rp n).le 6)
  have p := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (band_lb n) 2)
    (show 0 ≤ a by unfold a; have := a₀pos; have := level_nn n; positivity)
  unfold a level at s p
  apply le_of_mul_le_mul_right _ (pow_pos (rp n) 6)
  rw [show r n ^ 6 = ((n:ℝ)+1)^3 by rw [← rsq]; ring] at s t ⊢
  linarith only [s,p,t]

end ArithmeticTree

/-! ## Amplification via near-balanced multiplication -/

namespace ArithmeticTree
open Finset Filter Topology OMA.S_mo_281138

open Formula

lemma hit_small (y : ℝ) (i j : ℕ) :
    2*(t i * good y j) + 0 ≤ cross (both (hit y)) i j := by
  unfold good t
  rw [add_zero,← cross_sep,← cross_const_mul]
  apply cross_le
  intro v hv w hw
  have a : Y w ≤ Y (add v w) := by rw [Y_comm];exact Y_add hw hv
  have b : Y w ≤ Y (mul v w) := by rw [Y_mul hv hw];linarith only [Y_nn hv]
  rw [both]
  linarith only [hit_mono y a,hit_mono y b]

lemma hit_large {y a b : ℝ} (h : y ≤ a+b) (i j : ℕ) :
    good a i * good b j ≤ cross (both (hit y)) i j := by
  unfold good
  rw [← cross_sep]
  apply cross_le
  intro v hv w hw
  rw [both]
  apply le_add_of_nonneg_of_le (hit_nn y (add v w))
  unfold hit
  rw [Y_mul hv hw]
  split_ifs <;> linarith

lemma hit_step (y : ℝ) {n b : ℕ} (h : 2*b < n)
    {C : Finset ℕ} (hc : ∀ i ∈ C, b < i ∧ i+b < n) :
    (∑ i ∈ range (b+1), steps i * good y (n-i)) +
      ∑ i ∈ C, cross (both (hit y)) i (n-i) ≤ good y n := by
  have hu (i : ℕ) (x : Formula) (hx : x ∈ trees i) :
      2*hit y x ≤ hit y (pl x) + hit y (pr x) := by
    have p : Y x ≤ Y (pr x) := sub_nonneg.mp (gain_bounds hx).1
    have q : Y x ≤ Y (pl x) := by rw [unary_log];exact p
    linarith only [hit_mono y p,hit_mono y q]
  have he := split_lower (f:=hit y) (fun _ _ _ => hit_nn _ _)
    (by intro x z e;unfold hit Y;rw [e]) hu h hc
    (z:=fun _ => 0) (fun i _ => hit_small y i _)
  simp only [sum_const_zero,mul_zero,add_zero] at he
  exact he

lemma hit_renew {b n : ℕ} (hb : 12*b ≤ n) (hn : 0 < n) {z y : ℝ} (hz : 0 ≤ z)
    (h : ∀ k, n-2*b ≤ k → k ≤ n-b →
      z ≤ ∑ i ∈ Icc (k-n/2) (n/2), cross (both (hit y)) i (k-i)) :
    (b:ℝ) * z / 4 ≤ good y n * r n := by
  let a := n-2*b
  let w : SeqR := fun k => if k ≤ n-b then z else 0
  have hw (k : ℕ) : 0 ≤ w k := by unfold w; split_ifs <;> first | exact hz | exact le_rfl
  have h₁ (k : ℕ) (hk : a ≤ k) (hk' : k ≤ n) :
      (∑ i ∈ range (k-a+1), steps i * good y (k-i)) + w k ≤ good y k := by
    dsimp [a] at hk ⊢
    let C := if k ≤ n-b then Icc (k-n/2) (n/2) else ∅
    have hc : ∀ i ∈ C, 2*b < i ∧ i+2*b < k := by
      intro i hi
      unfold C at hi
      split_ifs at hi
      · have := mem_Icc.mp hi
        omega
      · exact (notMem_empty i hi).elim
    refine le_trans (add_le_add ?_ ?_) (hit_step y (by omega) hc)
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun i _ _ => mul_nonneg (steps_nn i) (good_nn _ _))
    · unfold C w
      split_ifs with h'
      · exact h k hk h'
      · simp
  have e := splice (x:=good y) (z:=w) (show a ≤ n by unfold a;omega) h₁
  have es : Icc b (2*b) ⊆ range (n-a+1) := by
    intro i hi
    have := mem_Icc.mp hi
    rw [mem_range]
    unfold a
    omega
  have lb : ∑ d ∈ Icc b (2*b), z/4 ≤ (∑ d ∈ Icc b (2*b), g d * w (n-d)) * r n := by
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    have := mem_Icc.mp hi
    rw [show w (n-i) = z by unfold w;rw [if_pos (by omega)]]
    linarith only [mul_le_mul_of_nonneg_right (g_compare' (show i ≤ n by omega)) hz]
  simp only [sum_const,nsmul_eq_mul,Nat.card_Icc] at lb
  have lt : (b:ℝ) ≤ ↑(2*b+1-b) := by exact_mod_cast (show b ≤ 2*b+1-b by omega)
  have h₂ := sum_le_sum_of_subset_of_nonneg (f:=fun d => g d * w (n-d))
    es (fun i _ _ => mul_nonneg (g_nonneg i) (hw _))
  linarith only [mul_le_mul_of_nonneg_right (h₂.trans e) (rp n).le,lb,
    mul_le_mul_of_nonneg_right lt hz]

end ArithmeticTree

namespace ArithmeticTree
open Finset Filter Topology OMA.S_mo_281138

lemma tile {n i j : ℕ} {η : ℝ}
    (h : (1+η)*H n ≤ H (n/2))
    (hi : i ≤ n/2) (hj : j ≤ n/2)
    (hk : ((n:ℝ)+1-((i:ℝ)+j+2))*(1+η) ≤ η/2*(n+1)) :
    (1+η/2) * level n ≤ level i + level j := by
  unfold level
  linarith only [mul_le_mul_of_nonneg_left (h.trans (H_anti hi))
      (show 0 ≤ (i:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left (h.trans (H_anti hj)) (show 0 ≤ (j:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right hk (H_nn n)]

lemma boost_at {n b N : ℕ} {η ε δ a : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (hδ : 0 < δ) (ha : 0 < a)
    (hd : (1+η)*H n ≤ H (n/2))
    (hn : 0 < n) (hN : 3*N ≤ n) (hb : 12*b ≤ n)
    (h₁ : ε*(n+1) ≤ 2*(b:ℝ)) (h₂ : 2*(b:ℝ)*(1+η) ≤ η/2*(n+1))
    (hp : ∀ i, N ≤ i → δ ≤ good (a*level i) i * r i ^3) :
    ε^2 * δ^2 / 16 ≤ good ((1+η/2)*a*level n) n * r n ^3 := by
  let y := (1+η/2)*a*level n
  let z := (b:ℝ)*δ^2 / r n ^ 6
  have hr := rp n
  have hz : 0 ≤ z := by unfold z;positivity
  have ht (i : ℕ) (hi : N ≤ i) (hi' : i ≤ n/2) :
      δ ≤ good (a*level i) i * r n ^3 :=
    (hp i hi).trans (good_scale (by omega) _)
  have h₀ (k : ℕ) (hk : n-2*b ≤ k) (hk' : k ≤ n-b) :
      z ≤ ∑ i ∈ Icc (k-n/2) (n/2), cross (both (hit y)) i (k-i) := by
    have pair (i : ℕ) (hi : i ∈ Icc (k-n/2) (n/2)) :
        δ^2 ≤ cross (both (hit y)) i (k-i) * r n ^ 6 := by
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      have e := ht i (by omega) hu
      have f := ht (k-i) (by omega) (by omega)
      have cut : (n:ℝ)+1 ≤ (i:ℝ)+(k-i:ℕ)+2+2*b := by
        exact_mod_cast (show n+1 ≤ i+(k-i)+2+2*b by omega)
      have s := tile hd hu (show k-i ≤ n/2 by omega) (by
        linarith only [h₂,mul_le_mul_of_nonneg_right cut (show 0 ≤ 1+η by positivity)])
      have q : y ≤ a*level i+a*level (k-i) := by
        unfold y
        linarith only [mul_le_mul_of_nonneg_left s ha.le]
      linarith only [mul_le_mul e f hδ.le (hδ.le.trans e),
        mul_le_mul_of_nonneg_right (hit_large q i (k-i)) (pow_nonneg hr.le 6)]
    have q := sum_le_sum pair
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc,← sum_mul] at q
    have bc : (b:ℝ) ≤ ↑(n/2+1-(k-n/2)) := by
      exact_mod_cast (show b ≤ n/2+1-(k-n/2) by omega)
    exact (div_le_iff₀ (pow_pos hr 6)).mpr
      ((mul_le_mul_of_nonneg_right bc (sq_nonneg δ)).trans q)
  have e := hit_renew hb hn hz h₀
  unfold z at e
  rw [← mul_div_assoc,div_right_comm,div_le_iff₀ (pow_pos hr 6)] at e
  rw [← rsq] at h₁
  have l := pow_le_pow_left₀ (mul_nonneg hε.le (sq_nonneg _)) h₁ 2
  apply le_of_mul_le_mul_right _ (pow_pos hr 4)
  unfold y at e
  linarith only [e,mul_le_mul_of_nonneg_right l (sq_nonneg δ)]

lemma boost {η : ℝ} (hη : 0 < η)
    (hd : ∀ᶠ n : ℕ in atTop, (1+η)*H n ≤ H (n/2))
    {a : ℝ} (ha : 0 < a) (hp : Persistent a) : Persistent ((1+η/2)*a) := by
  obtain ⟨δ,hδ,hg⟩ := hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  let ε := η/(16*(1+η))
  have hε : 0 < ε := by unfold ε;positivity
  have he : ε*(1+η) = η/16 := by unfold ε;field_simp
  have hb' : ε ≤ 1/16 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+η by positivity)
    linarith only [he]
  refine ⟨ε^2*δ^2/16, by positivity, ?_⟩
  filter_upwards [hd,eventually_ge_atTop (3*N),eventually_ge_atTop 3,
    tendsto_atTop.1 tendsto_natCast_atTop_atTop ((2:ℝ)/ε)] with n h₀ hn hm hl
  let b := ⌊ε*((n:ℝ)+1)⌋₊
  have fl : (b:ℝ) ≤ ε*(n+1) := Nat.floor_le (by positivity)
  have fr : ε*(n+1) < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have hb : 12*b ≤ n := by
    have e : (3:ℝ) ≤ n := by exact_mod_cast hm
    have l : 12*(b:ℝ) ≤ n := by
      linarith only [e,fl,mul_le_mul_of_nonneg_right hb' (show 0 ≤ (n:ℝ)+1 by positivity)]
    exact_mod_cast l
  have h₁ : ε*(n+1) ≤ 2*(b:ℝ) := by
    rw [div_le_iff₀ hε] at hl
    linarith only [hl,fr,hε]
  have h₂ : 2*(b:ℝ)*(1+η) ≤ η/2*(n+1) := by
    linarith only [mul_le_mul_of_nonneg_right fl (show 0 ≤ 1+η by positivity),
      congrArg (fun x : ℝ => x*(n+1)) he,show 0 ≤ η*((n:ℝ)+1) by positivity]
  exact boost_at hη hε hδ ha h₀ (by omega) hn hb h₁ h₂ hN

lemma persistent_all (B : ℝ) : Persistent B := by
  obtain ⟨η,hη,hd⟩ := strict_drop
  have hk : 1 < 1+η/2 := by linarith only [hη]
  have hp (k : ℕ) : Persistent ((1+η/2)^k * a₀) := by
    induction k with
    | zero => simpa using start_pers
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      exact boost hη hd (by have := a₀pos;positivity) ih
  obtain ⟨k,hk'⟩ := (tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt hk)
    (B/a₀)).exists
  exact pers_mono (hp k) ((div_le_iff₀ a₀pos).mp hk')

end ArithmeticTree

/-! ## Uniform-fiber CDF and conclusion -/

namespace ArithmeticTree
open Finset Filter Topology OMA.S_mo_281138

lemma t_pos {n : ℕ} (hn : 2 ≤ n) : 0 < t n :=
  pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) (t_bounds hn).1) (pow_nonneg (rp n).le 3)

lemma complement (y : ℝ) (n : ℕ) :
    t n - good y n = q^n * ((trees n).filter fun x => (value x:ℝ) ≤ Real.exp y).card := by
  unfold good t mass
  rw [← sum_sub_distrib,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun x hx => ?_
  simp only [hit,Y,Real.lt_log_iff_exp_lt (value_pos hx),wt,(trees_iff.mp hx).2.1]
  split_ifs <;> linarith

lemma cdf_tail {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    cdf (fiber leaves n) value (Real.exp y) = 1 - good y n / t n := by
  have h : t n = q^n * (fiber leaves n).card := by rw [t,mass_const,trees,if_pos hn]
  have c := complement y n
  rw [trees,if_pos hn] at c
  rw [show 1 - good y n / t n = (t n - good y n) / t n by
    rw [sub_div,div_self (t_pos hn).ne']]
  rw [c,cdf,h,mul_div_mul_left _ _ (pow_pos qpos n).ne']

lemma markov (n : ℕ) (y : ℝ) : y * good y n ≤ u n := by
  unfold good u
  rw [← mass_scale]
  apply mass_mono
  intro x hx
  unfold hit
  split_ifs with e
  · simpa using e.le
  · simpa using Y_nn hx

lemma u_upper {n : ℕ} (hn : 2 ≤ n) : u n ≤ 160000 * level n * t n := by
  have hr := rp n
  have h := u_hi n
  rw [← rsq] at h
  have l := mul_le_mul_of_nonneg_left (t_bounds hn).1 (mul_nonneg (H_nn n) hr.le)
  apply le_of_mul_le_mul_right _ (pow_pos hr 2)
  unfold level
  rw [← rsq]
  linarith only [h,H_low n,l]

lemma tight {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
    1-ε < cdf (fiber leaves n) value (Real.exp (B*level n)) := by
  let B := 160001/ε
  have hB : 0 < B := by unfold B;positivity
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [cdf_tail hn,sub_lt_sub_iff_left,div_lt_iff₀ (t_pos hn)]
  have h : B * ε = 160001 := by unfold B;field_simp
  apply lt_of_mul_lt_mul_left _ (mul_pos hB (level_pos hn)).le
  linarith only [markov n (B*level n),u_upper hn,
    congrArg (fun x : ℝ => x*level n*t n) h,mul_pos (level_pos hn) (t_pos hn)]

lemma tall (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
    cdf (fiber leaves n) value (Real.exp (B*level n)) ≤ 1-δ := by
  obtain ⟨δ,hδ,hp⟩ := persistent_all B
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop 2,hp] with n hn h
  rw [cdf_tail hn,sub_le_sub_iff_left,le_div_iff₀ (t_pos hn)]
  apply le_of_mul_le_mul_right _ (pow_pos (rp n) 3)
  linarith only [h,mul_le_mul_of_nonneg_left (t_hi n) hδ.le]

theorem finish : OMA.R_mo_281138_R1.H2 :=
  ⟨level,level_inf,fun _ h => tight h,fun B _ => tall B⟩

end ArithmeticTree

theorem result : OMA.R_mo_281138_R1.H2 := ArithmeticTree.finish

end
end Child1

-- Adapted from proofs/mo-281138.R1.H3.lean.
namespace Child2

/-!
# Proof of mo-281138.R1.H3

We prove that the mean arithmetic value of a uniformly random legal ordered arithmetic formula
with `n` leaves satisfies
`mean (fiber leaves n) value / ((Real.sqrt 2 - 1) / (3 / Real.sqrt 5 - 1)) ^ n → K`
for an explicit positive constant `K > 0`.

## Proof outline
1. Structural induction shows that every legal formula `t` satisfies `1 ≤ leaves t`,
   `t ∈ bounded (leaves t)`, and `1 < value t ↔ 1 < leaves t`. Thus `fiber leaves n` decomposes
   disjointly into `add` pairs (`1 ≤ k ≤ n - 1`) and `mul` pairs (`2 ≤ k ≤ n - 2`), yielding
   exact quadratic identities in `PowerSeries ℝ` for `A = ∑ a_n X^n` and `B = ∑ b_n X^n`:
   `A = X + A^2 + (A - X)^2` and `B = X + 2 A B + (B - X)^2`.
2. Using the formal derivative `PowerSeries.derivative ℝ`, we prove purely algebraically that the
   binomial series `cS` for `(1 - X)^{1/2}` and `dS` for `(1 - X)^{-1/2}` satisfy
   `cS^2 = 1 - X` and `(1 - X) * dS^2 = 1`, and that `|c n| * n^2` is monotone increasing for
   `n ≥ 1` (giving `|c (n - k) / c n| ≤ 4` for `k ≤ n / 2` and `|c n| ≥ 1 / (2 n^2)` without
   Stirling's formula).
3. Factoring `1 - 4 X - 4 X^2 = (1 - α X)(1 - β X)` and
   `1 - 5 X - 5 X^2 = (1 - γ X)(1 - δ X)` with `α = 2 (√2 + 1)` and `γ = (5 + 3 √5) / 2`, we
   express `A` and `B` explicitly in `PowerSeries ℝ` as
   `A = (1 + 2 X - cS(α X) cS(β X)) / 4` and
   `B = (1 + 2 X - 2 A - cS(γ X) cS(δ X) cS(-X) G) / 2`,
   where `G = ∑ d_m U^m` is the formal series for `H^{-1/2} = (1 - U)^{-1/2}` and
   `∑' k, |U_k| (9/50)^k < 1/2`.
4. A single dominated-convergence transfer lemma for `cS(λ X) * g` (when `g` is `ℓ¹_r`-summable
   with `λ * r > 1`) yields `a_n / ((-c_n) α^n) → L_A > 0` and `b_n / ((-c_n) γ^n) → L_B > 0`.
   Dividing cancels `-c_n` and yields `mean (fiber leaves n) value / (γ / α)^n → L_B / L_A > 0`,
   with `γ / α = (√2 - 1) / (3 / √5 - 1)`.
-/

namespace MO281138H3

noncomputable section

open OMA.S_mo_281138 Filter PowerSeries
open scoped Topology BigOperators

/- ### Section 1: Combinatorial recurrences for `fiber leaves n` -/

lemma leaves_pos (t : Formula) : 1 ≤ leaves t := by
  induction t with
  | one => decide
  | add x y ihx ihy => simp [leaves]; omega
  | mul x y ihx ihy => simp [leaves]; omega

lemma one_mem_bounded (n : ℕ) : Formula.one ∈ bounded n := by
  cases n with
  | zero => simp [bounded]
  | succ n => simp [bounded]

lemma mem_bounded_of_leaves_le (t : Formula) : ∀ n : ℕ, leaves t ≤ n → t ∈ bounded n := by
  induction t with
  | one =>
    intro n _
    exact one_mem_bounded n
  | add x y ihx ihy =>
    intro n hn
    have hx1 := leaves_pos x
    have hy1 := leaves_pos y
    cases n with
    | zero => simp [leaves] at hn; omega
    | succ m =>
      have hxm : leaves x ≤ m := by simp [leaves] at hn; omega
      have hym : leaves y ≤ m := by simp [leaves] at hn; omega
      simp only [bounded, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.product_eq_sprod, Finset.mem_product]
      exact Or.inr (Or.inl ⟨⟨x, y⟩, ⟨ihx m hxm, ihy m hym⟩, rfl⟩)
  | mul x y ihx ihy =>
    intro n hn
    have hx1 := leaves_pos x
    have hy1 := leaves_pos y
    cases n with
    | zero => simp [leaves] at hn; omega
    | succ m =>
      have hxm : leaves x ≤ m := by simp [leaves] at hn; omega
      have hym : leaves y ≤ m := by simp [leaves] at hn; omega
      simp only [bounded, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.product_eq_sprod, Finset.mem_product]
      exact Or.inr (Or.inr ⟨⟨x, y⟩, ⟨ihx m hxm, ihy m hym⟩, rfl⟩)

lemma value_pos_of_legal (t : Formula) : 1 ≤ value t := by
  induction t with
  | one => decide
  | add x y ihx ihy => simp [value]; omega
  | mul x y ihx ihy => simp [value]; exact Nat.mul_pos ihx ihy

lemma one_lt_value_iff_of_legal {t : Formula} (ht : legal t = true) :
    1 < value t ↔ 1 < leaves t := by
  induction t with
  | one => simp [value, leaves]
  | add x y _ _ =>
    have hx := value_pos_of_legal x
    have hy := value_pos_of_legal y
    have hxl := leaves_pos x
    have hyl := leaves_pos y
    simp only [value, leaves]
    constructor <;> intro _ <;> omega
  | mul x y _ _ =>
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at ht
    have hxl := leaves_pos x
    have hyl := leaves_pos y
    simp only [value, leaves]
    constructor
    · intro _; omega
    · intro _; nlinarith [ht.1.2, ht.2]

lemma mem_fiber_leaves_iff (n : ℕ) (t : Formula) :
    t ∈ fiber leaves n ↔ legal t = true ∧ leaves t = n := by
  simp only [fiber, Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨mem_bounded_of_leaves_le t n h2.le, h1, h2⟩

def aSeq (n : ℕ) : ℝ := ((fiber leaves n).card : ℝ)

def bSeq (n : ℕ) : ℝ := ∑ t ∈ fiber leaves n, (value t : ℝ)

lemma aSeq_zero : aSeq 0 = 0 := by
  unfold aSeq
  have hem : fiber leaves 0 = ∅ := by
    ext t
    simp only [mem_fiber_leaves_iff, Finset.notMem_empty, iff_false, not_and]
    intro _ h0
    have := leaves_pos t
    omega
  rw [hem]; simp

lemma bSeq_zero : bSeq 0 = 0 := by
  unfold bSeq
  have hem : fiber leaves 0 = ∅ := by
    ext t
    simp only [mem_fiber_leaves_iff, Finset.notMem_empty, iff_false, not_and]
    intro _ h0
    have := leaves_pos t
    omega
  rw [hem]; simp

lemma fiber_leaves_one : fiber leaves 1 = {Formula.one} := by
  ext t
  simp only [mem_fiber_leaves_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hl⟩
    cases t with
    | one => rfl
    | add x y =>
      have := leaves_pos x; have := leaves_pos y; simp [leaves] at hl; omega
    | mul x y =>
      have := leaves_pos x; have := leaves_pos y; simp [leaves] at hl; omega
  · rintro rfl; simp [legal, leaves]

lemma aSeq_one : aSeq 1 = 1 := by simp [aSeq, fiber_leaves_one]

lemma bSeq_one : bSeq 1 = 1 := by simp [bSeq, fiber_leaves_one, value]

lemma fiber_leaves_decomp {n : ℕ} (hn : 2 ≤ n) :
    fiber leaves n =
      ((Finset.range (n + 1)).biUnion fun k =>
        (fiber leaves k ×ˢ fiber leaves (n - k)).image fun p => Formula.add p.1 p.2) ∪
      ((Finset.Icc 2 (n - 2)).biUnion fun k =>
        (fiber leaves k ×ˢ fiber leaves (n - k)).image fun p => Formula.mul p.1 p.2) := by
  ext t
  simp only [mem_fiber_leaves_iff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_Icc, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨hleg, hlen⟩
    cases t with
    | one => simp [leaves] at hlen; omega
    | add x y =>
      simp only [legal, Bool.and_eq_true] at hleg
      simp only [leaves] at hlen
      left
      refine ⟨leaves x, by omega, (x, y), ⟨⟨hleg.1, rfl⟩, ⟨hleg.2, by dsimp; omega⟩⟩, rfl⟩
    | mul x y =>
      simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at hleg
      simp only [leaves] at hlen
      have hx2 : 2 ≤ leaves x := by
        have := (one_lt_value_iff_of_legal hleg.1.1.1).mp hleg.1.2; omega
      have hy2 : 2 ≤ leaves y := by
        have := (one_lt_value_iff_of_legal hleg.1.1.2).mp hleg.2; omega
      right
      refine ⟨leaves x, ⟨hx2, by omega⟩, (x, y),
        ⟨⟨hleg.1.1.1, rfl⟩, ⟨hleg.1.1.2, by dsimp; omega⟩⟩, rfl⟩
  · rintro (⟨k, hk, ⟨x, y⟩, ⟨⟨hxleg, hxl⟩, ⟨hyleg, hyl⟩⟩, rfl⟩ |
            ⟨k, hk, ⟨x, y⟩, ⟨⟨hxleg, hxl⟩, ⟨hyleg, hyl⟩⟩, rfl⟩)
    · dsimp at hxl hyl
      refine ⟨by simp [legal, hxleg, hyleg], ?_⟩
      have := leaves_pos x; have := leaves_pos y
      simp only [leaves]; omega
    · have hxl' : leaves x = k := hxl
      have hyl' : leaves y = n - k := hyl
      have hxv : 1 < value x := (one_lt_value_iff_of_legal hxleg).mpr (by omega)
      have hyv : 1 < value y := (one_lt_value_iff_of_legal hyleg).mpr (by omega)
      refine ⟨by simp [legal, hxleg, hyleg, hxv, hyv], ?_⟩
      simp only [leaves]; omega

lemma aSeq_rec {n : ℕ} (hn : 2 ≤ n) :
    aSeq n =
      (∑ k ∈ Finset.range (n + 1), aSeq k * aSeq (n - k)) +
      (∑ k ∈ Finset.range (n + 1),
        (if k = 1 then 0 else aSeq k) * (if n - k = 1 then 0 else aSeq (n - k))) := by
  let addPart : Finset Formula :=
    (Finset.range (n + 1)).biUnion fun k =>
      (fiber leaves k ×ˢ fiber leaves (n - k)).image fun p => Formula.add p.1 p.2
  let mulPart : Finset Formula :=
    (Finset.Icc 2 (n - 2)).biUnion fun k =>
      (fiber leaves k ×ˢ fiber leaves (n - k)).image fun p => Formula.mul p.1 p.2
  have hdj : Disjoint addPart mulPart := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [addPart, mulPart, Finset.mem_biUnion, Finset.mem_image] at ht1 ht2
    obtain ⟨_, _, _, _, rfl⟩ := ht1
    obtain ⟨_, _, _, _, h⟩ := ht2
    exact Formula.noConfusion h
  have hadd_disj : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ)
      (fun k => (fiber leaves k ×ˢ fiber leaves (n - k)).image fun p => Formula.add p.1 p.2) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨⟨x₁, y₁⟩, h1, rfl⟩ := Finset.mem_image.mp ht1
    obtain ⟨⟨x₂, y₂⟩, h2, heq⟩ := Finset.mem_image.mp ht2
    cases heq
    have hk1 := ((mem_fiber_leaves_iff k₁ x₁).mp (Finset.mem_product.mp h1).1).2
    have hk2 := ((mem_fiber_leaves_iff k₂ x₁).mp (Finset.mem_product.mp h2).1).2
    exact hne (hk1.symm.trans hk2)
  have hmul_disj : Set.PairwiseDisjoint (↑(Finset.Icc 2 (n - 2)) : Set ℕ)
      (fun k => (fiber leaves k ×ˢ fiber leaves (n - k)).image fun p => Formula.mul p.1 p.2) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨⟨x₁, y₁⟩, h1, rfl⟩ := Finset.mem_image.mp ht1
    obtain ⟨⟨x₂, y₂⟩, h2, heq⟩ := Finset.mem_image.mp ht2
    cases heq
    have hk1 := ((mem_fiber_leaves_iff k₁ x₁).mp (Finset.mem_product.mp h1).1).2
    have hk2 := ((mem_fiber_leaves_iff k₂ x₁).mp (Finset.mem_product.mp h2).1).2
    exact hne (hk1.symm.trans hk2)
  have hadd_inj : Function.Injective (fun p : Formula × Formula => Formula.add p.1 p.2) := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h; cases h; rfl
  have hmul_inj : Function.Injective (fun p : Formula × Formula => Formula.mul p.1 p.2) := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h; cases h; rfl
  have hcard_add : addPart.card = ∑ k ∈ Finset.range (n + 1), (fiber leaves k).card * (fiber leaves (n - k)).card := by
    rw [Finset.card_biUnion hadd_disj]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.card_image_of_injective _ hadd_inj, Finset.card_product]
  have hcard_mul : mulPart.card = ∑ k ∈ Finset.Icc 2 (n - 2), (fiber leaves k).card * (fiber leaves (n - k)).card := by
    rw [Finset.card_biUnion hmul_disj]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.card_image_of_injective _ hmul_inj, Finset.card_product]
  have htot : (fiber leaves n).card = addPart.card + mulPart.card := by
    rw [fiber_leaves_decomp hn, Finset.card_union_of_disjoint hdj]
  have hmul_eq :
      (∑ k ∈ Finset.Icc 2 (n - 2), aSeq k * aSeq (n - k)) =
      ∑ k ∈ Finset.range (n + 1),
        (if k = 1 then 0 else aSeq k) * (if n - k = 1 then 0 else aSeq (n - k)) := by
    symm
    rw [← Finset.sum_subset (s₁ := Finset.Icc 2 (n - 2)) (s₂ := Finset.range (n + 1))]
    · apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have h1 : k ≠ 1 := by omega
      have h2 : n - k ≠ 1 := by omega
      simp [h1, h2]
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k hk hnot
      have hk' := Finset.mem_range.mp hk
      have hcases : k = 0 ∨ k = 1 ∨ n - k = 1 ∨ n - k = 0 := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
        omega
      rcases hcases with rfl | rfl | h1 | h0
      · simp [aSeq_zero]
      · simp
      · simp [h1]
      · simp [h0, aSeq_zero]
  change ((fiber leaves n).card : ℝ) = _
  rw [htot, Nat.cast_add, hcard_add, hcard_mul, Nat.cast_sum, Nat.cast_sum]
  simp only [Nat.cast_mul]
  change (∑ k ∈ Finset.range (n + 1), aSeq k * aSeq (n - k)) +
      (∑ k ∈ Finset.Icc 2 (n - 2), aSeq k * aSeq (n - k)) = _
  rw [hmul_eq]

lemma bSeq_rec {n : ℕ} (hn : 2 ≤ n) :
    bSeq n =
      2 * (∑ k ∈ Finset.range (n + 1), aSeq k * bSeq (n - k)) +
      (∑ k ∈ Finset.range (n + 1),
        (if k = 1 then 0 else bSeq k) * (if n - k = 1 then 0 else bSeq (n - k))) := by
  let addPart : Finset Formula :=
    (Finset.range (n + 1)).biUnion fun k =>
      (fiber leaves k ×ˢ fiber leaves (n - k)).image fun p => Formula.add p.1 p.2
  let mulPart : Finset Formula :=
    (Finset.Icc 2 (n - 2)).biUnion fun k =>
      (fiber leaves k ×ˢ fiber leaves (n - k)).image fun p => Formula.mul p.1 p.2
  have hdj : Disjoint addPart mulPart := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [addPart, mulPart, Finset.mem_biUnion, Finset.mem_image] at ht1 ht2
    obtain ⟨_, _, _, _, rfl⟩ := ht1
    obtain ⟨_, _, _, _, h⟩ := ht2
    exact Formula.noConfusion h
  have hadd_disj : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ)
      (fun k => (fiber leaves k ×ˢ fiber leaves (n - k)).image fun p => Formula.add p.1 p.2) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨⟨x₁, y₁⟩, h1, rfl⟩ := Finset.mem_image.mp ht1
    obtain ⟨⟨x₂, y₂⟩, h2, heq⟩ := Finset.mem_image.mp ht2
    cases heq
    have hk1 := ((mem_fiber_leaves_iff k₁ x₁).mp (Finset.mem_product.mp h1).1).2
    have hk2 := ((mem_fiber_leaves_iff k₂ x₁).mp (Finset.mem_product.mp h2).1).2
    exact hne (hk1.symm.trans hk2)
  have hmul_disj : Set.PairwiseDisjoint (↑(Finset.Icc 2 (n - 2)) : Set ℕ)
      (fun k => (fiber leaves k ×ˢ fiber leaves (n - k)).image fun p => Formula.mul p.1 p.2) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨⟨x₁, y₁⟩, h1, rfl⟩ := Finset.mem_image.mp ht1
    obtain ⟨⟨x₂, y₂⟩, h2, heq⟩ := Finset.mem_image.mp ht2
    cases heq
    have hk1 := ((mem_fiber_leaves_iff k₁ x₁).mp (Finset.mem_product.mp h1).1).2
    have hk2 := ((mem_fiber_leaves_iff k₂ x₁).mp (Finset.mem_product.mp h2).1).2
    exact hne (hk1.symm.trans hk2)
  have hadd_inj : Function.Injective (fun p : Formula × Formula => Formula.add p.1 p.2) := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h; cases h; rfl
  have hmul_inj : Function.Injective (fun p : Formula × Formula => Formula.mul p.1 p.2) := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h; cases h; rfl
  have hsum_add :
      (∑ t ∈ addPart, (value t : ℝ)) =
        2 * ∑ k ∈ Finset.range (n + 1), aSeq k * bSeq (n - k) := by
    rw [Finset.sum_biUnion hadd_disj]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (∑ t ∈ (fiber leaves k ×ˢ fiber leaves (n - k)).image (fun p => Formula.add p.1 p.2),
          (value t : ℝ)) =
          bSeq k * aSeq (n - k) + aSeq k * bSeq (n - k) := by
      intro k _
      rw [Finset.sum_image (fun _ _ _ _ h => hadd_inj h)]
      simp only [value, Nat.cast_add, Finset.sum_add_distrib, Finset.sum_product]
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, aSeq, bSeq]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hrev : (∑ k ∈ Finset.range (n + 1), bSeq k * aSeq (n - k)) =
        ∑ k ∈ Finset.range (n + 1), aSeq k * bSeq (n - k) := by
      rw [← Finset.sum_range_reflect (fun k => bSeq k * aSeq (n - k)) (n + 1)]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have h1 : n + 1 - 1 - k = n - k := by omega
      have h2 : n - (n - k) = k := by omega
      rw [h1, h2, mul_comm]
    rw [hrev, two_mul]
  have hsum_mul :
      (∑ t ∈ mulPart, (value t : ℝ)) =
        ∑ k ∈ Finset.range (n + 1),
          (if k = 1 then 0 else bSeq k) * (if n - k = 1 then 0 else bSeq (n - k)) := by
    rw [Finset.sum_biUnion hmul_disj]
    have hterm : ∀ k ∈ Finset.Icc 2 (n - 2),
        (∑ t ∈ (fiber leaves k ×ˢ fiber leaves (n - k)).image (fun p => Formula.mul p.1 p.2),
          (value t : ℝ)) = bSeq k * bSeq (n - k) := by
      intro k _
      rw [Finset.sum_image (fun _ _ _ _ h => hmul_inj h)]
      simp only [value, Nat.cast_mul, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul, bSeq]
    rw [Finset.sum_congr rfl hterm]
    symm
    rw [← Finset.sum_subset (s₁ := Finset.Icc 2 (n - 2)) (s₂ := Finset.range (n + 1))]
    · apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have h1 : k ≠ 1 := by omega
      have h2 : n - k ≠ 1 := by omega
      simp [h1, h2]
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k hk hnot
      have hk' := Finset.mem_range.mp hk
      have hcases : k = 0 ∨ k = 1 ∨ n - k = 1 ∨ n - k = 0 := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
        omega
      rcases hcases with rfl | rfl | h1 | h0
      · simp [bSeq_zero]
      · simp
      · simp [h1]
      · simp [h0, bSeq_zero]
  change (∑ t ∈ fiber leaves n, (value t : ℝ)) = _
  rw [fiber_leaves_decomp hn, Finset.sum_union hdj, hsum_add, hsum_mul]

/- ### Section 2: Binomial power series `cS` for `(1 - X)^{1/2}` and `dS` for `(1 - X)^{-1/2}` -/

/-- Taylor coefficients of `(1 - X)^{1/2}`. -/
def cCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((2 * (n : ℝ) - 1) / (2 * ((n : ℝ) + 1))) * cCoeff n

/-- Taylor coefficients of `(1 - X)^{-1/2}`. -/
def dCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) * dCoeff n

def cSeries : PowerSeries ℝ := PowerSeries.mk cCoeff

def dSeries : PowerSeries ℝ := PowerSeries.mk dCoeff

lemma cCoeff_neg {n : ℕ} (hn : 1 ≤ n) : cCoeff n < 0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [cCoeff]
      norm_num
    | succ m =>
      have hm : cCoeff (m + 1) < 0 := ih (by omega)
      simp only [cCoeff]
      have hpos : 0 < (2 * ((m + 1 : ℕ) : ℝ) - 1) / (2 * (((m + 1 : ℕ) : ℝ) + 1)) := by
        apply div_pos <;> push_cast <;> linarith
      exact mul_neg_of_pos_of_neg hpos hm

lemma abs_cCoeff_le_one (n : ℕ) : |cCoeff n| ≤ 1 := by
  induction n with
  | zero => simp [cCoeff]
  | succ k ih =>
    rw [cCoeff, abs_mul]
    have hfac : |(2 * (k : ℝ) - 1) / (2 * ((k : ℝ) + 1))| ≤ 1 := by
      rw [abs_le]
      have hd : 0 < 2 * ((k : ℝ) + 1) := by positivity
      constructor
      · rw [le_div_iff₀ hd]; linarith
      · rw [div_le_iff₀ hd]; linarith
    calc
      |(2 * (k : ℝ) - 1) / (2 * ((k : ℝ) + 1))| * |cCoeff k| ≤ 1 * 1 :=
        mul_le_mul hfac ih (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma dCoeff_nonneg (n : ℕ) : 0 ≤ dCoeff n := by
  induction n with
  | zero => simp [dCoeff]
  | succ k ih =>
    rw [dCoeff]
    exact mul_nonneg (by positivity) ih

lemma dCoeff_le_one (n : ℕ) : dCoeff n ≤ 1 := by
  induction n with
  | zero => simp [dCoeff]
  | succ k ih =>
    rw [dCoeff]
    have hfac : (2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc
      (2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) * dCoeff k ≤ 1 * 1 :=
        mul_le_mul hfac ih (dCoeff_nonneg k) zero_le_one
      _ = 1 := one_mul 1

/-- Key elementary monotonicity: `(-cCoeff n) * n^2` is increasing for `n ≥ 1`. -/
lemma neg_cCoeff_mul_sq_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (-cCoeff m) * (m : ℝ) ^ 2 ≤ (-cCoeff n) * (n : ℝ) ^ 2 := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    have hk : 1 ≤ k := le_trans hm hmk
    have hc : 0 < -cCoeff k := neg_pos.mpr (cCoeff_neg hk)
    have hstep : (-cCoeff k) * (k : ℝ) ^ 2 ≤ (-cCoeff (k + 1)) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [cCoeff, neg_mul_eq_mul_neg]
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hd : 0 < 2 * ((k : ℝ) + 1) := by positivity
      have hratio : (k : ℝ) ^ 2 ≤
          ((2 * (k : ℝ) - 1) / (2 * ((k : ℝ) + 1))) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast
        rw [div_mul_eq_mul_div, le_div_iff₀ hd]
        nlinarith
      nlinarith
    exact ih.trans hstep

lemma neg_cCoeff_lower {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * (n : ℝ) ^ 2) ≤ -cCoeff n := by
  have h := neg_cCoeff_mul_sq_mono (le_refl 1) hn
  have hc1 : -cCoeff 1 = 1 / 2 := by simp [cCoeff]; norm_num
  rw [hc1] at h
  have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma abs_cCoeff_ratio_le_four {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n / 2) :
    |cCoeff (n - k) / cCoeff n| ≤ 4 := by
  have hnk : 1 ≤ n - k := by omega
  have h1 := neg_cCoeff_mul_sq_mono hnk (Nat.sub_le n k)
  have hcn : 0 < -cCoeff n := neg_pos.mpr (cCoeff_neg (by omega))
  have hcnk : 0 < -cCoeff (n - k) := neg_pos.mpr (cCoeff_neg hnk)
  have h2 : |cCoeff (n - k) / cCoeff n| = (-cCoeff (n - k)) / (-cCoeff n) := by
    rw [← neg_div_neg_eq, abs_of_pos (div_pos hcnk hcn)]
  rw [h2, div_le_iff₀ hcn]
  have hhalf : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by
    have : n ≤ 2 * (n - k) := by omega
    exact_mod_cast this
  have hsq : (n : ℝ) ^ 2 ≤ 4 * ((n - k : ℕ) : ℝ) ^ 2 := by nlinarith
  have hpos_nk : 0 < ((n - k : ℕ) : ℝ) ^ 2 := by positivity
  nlinarith

lemma tendsto_cCoeff_ratio (k : ℕ) :
    Tendsto (fun n : ℕ => cCoeff (n - k) / cCoeff n) atTop (𝓝 1) := by
  induction k with
  | zero =>
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : cCoeff n ≠ 0 := (cCoeff_neg hn).ne
    simp [div_self hne]
  | succ k ih =>
    have hstep : Tendsto (fun n : ℕ => cCoeff (n - (k + 1)) / cCoeff (n - k)) atTop (𝓝 1) := by
      have hlim : Tendsto (fun m : ℕ => (2 * ((m : ℝ) + 1)) / (2 * (m : ℝ) - 1)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun m : ℕ => (2 + 2 / (m : ℝ)) / (2 - 1 / (m : ℝ))) atTop
            (𝓝 ((2 + 2 * 0) / (2 - 1 * 0))) := by
          refine Tendsto.div ?_ ?_ (by norm_num)
          · exact tendsto_const_nhds.add (tendsto_const_nhds.mul
              (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
          · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul
              (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
        have h2 : (2 + 2 * (0 : ℝ)) / (2 - 1 * 0) = 1 := by norm_num
        rw [h2] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hden : 2 * (m : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        field_simp
      have hcomp := hlim.comp (tendsto_sub_atTop_nat (k + 1))
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop (k + 2)] with n hn
      have hnk : n - k = (n - (k + 1)) + 1 := by omega
      have hcnk : cCoeff (n - (k + 1)) ≠ 0 := (cCoeff_neg (by omega)).ne
      have hnum : (2 * ((n - (k + 1) : ℕ) : ℝ) - 1) ≠ 0 := by
        have : (1 : ℝ) ≤ ((n - (k + 1) : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - (k + 1) by omega)
        linarith
      have hden : (2 * (((n - (k + 1) : ℕ) : ℝ) + 1)) ≠ 0 := by positivity
      dsimp only [Function.comp_def]
      rw [hnk, cCoeff]
      field_simp
    have hmul := hstep.mul ih
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 2)] with n hn
    have hne : cCoeff (n - k) ≠ 0 := (cCoeff_neg (by omega)).ne
    field_simp

lemma coeff_mul_range (f g : PowerSeries ℝ) (n : ℕ) :
    coeff n (f * g) = ∑ k ∈ Finset.range (n + 1), coeff k f * coeff (n - k) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g) n

lemma coeff_X_mul (f : PowerSeries ℝ) (n : ℕ) :
    coeff n (X * f) = if n = 0 then 0 else coeff (n - 1) f := by
  cases n with
  | zero => simp [coeff_mul_range, PowerSeries.coeff_X]
  | succ m =>
    rw [coeff_mul_range]
    have h1 : 1 ∈ Finset.range (m + 1 + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro k _ hk; simp [PowerSeries.coeff_X, hk]
    · intro h; exact absurd h1 h

lemma cSeries_sq : cSeries * cSeries = 1 - X := by
  have hdiff : C (2 : ℝ) * (1 - X) * PowerSeries.derivative ℝ cSeries = -cSeries := by
    apply PowerSeries.ext
    intro n
    rw [mul_assoc, PowerSeries.coeff_C_mul, sub_mul, one_mul, map_sub, map_neg]
    simp only [PowerSeries.coeff_derivative, coeff_X_mul, cSeries, PowerSeries.coeff_mk]
    cases n with
    | zero =>
      simp only [ite_true, sub_zero, Nat.cast_zero, zero_add, mul_one, cCoeff]
      ring
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel, cCoeff]
      push_cast
      have hden : (2 * ((m : ℝ) + 1 + 1)) ≠ 0 := by positivity
      field_simp
      ring
  have hP : (1 - X) * PowerSeries.derivative ℝ (cSeries * cSeries) = -(cSeries * cSeries) := by
    have hleib := (PowerSeries.derivative ℝ).leibniz cSeries cSeries
    have h2 : PowerSeries.derivative ℝ (cSeries * cSeries) =
        C (2 : ℝ) * PowerSeries.derivative ℝ cSeries * cSeries := by
      rw [hleib, smul_eq_mul]
      have hC2 : C (2 : ℝ) = (2 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 2
      rw [hC2]
      ring
    rw [h2]
    calc
      (1 - X) * (C (2 : ℝ) * PowerSeries.derivative ℝ cSeries * cSeries)
        = (C (2 : ℝ) * (1 - X) * PowerSeries.derivative ℝ cSeries) * cSeries := by ring
      _ = (-cSeries) * cSeries := by rw [hdiff]
      _ = -(cSeries * cSeries) := by ring
  set P : PowerSeries ℝ := cSeries * cSeries
  have hP_rec (n : ℕ) : (n + 1 : ℝ) * coeff (n + 1) P = ((n : ℝ) - 1) * coeff n P := by
    have h := congrArg (coeff n) hP
    rw [sub_mul, one_mul, map_sub, map_neg, PowerSeries.coeff_derivative, coeff_X_mul] at h
    cases n with
    | zero =>
      simp only [ite_true, sub_zero, Nat.cast_zero, zero_add] at h ⊢
      linarith
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel, PowerSeries.coeff_derivative] at h ⊢
      push_cast at h ⊢
      linarith
  have hP0 : coeff 0 P = 1 := by
    simp [P, coeff_mul_range, cSeries, cCoeff]
  have hP1 : coeff 1 P = -1 := by
    have h := hP_rec 0
    simp only [Nat.cast_zero, zero_add, zero_sub, hP0] at h
    linarith
  have hP2 : coeff 2 P = 0 := by
    have h := hP_rec 1
    simp only [Nat.cast_one, sub_self, zero_mul] at h
    linarith
  have hP_ge2 : ∀ m : ℕ, coeff (m + 2) P = 0 := by
    intro m
    induction m with
    | zero => exact hP2
    | succ m ih =>
      have h := hP_rec (m + 2)
      rw [ih, mul_zero] at h
      have hpos : ((m + 2 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h).resolve_left hpos
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [hP0]
  | succ m =>
    cases m with
    | zero => simp [hP1, PowerSeries.coeff_X]
    | succ k => simp [hP_ge2 k, PowerSeries.coeff_X]

lemma dSeries_sq_coeff (n : ℕ) : coeff n (dSeries * dSeries) = 1 := by
  have hdiff : C (2 : ℝ) * (1 - X) * PowerSeries.derivative ℝ dSeries = dSeries := by
    apply PowerSeries.ext
    intro n
    rw [mul_assoc, PowerSeries.coeff_C_mul, sub_mul, one_mul, map_sub]
    simp only [PowerSeries.coeff_derivative, coeff_X_mul, dSeries, PowerSeries.coeff_mk]
    cases n with
    | zero =>
      simp only [ite_true, sub_zero, Nat.cast_zero, zero_add, mul_one, dCoeff]
      ring
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel, dCoeff]
      push_cast
      have hden : (2 * ((m : ℝ) + 1 + 1)) ≠ 0 := by positivity
      field_simp
      ring
  have hQ : (1 - X) * PowerSeries.derivative ℝ (dSeries * dSeries) = dSeries * dSeries := by
    have hleib := (PowerSeries.derivative ℝ).leibniz dSeries dSeries
    have h2 : PowerSeries.derivative ℝ (dSeries * dSeries) =
        C (2 : ℝ) * PowerSeries.derivative ℝ dSeries * dSeries := by
      rw [hleib, smul_eq_mul]
      have hC2 : C (2 : ℝ) = (2 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 2
      rw [hC2]
      ring
    rw [h2]
    calc
      (1 - X) * (C (2 : ℝ) * PowerSeries.derivative ℝ dSeries * dSeries)
        = (C (2 : ℝ) * (1 - X) * PowerSeries.derivative ℝ dSeries) * dSeries := by ring
      _ = dSeries * dSeries := by rw [hdiff]
  set Q : PowerSeries ℝ := dSeries * dSeries
  induction n with
  | zero => simp [Q, coeff_mul_range, dSeries, dCoeff]
  | succ m ih =>
    have h := congrArg (coeff m) hQ
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative, coeff_X_mul] at h
    cases m with
    | zero =>
      simp only [ite_true, sub_zero, Nat.cast_zero, zero_add] at h
      rw [ih] at h
      linarith
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel, PowerSeries.coeff_derivative] at h
      rw [ih] at h
      push_cast at h
      have hpos : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
      nlinarith

/- ### Section 3: Exact Power Series Identities for `A` and `B` -/

def ASeries : PowerSeries ℝ := PowerSeries.mk aSeq

def BSeries : PowerSeries ℝ := PowerSeries.mk bSeq

lemma ASeries_eq : ASeries = X + ASeries * ASeries + (ASeries - X) * (ASeries - X) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [ASeries, aSeq_zero]
  | succ m =>
    cases m with
    | zero =>
      simp [ASeries, coeff_mul_range, Finset.sum_range_succ, aSeq_zero, aSeq_one,
        PowerSeries.coeff_X]
    | succ k =>
      have hrec := aSeq_rec (n := k + 2) (by omega)
      simp only [map_add, coeff_mul_range, ASeries, PowerSeries.coeff_mk, PowerSeries.coeff_X,
        map_sub]
      have hX0 : (if k + 2 = 1 then (1 : ℝ) else 0) = 0 := by simp
      rw [hX0, zero_add]
      rw [hrec]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases h1 : j = 1 <;> by_cases h2 : k + 2 - j = 1 <;> simp [h1, h2, aSeq_one]

lemma BSeries_eq : BSeries = X + C (2 : ℝ) * (ASeries * BSeries) + (BSeries - X) * (BSeries - X) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [ASeries, BSeries, aSeq_zero, bSeq_zero]
  | succ m =>
    cases m with
    | zero =>
      simp [ASeries, BSeries, coeff_mul_range, Finset.sum_range_succ, aSeq_zero,
        bSeq_zero, bSeq_one, PowerSeries.coeff_X]
    | succ k =>
      have hrec := bSeq_rec (n := k + 2) (by omega)
      simp only [map_add, map_sub, PowerSeries.coeff_C_mul, coeff_mul_range, ASeries, BSeries,
        PowerSeries.coeff_mk, PowerSeries.coeff_X]
      have hX0 : (if k + 2 = 1 then (1 : ℝ) else 0) = 0 := by simp
      rw [hX0, zero_add]
      rw [hrec]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases h1 : j = 1 <;> by_cases h2 : k + 2 - j = 1 <;> simp [h1, h2, bSeq_one]

lemma coeff_rescale_eq (μ : ℝ) (f : PowerSeries ℝ) (n : ℕ) :
    coeff n (PowerSeries.rescale μ f) = coeff n f * μ ^ n := by
  rw [PowerSeries.coeff_rescale, mul_comm]

lemma rescale_X_eq (μ : ℝ) : PowerSeries.rescale μ (X : PowerSeries ℝ) = C μ * X := by
  apply PowerSeries.ext
  intro n
  rw [coeff_rescale_eq, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

lemma rescale_cSeries_sq (μ : ℝ) :
    PowerSeries.rescale μ cSeries * PowerSeries.rescale μ cSeries = 1 - C μ * X := by
  rw [← map_mul, cSeries_sq, map_sub, map_one, rescale_X_eq]

/-- Uniqueness for the quadratic equation of `ASeries`. -/
lemma eq_ASeries_of_quad {F : PowerSeries ℝ} (h0 : coeff 0 F = 0)
    (hquad : F = X + F * F + (F - X) * (F - X)) : F = ASeries := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [h0]; simp [ASeries, aSeq_zero]
    | succ m =>
      have hF := congrArg (coeff (m + 1)) hquad
      have hA := congrArg (coeff (m + 1)) ASeries_eq
      rw [hF, hA]
      simp only [map_add, map_sub, coeff_mul_range]
      congr 1
      · congr 1
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        by_cases hk0 : k = 0
        · subst hk0; simp [h0, ASeries, aSeq_zero]
        · by_cases hkm : k = m + 1
          · subst hkm; simp [h0, ASeries, aSeq_zero]
          · rw [ih k (by omega), ih (m + 1 - k) (by omega)]
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        by_cases hk0 : k = 0
        · subst hk0; simp [h0, ASeries, aSeq_zero, PowerSeries.coeff_X]
        · by_cases hkm : k = m + 1
          · subst hkm; simp [h0, ASeries, aSeq_zero, PowerSeries.coeff_X]
          · rw [ih k (by omega), ih (m + 1 - k) (by omega)]

/-- Uniqueness for the quadratic equation of `BSeries`. -/
lemma eq_BSeries_of_quad {F : PowerSeries ℝ} (h0 : coeff 0 F = 0)
    (hquad : F = X + C (2 : ℝ) * (ASeries * F) + (F - X) * (F - X)) : F = BSeries := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [h0]; simp [BSeries, bSeq_zero]
    | succ m =>
      have hF := congrArg (coeff (m + 1)) hquad
      have hB := congrArg (coeff (m + 1)) BSeries_eq
      rw [hF, hB]
      simp only [map_add, map_sub, PowerSeries.coeff_C_mul, coeff_mul_range]
      congr 1
      · congr 1
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        by_cases hk0 : k = 0
        · subst hk0; simp [ASeries, aSeq_zero]
        · by_cases hkm : k = m + 1
          · subst hkm; simp [h0, BSeries, bSeq_zero]
          · rw [ih (m + 1 - k) (by omega)]
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        by_cases hk0 : k = 0
        · subst hk0; simp [h0, BSeries, bSeq_zero, PowerSeries.coeff_X]
        · by_cases hkm : k = m + 1
          · subst hkm; simp [h0, BSeries, bSeq_zero, PowerSeries.coeff_X]
          · rw [ih k (by omega), ih (m + 1 - k) (by omega)]

/-- Explicit algebraic constants `α, β, γ, δ`. -/
noncomputable def αVal : ℝ := 2 * (Real.sqrt 2 + 1)
noncomputable def βVal : ℝ := 2 * (1 - Real.sqrt 2)
noncomputable def γVal : ℝ := (5 + 3 * Real.sqrt 5) / 2
noncomputable def δVal : ℝ := (5 - 3 * Real.sqrt 5) / 2

lemma αVal_add_βVal : αVal + βVal = 4 := by unfold αVal βVal; ring
lemma αVal_mul_βVal : αVal * βVal = -4 := by
  unfold αVal βVal
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith
lemma γVal_add_δVal : γVal + δVal = 5 := by unfold γVal δVal; ring
lemma γVal_mul_δVal : γVal * δVal = -5 := by
  unfold γVal δVal
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma γVal_div_αVal : γVal / αVal = (Real.sqrt 2 - 1) / (3 / Real.sqrt 5 - 1) := by
  unfold γVal αVal
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have hs5 : 2 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_lt : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hden1 : 2 * (Real.sqrt 2 + 1) ≠ 0 := by linarith
  have hden2 : 3 / Real.sqrt 5 - 1 ≠ 0 := by
    have : 1 < 3 / Real.sqrt 5 := (one_lt_div (by linarith)).mpr hs5_lt
    linarith
  have hs50 : Real.sqrt 5 ≠ 0 := by linarith
  have h3s5 : 3 - Real.sqrt 5 ≠ 0 := by linarith
  field_simp
  nlinarith

noncomputable def SSeries : PowerSeries ℝ :=
  PowerSeries.rescale αVal cSeries * PowerSeries.rescale βVal cSeries

lemma SSeries_sq : SSeries * SSeries = 1 - C (4 : ℝ) * X - C (4 : ℝ) * X ^ 2 := by
  have h1 : SSeries * SSeries =
      (PowerSeries.rescale αVal cSeries * PowerSeries.rescale αVal cSeries) *
      (PowerSeries.rescale βVal cSeries * PowerSeries.rescale βVal cSeries) := by
    unfold SSeries; ring
  rw [h1, rescale_cSeries_sq, rescale_cSeries_sq]
  have hsum : C αVal + C βVal = C (4 : ℝ) := by rw [← map_add, αVal_add_βVal]
  have hprod : C αVal * C βVal = C (-4 : ℝ) := by rw [← map_mul, αVal_mul_βVal]
  calc
    (1 - C αVal * X) * (1 - C βVal * X)
      = 1 - (C αVal + C βVal) * X + (C αVal * C βVal) * X ^ 2 := by ring
    _ = 1 - C (4 : ℝ) * X + C (-4 : ℝ) * X ^ 2 := by rw [hsum, hprod]
    _ = 1 - C (4 : ℝ) * X - C (4 : ℝ) * X ^ 2 := by rw [map_neg]; ring

lemma constantCoeff_rescale_cSeries (μ : ℝ) :
    PowerSeries.constantCoeff (PowerSeries.rescale μ cSeries) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_rescale_eq, cSeries, PowerSeries.coeff_mk,
    pow_zero, mul_one]
  rfl

lemma ASeries_closed : ASeries = C (1 / 4 : ℝ) * (1 + C (2 : ℝ) * X - SSeries) := by
  symm
  apply eq_ASeries_of_quad
  · simp [SSeries, constantCoeff_rescale_cSeries]
  · suffices ∀ F : PowerSeries ℝ, C (4 : ℝ) * F = 1 + C (2 : ℝ) * X - SSeries →
        F = X + F * F + (F - X) * (F - X) by
      apply this
      rw [← mul_assoc, ← map_mul]
      norm_num
    intro F h4F
    have hS : SSeries = 1 + C (2 : ℝ) * X - C (4 : ℝ) * F := by
      rw [h4F]; ring
    have hquad : C (8 : ℝ) * (F - (X + F * F + (F - X) * (F - X))) = 0 := by
      have hsq := SSeries_sq
      rw [hS] at hsq
      have hC2 : C (2 : ℝ) = (2 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 2
      have hC4 : C (4 : ℝ) = (4 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 4
      have hC8 : C (8 : ℝ) = (8 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 8
      rw [hC2, hC4] at hsq
      rw [hC8]
      linear_combination -hsq
    have hzero : F - (X + F * F + (F - X) * (F - X)) = 0 := by
      have h := congrArg (fun g => C (1 / 8 : ℝ) * g) hquad
      rw [← mul_assoc, ← map_mul, mul_zero] at h
      norm_num at h
      exact h
    exact sub_eq_zero.mp hzero

/-- Non-negative power series `U` with `H = 1 - U` and `Q - P = 8 X H`. -/
def uCoeff : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | k + 2 => (aSeq (k + 3) + 2 * aSeq (k + 2)) / 2

def USeries : PowerSeries ℝ := PowerSeries.mk uCoeff
def HSeries : PowerSeries ℝ := 1 - USeries

lemma uCoeff_nonneg (k : ℕ) : 0 ≤ uCoeff k := by
  cases k with
  | zero => simp [uCoeff]
  | succ k =>
    cases k with
    | zero => simp [uCoeff]
    | succ k =>
      simp only [uCoeff, aSeq]
      positivity

lemma aSeq_two : aSeq 2 = 1 := by
  have h := aSeq_rec (n := 2) le_rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp [aSeq_zero, aSeq_one] at h
  linarith

lemma QP_diff :
    (1 + C (2 : ℝ) * X) * SSeries - (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2) =
      C (8 : ℝ) * X * HSeries := by
  have hS : SSeries = 1 + C (2 : ℝ) * X - C (4 : ℝ) * ASeries := by
    have h := congrArg (fun g => C (4 : ℝ) * g) ASeries_closed
    rw [← mul_assoc, ← map_mul] at h
    norm_num at h
    linear_combination h
  rw [hS]
  apply PowerSeries.ext
  intro n
  have hC2 : C (2 : ℝ) = (2 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 2
  have hC4 : C (4 : ℝ) = (4 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 4
  have hC8 : C (8 : ℝ) = (8 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 8
  have hsimp :
      (1 + C (2 : ℝ) * X) * (1 + C (2 : ℝ) * X - C (4 : ℝ) * ASeries) -
        (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2) =
      C (12 : ℝ) * X + C (12 : ℝ) * X ^ 2 - C (4 : ℝ) * ASeries - C (8 : ℝ) * (X * ASeries) := by
    have hC12 : C (12 : ℝ) = (12 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 12
    rw [hC2, hC4, hC8, hC12]; ring
  rw [hsimp, mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul]
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, coeff_X_mul, ASeries, HSeries, USeries,
    PowerSeries.coeff_mk, PowerSeries.coeff_X, pow_two]
  cases n with
  | zero =>
    simp [aSeq_zero]
  | succ m =>
    cases m with
    | zero =>
      simp [aSeq_zero, aSeq_one, uCoeff]
      norm_num
    | succ k =>
      cases k with
      | zero =>
        simp [aSeq_one, aSeq_two, uCoeff]
        ring
      | succ j =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
          Nat.add_sub_cancel, PowerSeries.coeff_one, uCoeff]
        have h31 : ¬ j + 1 + 1 + 1 = 1 := by omega
        have h21 : ¬ j + 1 + 1 = 1 := by omega
        simp only [h31, h21, ite_false]
        ring

lemma coeff_X_cancel {f g : PowerSeries ℝ} (h : X * f = X * g) : f = g := by
  apply PowerSeries.ext
  intro n
  have h1 := congrArg (coeff (n + 1)) h
  simpa [coeff_X_mul] using h1

lemma ΔB_mul_H :
    C (1 / 2 : ℝ) * ((1 + C (2 : ℝ) * X) * SSeries + (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2)) *
        HSeries =
      (1 + X) * (1 - C (5 : ℝ) * X - C (5 : ℝ) * X ^ 2) := by
  apply coeff_X_cancel
  have h1 :
      C (16 : ℝ) * (X * (C (1 / 2 : ℝ) *
        ((1 + C (2 : ℝ) * X) * SSeries + (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2)) * HSeries)) =
      ((1 + C (2 : ℝ) * X) * SSeries + (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2)) *
        (C (8 : ℝ) * X * HSeries) := by
    have hC16 : C (16 : ℝ) = (16 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 16
    have hC8 : C (8 : ℝ) = (8 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 8
    have hChalf : C (1 / 2 : ℝ) * (16 : PowerSeries ℝ) = (8 : PowerSeries ℝ) := by
      rw [← map_ofNat (C (R := ℝ)) 16, ← map_mul, show (1 / 2 : ℝ) * 16 = 8 by norm_num, map_ofNat]
    rw [hC16, hC8]
    linear_combination
      ((1 + C (2 : ℝ) * X) * SSeries + (1 - 8 * X - 8 * X ^ 2)) * HSeries * X * hChalf
  rw [← QP_diff] at h1
  have hdiffsq :
      ((1 + C (2 : ℝ) * X) * SSeries + (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2)) *
        ((1 + C (2 : ℝ) * X) * SSeries - (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2)) =
      C (16 : ℝ) * (X * ((1 + X) * (1 - C (5 : ℝ) * X - C (5 : ℝ) * X ^ 2))) := by
    have hSsq := SSeries_sq
    have hC2 : C (2 : ℝ) = (2 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 2
    have hC4 : C (4 : ℝ) = (4 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 4
    have hC5 : C (5 : ℝ) = (5 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 5
    have hC8 : C (8 : ℝ) = (8 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 8
    have hC16 : C (16 : ℝ) = (16 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 16
    rw [hC4] at hSsq
    rw [hC2, hC5, hC8, hC16]
    linear_combination (1 + 2 * X) ^ 2 * hSsq
  rw [hdiffsq] at h1
  have h2 := congrArg (fun g => C (1 / 16 : ℝ) * g) h1
  have h16 : C (1 / 16 : ℝ) * C (16 : ℝ) = 1 := by rw [← map_mul]; norm_num
  simp only [← mul_assoc, h16, one_mul] at h2
  linear_combination h2

lemma coeff_USeries_pow_eq_zero {m n : ℕ} (hmn : n < m) : coeff n (USeries ^ m) = 0 := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, coeff_mul_range]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    by_cases hkn : k = n
    · subst hkn; simp [USeries, uCoeff]
    · rw [ih (by omega), zero_mul]

/-- Formal power series `G = ∑ d_m U^m` representing `H^{-1/2} = (1 - U)^{-1/2}`. -/
def GSeries : PowerSeries ℝ :=
  PowerSeries.mk fun n => ∑ m ∈ Finset.range (n + 1), dCoeff m * coeff n (USeries ^ m)

/-- Formal geometric series `∑ U^m` representing `H^{-1} = (1 - U)^{-1}`. -/
def geomUSeries : PowerSeries ℝ :=
  PowerSeries.mk fun n => ∑ m ∈ Finset.range (n + 1), coeff n (USeries ^ m)

lemma GSeries_sq : GSeries * GSeries = geomUSeries := by
  apply PowerSeries.ext
  intro n
  rw [coeff_mul_range]
  simp only [GSeries, geomUSeries, PowerSeries.coeff_mk]
  have hext (k : ℕ) (hk : k ≤ n) :
      (∑ i ∈ Finset.range (k + 1), dCoeff i * coeff k (USeries ^ i)) =
        ∑ i ∈ Finset.range (n + 1), dCoeff i * coeff k (USeries ^ i) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    rw [Finset.mem_range] at hi
    rw [coeff_USeries_pow_eq_zero (by omega), mul_zero]
  have h1 :
      (∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (k + 1), dCoeff i * coeff k (USeries ^ i)) *
        (∑ j ∈ Finset.range (n - k + 1), dCoeff j * coeff (n - k) (USeries ^ j))) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n + 1), dCoeff i * coeff k (USeries ^ i)) *
        (∑ j ∈ Finset.range (n + 1), dCoeff j * coeff (n - k) (USeries ^ j)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [hext k (by omega), hext (n - k) (by omega)]
  rw [h1]
  have h2 :
      (∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n + 1), dCoeff i * coeff k (USeries ^ i)) *
        (∑ j ∈ Finset.range (n + 1), dCoeff j * coeff (n - k) (USeries ^ j))) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        dCoeff i * dCoeff j * coeff n (USeries ^ (i + j)) := by
    have hmul_sum (k : ℕ) :
        (∑ i ∈ Finset.range (n + 1), dCoeff i * coeff k (USeries ^ i)) *
        (∑ j ∈ Finset.range (n + 1), dCoeff j * coeff (n - k) (USeries ^ j)) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          dCoeff i * dCoeff j * (coeff k (USeries ^ i) * coeff (n - k) (USeries ^ j)) := by
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [hmul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum, ← coeff_mul_range, ← pow_add]
  rw [h2]
  have h3 :
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        dCoeff i * dCoeff j * coeff n (USeries ^ (i + j))) =
      ∑ m ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (m + 1), dCoeff i * dCoeff (m - i)) * coeff n (USeries ^ m) := by
    have hdiag :
        (∑ m ∈ Finset.range (n + 1),
          (∑ i ∈ Finset.range (m + 1), dCoeff i * dCoeff (m - i)) * coeff n (USeries ^ m)) =
        ∑ m ∈ Finset.range (n + 1),
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
            dCoeff p.1 * dCoeff p.2 * coeff n (USeries ^ (p.1 + p.2)) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => dCoeff i * dCoeff j * coeff n (USeries ^ (i + j))) m]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [Nat.add_sub_cancel' (by omega)]
    rw [hdiag, ← Finset.sum_biUnion]
    · symm
      rw [← Finset.sum_product']
      apply Finset.sum_subset
      · intro ⟨i, j⟩ hij
        obtain ⟨m, hm, hijm⟩ := Finset.mem_biUnion.mp hij
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hijm
        rw [Finset.mem_range] at hm
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      · intro ⟨i, j⟩ hij hnot
        have hgt : n < i + j := by
          by_contra hle
          push Not at hle
          apply hnot
          exact Finset.mem_biUnion.mpr ⟨i + j, Finset.mem_range.mpr (by omega),
            Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
        rw [coeff_USeries_pow_eq_zero hgt, mul_zero]
    · intro m₁ _ m₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp1 hp2
      exact hne (hp1.symm.trans hp2)
  rw [h3]
  apply Finset.sum_congr rfl
  intro m _
  have hd : ∑ i ∈ Finset.range (m + 1), dCoeff i * dCoeff (m - i) = 1 := by
    simpa [coeff_mul_range, dSeries] using dSeries_sq_coeff m
  rw [hd, one_mul]

lemma HSeries_mul_geomU : HSeries * geomUSeries = 1 := by
  apply PowerSeries.ext
  intro n
  rw [HSeries, sub_mul, one_mul, map_sub, coeff_mul_range]
  simp only [geomUSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  have hext (k : ℕ) (hk : k ≤ n) :
      (∑ m ∈ Finset.range (n - k + 1), coeff (n - k) (USeries ^ m)) =
        ∑ m ∈ Finset.range (n + 1), coeff (n - k) (USeries ^ m) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro m _ hm
    rw [Finset.mem_range] at hm
    exact coeff_USeries_pow_eq_zero (by omega)
  have h1 :
      (∑ k ∈ Finset.range (n + 1), coeff k USeries *
        ∑ m ∈ Finset.range (n - k + 1), coeff (n - k) (USeries ^ m)) =
      ∑ m ∈ Finset.range (n + 1), coeff n (USeries ^ (m + 1)) := by
    have h1a :
        (∑ k ∈ Finset.range (n + 1), coeff k USeries *
          ∑ m ∈ Finset.range (n - k + 1), coeff (n - k) (USeries ^ m)) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ m ∈ Finset.range (n + 1), coeff k USeries * coeff (n - k) (USeries ^ m) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hext k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), Finset.mul_sum]
    rw [h1a, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    rw [← coeff_mul_range, ← pow_succ']
  rw [h1]
  rw [Finset.sum_range_succ (fun m => coeff n (USeries ^ (m + 1))) n,
    coeff_USeries_pow_eq_zero (Nat.lt_succ_self n), add_zero]
  rw [Finset.sum_range_succ' (fun m => coeff n (USeries ^ m)) n]
  simp only [pow_zero, PowerSeries.coeff_one]
  ring

lemma HSeries_mul_cancel {f g : PowerSeries ℝ} (h : HSeries * f = HSeries * g) : f = g := by
  have h1 := congrArg (fun p => geomUSeries * p) h
  rw [← mul_assoc, ← mul_assoc, mul_comm geomUSeries HSeries, HSeries_mul_geomU, one_mul, one_mul] at h1
  exact h1

noncomputable def WSeries : PowerSeries ℝ :=
  PowerSeries.rescale δVal cSeries * (PowerSeries.rescale (-1) cSeries * GSeries)

noncomputable def RBSeries : PowerSeries ℝ :=
  PowerSeries.rescale γVal cSeries * WSeries

lemma RBSeries_sq :
    RBSeries * RBSeries =
      C (1 / 2 : ℝ) * ((1 + C (2 : ℝ) * X) * SSeries + (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2)) := by
  apply HSeries_mul_cancel
  rw [mul_comm HSeries (C (1 / 2 : ℝ) * _), ΔB_mul_H]
  have h1 : HSeries * (RBSeries * RBSeries) =
      (PowerSeries.rescale γVal cSeries * PowerSeries.rescale γVal cSeries) *
      (PowerSeries.rescale δVal cSeries * PowerSeries.rescale δVal cSeries) *
      (PowerSeries.rescale (-1) cSeries * PowerSeries.rescale (-1) cSeries) *
      (HSeries * (GSeries * GSeries)) := by
    unfold RBSeries WSeries; ring
  rw [h1, rescale_cSeries_sq, rescale_cSeries_sq, rescale_cSeries_sq, GSeries_sq, HSeries_mul_geomU,
    mul_one]
  have hsum : C γVal + C δVal = C (5 : ℝ) := by rw [← map_add, γVal_add_δVal]
  have hprod : C γVal * C δVal = C (-5 : ℝ) := by rw [← map_mul, γVal_mul_δVal]
  have hm1 : 1 - C (-1 : ℝ) * X = 1 + X := by rw [map_neg, map_one]; ring
  rw [hm1]
  calc
    (1 - C γVal * X) * (1 - C δVal * X) * (1 + X)
      = (1 + X) * (1 - (C γVal + C δVal) * X + (C γVal * C δVal) * X ^ 2) := by ring
    _ = (1 + X) * (1 - C (5 : ℝ) * X + C (-5 : ℝ) * X ^ 2) := by rw [hsum, hprod]
    _ = (1 + X) * (1 - C (5 : ℝ) * X - C (5 : ℝ) * X ^ 2) := by rw [map_neg]; ring

lemma BSeries_closed : BSeries = C (1 / 2 : ℝ) * (1 + C (2 : ℝ) * X - C (2 : ℝ) * ASeries - RBSeries) := by
  symm
  apply eq_BSeries_of_quad
  · simp [ASeries, RBSeries, WSeries, GSeries, constantCoeff_rescale_cSeries, dCoeff, aSeq_zero]
  · suffices ∀ F : PowerSeries ℝ,
        C (2 : ℝ) * F = 1 + C (2 : ℝ) * X - C (2 : ℝ) * ASeries - RBSeries →
        F = X + C (2 : ℝ) * (ASeries * F) + (F - X) * (F - X) by
      apply this
      rw [← mul_assoc, ← map_mul]
      norm_num
    intro F h2F
    have hRB : RBSeries = 1 + C (2 : ℝ) * X - C (2 : ℝ) * ASeries - C (2 : ℝ) * F := by
      rw [h2F]; ring
    have hS : SSeries = 1 + C (2 : ℝ) * X - C (4 : ℝ) * ASeries := by
      have h := congrArg (fun g => C (4 : ℝ) * g) ASeries_closed
      rw [← mul_assoc, ← map_mul] at h
      norm_num at h
      linear_combination h
    have hAquad : C (2 : ℝ) * (ASeries * ASeries) - (1 + C (2 : ℝ) * X) * ASeries + (X + X ^ 2) = 0 := by
      have h := ASeries_eq
      have hC2 : C (2 : ℝ) = (2 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 2
      rw [hC2]
      linear_combination -h
    have hquad : C (8 : ℝ) * (F - (X + C (2 : ℝ) * (ASeries * F) + (F - X) * (F - X))) = 0 := by
      have hsq := RBSeries_sq
      rw [hRB, hS] at hsq
      have hC2 : C (2 : ℝ) = (2 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 2
      have hC4 : C (4 : ℝ) = (4 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 4
      have hC8 : C (8 : ℝ) = (8 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 8
      have hChalf : (2 : PowerSeries ℝ) * C (1 / 2 : ℝ) = 1 := by
        rw [← map_ofNat (C (R := ℝ)) 2, ← map_mul]; norm_num
      have hsq2 := congrArg (fun p => (2 : PowerSeries ℝ) * p) hsq
      rw [← mul_assoc (2 : PowerSeries ℝ) (C (1 / 2 : ℝ)), hChalf, one_mul, hC2, hC4, hC8] at hsq2
      rw [hC2] at hAquad
      rw [hC2, hC8]
      linear_combination -hsq2 + (4 : PowerSeries ℝ) * hAquad
    have hzero : F - (X + C (2 : ℝ) * (ASeries * F) + (F - X) * (F - X)) = 0 := by
      have h := congrArg (fun g => C (1 / 8 : ℝ) * g) hquad
      rw [← mul_assoc, ← map_mul, mul_zero] at h
      norm_num at h
      exact h
    exact sub_eq_zero.mp hzero

/- ### Section 4: `ℓ¹_r` summability, Cauchy products, and the universal transfer lemma -/

def L1Summable (r : ℝ) (f : PowerSeries ℝ) : Prop :=
  Summable fun n : ℕ => |coeff n f| * r ^ n

lemma l1_eval_summable {r x : ℝ} {f : PowerSeries ℝ} (_hr : 0 ≤ r) (hx : |x| ≤ r)
    (hf : L1Summable r f) : Summable fun n : ℕ => ‖coeff n f * x ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hf
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx n) (abs_nonneg _)

lemma l1_mul {r : ℝ} {f g : PowerSeries ℝ} (hr : 0 ≤ r)
    (hf : L1Summable r f) (hg : L1Summable r g) :
    L1Summable r (f * g) ∧
      (∑' n : ℕ, |coeff n (f * g)| * r ^ n) ≤
        (∑' n : ℕ, |coeff n f| * r ^ n) * (∑' n : ℕ, |coeff n g| * r ^ n) := by
  have hprod_sum : Summable fun n : ℕ =>
      ∑ k ∈ Finset.range (n + 1), (|coeff k f| * r ^ k) * (|coeff (n - k) g| * r ^ (n - k)) := by
    apply summable_of_sum_range_le (c := (∑' n, |coeff n f| * r ^ n) * (∑' n, |coeff n g| * r ^ n))
    · intro n
      exact Finset.sum_nonneg fun k _ => by positivity
    · intro N
      have hle :
          (∑ n ∈ Finset.range N,
            ∑ k ∈ Finset.range (n + 1), (|coeff k f| * r ^ k) * (|coeff (n - k) g| * r ^ (n - k))) ≤
          (∑ k ∈ Finset.range N, |coeff k f| * r ^ k) *
          (∑ j ∈ Finset.range N, |coeff j g| * r ^ j) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        have hdiag :
            (∑ n ∈ Finset.range N,
              ∑ k ∈ Finset.range (n + 1), (|coeff k f| * r ^ k) * (|coeff (n - k) g| * r ^ (n - k))) =
            ∑ n ∈ Finset.range N,
              ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (|coeff p.1 f| * r ^ p.1) * (|coeff p.2 g| * r ^ p.2) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => (|coeff i f| * r ^ i) * (|coeff j g| * r ^ j)) n]
        rw [hdiag, ← Finset.sum_biUnion]
        · apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨n, hn, hpn⟩ := Finset.mem_biUnion.mp hp
            rw [Finset.mem_range] at hn
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpn
            exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
          · intro _ _ _; positivity
        · intro n₁ _ n₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp1 hp2
          exact hne (hp1.symm.trans hp2)
      exact hle.trans (mul_le_mul (hf.sum_le_tsum _ (fun _ _ => by positivity))
        (hg.sum_le_tsum _ (fun _ _ => by positivity))
        (Finset.sum_nonneg fun _ _ => by positivity)
        (tsum_nonneg fun _ => by positivity))
  have hpoint (n : ℕ) :
      |coeff n (f * g)| * r ^ n ≤
        ∑ k ∈ Finset.range (n + 1), (|coeff k f| * r ^ k) * (|coeff (n - k) g| * r ^ (n - k)) := by
    rw [coeff_mul_range]
    calc
      |∑ k ∈ Finset.range (n + 1), coeff k f * coeff (n - k) g| * r ^ n
        ≤ (∑ k ∈ Finset.range (n + 1), |coeff k f * coeff (n - k) g|) * r ^ n :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hr n)
      _ = ∑ k ∈ Finset.range (n + 1), (|coeff k f| * r ^ k) * (|coeff (n - k) g| * r ^ (n - k)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k hk
          have hk' := Finset.mem_range.mp hk
          rw [abs_mul, show r ^ n = r ^ k * r ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
          ring
  have hsum_fg : L1Summable r (f * g) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpoint hprod_sum
  refine ⟨hsum_fg, ?_⟩
  have heq :
      (∑' n : ℕ, |coeff n f| * r ^ n) * (∑' n : ℕ, |coeff n g| * r ^ n) =
      ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), (|coeff k f| * r ^ k) * (|coeff (n - k) g| * r ^ (n - k)) := by
    apply tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    · simpa [L1Summable, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr] using hf
    · simpa [L1Summable, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr] using hg
  rw [heq]
  exact hsum_fg.tsum_le_tsum hpoint hprod_sum

lemma l1_eval_mul {r x : ℝ} {f g : PowerSeries ℝ} (hr : 0 ≤ r) (hx : |x| ≤ r)
    (hf : L1Summable r f) (hg : L1Summable r g) :
    (∑' n : ℕ, coeff n (f * g) * x ^ n) =
      (∑' n : ℕ, coeff n f * x ^ n) * (∑' n : ℕ, coeff n g * x ^ n) := by
  symm
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (l1_eval_summable hr hx hf) (l1_eval_summable hr hx hg)]
  apply tsum_congr
  intro n
  rw [coeff_mul_range, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [show x ^ n = x ^ k * x ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
  ring

lemma l1_rescale_cSeries {r μ : ℝ} (hr : 0 ≤ r) (hμr : |μ| * r < 1) :
    L1Summable r (PowerSeries.rescale μ cSeries) := by
  unfold L1Summable
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (summable_geometric_of_lt_one (by positivity) hμr)
  rw [coeff_rescale_eq, cSeries, PowerSeries.coeff_mk, abs_mul, abs_pow, mul_assoc, ← mul_pow]
  calc
    |cCoeff n| * (|μ| * r) ^ n ≤ 1 * (|μ| * r) ^ n :=
      mul_le_mul_of_nonneg_right (abs_cCoeff_le_one n) (by positivity)
    _ = (|μ| * r) ^ n := one_mul _

lemma eval_cSeries_pos_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    0 < ∑' n : ℕ, cCoeff n * x ^ n := by
  have hsum : Summable fun n : ℕ => cCoeff n * x ^ n := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (by positivity) (show (1 / 2 : ℝ) < 1 by norm_num))
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      |cCoeff n| * |x| ^ n ≤ 1 * (1 / 2 : ℝ) ^ n :=
        mul_le_mul (abs_cCoeff_le_one n) (pow_le_pow_left₀ (abs_nonneg x) hx n) (by positivity) zero_le_one
      _ = (1 / 2 : ℝ) ^ n := one_mul _
  rw [hsum.tsum_eq_zero_add]
  have htail : Summable fun n : ℕ => cCoeff (n + 1) * x ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr hsum
  have htail_abs : Summable fun n : ℕ => |cCoeff (n + 1) * x ^ (n + 1)| := by
    have hnorm : Summable fun n : ℕ => |cCoeff n * x ^ n| := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
        (summable_geometric_of_lt_one (by positivity) (show (1 / 2 : ℝ) < 1 by norm_num))
      rw [abs_mul, abs_pow]
      calc
        |cCoeff n| * |x| ^ n ≤ 1 * (1 / 2 : ℝ) ^ n :=
          mul_le_mul (abs_cCoeff_le_one n) (pow_le_pow_left₀ (abs_nonneg x) hx n) (by positivity) zero_le_one
        _ = (1 / 2 : ℝ) ^ n := one_mul _
    exact (summable_nat_add_iff 1).mpr hnorm
  have hbound : ∑' n : ℕ, |cCoeff (n + 1) * x ^ (n + 1)| ≤ 1 / 2 := by
    have hdom : Summable fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) :=
      ((summable_geometric_of_lt_one (by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)).comp_injective
        Nat.succ_injective).mul_left (1 / 2)
    have hle : ∀ n : ℕ, |cCoeff (n + 1) * x ^ (n + 1)| ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
      intro n
      have hc_half : |cCoeff (n + 1)| ≤ 1 / 2 := by
        induction n with
        | zero => simp [cCoeff]; norm_num
        | succ k ih =>
          rw [cCoeff, abs_mul]
          have hfac : |(2 * ((k + 1 : ℕ) : ℝ) - 1) / (2 * (((k + 1 : ℕ) : ℝ) + 1))| ≤ 1 := by
            rw [abs_le]; constructor
            · rw [le_div_iff₀ (by positivity)]; push_cast; linarith
            · rw [div_le_iff₀ (by positivity)]; push_cast; linarith
          calc
            _ ≤ 1 * (1 / 2 : ℝ) := mul_le_mul hfac ih (abs_nonneg _) zero_le_one
            _ = 1 / 2 := one_mul _
      rw [abs_mul, abs_pow]
      exact mul_le_mul hc_half (pow_le_pow_left₀ (abs_nonneg x) hx _) (by positivity) (by norm_num)
    have hsum_dom : (∑' n : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) = 1 / 2 := by
      have h1 : ∀ n : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
        intro n; rw [pow_succ]; ring
      simp_rw [h1, tsum_mul_left,
        tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
      norm_num
    exact (htail_abs.tsum_le_tsum hle hdom).trans_eq hsum_dom
  have hneg : -(1 / 2 : ℝ) ≤ ∑' n : ℕ, cCoeff (n + 1) * x ^ (n + 1) := by
    have htail_norm : Summable fun n : ℕ => ‖cCoeff (n + 1) * x ^ (n + 1)‖ := by
      simpa only [Real.norm_eq_abs] using htail_abs
    have h1 := norm_tsum_le_tsum_norm htail_norm
    rw [Real.norm_eq_abs] at h1
    simp only [Real.norm_eq_abs] at h1
    linarith [(abs_le.mp (h1.trans hbound)).1]
  have hc0 : cCoeff 0 = 1 := rfl
  rw [hc0, pow_zero, mul_one]
  linarith

/-- Universal transfer lemma: if `g` is `ℓ¹_r`-summable with `μ * r > 1`, then
`coeff n (rescale μ cSeries * g) / (cCoeff n * μ ^ n) → ∑' k, coeff k g * μ⁻¹ ^ k`. -/
lemma tendsto_mul_rescale_cSeries {μ r : ℝ} {g : PowerSeries ℝ}
    (hμ : 0 < μ) (hr : 0 < r) (hμr : 1 < μ * r) (hg : L1Summable r g) :
    Tendsto (fun n : ℕ => coeff n (PowerSeries.rescale μ cSeries * g) / (cCoeff n * μ ^ n))
      atTop (𝓝 (∑' k : ℕ, coeff k g * μ⁻¹ ^ k)) := by
  have hμinv_le : |μ⁻¹| ≤ r := by
    rw [abs_of_pos (inv_pos.mpr hμ)]
    exact (inv_le_iff_one_le_mul₀' hμ).mpr hμr.le
  have hg_inv_abs : Summable fun k : ℕ => |coeff k g| * μ⁻¹ ^ k := by
    simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hμ] using
      l1_eval_summable hr.le hμinv_le hg
  -- Split the Cauchy sum at `n / 2`: head converges by dominated convergence, tail decays exponentially.
  let head (n k : ℕ) : ℝ :=
    if k ≤ n / 2 then (cCoeff (n - k) / cCoeff n) * (coeff k g * μ⁻¹ ^ k) else 0
  let tail (n : ℕ) : ℝ :=
    ∑ k ∈ Finset.Ioc (n / 2) n, (cCoeff (n - k) / cCoeff n) * (coeff k g * μ⁻¹ ^ k)
  have hhead_tendsto :
      Tendsto (fun n : ℕ => ∑' k : ℕ, head n k) atTop (𝓝 (∑' k : ℕ, coeff k g * μ⁻¹ ^ k)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun k => 4 * (|coeff k g| * μ⁻¹ ^ k))
      (hg_inv_abs.mul_left 4) ?_ ?_
    · intro k
      have h1 : Tendsto (fun n : ℕ => (cCoeff (n - k) / cCoeff n) * (coeff k g * μ⁻¹ ^ k))
          atTop (𝓝 (1 * (coeff k g * μ⁻¹ ^ k))) :=
        (tendsto_cCoeff_ratio k).mul tendsto_const_nhds
      rw [one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (2 * k)] with n hn
      dsimp only [head]
      rw [if_pos (by omega)]
    · filter_upwards [eventually_ge_atTop 2] with n hn k
      dsimp only [head]
      split_ifs with hk
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hμ)]
        exact mul_le_mul_of_nonneg_right (abs_cCoeff_ratio_le_four hn hk) (by positivity)
      · rw [norm_zero]
        positivity
  have htail_tendsto : Tendsto tail atTop (𝓝 0) := by
    set q : ℝ := 1 / (μ * r)
    have hq_pos : 0 < q := by dsimp [q]; positivity
    have hq_lt : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).mpr hμr
    have hM : 0 ≤ ∑' k : ℕ, |coeff k g| * r ^ k := tsum_nonneg fun _ => by positivity
    have hpow_lim : Tendsto (fun n : ℕ => (2 * (n : ℝ) ^ 2 * q ^ (n / 2)) *
        (∑' k : ℕ, |coeff k g| * r ^ k)) atTop (𝓝 0) := by
      have hq_sqrt_lt : Real.sqrt q < 1 := by
        rw [Real.sqrt_lt' zero_lt_one]; simpa using hq_lt
      have hq_sqrt_nonneg : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
      have hbase : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (Real.sqrt q) ^ n) atTop (𝓝 0) :=
        tendsto_pow_const_mul_const_pow_of_lt_one 2 hq_sqrt_nonneg hq_sqrt_lt
      have hbound_lim : Tendsto (fun n : ℕ => (2 / q) * ((n : ℝ) ^ 2 * (Real.sqrt q) ^ n) *
          (∑' k : ℕ, |coeff k g| * r ^ k)) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := 2 / q)).mul hbase).mul tendsto_const_nhds
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) hbound_lim
      have hq_half : q ^ (n / 2) ≤ (1 / q) * (Real.sqrt q) ^ n := by
        have h1 : (Real.sqrt q) ^ (2 * (n / 2)) = q ^ (n / 2) := by
          rw [pow_mul, Real.sq_sqrt hq_pos.le]
        have h2 : n ≤ 2 * (n / 2) + 1 := by omega
        have h3 : (Real.sqrt q) ^ (2 * (n / 2) + 2) ≤ (Real.sqrt q) ^ n :=
          pow_le_pow_of_le_one hq_sqrt_nonneg hq_sqrt_lt.le (by omega)
        have h4 : (Real.sqrt q) ^ (2 * (n / 2) + 2) = q ^ (n / 2) * q := by
          rw [pow_add, h1, Real.sq_sqrt hq_pos.le]
        rw [h4] at h3
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hq_pos]
        exact h3
      have hmul := mul_le_mul_of_nonneg_left hq_half (show 0 ≤ 2 * (n : ℝ) ^ 2 by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hmul hM
      calc
        2 * (n : ℝ) ^ 2 * q ^ (n / 2) * (∑' k, |coeff k g| * r ^ k)
          ≤ 2 * (n : ℝ) ^ 2 * ((1 / q) * (Real.sqrt q) ^ n) * (∑' k, |coeff k g| * r ^ k) := hmul2
        _ = 2 / q * ((n : ℝ) ^ 2 * (Real.sqrt q) ^ n) * (∑' k, |coeff k g| * r ^ k) := by ring
    refine squeeze_zero_norm' ?_ hpow_lim
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs]
    have hcn : 1 / (2 * (n : ℝ) ^ 2) ≤ |cCoeff n| := by
      have h := neg_cCoeff_lower hn
      rw [abs_of_neg (cCoeff_neg hn)]
      exact h
    have hinv_cn : |cCoeff n|⁻¹ ≤ 2 * (n : ℝ) ^ 2 := by
      have hpos : 0 < 1 / (2 * (n : ℝ) ^ 2) := by positivity
      have := inv_anti₀ hpos hcn
      simpa using this
    calc
      |tail n| ≤ ∑ k ∈ Finset.Ioc (n / 2) n,
          |(cCoeff (n - k) / cCoeff n) * (coeff k g * μ⁻¹ ^ k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ioc (n / 2) n,
          (2 * (n : ℝ) ^ 2 * q ^ (n / 2)) * (|coeff k g| * r ^ k) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' := Finset.mem_Ioc.mp hk
        rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hμ)]
        have hratio : |cCoeff (n - k)| / |cCoeff n| ≤ 2 * (n : ℝ) ^ 2 := by
          rw [div_eq_mul_inv]
          calc
            |cCoeff (n - k)| * |cCoeff n|⁻¹ ≤ 1 * (2 * (n : ℝ) ^ 2) :=
              mul_le_mul (abs_cCoeff_le_one _) hinv_cn (by positivity) zero_le_one
            _ = 2 * (n : ℝ) ^ 2 := one_mul _
        have hqk : μ⁻¹ ^ k = q ^ k * r ^ k := by
          dsimp [q]
          rw [← mul_pow]
          congr 1
          field_simp
        have hqle : q ^ k ≤ q ^ (n / 2) := pow_le_pow_of_le_one hq_pos.le hq_lt.le (by omega)
        rw [hqk]
        calc
          |cCoeff (n - k)| / |cCoeff n| * (|coeff k g| * (q ^ k * r ^ k))
            = (|cCoeff (n - k)| / |cCoeff n| * q ^ k) * (|coeff k g| * r ^ k) := by ring
          _ ≤ (2 * (n : ℝ) ^ 2 * q ^ (n / 2)) * (|coeff k g| * r ^ k) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul hratio hqle (by positivity) (by positivity)
      _ = (2 * (n : ℝ) ^ 2 * q ^ (n / 2)) * ∑ k ∈ Finset.Ioc (n / 2) n, |coeff k g| * r ^ k := by
        rw [← Finset.mul_sum]
      _ ≤ (2 * (n : ℝ) ^ 2 * q ^ (n / 2)) * ∑' k : ℕ, |coeff k g| * r ^ k := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hg.sum_le_tsum _ (fun _ _ => by positivity)
  have hsum_lim := hhead_tendsto.add htail_tendsto
  rw [add_zero] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hhead_fin : (∑' k : ℕ, head n k) =
      ∑ k ∈ Finset.range (n / 2 + 1), (cCoeff (n - k) / cCoeff n) * (coeff k g * μ⁻¹ ^ k) := by
    rw [tsum_eq_sum (s := Finset.range (n / 2 + 1))]
    · apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      dsimp only [head]
      rw [if_pos (by omega)]
    · intro k hk
      rw [Finset.mem_range] at hk
      dsimp only [head]
      rw [if_neg (by omega)]
  rw [hhead_fin]
  have hsplit :
      (∑ k ∈ Finset.range (n + 1), (cCoeff (n - k) / cCoeff n) * (coeff k g * μ⁻¹ ^ k)) =
      (∑ k ∈ Finset.range (n / 2 + 1), (cCoeff (n - k) / cCoeff n) * (coeff k g * μ⁻¹ ^ k)) +
      tail n := by
    dsimp only [tail]
    have hdisj : Disjoint (Finset.range (n / 2 + 1)) (Finset.Ioc (n / 2) n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_range] at hk1
      rw [Finset.mem_Ioc] at hk2
      omega
    have hunion : Finset.range (n / 2 + 1) ∪ Finset.Ioc (n / 2) n = Finset.range (n + 1) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]
      omega
    rw [← Finset.sum_union hdisj, hunion]
  rw [← hsplit, mul_comm (PowerSeries.rescale μ cSeries) g, coeff_mul_range, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [coeff_rescale_eq, cSeries, PowerSeries.coeff_mk]
  have hμn : μ ^ (n - k) / μ ^ n = μ⁻¹ ^ k := by
    rw [inv_pow, div_eq_mul_inv, show μ ^ n = μ ^ (n - k) * μ ^ k by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]]
    have h1 : μ ^ (n - k) ≠ 0 := pow_ne_zero _ hμ.ne'
    have h2 : μ ^ k ≠ 0 := pow_ne_zero _ hμ.ne'
    field_simp
  have hcn : cCoeff n ≠ 0 := (cCoeff_neg hn).ne
  have hμne : μ ^ n ≠ 0 := pow_ne_zero _ hμ.ne'
  calc
    cCoeff (n - k) / cCoeff n * (coeff k g * μ⁻¹ ^ k)
      = (cCoeff (n - k) / cCoeff n) * coeff k g * (μ ^ (n - k) / μ ^ n) := by rw [hμn]; ring
    _ = coeff k g * (cCoeff (n - k) * μ ^ (n - k)) / (cCoeff n * μ ^ n) := by field_simp

/- ### Section 5: Concrete bounds at `r = 9 / 50`, summability of `GSeries`, and main theorem -/

lemma l1_GSeries_at_r : L1Summable (9 / 50 : ℝ) GSeries := by
  set r : ℝ := 9 / 50
  have hr : 0 < r := by dsimp [r]; norm_num
  have hs2_lo : (141 / 100 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < (142 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hαr_lt : |αVal| * r < 1 := by
    have hα_pos : 0 < αVal := by unfold αVal; linarith
    rw [abs_of_pos hα_pos]
    unfold αVal; dsimp [r]; linarith
  have hβr_lt : |βVal| * r < 1 := by
    have hβ_neg : βVal < 0 := by unfold βVal; linarith
    rw [abs_of_neg hβ_neg]
    unfold βVal; dsimp [r]; linarith
  have hS_l1 : L1Summable r SSeries :=
    (l1_mul hr.le (l1_rescale_cSeries hr.le hαr_lt) (l1_rescale_cSeries hr.le hβr_lt)).1
  -- Evaluate `SSeries` at `r = 9/50` and verify `S(r) > 0`.
  have hS_sq_eval : (∑' n : ℕ, coeff n SSeries * r ^ n) ^ 2 = 376 / 2500 := by
    rw [sq, ← l1_eval_mul hr.le (by rw [abs_of_pos hr]) hS_l1 hS_l1, SSeries_sq]
    have hfin : (∑' n : ℕ, coeff n (1 - C (4 : ℝ) * X - C (4 : ℝ) * X ^ 2) * r ^ n) =
        ∑ n ∈ Finset.range 3, coeff n (1 - C (4 : ℝ) * X - C (4 : ℝ) * X ^ 2) * r ^ n := by
      apply tsum_eq_sum
      intro n hn
      rw [Finset.mem_range] at hn
      have h3 : 3 ≤ n := by omega
      simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        pow_two, coeff_X_mul]
      have h0 : n ≠ 0 := by omega
      have h1 : n ≠ 1 := by omega
      have h2 : n - 1 ≠ 1 := by omega
      simp [h0, h1, h2]
    rw [hfin, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      pow_two, coeff_X_mul]
    dsimp [r]
    norm_num
  have hS_pos : 0 < ∑' n : ℕ, coeff n SSeries * r ^ n := by
    rw [SSeries, l1_eval_mul hr.le (by rw [abs_of_pos hr])
      (l1_rescale_cSeries hr.le hαr_lt) (l1_rescale_cSeries hr.le hβr_lt)]
    have hβ_pos : 0 < ∑' n : ℕ, coeff n (PowerSeries.rescale βVal cSeries) * r ^ n := by
      have heq : ∀ n : ℕ, coeff n (PowerSeries.rescale βVal cSeries) * r ^ n =
          cCoeff n * (βVal * r) ^ n := fun n => by
        rw [coeff_rescale_eq, cSeries, PowerSeries.coeff_mk, mul_pow]; ring
      simp_rw [heq]
      apply eval_cSeries_pos_of_abs_le_half
      rw [abs_mul, abs_of_pos hr]
      have hβ_neg : βVal < 0 := by unfold βVal; linarith
      rw [abs_of_neg hβ_neg]
      unfold βVal; dsimp [r]; linarith
    have hα_pos : 0 < ∑' n : ℕ, coeff n (PowerSeries.rescale αVal cSeries) * r ^ n := by
      have heq : ∀ n : ℕ, coeff n (PowerSeries.rescale αVal cSeries) * r ^ n =
          cCoeff n * (αVal * r) ^ n := fun n => by
        rw [coeff_rescale_eq, cSeries, PowerSeries.coeff_mk, mul_pow]; ring
      simp_rw [heq]
      set x : ℝ := αVal * r
      have hx_pos : 0 < x := by dsimp [x]; unfold αVal; dsimp [r]; linarith
      have hx_le : x ≤ 88 / 100 := by dsimp [x]; unfold αVal; dsimp [r]; linarith
      have hsum : Summable fun n : ℕ => cCoeff n * x ^ n := by
        refine Summable.of_norm ?_
        have h := l1_rescale_cSeries hr.le hαr_lt
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h
        rw [Real.norm_eq_abs, coeff_rescale_eq, cSeries, PowerSeries.coeff_mk, abs_mul, abs_mul,
          abs_pow, abs_pow]
        dsimp [x]; rw [abs_mul, abs_of_pos hr, mul_pow]; ring_nf; exact le_rfl
      -- Split off `n = 0, 1, 2` and bound the tail `n ≥ 3` by `(1/16) * (88/100)^n`.
      rw [hsum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add,
        ((summable_nat_add_iff 2).mpr hsum).tsum_eq_zero_add]
      have hc0 : cCoeff 0 = 1 := rfl
      have hc1 : cCoeff 1 = -1 / 2 := by norm_num [cCoeff]
      have hc2 : cCoeff 2 = -1 / 8 := by norm_num [cCoeff]
      have hc3_bound : ∀ k : ℕ, |cCoeff (k + 3)| ≤ 1 / 16 := by
        intro k
        induction k with
        | zero => simp [cCoeff]; norm_num
        | succ m ih =>
          rw [show m + 1 + 3 = (m + 3) + 1 by omega, cCoeff, abs_mul]
          have hfac : |(2 * ((m + 3 : ℕ) : ℝ) - 1) / (2 * (((m + 3 : ℕ) : ℝ) + 1))| ≤ 1 := by
            rw [abs_le]; constructor
            · rw [le_div_iff₀ (by positivity)]; push_cast; linarith
            · rw [div_le_iff₀ (by positivity)]; push_cast; linarith
          calc
            _ ≤ 1 * (1 / 16 : ℝ) := mul_le_mul hfac ih (abs_nonneg _) zero_le_one
            _ = 1 / 16 := one_mul _
      have hdom : Summable fun k : ℕ => (1 / 16 : ℝ) * (88 / 100 : ℝ) ^ (k + 3) :=
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
          (fun a b h => by omega)).mul_left (1 / 16)
      have htail_abs : Summable fun k : ℕ => |cCoeff (k + 3) * x ^ (k + 3)| := by
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hdom
        rw [abs_mul, abs_pow, abs_of_pos hx_pos]
        exact mul_le_mul (hc3_bound k) (pow_le_pow_left₀ hx_pos.le hx_le _) (by positivity) (by norm_num)
      have htail_le : ∑' k : ℕ, |cCoeff (k + 3) * x ^ (k + 3)| ≤
          (1 / 16 : ℝ) * (88 / 100 : ℝ) ^ 3 / (1 - 88 / 100) := by
        have hdom_val : (∑' k : ℕ, (1 / 16 : ℝ) * (88 / 100 : ℝ) ^ (k + 3)) =
            (1 / 16 : ℝ) * (88 / 100 : ℝ) ^ 3 / (1 - 88 / 100) := by
          have h1 : ∀ k : ℕ, (1 / 16 : ℝ) * (88 / 100 : ℝ) ^ (k + 3) =
              ((1 / 16 : ℝ) * (88 / 100 : ℝ) ^ 3) * (88 / 100 : ℝ) ^ k := fun k => by
            rw [pow_add]; ring
          rw [tsum_congr h1, tsum_mul_left,
            tsum_geometric_of_lt_one (r := (88 / 100 : ℝ)) (by norm_num) (by norm_num)]
          ring
        rw [← hdom_val]
        refine htail_abs.tsum_le_tsum (fun k => ?_) hdom
        rw [abs_mul, abs_pow, abs_of_pos hx_pos]
        exact mul_le_mul (hc3_bound k) (pow_le_pow_left₀ hx_pos.le hx_le _) (by positivity) (by norm_num)
      have htail_ge : -((1 / 16 : ℝ) * (88 / 100 : ℝ) ^ 3 / (1 - 88 / 100)) ≤
          ∑' k : ℕ, cCoeff (k + 3) * x ^ (k + 3) := by
        have htail_norm : Summable fun k : ℕ => ‖cCoeff (k + 3) * x ^ (k + 3)‖ := by
          simpa only [Real.norm_eq_abs] using htail_abs
        have h1 := norm_tsum_le_tsum_norm htail_norm
        rw [Real.norm_eq_abs] at h1
        simp only [Real.norm_eq_abs] at h1
        linarith [(abs_le.mp (h1.trans htail_le)).1]
      have hx2 : x ^ 2 ≤ (88 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hx_pos.le hx_le 2
      simp only [hc0, hc1, hc2, pow_zero, mul_one]
      have h3_shift : (∑' k : ℕ, cCoeff (k + 1 + 1 + 1) * x ^ (k + 1 + 1 + 1)) =
          ∑' k : ℕ, cCoeff (k + 3) * x ^ (k + 3) := rfl
      rw [h3_shift]
      linarith
    exact mul_pos hα_pos hβ_pos
  have hS_ge : (19 / 50 : ℝ) ≤ ∑' n : ℕ, coeff n SSeries * r ^ n := by
    have h1 : (19 / 50 : ℝ) ^ 2 ≤ (∑' n : ℕ, coeff n SSeries * r ^ n) ^ 2 := by
      rw [hS_sq_eval]; norm_num
    nlinarith
  -- Deduce `L1Summable r ASeries`, `L1Summable r USeries`, and `∑' k, |uCoeff k| * r^k < 1/2`.
  have hA_l1 : L1Summable r ASeries := by
    have h1 : ∀ n : ℕ, 2 ≤ n → |aSeq n| * r ^ n = (1 / 4 : ℝ) * (|coeff n SSeries| * r ^ n) := by
      intro n hn
      have hA := congrArg (coeff n) ASeries_closed
      simp only [ASeries, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_sub, map_add,
        PowerSeries.coeff_one, PowerSeries.coeff_X] at hA
      have h0 : n ≠ 0 := by omega
      have h1' : n ≠ 1 := by omega
      simp only [h0, h1', ite_false, mul_zero, add_zero, zero_sub] at hA
      rw [hA, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      ring
    rw [L1Summable, ← summable_nat_add_iff 2]
    have hS2 : Summable fun n : ℕ => (1 / 4 : ℝ) * (|coeff (n + 2) SSeries| * r ^ (n + 2)) :=
      ((summable_nat_add_iff 2).mpr hS_l1).mul_left (1 / 4)
    refine hS2.congr fun n => ?_
    simpa [ASeries] using (h1 (n + 2) (by omega)).symm
  have hU_l1 : L1Summable r USeries := by
    rw [L1Summable, ← summable_nat_add_iff 2]
    have hA3 : Summable fun k : ℕ => (1 / (2 * r)) * (|coeff (k + 3) ASeries| * r ^ (k + 3)) :=
      ((summable_nat_add_iff 3).mpr hA_l1).mul_left (1 / (2 * r))
    have hA2 : Summable fun k : ℕ => |coeff (k + 2) ASeries| * r ^ (k + 2) :=
      (summable_nat_add_iff 2).mpr hA_l1
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (hA3.add hA2)
    simp only [USeries, ASeries, PowerSeries.coeff_mk, uCoeff]
    have ha3 : 0 ≤ aSeq (k + 3) := by unfold aSeq; positivity
    have ha2 : 0 ≤ aSeq (k + 2) := by unfold aSeq; positivity
    rw [abs_of_nonneg (by positivity), abs_of_nonneg ha3, abs_of_nonneg ha2, pow_succ]
    have hrne : r ≠ 0 := hr.ne'
    exact le_of_eq (by field_simp; ring)
  have hH_l1 : L1Summable r HSeries := by
    rw [HSeries, L1Summable, ← summable_nat_add_iff 1]
    have hU1 := (summable_nat_add_iff 1).mpr hU_l1
    refine hU1.congr fun n => ?_
    simp [PowerSeries.coeff_one]
  -- Evaluate `QP_diff` at `r = 9 / 50` to obtain `∑' k, uCoeff k * r^k < 1 / 2`.
  have hU_norm_le : ∑' k : ℕ, |coeff k USeries| * r ^ k ≤ 1 / 2 := by
    have h1X_l1 : L1Summable r (1 + C (2 : ℝ) * X) := by
      rw [L1Summable, ← summable_nat_add_iff 2]
      have hzero : ∀ n : ℕ, |coeff (n + 2) (1 + C (2 : ℝ) * X)| * r ^ (n + 2) = 0 := fun n => by
        simp [PowerSeries.coeff_one]
      simp_rw [hzero]
      exact summable_zero
    have h8X_l1 : L1Summable r (C (8 : ℝ) * X) := by
      rw [L1Summable, ← summable_nat_add_iff 2]
      have hzero : ∀ n : ℕ, |coeff (n + 2) (C (8 : ℝ) * X)| * r ^ (n + 2) = 0 := fun n => by
        simp
      simp_rw [hzero]
      exact summable_zero
    have hP_eval : (∑' n : ℕ, coeff n (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2) * r ^ n) =
        -1748 / 2500 := by
      rw [tsum_eq_sum (s := Finset.range 3)]
      · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
          pow_two, coeff_X_mul]
        dsimp [r]; norm_num
      · intro n hn
        rw [Finset.mem_range] at hn
        have h3 : 3 ≤ n := by omega
        simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
          pow_two, coeff_X_mul]
        have h0 : n ≠ 0 := by omega
        have h1 : n ≠ 1 := by omega
        have h2 : n - 1 ≠ 1 := by omega
        simp [h0, h1, h2]
    have h1X_eval : (∑' n : ℕ, coeff n (1 + C (2 : ℝ) * X) * r ^ n) = 34 / 25 := by
      rw [tsum_eq_sum (s := Finset.range 2)]
      · rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        dsimp [r]; norm_num
      · intro n hn
        rw [Finset.mem_range] at hn
        have h2 : 2 ≤ n := by omega
        simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        have h0 : n ≠ 0 := by omega
        have h1 : n ≠ 1 := by omega
        simp [h0, h1]
    have h8X_eval : (∑' n : ℕ, coeff n (C (8 : ℝ) * X) * r ^ n) = 36 / 25 := by
      rw [tsum_eq_sum (s := Finset.range 2)]
      · rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        dsimp [r]; norm_num
      · intro n hn
        rw [Finset.mem_range] at hn
        have h2 : 2 ≤ n := by omega
        simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        have h1 : n ≠ 1 := by omega
        simp [h1]
    have hP_l1 : L1Summable r (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2) := by
      rw [L1Summable, ← summable_nat_add_iff 3]
      have hzero : ∀ n : ℕ,
          |coeff (n + 3) (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2)| * r ^ (n + 3) = 0 := fun n => by
        simp [PowerSeries.coeff_one, PowerSeries.coeff_X, pow_two]
      simp_rw [hzero]
      exact summable_zero
    have hQP_eval :
        (∑' n : ℕ, coeff n ((1 + C (2 : ℝ) * X) * SSeries) * r ^ n) -
          (∑' n : ℕ, coeff n (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2) * r ^ n) =
        (∑' n : ℕ, coeff n (C (8 : ℝ) * X * HSeries) * r ^ n) := by
      rw [← QP_diff]
      have hs1 := (l1_eval_summable hr.le (by rw [abs_of_pos hr]) (l1_mul hr.le h1X_l1 hS_l1).1).of_norm
      have hs2 := (l1_eval_summable hr.le (by rw [abs_of_pos hr]) hP_l1).of_norm
      rw [← hs1.tsum_sub hs2]
      apply tsum_congr
      intro n
      simp [sub_mul]
    rw [l1_eval_mul hr.le (by rw [abs_of_pos hr]) h1X_l1 hS_l1,
        l1_eval_mul hr.le (by rw [abs_of_pos hr]) h8X_l1 hH_l1,
        h1X_eval, hP_eval, h8X_eval] at hQP_eval
    have hH_eval : (∑' n : ℕ, coeff n HSeries * r ^ n) = 1 - ∑' n : ℕ, coeff n USeries * r ^ n := by
      have h1_eval : (∑' n : ℕ, coeff n (1 : PowerSeries ℝ) * r ^ n) = 1 := by
        rw [tsum_eq_single 0]
        · simp
        · intro n hn; simp [PowerSeries.coeff_one, hn]
      have hs1 : Summable fun n : ℕ => coeff n (1 : PowerSeries ℝ) * r ^ n := by
        rw [← summable_nat_add_iff 1]
        simp [PowerSeries.coeff_one]
      have hs2 := (l1_eval_summable hr.le (by rw [abs_of_pos hr]) hU_l1).of_norm
      rw [← h1_eval, ← hs1.tsum_sub hs2]
      apply tsum_congr
      intro n
      simp [HSeries, sub_mul]
    have hU_abs_eq : (∑' k : ℕ, |coeff k USeries| * r ^ k) = ∑' k : ℕ, coeff k USeries * r ^ k := by
      apply tsum_congr
      intro k
      simp [USeries, abs_of_nonneg (uCoeff_nonneg k)]
    rw [hU_abs_eq]
    linarith
  -- By submultiplicativity of the `ℓ¹_r` norm, `‖U^m‖_r ≤ (1/2)^m`, so `GSeries` is `ℓ¹_r`-summable.
  have hUm_l1 : ∀ m : ℕ, L1Summable r (USeries ^ m) ∧
      (∑' n : ℕ, |coeff n (USeries ^ m)| * r ^ n) ≤ (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
      have h1 : L1Summable r (1 : PowerSeries ℝ) := by
        rw [L1Summable, ← summable_nat_add_iff 1]
        simp [PowerSeries.coeff_one]
      refine ⟨by simpa using h1, ?_⟩
      simp only [pow_zero]
      rw [tsum_eq_single 0]
      · simp
      · intro n hn; simp [PowerSeries.coeff_one, hn]
    | succ m ih =>
      rw [pow_succ]
      have hmul := l1_mul hr.le ih.1 hU_l1
      refine ⟨hmul.1, hmul.2.trans ?_⟩
      rw [pow_succ]
      exact mul_le_mul ih.2 hU_norm_le (tsum_nonneg fun _ => by positivity) (by positivity)
  have hUm_nonneg : ∀ m n : ℕ, 0 ≤ coeff n (USeries ^ m) := by
    intro m
    induction m with
    | zero => intro n; simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
    | succ m ih =>
      intro n
      rw [pow_succ, coeff_mul_range]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih k) (by simpa [USeries] using uCoeff_nonneg _)
  apply summable_of_sum_range_le (c := 2)
  · intro n; positivity
  · intro N
    have h1 :
        (∑ n ∈ Finset.range N, |coeff n GSeries| * r ^ n) ≤
        ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, |coeff n (USeries ^ m)| * r ^ n := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' := Finset.mem_range.mp hn
      simp only [GSeries, PowerSeries.coeff_mk]
      have hnonneg : 0 ≤ ∑ m ∈ Finset.range (n + 1), dCoeff m * coeff n (USeries ^ m) :=
        Finset.sum_nonneg fun m _ => mul_nonneg (dCoeff_nonneg m) (hUm_nonneg m n)
      rw [abs_of_nonneg hnonneg, Finset.sum_mul]
      calc
        ∑ m ∈ Finset.range (n + 1), dCoeff m * coeff n (USeries ^ m) * r ^ n
          ≤ ∑ m ∈ Finset.range (n + 1), |coeff n (USeries ^ m)| * r ^ n := by
            apply Finset.sum_le_sum
            intro m _
            rw [abs_of_nonneg (hUm_nonneg m n)]
            have hle : dCoeff m * coeff n (USeries ^ m) ≤ 1 * coeff n (USeries ^ m) :=
              mul_le_mul_of_nonneg_right (dCoeff_le_one m) (hUm_nonneg m n)
            rw [one_mul] at hle
            exact mul_le_mul_of_nonneg_right hle (by positivity)
        _ ≤ ∑ m ∈ Finset.range N, |coeff n (USeries ^ m)| * r ^ n :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
    calc
      ∑ n ∈ Finset.range N, |coeff n GSeries| * r ^ n
        ≤ ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, |coeff n (USeries ^ m)| * r ^ n := by
          rw [Finset.sum_comm]; exact h1
      _ ≤ ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m := by
          apply Finset.sum_le_sum
          intro m _
          exact ((hUm_l1 m).1.sum_le_tsum _ (fun _ _ => by positivity)).trans (hUm_l1 m).2
      _ ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ m :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _ (fun _ _ => by positivity)
      _ = 2 := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

lemma GSeries_eval_pos {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 9 / 50) :
    0 < ∑' n : ℕ, coeff n GSeries * x ^ n := by
  have hsum : Summable fun n : ℕ => coeff n GSeries * x ^ n :=
    (l1_eval_summable (by norm_num) (by rw [abs_of_nonneg hx0]; exact hx) l1_GSeries_at_r).of_norm
  have hUm_nonneg : ∀ m n : ℕ, 0 ≤ coeff n (USeries ^ m) := by
    intro m
    induction m with
    | zero => intro n; simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
    | succ m ih =>
      intro n
      rw [pow_succ, coeff_mul_range]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih k) (by simpa [USeries] using uCoeff_nonneg _)
  have hG_nonneg : ∀ n : ℕ, 0 ≤ coeff n GSeries := by
    intro n
    simp only [GSeries, PowerSeries.coeff_mk]
    exact Finset.sum_nonneg fun m _ => mul_nonneg (dCoeff_nonneg m) (hUm_nonneg m n)
  have h0 : (1 : ℝ) ≤ ∑' n : ℕ, coeff n GSeries * x ^ n := by
    have hle := hsum.le_tsum 0 (fun n _ => mul_nonneg (hG_nonneg n) (pow_nonneg hx0 n))
    simpa [GSeries, dCoeff] using hle
  linarith

/-- Main theorem proving `OMA.R_mo_281138_R1.H3`. -/
theorem proof_H3 : OMA.R_mo_281138_R1.H3 := by
  have hs2_lo : (141 / 100 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < (142 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs5_lo : (223 / 100 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_hi : Real.sqrt 5 < (224 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hα_pos : 0 < αVal := by unfold αVal; linarith
  have hγ_pos : 0 < γVal := by unfold γVal; linarith
  have hα_lt_γ : αVal < γVal := by unfold αVal γVal; linarith
  -- Asymptotic for `aSeq`: `aSeq n / ((-cCoeff n) * αVal ^ n) → L_A > 0`.
  let L_A : ℝ := (1 / 4 : ℝ) * ∑' k : ℕ, coeff k (PowerSeries.rescale βVal cSeries) * αVal⁻¹ ^ k
  have hLA_pos : 0 < L_A := by
    dsimp [L_A]
    apply mul_pos (by norm_num)
    have heq : ∀ k : ℕ, coeff k (PowerSeries.rescale βVal cSeries) * αVal⁻¹ ^ k =
        cCoeff k * (βVal * αVal⁻¹) ^ k := fun k => by
      rw [coeff_rescale_eq, cSeries, PowerSeries.coeff_mk, mul_pow]; ring
    simp_rw [heq]
    apply eval_cSeries_pos_of_abs_le_half
    rw [abs_mul, abs_inv, abs_of_pos hα_pos]
    have hβ_neg : βVal < 0 := by unfold βVal; linarith
    rw [abs_of_neg hβ_neg, mul_inv_le_iff₀ hα_pos]
    unfold αVal βVal; linarith
  have ha_lim : Tendsto (fun n : ℕ => aSeq n / ((-cCoeff n) * αVal ^ n)) atTop (𝓝 L_A) := by
    have h1 := tendsto_mul_rescale_cSeries (μ := αVal) (r := 1 / 4) (g := PowerSeries.rescale βVal cSeries)
      hα_pos (by norm_num) (by unfold αVal; linarith)
      (l1_rescale_cSeries (by norm_num) (by
        have hβ_neg : βVal < 0 := by unfold βVal; linarith
        rw [abs_of_neg hβ_neg]; unfold βVal; linarith))
    have h2 : Tendsto (fun n : ℕ => (1 / 4 : ℝ) *
        (coeff n SSeries / (cCoeff n * αVal ^ n))) atTop (𝓝 L_A) :=
      tendsto_const_nhds.mul h1
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hA := congrArg (coeff n) ASeries_closed
    simp only [ASeries, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_sub, map_add,
      PowerSeries.coeff_one, PowerSeries.coeff_X] at hA
    have h0 : n ≠ 0 := by omega
    have h1' : n ≠ 1 := by omega
    simp only [h0, h1', ite_false, mul_zero, add_zero, zero_sub] at hA
    rw [hA]
    ring
  -- Asymptotic for `bSeq`: `bSeq n / ((-cCoeff n) * γVal ^ n) → L_B > 0`.
  set r : ℝ := 9 / 50
  have hr : 0 < r := by dsimp [r]; norm_num
  have hγr : 1 < γVal * r := by unfold γVal; dsimp [r]; linarith
  have hδr : |δVal| * r < 1 := by
    have hδ_neg : δVal < 0 := by unfold δVal; linarith
    rw [abs_of_neg hδ_neg]; unfold δVal; dsimp [r]; linarith
  have hm1r : |(-1 : ℝ)| * r < 1 := by dsimp [r]; norm_num
  have hW_l1 : L1Summable r WSeries :=
    (l1_mul hr.le (l1_rescale_cSeries hr.le hδr)
      (l1_mul hr.le (l1_rescale_cSeries hr.le hm1r) l1_GSeries_at_r).1).1
  let L_B : ℝ := (1 / 2 : ℝ) * ∑' k : ℕ, coeff k WSeries * γVal⁻¹ ^ k
  have hLB_pos : 0 < L_B := by
    dsimp [L_B]
    apply mul_pos (by norm_num)
    have hγinv_le : |γVal⁻¹| ≤ r := by
      rw [abs_of_pos (inv_pos.mpr hγ_pos)]
      exact (inv_le_iff_one_le_mul₀' hγ_pos).mpr hγr.le
    rw [WSeries,
      l1_eval_mul hr.le hγinv_le (l1_rescale_cSeries hr.le hδr)
        (l1_mul hr.le (l1_rescale_cSeries hr.le hm1r) l1_GSeries_at_r).1,
      l1_eval_mul hr.le hγinv_le (l1_rescale_cSeries hr.le hm1r) l1_GSeries_at_r]
    apply mul_pos
    · have heq : ∀ k : ℕ, coeff k (PowerSeries.rescale δVal cSeries) * γVal⁻¹ ^ k =
          cCoeff k * (δVal * γVal⁻¹) ^ k := fun k => by
        rw [coeff_rescale_eq, cSeries, PowerSeries.coeff_mk, mul_pow]; ring
      simp_rw [heq]
      apply eval_cSeries_pos_of_abs_le_half
      rw [abs_mul, abs_inv, abs_of_pos hγ_pos]
      have hδ_neg : δVal < 0 := by unfold δVal; linarith
      rw [abs_of_neg hδ_neg, mul_inv_le_iff₀ hγ_pos]
      unfold γVal δVal; linarith
    · apply mul_pos
      · have heq : ∀ k : ℕ, coeff k (PowerSeries.rescale (-1) cSeries) * γVal⁻¹ ^ k =
            cCoeff k * ((-1) * γVal⁻¹) ^ k := fun k => by
          rw [coeff_rescale_eq, cSeries, PowerSeries.coeff_mk, mul_pow]; ring
        simp_rw [heq]
        apply eval_cSeries_pos_of_abs_le_half
        rw [abs_mul, abs_neg, abs_one, one_mul, abs_inv, abs_of_pos hγ_pos, inv_le_iff_one_le_mul₀' hγ_pos]
        unfold γVal; linarith
      · apply GSeries_eval_pos (inv_nonneg.mpr hγ_pos.le)
        exact (inv_le_iff_one_le_mul₀' hγ_pos).mpr hγr.le
  have hb_lim : Tendsto (fun n : ℕ => bSeq n / ((-cCoeff n) * γVal ^ n)) atTop (𝓝 L_B) := by
    have hRB_lim := tendsto_mul_rescale_cSeries (μ := γVal) (r := r) (g := WSeries)
      hγ_pos hr hγr hW_l1
    have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) *
        (coeff n RBSeries / (cCoeff n * γVal ^ n))) atTop (𝓝 L_B) :=
      tendsto_const_nhds.mul hRB_lim
    have hratio_pow : Tendsto (fun n : ℕ => (αVal / γVal) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hα_pos.le hγ_pos.le)
        ((div_lt_one hγ_pos).mpr hα_lt_γ)
    have hA_negl : Tendsto (fun n : ℕ => aSeq n / ((-cCoeff n) * γVal ^ n)) atTop (𝓝 0) := by
      have hmul := ha_lim.mul hratio_pow
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hαne : αVal ^ n ≠ 0 := pow_ne_zero n hα_pos.ne'
      have hγne : γVal ^ n ≠ 0 := pow_ne_zero n hγ_pos.ne'
      have hcne : (-cCoeff n) ≠ 0 := (neg_pos.mpr (cCoeff_neg hn)).ne'
      rw [div_pow]
      field_simp
    have hcomb := h1.sub hA_negl
    rw [sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hB := congrArg (coeff n) BSeries_closed
    simp only [BSeries, ASeries, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_sub, map_add,
      PowerSeries.coeff_one, PowerSeries.coeff_X] at hB
    have h0 : n ≠ 0 := by omega
    have h1' : n ≠ 1 := by omega
    simp only [h0, h1', ite_false, mul_zero, add_zero, zero_sub] at hB
    rw [hB]
    ring
  -- Divide the two asymptotics: `-cCoeff n` cancels and `γVal / αVal = (√2 - 1) / (3 / √5 - 1)`.
  refine ⟨L_B / L_A, div_pos hLB_pos hLA_pos, ?_⟩
  have hdiv := hb_lim.div ha_lim hLA_pos.ne'
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hcn : cCoeff n ≠ 0 := (cCoeff_neg (by omega)).ne
  have hαn : αVal ^ n ≠ 0 := pow_ne_zero n hα_pos.ne'
  have hγn : γVal ^ n ≠ 0 := pow_ne_zero n hγ_pos.ne'
  rw [← γVal_div_αVal, mean, div_pow]
  change bSeq n / ((-cCoeff n) * γVal ^ n) / (aSeq n / ((-cCoeff n) * αVal ^ n)) =
    bSeq n / aSeq n / (γVal ^ n / αVal ^ n)
  field_simp

end
end MO281138H3

theorem result : OMA.R_mo_281138_R1.H3 := MO281138H3.proof_H3

end Child2

-- Adapted from proofs/mo-281138.R1.H4.lean.
namespace Child3

/-!
# Linear Mean and Gaussian Limit for Leaf Count at Fixed Value (`mo-281138.R1.H4`)

We prove `OMA.R_mo_281138_R1.H4`: for uniform legal arithmetic formulas of value `n`,
1. `mean (fiber value n) leaves / n` converges to a positive limit `μ > 0`, and
2. `leaves` satisfies `affineContinuous (fiber value) leaves` with a standard Gaussian limit.

The proof uses bivariate generating functions `G(z, u) = u z + G(z, u)^2 + M(z, u)` where
`M(z, u)` encodes multiplicative decompositions (`d * (n / d) = n`). Because the additive term
dominates, `M(z, u)` is analytic on a strictly larger disk `|z| < √ρ₀`, allowing an elementary
contraction-mapping construction of the dominant square-root singularity `ρ(θ) = exp(-w(θ))`,
uniform `ℓ¹_r` power-series factorization `1 - 2 G(z, e^{i θ}) = √(1 - z / ρ(θ)) · S(z, θ)`,
a complex transfer lemma, and Lévy's continuity theorem (`ProbabilityMeasure.tendsto_of_tendsto_charFun`).
-/

namespace MO281138H4

open OMA.S_mo_281138 Filter MeasureTheory ProbabilityTheory
open scoped Topology

noncomputable section

/- ### Section 1: Combinatorial recurrences for `fiber value n` -/

lemma leaves_pos (t : Formula) : 1 ≤ leaves t := by
  induction t with
  | one => simp [leaves]
  | add x y ihx ihy => simp [leaves]; omega
  | mul x y ihx ihy => simp [leaves]; omega

lemma leaves_le_value_of_legal {t : Formula} (ht : legal t = true) : leaves t ≤ value t := by
  induction t with
  | one => simp [leaves, value]
  | add x y ihx ihy =>
    simp only [legal, Bool.and_eq_true] at ht
    simp only [leaves, value]
    have := ihx ht.1
    have := ihy ht.2
    omega
  | mul x y ihx ihy =>
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at ht
    simp only [leaves, value]
    have hx := ihx ht.1.1.1
    have hy := ihy ht.1.1.2
    have h1 : 2 ≤ value x := ht.1.2
    have h2 : 2 ≤ value y := ht.2
    nlinarith

lemma value_pos_of_legal {t : Formula} (ht : legal t = true) : 1 ≤ value t :=
  le_trans (leaves_pos t) (leaves_le_value_of_legal ht)

lemma mem_bounded_of_leaves_le {t : Formula} {n : ℕ} (h : leaves t ≤ n) : t ∈ bounded n := by
  induction t generalizing n with
  | one =>
    cases n with
    | zero => simp [bounded]
    | succ k => simp [bounded]
  | add x y ihx ihy =>
    simp only [leaves] at h
    have hx := leaves_pos x
    have hy := leaves_pos y
    cases n with
    | zero => omega
    | succ k =>
      simp only [bounded, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.product_eq_sprod, Finset.mem_product]
      right; left
      exact ⟨(x, y), ⟨ihx (by omega), ihy (by omega)⟩, rfl⟩
  | mul x y ihx ihy =>
    simp only [leaves] at h
    have hx := leaves_pos x
    have hy := leaves_pos y
    cases n with
    | zero => omega
    | succ k =>
      simp only [bounded, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.product_eq_sprod, Finset.mem_product]
      right; right
      exact ⟨(x, y), ⟨ihx (by omega), ihy (by omega)⟩, rfl⟩

lemma mem_fiber_value_iff {n : ℕ} {t : Formula} :
    t ∈ fiber value n ↔ legal t = true ∧ value t = n := by
  simp only [fiber, Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · rintro ⟨hleg, hval⟩
    refine ⟨mem_bounded_of_leaves_le ?_, hleg, hval⟩
    exact hval ▸ leaves_le_value_of_legal hleg

lemma fiber_value_zero : fiber value 0 = ∅ := by
  ext t
  simp only [mem_fiber_value_iff, Finset.notMem_empty, iff_false, not_and]
  intro hleg hval
  have := value_pos_of_legal hleg
  omega

lemma fiber_value_one : fiber value 1 = {.one} := by
  ext t
  simp only [mem_fiber_value_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hleg, hval⟩
    cases t with
    | one => rfl
    | add x y =>
      simp only [legal, Bool.and_eq_true] at hleg
      simp only [value] at hval
      have := value_pos_of_legal hleg.1
      have := value_pos_of_legal hleg.2
      omega
    | mul x y =>
      simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at hleg
      simp only [value] at hval
      have : 2 ≤ value x := hleg.1.2
      have : 2 ≤ value y := hleg.2
      nlinarith
  · rintro rfl
    simp [legal, value]

lemma exists_mulPairs_fn : ∃ f : ℕ → Finset (Formula × Formula), ∀ n,
    f n = (n.divisors.filter fun d => 1 < d ∧ d < n).biUnion fun d =>
      fiber value d ×ˢ fiber value (n / d) :=
  ⟨_, fun _ => rfl⟩

/-- Proper-divisor multiplication pairs whose product of values equals `n`. -/
def mulPairs : ℕ → Finset (Formula × Formula) := exists_mulPairs_fn.choose

lemma mulPairs_def (n : ℕ) :
    mulPairs n = (n.divisors.filter fun d => 1 < d ∧ d < n).biUnion fun d =>
      fiber value d ×ˢ fiber value (n / d) :=
  exists_mulPairs_fn.choose_spec n

/-- Additive pairs whose sum of values equals `n`. -/
def addPairs (n : ℕ) : Finset (Formula × Formula) :=
  (Finset.Ico 1 n).biUnion fun k =>
    fiber value k ×ˢ fiber value (n - k)

lemma mem_mulPairs_iff {n : ℕ} {p : Formula × Formula} :
    p ∈ mulPairs n ↔
      legal p.1 = true ∧ legal p.2 = true ∧
      1 < value p.1 ∧ 1 < value p.2 ∧ value p.1 * value p.2 = n := by
  rcases p with ⟨x, y⟩
  simp only [mulPairs_def, Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors,
    Finset.mem_product, mem_fiber_value_iff]
  constructor
  · rintro ⟨d, ⟨⟨hd, hn0⟩, h1d, hdn⟩, ⟨hxleg, hxv⟩, ⟨hyleg, hyv⟩⟩
    refine ⟨hxleg, hyleg, by omega, ?_, ?_⟩
    · have hprod : d * (n / d) = n := Nat.mul_div_cancel' hd
      by_contra hle
      have hy1 : value y ≤ 1 := by omega
      have hypos := value_pos_of_legal hyleg
      have : value y = 1 := by omega
      have : n / d = 1 := by omega
      rw [this, mul_one] at hprod
      omega
    · rw [hxv, hyv, Nat.mul_div_cancel' hd]
  · rintro ⟨hxleg, hyleg, hxv, hyv, hprod⟩
    have hn0 : n ≠ 0 := by nlinarith
    have hd : value x ∣ n := ⟨value y, hprod.symm⟩
    have hxn : value x < n := by nlinarith
    refine ⟨value x, ⟨⟨hd, hn0⟩, hxv, hxn⟩, ⟨hxleg, rfl⟩, ⟨hyleg, ?_⟩⟩
    exact (Nat.div_eq_of_eq_mul_right (by omega) hprod.symm).symm

lemma mem_addPairs_iff {n : ℕ} {p : Formula × Formula} :
    p ∈ addPairs n ↔
      legal p.1 = true ∧ legal p.2 = true ∧ value p.1 + value p.2 = n := by
  rcases p with ⟨x, y⟩
  simp only [addPairs, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_product, mem_fiber_value_iff]
  constructor
  · rintro ⟨k, hk, ⟨hxleg, hxv⟩, ⟨hyleg, hyv⟩⟩
    exact ⟨hxleg, hyleg, by omega⟩
  · rintro ⟨hxleg, hyleg, hsum⟩
    have hx := value_pos_of_legal hxleg
    have hy := value_pos_of_legal hyleg
    exact ⟨value x, ⟨hx, by omega⟩, ⟨hxleg, rfl⟩, ⟨hyleg, by omega⟩⟩

lemma mulPairs_eq_empty_of_lt_four {n : ℕ} (hn : n < 4) : mulPairs n = ∅ := by
  ext p
  simp only [mem_mulPairs_iff, Finset.notMem_empty, iff_false]
  rintro ⟨_, _, h1, h2, hprod⟩
  nlinarith

lemma fiber_value_decomp {n : ℕ} (hn : 2 ≤ n) :
    fiber value n =
      (addPairs n).image (fun p => Formula.add p.1 p.2) ∪
      (mulPairs n).image (fun p => Formula.mul p.1 p.2) := by
  ext t
  simp only [mem_fiber_value_iff, Finset.mem_union, Finset.mem_image, mem_addPairs_iff,
    mem_mulPairs_iff]
  constructor
  · rintro ⟨hleg, hval⟩
    cases t with
    | one => simp [value] at hval; omega
    | add x y =>
      simp only [legal, Bool.and_eq_true] at hleg
      simp only [value] at hval
      exact Or.inl ⟨(x, y), ⟨hleg.1, hleg.2, hval⟩, rfl⟩
    | mul x y =>
      simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at hleg
      simp only [value] at hval
      exact Or.inr ⟨(x, y), ⟨hleg.1.1.1, hleg.1.1.2, hleg.1.2, hleg.2, hval⟩, rfl⟩
  · rintro (⟨⟨x, y⟩, ⟨hx, hy, hs⟩, rfl⟩ | ⟨⟨x, y⟩, ⟨hx, hy, h1, h2, hp⟩, rfl⟩)
    · exact ⟨by simp [legal, hx, hy], hs⟩
    · exact ⟨by simp [legal, hx, hy, h1, h2], hp⟩

lemma disjoint_add_mul_image (n : ℕ) :
    Disjoint ((addPairs n).image fun p => Formula.add p.1 p.2)
             ((mulPairs n).image fun p => Formula.mul p.1 p.2) := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht1
  obtain ⟨q, _, h⟩ := Finset.mem_image.mp ht2
  cases h

lemma add_pair_inj : Function.Injective (fun p : Formula × Formula => Formula.add p.1 p.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  cases h; rfl

lemma mul_pair_inj : Function.Injective (fun p : Formula × Formula => Formula.mul p.1 p.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  cases h; rfl

lemma addPairs_disj (n : ℕ) :
    ((Finset.Ico 1 n : Set ℕ)).PairwiseDisjoint (fun k => fiber value k ×ˢ fiber value (n - k)) := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp1 hp2
  rw [Finset.mem_product, mem_fiber_value_iff, mem_fiber_value_iff] at hp1 hp2
  exact hne (hp1.1.2.symm.trans hp2.1.2)

lemma mulPairs_disj (n : ℕ) :
    ((n.divisors.filter fun d => 1 < d ∧ d < n : Set ℕ)).PairwiseDisjoint
      (fun d => fiber value d ×ˢ fiber value (n / d)) := by
  intro d₁ _ d₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp1 hp2
  rw [Finset.mem_product, mem_fiber_value_iff, mem_fiber_value_iff] at hp1 hp2
  exact hne (hp1.1.2.symm.trans hp2.1.2)

/-- Natural-number counts and leaf sums on `fiber value n`. -/
def gNat (n : ℕ) : ℕ := (fiber value n).card
lemma card_fiber_value (n : ℕ) : (fiber value n).card = gNat n := rfl
def mNat (n : ℕ) : ℕ := (mulPairs n).card
def lNat (n : ℕ) : ℕ := ∑ t ∈ fiber value n, leaves t
def mlNat (n : ℕ) : ℕ := ∑ p ∈ mulPairs n, (leaves p.1 + leaves p.2)

/-- Complex bivariate counting polynomials `g_n(u)` and `m_n(u)`. -/
def gSeq (u : ℂ) (n : ℕ) : ℂ := ∑ t ∈ fiber value n, u ^ leaves t
def mSeq (u : ℂ) (n : ℕ) : ℂ := ∑ p ∈ mulPairs n, u ^ (leaves p.1 + leaves p.2)

lemma gNat_zero : gNat 0 = 0 := by simp [gNat, fiber_value_zero]
lemma gNat_one : gNat 1 = 1 := by simp [gNat, fiber_value_one]
lemma lNat_zero : lNat 0 = 0 := by simp [lNat, fiber_value_zero]
lemma lNat_one : lNat 1 = 1 := by simp [lNat, fiber_value_one, leaves]
lemma mNat_eq_zero_of_lt_four {n : ℕ} (hn : n < 4) : mNat n = 0 := by
  simp [mNat, mulPairs_eq_empty_of_lt_four hn]
lemma mlNat_eq_zero_of_lt_four {n : ℕ} (hn : n < 4) : mlNat n = 0 := by
  simp [mlNat, mulPairs_eq_empty_of_lt_four hn]

lemma gSeq_zero (u : ℂ) : gSeq u 0 = 0 := by simp [gSeq, fiber_value_zero]
lemma gSeq_one (u : ℂ) : gSeq u 1 = u := by simp [gSeq, fiber_value_one, leaves]
lemma mSeq_eq_zero_of_lt_four (u : ℂ) {n : ℕ} (hn : n < 4) : mSeq u n = 0 := by
  simp [mSeq, mulPairs_eq_empty_of_lt_four hn]

lemma gSeq_one_arg (n : ℕ) : gSeq 1 n = (gNat n : ℂ) := by
  simp [gSeq, gNat]

lemma mSeq_one_arg (n : ℕ) : mSeq 1 n = (mNat n : ℂ) := by
  simp [mSeq, mNat]

lemma norm_gSeq_le {u : ℂ} (hu : ‖u‖ ≤ 1) (n : ℕ) : ‖gSeq u n‖ ≤ (gNat n : ℝ) := by
  unfold gSeq gNat
  calc
    ‖∑ t ∈ fiber value n, u ^ leaves t‖ ≤ ∑ t ∈ fiber value n, ‖u ^ leaves t‖ := norm_sum_le _ _
    _ ≤ ∑ _t ∈ fiber value n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro t _
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg u) hu
    _ = ((fiber value n).card : ℝ) := by simp

lemma norm_mSeq_le {u : ℂ} (hu : ‖u‖ ≤ 1) (n : ℕ) : ‖mSeq u n‖ ≤ (mNat n : ℝ) := by
  unfold mSeq mNat
  calc
    ‖∑ p ∈ mulPairs n, u ^ (leaves p.1 + leaves p.2)‖
      ≤ ∑ p ∈ mulPairs n, ‖u ^ (leaves p.1 + leaves p.2)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ mulPairs n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg u) hu
    _ = ((mulPairs n).card : ℝ) := by simp

lemma mNat_eq_sum_divisors (n : ℕ) :
    mNat n = ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n), gNat d * gNat (n / d) := by
  unfold mNat gNat
  rw [mulPairs_def, Finset.card_biUnion (mulPairs_disj n)]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.card_product]

lemma gSeq_rec (u : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    gSeq u n = (∑ k ∈ Finset.range (n + 1), gSeq u k * gSeq u (n - k)) + mSeq u n := by
  unfold gSeq
  rw [fiber_value_decomp hn, Finset.sum_union (disjoint_add_mul_image n),
    Finset.sum_image (fun _ _ _ _ h => add_pair_inj h),
    Finset.sum_image (fun _ _ _ _ h => mul_pair_inj h)]
  congr 1
  · unfold addPairs
    rw [Finset.sum_biUnion (addPairs_disj n)]
    have hprod : ∀ k ∈ Finset.Ico 1 n,
        (∑ p ∈ fiber value k ×ˢ fiber value (n - k), u ^ leaves (Formula.add p.1 p.2)) =
        gSeq u k * gSeq u (n - k) := by
      intro k _
      simp only [leaves, pow_add, Finset.sum_product, gSeq, Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl hprod]
    apply Finset.sum_subset
    · intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
    · intro k hk hnot
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Ico] at hnot
      by_cases hk0 : k = 0
      · subst hk0; simp [gSeq_zero]
      · have hkn : k = n := by omega
        subst hkn; simp [gSeq_zero]

lemma gNat_rec {n : ℕ} (hn : 2 ≤ n) :
    gNat n = (∑ k ∈ Finset.range (n + 1), gNat k * gNat (n - k)) + mNat n := by
  have h := gSeq_rec 1 hn
  simp only [gSeq_one_arg, mSeq_one_arg] at h
  exact_mod_cast h

lemma lNat_rec {n : ℕ} (hn : 2 ≤ n) :
    lNat n = 2 * (∑ k ∈ Finset.range (n + 1), lNat k * gNat (n - k)) + mlNat n := by
  unfold lNat
  rw [fiber_value_decomp hn, Finset.sum_union (disjoint_add_mul_image n),
    Finset.sum_image (fun _ _ _ _ h => add_pair_inj h),
    Finset.sum_image (fun _ _ _ _ h => mul_pair_inj h)]
  congr 1
  · unfold addPairs
    rw [Finset.sum_biUnion (addPairs_disj n)]
    have hprod : ∀ k ∈ Finset.Ico 1 n,
        (∑ p ∈ fiber value k ×ˢ fiber value (n - k), leaves (Formula.add p.1 p.2)) =
        lNat k * gNat (n - k) + gNat k * lNat (n - k) := by
      intro k _
      simp only [leaves, Finset.sum_product, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        ← Finset.mul_sum, lNat, gNat]
      ring
    rw [Finset.sum_congr rfl hprod, Finset.sum_add_distrib]
    have hsub1 : (∑ k ∈ Finset.Ico 1 n, lNat k * gNat (n - k)) =
        ∑ k ∈ Finset.range (n + 1), lNat k * gNat (n - k) := by
      apply Finset.sum_subset
      · intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
      · intro k hk hnot
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Ico] at hnot
        by_cases hk0 : k = 0
        · subst hk0; simp [lNat_zero]
        · have hkn : k = n := by omega
          subst hkn; simp [gNat_zero]
    have hsub2 : (∑ k ∈ Finset.Ico 1 n, gNat k * lNat (n - k)) =
        ∑ k ∈ Finset.range (n + 1), gNat k * lNat (n - k) := by
      apply Finset.sum_subset
      · intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
      · intro k hk hnot
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Ico] at hnot
        by_cases hk0 : k = 0
        · subst hk0; simp [gNat_zero]
        · have hkn : k = n := by omega
          subst hkn; simp [lNat_zero]
    have hrev : (∑ k ∈ Finset.range (n + 1), gNat k * lNat (n - k)) =
        ∑ k ∈ Finset.range (n + 1), lNat k * gNat (n - k) := by
      rw [← Finset.sum_range_reflect (fun k => gNat k * lNat (n - k)) (n + 1)]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega, mul_comm]
    rw [hsub1, hsub2, hrev]
    unfold lNat
    ring

-- End of Section 1 combinatorics.

lemma sum_range_three (f : ℕ → ℕ) : ∑ k ∈ Finset.range (2 + 1), f k = f 0 + f 1 + f 2 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

lemma sum_range_four (f : ℕ → ℕ) : ∑ k ∈ Finset.range (3 + 1), f k = f 0 + f 1 + f 2 + f 3 := by
  rw [Finset.sum_range_succ, sum_range_three]

lemma sum_range_five (f : ℕ → ℕ) : ∑ k ∈ Finset.range (4 + 1), f k = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Finset.sum_range_succ, sum_range_four]

lemma rec_val_2 (f : ℕ → ℕ) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (h2 : f 2 = (∑ k ∈ Finset.range (2 + 1), f k * f (2 - k)) + 0) : f 2 = 1 := by
  rw [sum_range_three (fun k => f k * f (2 - k))] at h2
  simp only [h0, h1] at h2
  omega

lemma rec_val_3 (f : ℕ → ℕ) (h0 : f 0 = 0) (h1 : f 1 = 1) (h2 : f 2 = 1)
    (h3 : f 3 = (∑ k ∈ Finset.range (3 + 1), f k * f (3 - k)) + 0) : f 3 = 2 := by
  rw [sum_range_four (fun k => f k * f (3 - k))] at h3
  simp only [h0, h1, h2] at h3
  omega

lemma rec_val_4 (f : ℕ → ℕ) (h0 : f 0 = 0) (h1 : f 1 = 1) (h2 : f 2 = 1) (h3 : f 3 = 2)
    (h4 : f 4 = (∑ k ∈ Finset.range (4 + 1), f k * f (4 - k)) + 1) : f 4 = 6 := by
  rw [sum_range_five (fun k => f k * f (4 - k))] at h4
  simp only [h0, h1, h2, h3] at h4
  omega

lemma gNat_two : gNat 2 = 1 :=
  rec_val_2 gNat gNat_zero gNat_one (by
    rw [← mNat_eq_zero_of_lt_four (by omega : 2 < 4)]
    exact gNat_rec (n := 2) le_rfl)

lemma gNat_three : gNat 3 = 2 :=
  rec_val_3 gNat gNat_zero gNat_one gNat_two (by
    rw [← mNat_eq_zero_of_lt_four (by omega : 3 < 4)]
    exact gNat_rec (n := 3) (by omega))

lemma mNat_four : mNat 4 = 1 := by
  rw [mNat_eq_sum_divisors]
  have hdiv : (Nat.divisors 4).filter (fun d => 1 < d ∧ d < 4) = {2} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, h1, h4⟩
      interval_cases d
      · rfl
      · exfalso; exact absurd hd (by omega)
    · rintro rfl; exact ⟨⟨by norm_num, by norm_num⟩, by omega, by omega⟩
  rw [hdiv, Finset.sum_singleton, gNat_two]

lemma gNat_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ gNat n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst h1; simp [gNat_one]
    · have h2 : 2 ≤ n := by omega
      have hrec := gNat_rec h2
      have hterm : gNat 1 * gNat (n - 1) ≤ ∑ k ∈ Finset.range (n + 1), gNat k * gNat (n - k) :=
        Finset.single_le_sum (f := fun k => gNat k * gNat (n - k)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      have hprev := ih (n - 1) (by omega) (by omega)
      rw [gNat_one, one_mul] at hterm
      omega

lemma gNat_supermul (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : gNat a * gNat b ≤ gNat (a + b) := by
  have hrec := gNat_rec (n := a + b) (by omega)
  have hterm : gNat a * gNat (a + b - a) ≤
      ∑ k ∈ Finset.range (a + b + 1), gNat k * gNat (a + b - k) :=
    Finset.single_le_sum (f := fun k => gNat k * gNat (a + b - k)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  rw [Nat.add_sub_cancel_left] at hterm
  omega

lemma gNat_lower_exp : ∀ n : ℕ, 1 ≤ n → ((5 / 2 : ℝ) ^ n) / 25 ≤ (gNat n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 1 => rw [gNat_one]; norm_num
    | 2 => rw [gNat_two]; norm_num
    | 3 => rw [gNat_three]; norm_num
    | 4 =>
      have h4 : gNat 4 = 6 :=
        rec_val_4 gNat gNat_zero gNat_one gNat_two gNat_three (by
          have h := gNat_rec (n := 4) (by omega)
          rw [mNat_four] at h
          exact h)
      rw [h4]; norm_num
    | k + 5 =>
      have hrec := gNat_rec (n := k + 5) (by omega)
      have hsum_ge : gNat 1 * gNat (k + 4) + gNat 2 * gNat (k + 3) +
          gNat (k + 3) * gNat 2 + gNat (k + 4) * gNat 1 ≤
          ∑ j ∈ Finset.range (k + 5 + 1), gNat j * gNat (k + 5 - j) := by
        have hsub : ({1, 2, k + 3, k + 4} : Finset ℕ) ⊆ Finset.range (k + 5 + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]; omega
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => gNat j * gNat (k + 5 - j))
          hsub (fun _ _ _ => Nat.zero_le _)
        have hne1 : (1 : ℕ) ∉ ({2, k + 3, k + 4} : Finset ℕ) := by simp
        have hne2 : (2 : ℕ) ∉ ({k + 3, k + 4} : Finset ℕ) := by simp
        have hne3 : k + 3 ∉ ({k + 4} : Finset ℕ) := by simp
        rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
          Finset.sum_singleton] at hle
        have hsub1 : k + 5 - 1 = k + 4 := by omega
        have hsub2 : k + 5 - 2 = k + 3 := by omega
        have hsub3 : k + 5 - (k + 3) = 2 := by omega
        have hsub4 : k + 5 - (k + 4) = 1 := by omega
        rw [hsub1, hsub2, hsub3, hsub4] at hle
        omega
      have hgt : 2 * gNat (k + 4) + 2 * gNat (k + 3) ≤ gNat (k + 5) := by
        rw [gNat_one, gNat_two] at hsum_ge
        omega
      have h3 := ih (k + 4) (by omega) (by omega)
      have h2 := ih (k + 3) (by omega) (by omega)
      have hcast : (2 : ℝ) * (gNat (k + 4) : ℝ) + 2 * (gNat (k + 3) : ℝ) ≤ (gNat (k + 5) : ℝ) := by
        exact_mod_cast hgt
      have hpow3 : (5 / 2 : ℝ) ^ (k + 4) = (5 / 2 : ℝ) * (5 / 2 : ℝ) ^ (k + 3) := by
        rw [pow_succ']
      have hpow4 : (5 / 2 : ℝ) ^ (k + 5) = (25 / 4 : ℝ) * (5 / 2 : ℝ) ^ (k + 3) := by
        rw [pow_succ', pow_succ']; ring
      rw [hpow3] at h3
      rw [hpow4]
      have hp : (0 : ℝ) ≤ (5 / 2 : ℝ) ^ (k + 3) := by positivity
      linarith

lemma mulPairs_leaves_le {n : ℕ} {p : Formula × Formula} (hp : p ∈ mulPairs n) :
    leaves p.1 + leaves p.2 ≤ n := by
  rw [mem_mulPairs_iff] at hp
  have h1 := leaves_le_value_of_legal hp.1
  have h2 := leaves_le_value_of_legal hp.2.1
  have hv1 : 2 ≤ value p.1 := hp.2.2.1
  have hv2 : 2 ≤ value p.2 := hp.2.2.2.1
  have hprod : value p.1 * value p.2 = n := hp.2.2.2.2
  nlinarith

lemma mlNat_le (n : ℕ) : mlNat n ≤ n * mNat n := by
  unfold mlNat mNat
  calc
    ∑ p ∈ mulPairs n, (leaves p.1 + leaves p.2) ≤ ∑ _p ∈ mulPairs n, n :=
      Finset.sum_le_sum fun p hp => mulPairs_leaves_le hp
    _ = (mulPairs n).card * n := by simp
    _ = n * (mulPairs n).card := mul_comm _ _

lemma exists_mem_mulPairs_six :
    ∃ p ∈ mulPairs 6, leaves p.1 + leaves p.2 = 5 := by
  let t2 : Formula := Formula.add Formula.one Formula.one
  let t3 : Formula := Formula.add t2 Formula.one
  refine ⟨(t2, t3), ?_, by simp [t2, t3, leaves]⟩
  rw [mem_mulPairs_iff]
  simp [t2, t3, legal, value]

/- ### Section 2: Elementary radius `ρ₀`, bounds `23/100 ≤ ρ₀ < 1/4`, and `4(ρ₀ + M(ρ₀)) = 1` -/

lemma sum_gNat_at_23_100 :
    ∀ N : ℕ, (∑ n ∈ Finset.range N, (gNat n : ℝ) * (23 / 100 : ℝ) ^ n) ≤ 1 / 2 := by
  set r : ℝ := 23 / 100
  have hr_pos : 0 < r := by dsimp [r]; norm_num
  have hr_le : r ≤ 1 / 4 := by dsimp [r]; norm_num
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hN : N = 0
    · subst hN; simp [gNat_zero]
    by_cases hN1 : N = 1
    · subst hN1; rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [gNat_zero, gNat_one]; dsimp [r]; norm_num
    -- Split `∑_{n=0}^N g_n r^n` into `n = 1`, `add` convolution, and `mul` convolution.
    have hsplit :
        (∑ n ∈ Finset.range (N + 1), (gNat n : ℝ) * r ^ n) =
        r +
        (∑ n ∈ Finset.Icc 2 N, (∑ k ∈ Finset.Ico 1 n, ((gNat k : ℝ) * r ^ k) *
          ((gNat (n - k) : ℝ) * r ^ (n - k)))) +
        (∑ n ∈ Finset.Icc 2 N, (mNat n : ℝ) * r ^ n) := by
      have hrange : Finset.range (N + 1) = {0, 1} ∪ Finset.Icc 2 N := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Icc]; omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 N) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rw [Finset.mem_Icc] at hx2; omega
      rw [hrange, Finset.sum_union hdisj, Finset.sum_insert (by simp), Finset.sum_singleton]
      simp only [gNat_zero, Nat.cast_zero, zero_mul, gNat_one, Nat.cast_one, pow_one, one_mul,
        zero_add]
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_Icc.mp hn
      have hrec := gNat_rec hn'.1
      have hcast : (gNat n : ℝ) =
          (∑ k ∈ Finset.range (n + 1), (gNat k : ℝ) * (gNat (n - k) : ℝ)) + (mNat n : ℝ) := by
        exact_mod_cast hrec
      rw [hcast, add_mul]
      congr 1
      rw [Finset.sum_mul]
      have hsub : (∑ k ∈ Finset.range (n + 1), (gNat k : ℝ) * (gNat (n - k) : ℝ) * r ^ n) =
          ∑ k ∈ Finset.Ico 1 n, (gNat k : ℝ) * (gNat (n - k) : ℝ) * r ^ n := by
        symm
        apply Finset.sum_subset
        · intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
        · intro k hk hnot
          rw [Finset.mem_range] at hk; rw [Finset.mem_Ico] at hnot
          by_cases hk0 : k = 0
          · subst hk0; simp [gNat_zero]
          · have hkn : k = n := by omega
            subst hkn; simp [gNat_zero]
      rw [hsub]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_Ico.mp hk
      rw [show r ^ n = r ^ k * r ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
      ring
    -- Bound the additive double sum by `S_N^2 ≤ 1/4`.
    have hadd_le :
        (∑ n ∈ Finset.Icc 2 N, (∑ k ∈ Finset.Ico 1 n,
          ((gNat k : ℝ) * r ^ k) * ((gNat (n - k) : ℝ) * r ^ (n - k)))) ≤
        (∑ a ∈ Finset.range N, (gNat a : ℝ) * r ^ a) ^ 2 := by
      let f : ℕ × ℕ → ℝ := fun p => ((gNat p.1 : ℝ) * r ^ p.1) * ((gNat p.2 : ℝ) * r ^ p.2)
      have hlhs :
          (∑ n ∈ Finset.Icc 2 N, (∑ k ∈ Finset.Ico 1 n,
            ((gNat k : ℝ) * r ^ k) * ((gNat (n - k) : ℝ) * r ^ (n - k)))) =
          ∑ p ∈ (Finset.Icc 2 N).biUnion (fun n => (Finset.Ico 1 n).image fun k => (k, n - k)),
            f p := by
        rw [Finset.sum_biUnion]
        · apply Finset.sum_congr rfl
          intro n _
          rw [Finset.sum_image]
          intro a ha b hb hab
          exact congrArg Prod.fst hab
        · intro n₁ _ n₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.mp hp2
          rw [Finset.mem_Ico] at hk₁ hk₂
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          dsimp at h1 h2
          omega
      rw [hlhs, sq, Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨n, hn, hp'⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp'
        rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ico] at hk
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      · intro _ _ _; dsimp [f]; positivity
    -- Bound the multiplicative double sum by `r^4 + r * (1/2 - r)^2`.
    have hmul_le :
        (∑ n ∈ Finset.Icc 2 N, (mNat n : ℝ) * r ^ n) ≤ r ^ 4 + r * (1 / 2 - r) ^ 2 := by
      let S2 := (Finset.Ico 2 N) ×ˢ (Finset.Ico 2 N)
      have hS2_sum : (∑ a ∈ Finset.Ico 2 N, (gNat a : ℝ) * r ^ a) ≤ 1 / 2 - r := by
        have hrange : Finset.range N = {0, 1} ∪ Finset.Ico 2 N := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_Ico]; omega
        have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 N) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
          rw [Finset.mem_Ico] at hx2; omega
        have h1 := ih
        rw [hrange, Finset.sum_union hdisj, Finset.sum_insert (by simp), Finset.sum_singleton] at h1
        simp only [gNat_zero, Nat.cast_zero, zero_mul, gNat_one, Nat.cast_one, pow_one, one_mul,
          zero_add] at h1
        linarith
      let g : ℕ × ℕ → ℝ := fun p => (gNat p.1 : ℝ) * (gNat p.2 : ℝ) * r ^ (p.1 * p.2)
      have hlhs :
          (∑ n ∈ Finset.Icc 2 N, (mNat n : ℝ) * r ^ n) =
          ∑ p ∈ (Finset.Icc 2 N).biUnion (fun n =>
            (n.divisors.filter fun d => 1 < d ∧ d < n).image fun d => (d, n / d)), g p := by
        rw [Finset.sum_biUnion]
        · apply Finset.sum_congr rfl
          intro n _
          rw [mNat_eq_sum_divisors, Nat.cast_sum, Finset.sum_mul, Finset.sum_image]
          · apply Finset.sum_congr rfl
            intro d hd
            have hd' := (Finset.mem_filter.mp hd).1
            have hdiv := (Nat.mem_divisors.mp hd').1
            dsimp [g]
            rw [Nat.cast_mul, Nat.mul_div_cancel' hdiv]
          · intro d₁ _ d₂ _ h; exact congrArg Prod.fst h
        · intro n₁ _ n₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨d₂, hd₂, heq⟩ := Finset.mem_image.mp hp2
          have hdiv1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1
          have hdiv2 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂).1).1
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          dsimp at h1 h2
          have hn1 : d₁ * (n₁ / d₁) = n₁ := Nat.mul_div_cancel' hdiv1
          have hn2 : d₂ * (n₂ / d₂) = n₂ := Nat.mul_div_cancel' hdiv2
          rw [h1] at hn2 h2
          rw [h2] at hn2
          exact hne (hn1.symm.trans hn2)
      have hsub : (Finset.Icc 2 N).biUnion (fun n =>
          (n.divisors.filter fun d => 1 < d ∧ d < n).image fun d => (d, n / d)) ⊆ S2 := by
        intro p hp
        obtain ⟨n, hn, hp'⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp'
        have hn' := Finset.mem_Icc.mp hn
        obtain ⟨hddiv, h1d, hdn⟩ := Finset.mem_filter.mp hd
        have hdvd := (Nat.mem_divisors.mp hddiv).1
        have hprod : d * (n / d) = n := Nat.mul_div_cancel' hdvd
        have h2q : 2 ≤ n / d := by nlinarith
        have hqn : n / d < n := by nlinarith
        exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨h1d, by omega⟩,
          Finset.mem_Ico.mpr ⟨h2q, by omega⟩⟩
      calc
        (∑ n ∈ Finset.Icc 2 N, (mNat n : ℝ) * r ^ n) ≤ ∑ p ∈ S2, g p := by
          rw [hlhs]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [g]; positivity)
        _ ≤ r ^ 4 + r * (∑ a ∈ Finset.Ico 2 N, (gNat a : ℝ) * r ^ a) ^ 2 := by
          have hpoint : ∀ p ∈ S2,
              g p ≤ (if p = (2, 2) then r ^ 4 else 0) +
                r * (((gNat p.1 : ℝ) * r ^ p.1) * ((gNat p.2 : ℝ) * r ^ p.2)) := by
            intro p hp
            have hp' := Finset.mem_product.mp hp
            have ha := Finset.mem_Ico.mp hp'.1
            have hb := Finset.mem_Ico.mp hp'.2
            dsimp [g]
            by_cases h22 : p = (2, 2)
            · rw [if_pos h22, h22]
              simp only [gNat_two, Nat.cast_one, one_mul]
              have hnn : 0 ≤ r * (r ^ 2 * r ^ 2) := by positivity
              have h22' : (2 : ℕ) * 2 = 4 := rfl
              rw [h22']; linarith
            · rw [if_neg h22, zero_add]
              have hexp : p.1 + p.2 + 1 ≤ p.1 * p.2 := by
                rcases p with ⟨a, b⟩
                dsimp at ha hb h22 ⊢
                have hne : a ≠ 2 ∨ b ≠ 2 := by
                  by_contra h; push Not at h; exact h22 (Prod.ext h.1 h.2)
                rcases hne with hne | hne
                · have ha3 : 3 ≤ a := by omega
                  nlinarith
                · have hb3 : 3 ≤ b := by omega
                  nlinarith
              have hpow : r ^ (p.1 * p.2) ≤ r ^ (p.1 + p.2 + 1) :=
                pow_le_pow_of_le_one hr_pos.le (by dsimp [r]; norm_num) hexp
              have hrw : r ^ (p.1 + p.2 + 1) = r * (r ^ p.1 * r ^ p.2) := by
                rw [pow_succ, pow_add]; ring
              rw [hrw] at hpow
              calc
                (gNat p.1 : ℝ) * (gNat p.2 : ℝ) * r ^ (p.1 * p.2)
                  ≤ (gNat p.1 : ℝ) * (gNat p.2 : ℝ) * (r * (r ^ p.1 * r ^ p.2)) :=
                    mul_le_mul_of_nonneg_left hpow (by positivity)
                _ = r * ((gNat p.1 : ℝ) * r ^ p.1 * ((gNat p.2 : ℝ) * r ^ p.2)) := by ring
          calc
            ∑ p ∈ S2, g p ≤ ∑ p ∈ S2, ((if p = (2, 2) then r ^ 4 else 0) +
                r * (((gNat p.1 : ℝ) * r ^ p.1) * ((gNat p.2 : ℝ) * r ^ p.2))) :=
              Finset.sum_le_sum hpoint
            _ = (∑ p ∈ S2, if p = (2, 2) then r ^ 4 else 0) +
                r * (∑ a ∈ Finset.Ico 2 N, (gNat a : ℝ) * r ^ a) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, sq, Finset.sum_mul_sum,
                ← Finset.sum_product']
            _ ≤ r ^ 4 + r * (∑ a ∈ Finset.Ico 2 N, (gNat a : ℝ) * r ^ a) ^ 2 := by
              have hite : (∑ p ∈ S2, if p = (2, 2) then r ^ 4 else 0) ≤ r ^ 4 := by
                rw [Finset.sum_ite_eq']
                split_ifs
                · exact le_rfl
                · positivity
              linarith
        _ ≤ r ^ 4 + r * (1 / 2 - r) ^ 2 := by
          have hnn : 0 ≤ ∑ a ∈ Finset.Ico 2 N, (gNat a : ℝ) * r ^ a :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hsq := pow_le_pow_left₀ hnn hS2_sum 2
          nlinarith
    have hS_nn : 0 ≤ ∑ a ∈ Finset.range N, (gNat a : ℝ) * r ^ a :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hS_sq : (∑ a ∈ Finset.range N, (gNat a : ℝ) * r ^ a) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hS_nn ih 2
    rw [hsplit]
    have hnum : r + (1 / 2 : ℝ) ^ 2 + (r ^ 4 + r * (1 / 2 - r) ^ 2) ≤ 1 / 2 := by
      dsimp [r]; norm_num
    linarith

lemma gNat_upper_exp (n : ℕ) : (gNat n : ℝ) ≤ (100 / 23 : ℝ) ^ n := by
  have h := sum_gNat_at_23_100 (n + 1)
  have hsingle : (gNat n : ℝ) * (23 / 100 : ℝ) ^ n ≤
      ∑ k ∈ Finset.range (n + 1), (gNat k : ℝ) * (23 / 100 : ℝ) ^ k :=
    Finset.single_le_sum (f := fun k => (gNat k : ℝ) * (23 / 100 : ℝ) ^ k)
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have h1 : (gNat n : ℝ) * (23 / 100 : ℝ) ^ n ≤ 1 := by linarith
  have hpos : (0 : ℝ) < (23 / 100 : ℝ) ^ n := by positivity
  have hinv : (100 / 23 : ℝ) ^ n = 1 / ((23 / 100 : ℝ) ^ n) := by
    rw [one_div, ← inv_pow]; norm_num
  rw [hinv, le_div_iff₀ hpos]
  exact h1

/-- Exponential growth rate `L = sup_{n ≥ 1} gNat(n)^{1/n}` and convergence radius `ρ₀ = L⁻¹`. -/
def growthSet : Set ℝ := {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (gNat n : ℝ) ^ (1 / (n : ℝ))}
def growthRate : ℝ := sSup growthSet
def ρ₀ : ℝ := growthRate⁻¹

lemma growthSet_nonempty : growthSet.Nonempty := ⟨1, 1, le_rfl, by simp [gNat_one]⟩

lemma growthSet_bddAbove : BddAbove growthSet := by
  refine ⟨100 / 23, ?_⟩
  rintro x ⟨n, hn, rfl⟩
  have h1 := gNat_upper_exp n
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc
    (gNat n : ℝ) ^ (1 / (n : ℝ)) ≤ ((100 / 23 : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = ((100 / 23 : ℝ) ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by rw [Real.rpow_natCast]
    _ = 100 / 23 := by
      rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hn'.ne', Real.rpow_one]

lemma growthRate_le : growthRate ≤ 100 / 23 :=
  csSup_le growthSet_nonempty (by
    rintro x ⟨n, hn, rfl⟩
    exact growthSet_bddAbove.choose_spec |> fun _ => by
      have h1 := gNat_upper_exp n
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      calc
        (gNat n : ℝ) ^ (1 / (n : ℝ)) ≤ ((100 / 23 : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
        _ = ((100 / 23 : ℝ) ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by rw [Real.rpow_natCast]
        _ = 100 / 23 := by
          rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hn'.ne', Real.rpow_one])

lemma growthRate_ge_five_halves : (5 / 2 : ℝ) ≤ growthRate := by
  by_contra hlt
  push Not at hlt
  have hgt : 0 < (5 / 2 : ℝ) - growthRate := by linarith
  -- Since `(1 / 25)^(1/n) → 1`, pick `n` with `(5 / 2) * (1 / 25)^(1/n) > growthRate`.
  have htend : Tendsto (fun n : ℕ => (5 / 2 : ℝ) * ((1 / 25 : ℝ) ^ (1 / (n : ℝ)))) atTop (𝓝 (5 / 2)) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n : ℕ => (1 / 25 : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 ((1 / 25 : ℝ) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow (by norm_num)).tendsto.comp h0
    rw [Real.rpow_zero] at h1
    simpa using tendsto_const_nhds.mul h1
  have hev := (tendsto_order.mp htend).1 growthRate hlt
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  have hn1 := hN N le_rfl
  set n := N
  have hmem : (gNat n : ℝ) ^ (1 / (n : ℝ)) ∈ growthSet := ⟨n, hn1.2, rfl⟩
  have hle_sup : (gNat n : ℝ) ^ (1 / (n : ℝ)) ≤ growthRate := le_csSup growthSet_bddAbove hmem
  have hlow := gNat_lower_exp n hn1.2
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1.2
  have hpow_low : (5 / 2 : ℝ) * ((1 / 25 : ℝ) ^ (1 / (n : ℝ))) ≤ (gNat n : ℝ) ^ (1 / (n : ℝ)) := by
    have hrew : ((5 / 2 : ℝ) ^ n) / 25 = (5 / 2 : ℝ) ^ (n : ℝ) * (1 / 25 : ℝ) := by
      rw [Real.rpow_natCast]; ring
    rw [hrew] at hlow
    calc
      (5 / 2 : ℝ) * ((1 / 25 : ℝ) ^ (1 / (n : ℝ)))
        = ((5 / 2 : ℝ) ^ (n : ℝ)) ^ (1 / (n : ℝ)) * ((1 / 25 : ℝ) ^ (1 / (n : ℝ))) := by
          rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hn'.ne', Real.rpow_one]
      _ = ((5 / 2 : ℝ) ^ (n : ℝ) * (1 / 25 : ℝ)) ^ (1 / (n : ℝ)) :=
          (Real.mul_rpow (by positivity) (by norm_num)).symm
      _ ≤ (gNat n : ℝ) ^ (1 / (n : ℝ)) := Real.rpow_le_rpow (by positivity) hlow (by positivity)
  linarith [hn1.1]

lemma growthRate_pos : 0 < growthRate := by linarith [growthRate_ge_five_halves]

lemma ρ₀_pos : 0 < ρ₀ := inv_pos.mpr growthRate_pos

lemma ρ₀_ge : (23 / 100 : ℝ) ≤ ρ₀ := by
  unfold ρ₀
  rw [show (23 / 100 : ℝ) = (100 / 23 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ growthRate_pos growthRate_le

lemma ρ₀_le_two_fifths : ρ₀ ≤ 2 / 5 := by
  unfold ρ₀
  rw [show (2 / 5 : ℝ) = (5 / 2 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) growthRate_ge_five_halves

lemma gNat_le_ρ₀_inv_pow (n : ℕ) : (gNat n : ℝ) ≤ ρ₀⁻¹ ^ n := by
  cases n with
  | zero => simp [gNat_zero]
  | succ k =>
    have hmem : (gNat (k + 1) : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) ∈ growthSet :=
      ⟨k + 1, Nat.succ_pos k, rfl⟩
    have hle : (gNat (k + 1) : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤ growthRate :=
      le_csSup growthSet_bddAbove hmem
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hpow := Real.rpow_le_rpow (by positivity) hle hpos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hpos.ne', Real.rpow_one,
      Real.rpow_natCast] at hpow
    simpa [ρ₀] using hpow

lemma not_summable_gNat_of_gt {r : ℝ} (hr : ρ₀ < r) :
    ¬ Summable fun n : ℕ => (gNat n : ℝ) * r ^ n := by
  intro hsum
  have hr_pos : 0 < r := lt_trans ρ₀_pos hr
  have hinv_lt : r⁻¹ < growthRate := by
    have := inv_strictAnti₀ ρ₀_pos hr
    simpa [ρ₀] using this
  obtain ⟨x, ⟨m, hm, rfl⟩, hx⟩ := exists_lt_of_lt_csSup growthSet_nonempty hinv_lt
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpow : (r⁻¹) ^ m < (gNat m : ℝ) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hx hm'
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hm'.ne', Real.rpow_one,
      Real.rpow_natCast] at h1
    exact h1
  have hgt1 : 1 < (gNat m : ℝ) * r ^ m := by
    rw [inv_pow] at hpow
    have h1 := mul_lt_mul_of_pos_right hpow (pow_pos hr_pos m)
    rwa [inv_mul_cancel₀ (pow_ne_zero m hr_pos.ne')] at h1
  have hge1 : ∀ k : ℕ, 1 ≤ k → 1 ≤ (gNat (k * m) : ℝ) * r ^ (k * m) := by
    intro k hk
    induction k with
    | zero => omega
    | succ j ih =>
      by_cases hj : j = 0
      · subst hj; simpa using hgt1.le
      · have hj1 : 1 ≤ j := by omega
        have hsup := gNat_supermul (j * m) m (by nlinarith) hm
        have hcast : (gNat (j * m) : ℝ) * (gNat m : ℝ) ≤ (gNat (j * m + m) : ℝ) := by
          exact_mod_cast hsup
        rw [Nat.succ_mul, pow_add]
        calc
          (1 : ℝ) = 1 * 1 := by ring
          _ ≤ ((gNat (j * m) : ℝ) * r ^ (j * m)) * ((gNat m : ℝ) * r ^ m) :=
            mul_le_mul (ih hj1) hgt1.le (by positivity) (by positivity)
          _ = ((gNat (j * m) : ℝ) * (gNat m : ℝ)) * (r ^ (j * m) * r ^ m) := by ring
          _ ≤ (gNat (j * m + m) : ℝ) * (r ^ (j * m) * r ^ m) :=
            mul_le_mul_of_nonneg_right hcast (by positivity)
  have htend := hsum.tendsto_atTop_zero
  have hlt_half := (tendsto_order.mp htend).2 (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlt_half
  have hkm : N ≤ (N + 1) * m := by nlinarith
  have h1 := hge1 (N + 1) (by omega)
  have h2 := hN ((N + 1) * m) hkm
  linarith

lemma summable_gNat_of_lt {r : ℝ} (hr0 : 0 ≤ r) (hr : r < ρ₀) :
    Summable fun n : ℕ => (gNat n : ℝ) * r ^ n := by
  have hρ := ρ₀_pos
  have hratio_lt : r / ρ₀ < 1 := (div_lt_one ρ₀_pos).mpr hr
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (summable_geometric_of_lt_one (by positivity) hratio_lt)
  have hle := gNat_le_ρ₀_inv_pow n
  calc
    (gNat n : ℝ) * r ^ n ≤ ρ₀⁻¹ ^ n * r ^ n := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = (r / ρ₀) ^ n := by rw [← mul_pow, inv_mul_eq_div]

lemma mNat_le_bound (n : ℕ) :
    (mNat n : ℝ) ≤ (n : ℝ) * ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ n := by
  have hρ := ρ₀_pos
  by_cases hn : n < 4
  · rw [mNat_eq_zero_of_lt_four hn]; simp; positivity
  rw [mNat_eq_sum_divisors, Nat.cast_sum]
  have hterm : ∀ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n),
      ((gNat d * gNat (n / d) : ℕ) : ℝ) ≤ ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ n := by
    intro d hd
    obtain ⟨hddiv, h1d, hdn⟩ := Finset.mem_filter.mp hd
    have hdvd := (Nat.mem_divisors.mp hddiv).1
    have hprod : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have h2q : 2 ≤ n / d := by nlinarith
    have hsum_le : 2 * (d + n / d) ≤ n + 4 := by
      have h2 : ((d : ℤ) - 2) * ((n / d : ℤ) - 2) ≥ 0 := by
        have hd2 : (2 : ℤ) ≤ d := by exact_mod_cast h1d
        have hq2 : (2 : ℤ) ≤ n / d := by exact_mod_cast h2q
        nlinarith
      have hpz : (d : ℤ) * (n / d : ℤ) = (n : ℤ) := by exact_mod_cast hprod
      have hz : (2 : ℤ) * ((d : ℤ) + (n / d : ℤ)) ≤ (n : ℤ) + 4 := by nlinarith
      exact_mod_cast hz
    rw [Nat.cast_mul]
    have h1 := gNat_le_ρ₀_inv_pow d
    have h2 := gNat_le_ρ₀_inv_pow (n / d)
    have hρ1 : 1 ≤ ρ₀⁻¹ := by
      rw [one_le_inv₀ ρ₀_pos]
      linarith [ρ₀_le_two_fifths]
    have hsq1 : (ρ₀⁻¹ ^ (d + n / d)) ^ 2 ≤ (ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ n) ^ 2 := by
      have hsqrt_sq : ((Real.sqrt ρ₀)⁻¹) ^ 2 = ρ₀⁻¹ := by
        rw [inv_pow, Real.sq_sqrt ρ₀_pos.le]
      calc
        (ρ₀⁻¹ ^ (d + n / d)) ^ 2 = ρ₀⁻¹ ^ (2 * (d + n / d)) := by rw [← pow_mul, mul_comm]
        _ ≤ ρ₀⁻¹ ^ (n + 4) := pow_le_pow_right₀ hρ1 hsum_le
        _ = (ρ₀⁻¹ ^ 2) ^ 2 * ρ₀⁻¹ ^ n := by rw [pow_add, ← pow_mul]; ring
        _ = (ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ n) ^ 2 := by
          rw [mul_pow, ← pow_mul ((Real.sqrt ρ₀)⁻¹), mul_comm n 2, pow_mul, hsqrt_sq]
    have hle_exp : ρ₀⁻¹ ^ (d + n / d) ≤ ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ n :=
      (sq_le_sq₀ (by positivity) (by positivity)).mp hsq1
    calc
      (gNat d : ℝ) * (gNat (n / d) : ℝ) ≤ ρ₀⁻¹ ^ d * ρ₀⁻¹ ^ (n / d) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ρ₀⁻¹ ^ (d + n / d) := (pow_add _ _ _).symm
      _ ≤ ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ n := hle_exp
  calc
    ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n), ((gNat d * gNat (n / d) : ℕ) : ℝ)
      ≤ ∑ _d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n),
          (ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ n) := Finset.sum_le_sum hterm
    _ = ((n.divisors.filter (fun d => 1 < d ∧ d < n)).card : ℝ) *
          (ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ n) := by simp
    _ ≤ (n : ℝ) * (ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ n) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hsub : n.divisors.filter (fun d => 1 < d ∧ d < n) ⊆ Finset.range n := by
        intro d hd; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hd).2.2
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range n)
    _ = (n : ℝ) * ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ n := by ring

lemma summable_poly_mNat {r : ℝ} (k : ℕ) (hr0 : 0 ≤ r) (hr : r < Real.sqrt ρ₀) :
    Summable fun n : ℕ => (n : ℝ) ^ k * (mNat n : ℝ) * r ^ n := by
  have hq_pos : 0 ≤ r / Real.sqrt ρ₀ := by positivity
  have hq_lt : r / Real.sqrt ρ₀ < 1 := (div_lt_one (Real.sqrt_pos.mpr ρ₀_pos)).mpr hr
  -- Bound `n^(k+1) * q^n` by a geometric series with ratio `(1 + q)/2 < 1`.
  set q : ℝ := r / Real.sqrt ρ₀
  have hq2_lt : (q + 1) / 2 < 1 := by linarith
  have hq2_pos : 0 < (q + 1) / 2 := by linarith
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (k + 1) * (q / ((q + 1) / 2)) ^ n) atTop (𝓝 0) := by
    apply tendsto_pow_const_mul_const_pow_of_lt_one (k + 1) (by positivity)
    exact (div_lt_one hq2_pos).mpr (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 1 zero_lt_one)
  rw [← summable_nat_add_iff N]
  have hdom : Summable fun j : ℕ => ρ₀⁻¹ ^ 2 * ((q + 1) / 2) ^ (j + N) :=
    ((summable_geometric_of_lt_one hq2_pos.le hq2_lt).comp_injective
      (fun a b h => by omega)).mul_left (ρ₀⁻¹ ^ 2)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) hdom
  have hm := mNat_le_bound (j + N)
  have h1 : ((j + N : ℕ) : ℝ) ^ (k + 1) * q ^ (j + N) ≤ ((q + 1) / 2) ^ (j + N) := by
    have hj := hN (j + N) (by omega)
    rw [div_pow] at hj
    have hpos : (0 : ℝ) < ((q + 1) / 2) ^ (j + N) := pow_pos hq2_pos _
    have := mul_le_mul_of_nonneg_right hj.le hpos.le
    rw [mul_assoc, div_mul_cancel₀ _ hpos.ne', one_mul] at this
    exact this
  calc
    ((j + N : ℕ) : ℝ) ^ k * (mNat (j + N) : ℝ) * r ^ (j + N)
      ≤ ((j + N : ℕ) : ℝ) ^ k * (((j + N : ℕ) : ℝ) * ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ (j + N)) *
          r ^ (j + N) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hm (by positivity)
    _ = ρ₀⁻¹ ^ 2 * (((j + N : ℕ) : ℝ) ^ (k + 1) * q ^ (j + N)) := by
        dsimp [q]; rw [pow_succ, div_pow, inv_pow]; ring
    _ ≤ ρ₀⁻¹ ^ 2 * ((q + 1) / 2) ^ (j + N) := mul_le_mul_of_nonneg_left h1 (by positivity)

lemma ρ₀_lt_sqrt_ρ₀ : ρ₀ < Real.sqrt ρ₀ := by
  have h1 : ρ₀ ^ 2 < ρ₀ := by nlinarith [ρ₀_pos, ρ₀_le_two_fifths]
  rw [Real.lt_sqrt ρ₀_pos.le]
  exact h1

lemma eq_four_mul_ρ₀_add_M :
    4 * (ρ₀ + ∑' n : ℕ, (mNat n : ℝ) * ρ₀ ^ n) = 1 := by
  have hM_sum (r : ℝ) (hr0 : 0 ≤ r) (hr : r < Real.sqrt ρ₀) :
      Summable fun n : ℕ => (mNat n : ℝ) * r ^ n := by
    simpa using summable_poly_mNat 0 hr0 hr
  -- First show `4 * (r + M(r)) ≤ 1` for every `r ∈ (0, ρ₀)`.
  have hle_below : ∀ r : ℝ, 0 ≤ r → r < ρ₀ →
      4 * (r + ∑' n : ℕ, (mNat n : ℝ) * r ^ n) ≤ 1 := by
    intro r hr0 hr
    have hG_sum := summable_gNat_of_lt hr0 hr
    have hM_s := hM_sum r hr0 (lt_trans hr ρ₀_lt_sqrt_ρ₀)
    have hG_eq : (∑' n : ℕ, (gNat n : ℝ) * r ^ n) =
        r + (∑' n : ℕ, (gNat n : ℝ) * r ^ n) ^ 2 + ∑' n : ℕ, (mNat n : ℝ) * r ^ n := by
      have hsq : (∑' n : ℕ, (gNat n : ℝ) * r ^ n) ^ 2 =
          ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
            ((gNat k : ℝ) * r ^ k) * ((gNat (n - k) : ℝ) * r ^ (n - k)) := by
        rw [sq]
        apply tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
        · simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr0] using hG_sum
        · simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr0] using hG_sum
      have hconv_sum : Summable fun n : ℕ => ∑ k ∈ Finset.range (n + 1),
          ((gNat k : ℝ) * r ^ k) * ((gNat (n - k) : ℝ) * r ^ (n - k)) := by
        refine Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => by positivity)
          (fun n => ?_) hG_sum
        by_cases hn : n < 2
        · interval_cases n
          · simp [gNat_zero]
          · rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [gNat_zero, gNat_one]
            positivity
        · have hrec : (∑ k ∈ Finset.range (n + 1), (gNat k : ℝ) * (gNat (n - k) : ℝ)) ≤ (gNat n : ℝ) := by
            have := gNat_rec (n := n) (by omega)
            have hcast : (gNat n : ℝ) =
                (∑ k ∈ Finset.range (n + 1), (gNat k : ℝ) * (gNat (n - k) : ℝ)) + (mNat n : ℝ) := by
              exact_mod_cast this
            linarith [show (0 : ℝ) ≤ (mNat n : ℝ) by positivity]
          have hrew : (∑ k ∈ Finset.range (n + 1),
              ((gNat k : ℝ) * r ^ k) * ((gNat (n - k) : ℝ) * r ^ (n - k))) =
              (∑ k ∈ Finset.range (n + 1), (gNat k : ℝ) * (gNat (n - k) : ℝ)) * r ^ n := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k hk
            have hk' := Finset.mem_range.mp hk
            rw [show r ^ n = r ^ k * r ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
            ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right hrec (by positivity)
      rw [hsq, add_assoc, ← hconv_sum.tsum_add hM_s]
      rw [hG_sum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hG_sum).tsum_eq_zero_add]
      have hrhs_s := hconv_sum.add hM_s
      rw [hrhs_s.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hrhs_s).tsum_eq_zero_add]
      have h0 : (∑ k ∈ Finset.range (0 + 1), (gNat k : ℝ) * r ^ k * ((gNat (0 - k) : ℝ) * r ^ (0 - k))) +
          (mNat 0 : ℝ) * r ^ 0 = 0 := by
        simp [gNat_zero, mNat_eq_zero_of_lt_four (by omega : 0 < 4)]
      have h1 : (∑ k ∈ Finset.range (1 + 1), (gNat k : ℝ) * r ^ k * ((gNat (1 - k) : ℝ) * r ^ (1 - k))) +
          (mNat 1 : ℝ) * r = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [gNat_zero, mNat_eq_zero_of_lt_four (by omega : 1 < 4)]
      simp only [gNat_zero, Nat.cast_zero, zero_mul, gNat_one, Nat.cast_one, pow_one, one_mul,
        zero_add, h0]
      rw [h1, zero_add]
      congr 1
      apply tsum_congr
      intro k
      have hrec := gNat_rec (n := k + 2) (by omega)
      have hcast : (gNat (k + 2) : ℝ) =
          (∑ j ∈ Finset.range (k + 2 + 1), (gNat j : ℝ) * (gNat (k + 2 - j) : ℝ)) + (mNat (k + 2) : ℝ) := by
        exact_mod_cast hrec
      rw [show k + 1 + 1 = k + 2 by omega, hcast, add_mul, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show r ^ (k + 2) = r ^ j * r ^ (k + 2 - j) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
      ring
    nlinarith [sq_nonneg (1 - 2 * ∑' n : ℕ, (gNat n : ℝ) * r ^ n)]
  -- Continuity of `r ↦ 4 * (r + M(r))` on `[0, r_mid]` where `ρ₀ < r_mid < √ρ₀`.
  set r_mid : ℝ := (ρ₀ + Real.sqrt ρ₀) / 2
  have hρ_lt_mid : ρ₀ < r_mid := by dsimp [r_mid]; linarith [ρ₀_lt_sqrt_ρ₀]
  have hmid_lt_sqrt : r_mid < Real.sqrt ρ₀ := by dsimp [r_mid]; linarith [ρ₀_lt_sqrt_ρ₀]
  have hM_cont : ContinuousOn (fun r : ℝ => ∑' n : ℕ, (mNat n : ℝ) * r ^ n) (Set.Icc 0 r_mid) := by
    have hdom := hM_sum r_mid (by linarith [ρ₀_pos]) hmid_lt_sqrt
    refine continuousOn_tsum (u := fun n => (mNat n : ℝ) * r_mid ^ n)
      (fun n => (continuous_const.mul (continuous_pow n)).continuousOn) hdom ?_
    intro n r hr
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hr.1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 n) (by positivity)
  have hΦ_cont : ContinuousOn (fun r : ℝ => 4 * (r + ∑' n : ℕ, (mNat n : ℝ) * r ^ n))
      (Set.Icc 0 r_mid) :=
    continuousOn_const.mul (continuousOn_id.add hM_cont)
  -- Take `r → ρ₀⁻` to obtain `4 * (ρ₀ + M(ρ₀)) ≤ 1`.
  have hle : 4 * (ρ₀ + ∑' n : ℕ, (mNat n : ℝ) * ρ₀ ^ n) ≤ 1 := by
    have hseq : Tendsto (fun k : ℕ => ρ₀ * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 ρ₀) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        exact h.congr fun k => by dsimp [Function.comp]; push_cast; ring_nf
      have h1 := (tendsto_const_nhds (x := ρ₀)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
      simpa using h1
    have hmem : ∀ k : ℕ, ρ₀ * (1 - 1 / ((k : ℝ) + 2)) ∈ Set.Icc 0 r_mid := by
      intro k
      have hk : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
      have hk0 : 0 < 1 / ((k : ℝ) + 2) := by positivity
      constructor
      · exact mul_nonneg ρ₀_pos.le (by linarith)
      · have : ρ₀ * (1 - 1 / ((k : ℝ) + 2)) ≤ ρ₀ := by nlinarith [ρ₀_pos]
        linarith
    have hlim := (hΦ_cont.continuousWithinAt ⟨ρ₀_pos.le, hρ_lt_mid.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq (Eventually.of_forall hmem))
    refine le_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    have hk0 : 0 < 1 / ((k : ℝ) + 2) := by positivity
    exact hle_below _ (hmem k).1 (by nlinarith [ρ₀_pos])
  -- Show `4 * (ρ₀ + M(ρ₀)) ≥ 1` by contradiction: if `< 1`, `G(r)` converges for some `r > ρ₀`.
  by_contra hne
  have hlt : 4 * (ρ₀ + ∑' n : ℕ, (mNat n : ℝ) * ρ₀ ^ n) < 1 := lt_of_le_of_ne hle hne
  have hnhds : ∀ᶠ r in 𝓝[Set.Icc 0 r_mid] ρ₀,
      4 * (r + ∑' n : ℕ, (mNat n : ℝ) * r ^ n) < 1 :=
    (hΦ_cont.continuousWithinAt ⟨ρ₀_pos.le, hρ_lt_mid.le⟩).eventually (Iio_mem_nhds hlt)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  set r : ℝ := min r_mid (ρ₀ + ε / 2)
  have hr_gt : ρ₀ < r := lt_min hρ_lt_mid (by linarith)
  have hr_mem : r ∈ Set.Icc 0 r_mid := ⟨by linarith [ρ₀_pos], min_le_left _ _⟩
  have hr_dist : r ∈ Metric.ball ρ₀ ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hr_gt)]
    have : r ≤ ρ₀ + ε / 2 := min_le_right _ _
    linarith
  have hr_lt1 : 4 * (r + ∑' n : ℕ, (mNat n : ℝ) * r ^ n) < 1 := hball ⟨hr_dist, hr_mem⟩
  have hr0 : 0 ≤ r := hr_mem.1
  have hM_s := hM_sum r hr0 (lt_of_le_of_lt hr_mem.2 hmid_lt_sqrt)
  -- Partial sums of `G(r)` are bounded by `1/2`, contradicting `not_summable_gNat_of_gt`.
  have hpart : ∀ N : ℕ, (∑ n ∈ Finset.range N, (gNat n : ℝ) * r ^ n) ≤ 1 / 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      by_cases hN : N = 0
      · subst hN; simp [gNat_zero]
      by_cases hN1 : N = 1
      · subst hN1; rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [gNat_zero, Nat.cast_zero, zero_mul, gNat_one, Nat.cast_one, pow_one, one_mul,
          zero_add]
        have hM_nn : 0 ≤ ∑' n : ℕ, (mNat n : ℝ) * r ^ n := tsum_nonneg fun _ => by positivity
        linarith
      have hsplit :
          (∑ n ∈ Finset.range (N + 1), (gNat n : ℝ) * r ^ n) =
          r +
          (∑ n ∈ Finset.Icc 2 N, (∑ k ∈ Finset.Ico 1 n, ((gNat k : ℝ) * r ^ k) *
            ((gNat (n - k) : ℝ) * r ^ (n - k)))) +
          (∑ n ∈ Finset.Icc 2 N, (mNat n : ℝ) * r ^ n) := by
        have hrange : Finset.range (N + 1) = {0, 1} ∪ Finset.Icc 2 N := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_Icc]; omega
        have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 N) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
          rw [Finset.mem_Icc] at hx2; omega
        rw [hrange, Finset.sum_union hdisj, Finset.sum_insert (by simp), Finset.sum_singleton]
        simp only [gNat_zero, Nat.cast_zero, zero_mul, gNat_one, Nat.cast_one, pow_one, one_mul,
          zero_add]
        rw [add_assoc, ← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro n hn
        have hn' := Finset.mem_Icc.mp hn
        have hrec := gNat_rec hn'.1
        have hcast : (gNat n : ℝ) =
            (∑ k ∈ Finset.range (n + 1), (gNat k : ℝ) * (gNat (n - k) : ℝ)) + (mNat n : ℝ) := by
          exact_mod_cast hrec
        rw [hcast, add_mul]
        congr 1
        rw [Finset.sum_mul]
        have hsub : (∑ k ∈ Finset.range (n + 1), (gNat k : ℝ) * (gNat (n - k) : ℝ) * r ^ n) =
            ∑ k ∈ Finset.Ico 1 n, (gNat k : ℝ) * (gNat (n - k) : ℝ) * r ^ n := by
          symm
          apply Finset.sum_subset
          · intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
          · intro k hk hnot
            rw [Finset.mem_range] at hk; rw [Finset.mem_Ico] at hnot
            by_cases hk0 : k = 0
            · subst hk0; simp [gNat_zero]
            · have hkn : k = n := by omega
              subst hkn; simp [gNat_zero]
        rw [hsub]
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_Ico.mp hk
        rw [show r ^ n = r ^ k * r ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
        ring
      have hadd_le :
          (∑ n ∈ Finset.Icc 2 N, (∑ k ∈ Finset.Ico 1 n,
            ((gNat k : ℝ) * r ^ k) * ((gNat (n - k) : ℝ) * r ^ (n - k)))) ≤
          (∑ a ∈ Finset.range N, (gNat a : ℝ) * r ^ a) ^ 2 := by
        let f : ℕ × ℕ → ℝ := fun p => ((gNat p.1 : ℝ) * r ^ p.1) * ((gNat p.2 : ℝ) * r ^ p.2)
        have hlhs :
            (∑ n ∈ Finset.Icc 2 N, (∑ k ∈ Finset.Ico 1 n,
              ((gNat k : ℝ) * r ^ k) * ((gNat (n - k) : ℝ) * r ^ (n - k)))) =
            ∑ p ∈ (Finset.Icc 2 N).biUnion (fun n => (Finset.Ico 1 n).image fun k => (k, n - k)),
              f p := by
          rw [Finset.sum_biUnion]
          · apply Finset.sum_congr rfl
            intro n _
            rw [Finset.sum_image]
            intro a _ b _ hab; exact congrArg Prod.fst hab
          · intro n₁ _ n₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro p hp1 hp2
            obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hp1
            obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.mp hp2
            rw [Finset.mem_Ico] at hk₁ hk₂
            have h1 := congrArg Prod.fst heq
            have h2 := congrArg Prod.snd heq
            dsimp at h1 h2
            omega
        rw [hlhs, sq, Finset.sum_mul_sum, ← Finset.sum_product']
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨n, hn, hp'⟩ := Finset.mem_biUnion.mp hp
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp'
          rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ico] at hk
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
        · intro _ _ _; dsimp [f]; positivity
      have hM_le : (∑ n ∈ Finset.Icc 2 N, (mNat n : ℝ) * r ^ n) ≤
          ∑' n : ℕ, (mNat n : ℝ) * r ^ n :=
        hM_s.sum_le_tsum _ (fun _ _ => by positivity)
      have hS_sq : (∑ a ∈ Finset.range N, (gNat a : ℝ) * r ^ a) ^ 2 ≤ 1 / 4 := by
        have hnn : 0 ≤ ∑ a ∈ Finset.range N, (gNat a : ℝ) * r ^ a :=
          Finset.sum_nonneg fun _ _ => by positivity
        have := pow_le_pow_left₀ hnn ih 2
        linarith
      rw [hsplit]; linarith
  have hsum_r : Summable fun n : ℕ => (gNat n : ℝ) * r ^ n :=
    summable_of_sum_range_le (fun _ => by positivity) hpart
  exact not_summable_gNat_of_gt hr_gt hsum_r

lemma ρ₀_lt_quarter : ρ₀ < 1 / 4 := by
  have hρ := ρ₀_pos
  have hM_s : Summable fun n : ℕ => (mNat n : ℝ) * ρ₀ ^ n := by
    simpa using summable_poly_mNat 0 ρ₀_pos.le ρ₀_lt_sqrt_ρ₀
  have hM4 : (mNat 4 : ℝ) * ρ₀ ^ 4 ≤ ∑' n : ℕ, (mNat n : ℝ) * ρ₀ ^ n :=
    hM_s.le_tsum 4 (fun _ _ => by positivity)
  rw [mNat_four, Nat.cast_one, one_mul] at hM4
  have hpos4 : 0 < ρ₀ ^ 4 := pow_pos ρ₀_pos 4
  linarith [eq_four_mul_ρ₀_add_M]

lemma sum_gNat_at_ρ₀_le : ∀ N : ℕ, (∑ n ∈ Finset.range N, (gNat n : ℝ) * ρ₀ ^ n) ≤ 1 / 2 := by
  intro N
  have hlim : Tendsto (fun k : ℕ =>
      ∑ n ∈ Finset.range N, (gNat n : ℝ) * (ρ₀ * (1 - 1 / ((k : ℝ) + 2))) ^ n) atTop
      (𝓝 (∑ n ∈ Finset.range N, (gNat n : ℝ) * ρ₀ ^ n)) := by
    have h0 : Tendsto (fun k : ℕ => ρ₀ * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 ρ₀) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        exact h.congr fun k => by dsimp [Function.comp]; push_cast; ring_nf
      have h2 := (tendsto_const_nhds (x := ρ₀)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
      simpa using h2
    exact tendsto_finsetSum _ fun n _ => tendsto_const_nhds.mul (h0.pow n)
  refine le_of_tendsto hlim (Eventually.of_forall fun k => ?_)
  set r : ℝ := ρ₀ * (1 - 1 / ((k : ℝ) + 2))
  have hr0 : 0 ≤ r := by
    dsimp [r]; apply mul_nonneg ρ₀_pos.le
    have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    linarith
  have hr_lt : r < ρ₀ := by
    dsimp [r]; have : 0 < (1 : ℝ) / ((k : ℝ) + 2) := by positivity
    nlinarith [ρ₀_pos]
  have hM_s : Summable fun n : ℕ => (mNat n : ℝ) * ρ₀ ^ n := by
    simpa using summable_poly_mNat 0 ρ₀_pos.le ρ₀_lt_sqrt_ρ₀
  have hM_sr : Summable fun n : ℕ => (mNat n : ℝ) * r ^ n := by
    simpa using summable_poly_mNat 0 hr0 (lt_trans hr_lt ρ₀_lt_sqrt_ρ₀)
  have h4 : 4 * (r + ∑' n : ℕ, (mNat n : ℝ) * r ^ n) ≤ 1 := by
    have hM_le : (∑' n : ℕ, (mNat n : ℝ) * r ^ n) ≤ ∑' n : ℕ, (mNat n : ℝ) * ρ₀ ^ n :=
      hM_sr.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr0 hr_lt.le n) (by positivity)) hM_s
    linarith [eq_four_mul_ρ₀_add_M]
  -- Induction on `M ≤ N` gives `∑_{n < M} g_n r^n ≤ 1/2`.
  suffices ∀ M : ℕ, (∑ n ∈ Finset.range M, (gNat n : ℝ) * r ^ n) ≤ 1 / 2 from this N
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    by_cases hM0 : M = 0
    · subst hM0; simp [gNat_zero]
    by_cases hM1 : M = 1
    · subst hM1; rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [gNat_zero, Nat.cast_zero, zero_mul, gNat_one, Nat.cast_one, pow_one, one_mul,
        zero_add]
      have : 0 ≤ ∑' n : ℕ, (mNat n : ℝ) * r ^ n := tsum_nonneg fun _ => by positivity
      linarith
    have hsplit :
        (∑ n ∈ Finset.range (M + 1), (gNat n : ℝ) * r ^ n) =
        r +
        (∑ n ∈ Finset.Icc 2 M, (∑ j ∈ Finset.Ico 1 n, ((gNat j : ℝ) * r ^ j) *
          ((gNat (n - j) : ℝ) * r ^ (n - j)))) +
        (∑ n ∈ Finset.Icc 2 M, (mNat n : ℝ) * r ^ n) := by
      have hrange : Finset.range (M + 1) = {0, 1} ∪ Finset.Icc 2 M := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Icc]; omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 M) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rw [Finset.mem_Icc] at hx2; omega
      rw [hrange, Finset.sum_union hdisj, Finset.sum_insert (by simp), Finset.sum_singleton]
      simp only [gNat_zero, Nat.cast_zero, zero_mul, gNat_one, Nat.cast_one, pow_one, one_mul,
        zero_add]
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_Icc.mp hn
      have hrec := gNat_rec hn'.1
      have hcast : (gNat n : ℝ) =
          (∑ j ∈ Finset.range (n + 1), (gNat j : ℝ) * (gNat (n - j) : ℝ)) + (mNat n : ℝ) := by
        exact_mod_cast hrec
      rw [hcast, add_mul]
      congr 1
      rw [Finset.sum_mul]
      have hsub : (∑ j ∈ Finset.range (n + 1), (gNat j : ℝ) * (gNat (n - j) : ℝ) * r ^ n) =
          ∑ j ∈ Finset.Ico 1 n, (gNat j : ℝ) * (gNat (n - j) : ℝ) * r ^ n := by
        symm
        apply Finset.sum_subset
        · intro j hj; rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr (by omega)
        · intro j hj hnot
          rw [Finset.mem_range] at hj; rw [Finset.mem_Ico] at hnot
          by_cases hj0 : j = 0
          · subst hj0; simp [gNat_zero]
          · have hjn : j = n := by omega
            subst hjn; simp [gNat_zero]
      rw [hsub]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_Ico.mp hj
      rw [show r ^ n = r ^ j * r ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
      ring
    have hadd_le :
        (∑ n ∈ Finset.Icc 2 M, (∑ j ∈ Finset.Ico 1 n,
          ((gNat j : ℝ) * r ^ j) * ((gNat (n - j) : ℝ) * r ^ (n - j)))) ≤
        (∑ a ∈ Finset.range M, (gNat a : ℝ) * r ^ a) ^ 2 := by
      let f : ℕ × ℕ → ℝ := fun p => ((gNat p.1 : ℝ) * r ^ p.1) * ((gNat p.2 : ℝ) * r ^ p.2)
      have hlhs :
          (∑ n ∈ Finset.Icc 2 M, (∑ j ∈ Finset.Ico 1 n,
            ((gNat j : ℝ) * r ^ j) * ((gNat (n - j) : ℝ) * r ^ (n - j)))) =
          ∑ p ∈ (Finset.Icc 2 M).biUnion (fun n => (Finset.Ico 1 n).image fun j => (j, n - j)),
            f p := by
        rw [Finset.sum_biUnion]
        · apply Finset.sum_congr rfl
          intro n _
          rw [Finset.sum_image]
          intro a _ b _ hab; exact congrArg Prod.fst hab
        · intro n₁ _ n₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp hp2
          rw [Finset.mem_Ico] at hj₁ hj₂
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          dsimp at h1 h2
          omega
      rw [hlhs, sq, Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨n, hn, hp'⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp'
        rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ico] at hj
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      · intro _ _ _; dsimp [f]; positivity
    have hM_le : (∑ n ∈ Finset.Icc 2 M, (mNat n : ℝ) * r ^ n) ≤
        ∑' n : ℕ, (mNat n : ℝ) * r ^ n :=
      hM_sr.sum_le_tsum _ (fun _ _ => by positivity)
    have hS_sq : (∑ a ∈ Finset.range M, (gNat a : ℝ) * r ^ a) ^ 2 ≤ 1 / 4 := by
      have hnn : 0 ≤ ∑ a ∈ Finset.range M, (gNat a : ℝ) * r ^ a :=
        Finset.sum_nonneg fun _ _ => by positivity
      have := pow_le_pow_left₀ hnn ih 2
      linarith
    rw [hsplit]; linarith

lemma summable_gNat_at_ρ₀ : Summable fun n : ℕ => (gNat n : ℝ) * ρ₀ ^ n :=
  have hρ := ρ₀_pos
  summable_of_sum_range_le (fun _ => by positivity) sum_gNat_at_ρ₀_le

lemma tsum_gNat_at_ρ₀_le : (∑' n : ℕ, (gNat n : ℝ) * ρ₀ ^ n) ≤ 1 / 2 :=
  summable_gNat_at_ρ₀.tsum_le_of_sum_range_le sum_gNat_at_ρ₀_le

lemma tsum_gNat_tail_at_ρ₀_le : (∑' n : ℕ, (gNat (n + 2) : ℝ) * ρ₀ ^ (n + 2)) ≤ 27 / 100 := by
  have hsum := summable_gNat_at_ρ₀
  have hsplit := hsum.tsum_eq_zero_add
  have hsplit2 := ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add
  have htot := tsum_gNat_at_ρ₀_le
  rw [hsplit, hsplit2] at htot
  simp only [gNat_zero, Nat.cast_zero, zero_mul, gNat_one, Nat.cast_one, pow_one, one_mul,
    zero_add] at htot
  have hshift : (∑' n : ℕ, (gNat (n + 2) : ℝ) * ρ₀ ^ (n + 2)) =
      ∑' n : ℕ, (gNat (n + 1 + 1) : ℝ) * ρ₀ ^ (n + 1 + 1) := rfl
  rw [hshift]
  linarith [ρ₀_ge]

/- ### Section 3: Complex root `w(θ)` via contraction mapping and quadratic Taylor expansion -/

def w₀ : ℝ := -Real.log ρ₀
def r₁ : ℝ := (21 / 20 : ℝ) * ρ₀
def r₂ : ℝ := (11 / 10 : ℝ) * ρ₀

lemma r₁_pos : 0 < r₁ := mul_pos (by norm_num) ρ₀_pos
lemma r₂_pos : 0 < r₂ := mul_pos (by norm_num) ρ₀_pos

lemma r₂_lt_sqrt_ρ₀ : r₂ < Real.sqrt ρ₀ := by
  rw [Real.lt_sqrt r₂_pos.le]
  unfold r₂
  nlinarith [ρ₀_pos, ρ₀_lt_quarter]

lemma r₁_lt_r₂ : r₁ < r₂ := by unfold r₁ r₂; linarith [ρ₀_pos]

lemma r₁_lt_sqrt_ρ₀ : r₁ < Real.sqrt ρ₀ := lt_trans r₁_lt_r₂ r₂_lt_sqrt_ρ₀

lemma exp_neg_w₀ : Real.exp (-w₀) = ρ₀ := by
  unfold w₀; rw [neg_neg, Real.exp_log ρ₀_pos]

lemma cexp_neg_w₀ : Complex.exp (-(w₀ : ℂ)) = (ρ₀ : ℂ) := by
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, exp_neg_w₀]

/-- Real parameters `AVal`, `BVal`, `μVal`, `CVal`, `σSqVal`, `σVal` for the mean and CLT. -/
def AVal : ℝ := 4 * (ρ₀ + ∑' n : ℕ, (n : ℝ) * (mNat n : ℝ) * ρ₀ ^ n)
def BVal : ℝ := 4 * (ρ₀ + ∑' n : ℕ, (mlNat n : ℝ) * ρ₀ ^ n)
def μVal : ℝ := BVal / AVal
def CVal : ℝ :=
  4 * ((1 - μVal) ^ 2 * ρ₀ +
    ∑' n : ℕ, (∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal) ^ 2) * ρ₀ ^ n)
def σSqVal : ℝ := CVal / AVal
def σVal : ℝ := Real.sqrt σSqVal

lemma summable_mlNat_at_r {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.sqrt ρ₀) :
    Summable fun n : ℕ => (mlNat n : ℝ) * r ^ n := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (summable_poly_mNat 1 hr0 hr)
  have h := mlNat_le n
  have hcast : (mlNat n : ℝ) ≤ (n : ℝ) * (mNat n : ℝ) := by exact_mod_cast h
  simpa [pow_one] using mul_le_mul_of_nonneg_right hcast (by positivity)

lemma summable_var_terms :
    Summable fun n : ℕ =>
      (∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal) ^ 2) * ρ₀ ^ n := by
  have hρ := ρ₀_pos
  have hdom : Summable fun n : ℕ =>
      (1 + |μVal|) ^ 2 * ((n : ℝ) ^ 2 * (mNat n : ℝ) * ρ₀ ^ n) :=
    (summable_poly_mNat 2 ρ₀_pos.le ρ₀_lt_sqrt_ρ₀).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (pow_nonneg ρ₀_pos.le _)) (fun n => ?_) hdom
  have hle : (∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal) ^ 2) ≤
      ((1 + |μVal|) ^ 2 * (n : ℝ) ^ 2) * (mNat n : ℝ) := by
    calc
      ∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal) ^ 2
        ≤ ∑ _p ∈ mulPairs n, ((1 + |μVal|) ^ 2 * (n : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro p hp
          have hlp : ((leaves p.1 + leaves p.2 : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast mulPairs_leaves_le hp
          have habs : |(leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal| ≤
              (1 + |μVal|) * (n : ℝ) := by
            calc
              |(leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal|
                ≤ |(leaves p.1 + leaves p.2 : ℝ)| + |(n : ℝ) * μVal| := abs_sub _ _
              _ = (leaves p.1 + leaves p.2 : ℝ) + (n : ℝ) * |μVal| := by
                rw [abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              _ ≤ (n : ℝ) + (n : ℝ) * |μVal| := by push_cast at hlp; linarith
              _ = (1 + |μVal|) * (n : ℝ) := by ring
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rw [sq_abs, mul_pow] at hsq
          exact hsq
      _ = ((mulPairs n).card : ℝ) * ((1 + |μVal|) ^ 2 * (n : ℝ) ^ 2) := by simp
      _ = ((1 + |μVal|) ^ 2 * (n : ℝ) ^ 2) * (mNat n : ℝ) := by unfold mNat; ring
  calc
    (∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal) ^ 2) * ρ₀ ^ n
      ≤ ((1 + |μVal|) ^ 2 * (n : ℝ) ^ 2 * (mNat n : ℝ)) * ρ₀ ^ n :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = (1 + |μVal|) ^ 2 * ((n : ℝ) ^ 2 * (mNat n : ℝ) * ρ₀ ^ n) := by ring

lemma AVal_pos : 0 < AVal := by
  unfold AVal
  have hρ := ρ₀_pos
  have hnn : 0 ≤ ∑' n : ℕ, (n : ℝ) * (mNat n : ℝ) * ρ₀ ^ n := tsum_nonneg fun _ => by positivity
  linarith [ρ₀_pos]

lemma BVal_pos : 0 < BVal := by
  unfold BVal
  have hρ := ρ₀_pos
  have hnn : 0 ≤ ∑' n : ℕ, (mlNat n : ℝ) * ρ₀ ^ n := tsum_nonneg fun _ => by positivity
  linarith [ρ₀_pos]

lemma μVal_pos : 0 < μVal := div_pos BVal_pos AVal_pos

lemma CVal_pos : 0 < CVal := by
  unfold CVal
  obtain ⟨p₀, hp₀, hlp₀⟩ := exists_mem_mulPairs_six
  have h6_gen : ∀ (k : ℕ) (S : Finset (Formula × Formula)) (p : Formula × Formula),
      k = 6 → S = mulPairs k → p ∈ S → leaves p.1 + leaves p.2 = 5 →
      (5 - 6 * μVal) ^ 2 * ρ₀ ^ 6 ≤
        ∑' n : ℕ, (∑ q ∈ mulPairs n, ((leaves q.1 + leaves q.2 : ℝ) - (n : ℝ) * μVal) ^ 2) * ρ₀ ^ n := by
    intro k S p hk hS hp hlp
    have hts := summable_var_terms.le_tsum k (fun _ _ =>
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (pow_nonneg ρ₀_pos.le _))
    rw [← hS] at hts
    have h1 := Finset.single_le_sum
      (f := fun q : Formula × Formula => ((leaves q.1 + leaves q.2 : ℝ) - (k : ℝ) * μVal) ^ 2)
      (fun _ _ => sq_nonneg _) hp
    have hcast : (leaves p.1 : ℝ) + (leaves p.2 : ℝ) = 5 := by exact_mod_cast hlp
    have hkc : (k : ℝ) = 6 := by exact_mod_cast hk
    have hpow : ρ₀ ^ k = ρ₀ ^ 6 := by rw [hk]
    have h1' : (5 - 6 * μVal) ^ 2 = ((leaves p.1 + leaves p.2 : ℝ) - (k : ℝ) * μVal) ^ 2 := by
      rw [hcast, hkc]
    rw [← h1'] at h1
    rw [← hpow]
    exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg ρ₀_pos.le k)).trans hts
  have h6 := h6_gen 6 (mulPairs 6) p₀ rfl rfl hp₀ hlp₀
  have hpair : 0 < (1 - μVal) ^ 2 * ρ₀ + (5 - 6 * μVal) ^ 2 * ρ₀ ^ 6 := by
    by_cases hμ1 : μVal = 1
    · rw [hμ1]
      have : 0 < ρ₀ ^ 6 := pow_pos ρ₀_pos 6
      nlinarith
    · have hsq1 : 0 < (1 - μVal) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hμ1))
      have h1 : 0 < (1 - μVal) ^ 2 * ρ₀ := mul_pos hsq1 ρ₀_pos
      have h2 : 0 ≤ (5 - 6 * μVal) ^ 2 * ρ₀ ^ 6 := mul_nonneg (sq_nonneg _) (pow_nonneg ρ₀_pos.le 6)
      linarith
  linarith

lemma σSqVal_pos : 0 < σSqVal := div_pos CVal_pos AVal_pos
lemma σVal_pos : 0 < σVal := Real.sqrt_pos.mpr σSqVal_pos

/-- Elementary complex exponential Lipschitz and Taylor remainder bounds. -/
lemma norm_cexp_sub_cexp_le (u v : ℂ) :
    ‖Complex.exp u - Complex.exp v‖ ≤ ‖u - v‖ * Real.exp (max u.re v.re) := by
  have hdiff : ∀ z ∈ segment ℝ v u, HasDerivAt Complex.exp (Complex.exp z) z :=
    fun z _ => Complex.hasDerivAt_exp z
  have hbound : ∀ z ∈ segment ℝ v u, ‖Complex.exp z‖ ≤ Real.exp (max u.re v.re) := by
    intro z hz
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    calc
      a * v.re + b * u.re ≤ a * max u.re v.re + b * max u.re v.re :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
      _ = max u.re v.re := by rw [← add_mul, hab, one_mul]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := segment ℝ v u) (f := Complex.exp) (f' := Complex.exp)
    (fun z hz => (hdiff z hz).hasDerivWithinAt) hbound (convex_segment v u)
    (left_mem_segment ℝ v u) (right_mem_segment ℝ v u)
  simpa [mul_comm] using h

lemma norm_cexp_I_mul_sub_one_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
  have h := norm_cexp_sub_cexp_le (Complex.I * (x : ℂ)) 0
  simp only [Complex.exp_zero, sub_zero, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_self, Complex.zero_re, max_self, Real.exp_zero, mul_one,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

lemma norm_cexp_sub_quad_le (z : ℂ) :
    ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ ‖z‖ ^ 3 * Real.exp ‖z‖ := by
  have hsum : HasSum (fun k : ℕ => z ^ k / (k.factorial : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) z
  have htail : HasSum (fun k : ℕ => z ^ (k + 3) / ((k + 3).factorial : ℂ))
      (Complex.exp z - (1 + z + z ^ 2 / 2)) := by
    have h1 := (hasSum_nat_add_iff' 3).mpr hsum
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h1
    simpa [Nat.factorial, add_assoc] using h1
  have hnorm_sum : Summable fun k : ℕ => ‖z‖ ^ 3 * (‖z‖ ^ k / (k.factorial : ℝ)) := by
    exact (Real.summable_pow_div_factorial ‖z‖).mul_left (‖z‖ ^ 3)
  have htail_norm : Summable fun k : ℕ => ‖z ^ (k + 3) / ((k + 3).factorial : ℂ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hnorm_sum
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hfac : (k.factorial : ℝ) ≤ ((k + 3).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    rw [pow_add, mul_comm (‖z‖ ^ k), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hfac) (by positivity)
  have h1 := norm_tsum_le_tsum_norm htail_norm
  rw [htail.tsum_eq] at h1
  calc
    ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖
      ≤ ∑' k : ℕ, ‖z ^ (k + 3) / ((k + 3).factorial : ℂ)‖ := h1
    _ ≤ ∑' k : ℕ, ‖z‖ ^ 3 * (‖z‖ ^ k / (k.factorial : ℝ)) := by
      refine htail_norm.tsum_le_tsum (fun k => ?_) hnorm_sum
      rw [norm_div, norm_pow, Complex.norm_natCast]
      have hfac : (k.factorial : ℝ) ≤ ((k + 3).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      rw [pow_add, mul_comm (‖z‖ ^ k), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hfac) (by positivity)
    _ = ‖z‖ ^ 3 * Real.exp ‖z‖ := by
      rw [tsum_mul_left, Real.exp_eq_exp_ℝ]
      congr 1
      exact (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ‖z‖).tsum_eq

/-- Characteristic equation function `Φ(w, θ) = 4 (e^{i θ - w} + M(e^{-w}, e^{i θ})) - 1`. -/
def ΦFun (w : ℂ) (θ : ℝ) : ℂ :=
  4 * (Complex.exp (Complex.I * (θ : ℂ) - w) +
    ∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * w))) - 1

/-- Contraction operator `T_θ(w) = w + AVal⁻¹ * Φ(w, θ)`. -/
def TMap (θ : ℝ) (w : ℂ) : ℂ := w + ((AVal : ℂ)⁻¹) * ΦFun w θ

lemma norm_cexp_neg_le {w : ℂ} {η : ℝ} (hw : w ∈ Metric.closedBall (w₀ : ℂ) η)
    (hη : η ≤ 1 / 20) : Real.exp (-w.re) ≤ r₂ := by
  have hre : w₀ - η ≤ w.re := by
    have hdist : ‖w - (w₀ : ℂ)‖ ≤ η := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have h1 : |w.re - w₀| ≤ η := by
      calc
        |w.re - w₀| = |(w - (w₀ : ℂ)).re| := by simp
        _ ≤ ‖w - (w₀ : ℂ)‖ := Complex.abs_re_le_norm _
        _ ≤ η := hdist
    linarith [(abs_le.mp h1).1]
  calc
    Real.exp (-w.re) ≤ Real.exp (-(w₀ - η)) := Real.exp_le_exp.mpr (by linarith)
    _ = ρ₀ * Real.exp η := by rw [neg_sub, sub_eq_add_neg, add_comm, Real.exp_add, exp_neg_w₀]
    _ ≤ ρ₀ * Real.exp (1 / 20) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hη) ρ₀_pos.le
    _ ≤ ρ₀ * (11 / 10 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ ρ₀_pos.le
      have h1 := Real.exp_bound (x := (1 / 20 : ℝ)) (n := 2) (by norm_num) (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
      simp only [pow_zero, Nat.factorial, div_one, pow_one, Nat.cast_one] at h1
      norm_num at h1
      linarith [(abs_le.mp h1).2]
    _ = r₂ := by unfold r₂; ring

lemma summable_Φ_terms {w : ℂ} {η : ℝ} (θ : ℝ) (hw : w ∈ Metric.closedBall (w₀ : ℂ) η)
    (hη : η ≤ 1 / 20) :
    Summable fun n : ℕ =>
      ‖mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * w))‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (by simpa using summable_poly_mNat 0 r₂_pos.le r₂_lt_sqrt_ρ₀)
  rw [norm_mul, Complex.norm_exp]
  have hu : ‖Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]; simp
  have hre : (-((n : ℂ) * w)).re = (n : ℝ) * (-w.re) := by simp
  rw [hre, Real.exp_nat_mul]
  exact mul_le_mul (norm_mSeq_le hu n)
    (pow_le_pow_left₀ (Real.exp_nonneg _) (norm_cexp_neg_le hw hη) n)
    (by positivity) (by positivity)

lemma norm_cexp_neg_mul_linear_rem {n : ℕ} {w₁ w₂ : ℂ} {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 20)
    (hw₁ : w₁ ∈ Metric.closedBall (w₀ : ℂ) η) (hw₂ : w₂ ∈ Metric.closedBall (w₀ : ℂ) η) :
    ‖(Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
      (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂)‖ ≤
    η * (n : ℝ) ^ 2 * r₂ ^ n * ‖w₁ - w₂‖ := by
  let f : ℂ → ℂ := fun z => Complex.exp (-((n : ℂ) * z)) + (n : ℂ) * (ρ₀ : ℂ) ^ n * z
  let f' : ℂ → ℂ := fun z => -(n : ℂ) * (Complex.exp (-((n : ℂ) * z)) - (ρ₀ : ℂ) ^ n)
  have hderiv : ∀ z : ℂ, HasDerivAt f (f' z) z := by
    intro z
    have h1 : HasDerivAt (fun z : ℂ => -((n : ℂ) * z)) (-(n : ℂ)) z := by
      simpa [neg_mul] using (hasDerivAt_id z).const_mul (-(n : ℂ))
    have h2 : HasDerivAt (fun z : ℂ => Complex.exp (-((n : ℂ) * z)))
        (Complex.exp (-((n : ℂ) * z)) * -(n : ℂ)) z := h1.cexp
    have h3 : HasDerivAt (fun z : ℂ => (n : ℂ) * (ρ₀ : ℂ) ^ n * z) ((n : ℂ) * (ρ₀ : ℂ) ^ n) z := by
      simpa using (hasDerivAt_id z).const_mul ((n : ℂ) * (ρ₀ : ℂ) ^ n)
    have hsum_eq : Complex.exp (-((n : ℂ) * z)) * -(n : ℂ) + (n : ℂ) * (ρ₀ : ℂ) ^ n = f' z := by
      dsimp [f']; ring
    rw [← hsum_eq]
    exact h2.add h3
  have hbound : ∀ z ∈ Metric.closedBall (w₀ : ℂ) η, ‖f' z‖ ≤ η * (n : ℝ) ^ 2 * r₂ ^ n := by
    intro z hz
    dsimp [f']
    rw [norm_mul, norm_neg, Complex.norm_natCast]
    have hρn : (ρ₀ : ℂ) ^ n = Complex.exp (-((n : ℂ) * (w₀ : ℂ))) := by
      rw [← cexp_neg_w₀, ← Complex.exp_nat_mul]; congr 1; ring
    rw [hρn]
    have hlip := norm_cexp_sub_cexp_le (-((n : ℂ) * z)) (-((n : ℂ) * (w₀ : ℂ)))
    have hdist : ‖z - (w₀ : ℂ)‖ ≤ η := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hdiff : ‖-((n : ℂ) * z) - -((n : ℂ) * (w₀ : ℂ))‖ ≤ (n : ℝ) * η := by
      rw [show -((n : ℂ) * z) - -((n : ℂ) * (w₀ : ℂ)) = -(n : ℂ) * (z - (w₀ : ℂ)) by ring,
        norm_mul, norm_neg, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg n)
    have hexp_max : Real.exp (max (-((n : ℂ) * z)).re (-((n : ℂ) * (w₀ : ℂ))).re) ≤ r₂ ^ n := by
      have h1 : Real.exp (-((n : ℂ) * z)).re ≤ r₂ ^ n := by
        rw [show (-((n : ℂ) * z)).re = (n : ℝ) * (-z.re) by simp, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_nonneg _) (norm_cexp_neg_le hz hη) n
      have h2 : Real.exp (-((n : ℂ) * (w₀ : ℂ))).re ≤ r₂ ^ n := by
        rw [show (-((n : ℂ) * (w₀ : ℂ))).re = (n : ℝ) * (-w₀) by simp,
          Real.exp_nat_mul, exp_neg_w₀]
        exact pow_le_pow_left₀ ρ₀_pos.le (by unfold r₂; linarith [ρ₀_pos]) n
      rcases le_total (-((n : ℂ) * z)).re (-((n : ℂ) * (w₀ : ℂ))).re with hle | hle
      · rwa [max_eq_right hle]
      · rwa [max_eq_left hle]
    calc
      (n : ℝ) * ‖Complex.exp (-((n : ℂ) * z)) - Complex.exp (-((n : ℂ) * (w₀ : ℂ)))‖
        ≤ (n : ℝ) * (((n : ℝ) * η) * r₂ ^ n) :=
          mul_le_mul_of_nonneg_left
            (hlip.trans (mul_le_mul hdiff hexp_max (Real.exp_nonneg _) (by positivity)))
            (Nat.cast_nonneg n)
      _ = η * (n : ℝ) ^ 2 * r₂ ^ n := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Metric.closedBall (w₀ : ℂ) η) (f := f) (f' := f')
    (fun z _ => (hderiv z).hasDerivWithinAt) hbound (convex_closedBall _ _) hw₂ hw₁
  simpa only [f, show (Complex.exp (-((n : ℂ) * w₁)) + (n : ℂ) * (ρ₀ : ℂ) ^ n * w₁) -
      (Complex.exp (-((n : ℂ) * w₂)) + (n : ℂ) * (ρ₀ : ℂ) ^ n * w₂) =
      (Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
        (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂) by ring] using hmv

lemma norm_mSeq_sub_mNat_le (θ : ℝ) (n : ℕ) :
    ‖mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)‖ ≤ |θ| * (n : ℝ) * (mNat n : ℝ) := by
  rw [mSeq, ← mSeq_one_arg, mSeq, ← Finset.sum_sub_distrib]
  calc
    ‖∑ p ∈ mulPairs n, ((Complex.exp (Complex.I * (θ : ℂ))) ^ (leaves p.1 + leaves p.2) -
        (1 : ℂ) ^ (leaves p.1 + leaves p.2))‖
      ≤ ∑ p ∈ mulPairs n, ‖(Complex.exp (Complex.I * (θ : ℂ))) ^ (leaves p.1 + leaves p.2) - 1‖ := by
        simpa using norm_sum_le (mulPairs n) (fun p =>
          (Complex.exp (Complex.I * (θ : ℂ))) ^ (leaves p.1 + leaves p.2) - 1)
    _ ≤ ∑ _p ∈ mulPairs n, (|θ| * (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← Complex.exp_nat_mul, show ((leaves p.1 + leaves p.2 : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) =
        Complex.I * (((leaves p.1 + leaves p.2 : ℕ) : ℝ) * θ : ℝ) by push_cast; ring]
      have h1 := norm_cexp_I_mul_sub_one_le (((leaves p.1 + leaves p.2 : ℕ) : ℝ) * θ)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at h1
      have h2 : ((leaves p.1 + leaves p.2 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast mulPairs_leaves_le hp
      exact h1.trans (by rw [mul_comm |θ|]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg θ))
    _ = ((mulPairs n).card : ℝ) * (|θ| * (n : ℝ)) := by simp
    _ = |θ| * (n : ℝ) * (mNat n : ℝ) := by unfold mNat; ring

lemma ΦFun_at_zero : ΦFun (w₀ : ℂ) 0 = 0 := by
  unfold ΦFun
  have h1 : Complex.exp (Complex.I * ((0 : ℝ) : ℂ) - (w₀ : ℂ)) = (ρ₀ : ℂ) := by
    simp [cexp_neg_w₀]
  have h2 : (∑' n : ℕ, mSeq (Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) n *
      Complex.exp (-((n : ℂ) * (w₀ : ℂ)))) = ((∑' n : ℕ, (mNat n : ℝ) * ρ₀ ^ n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mSeq_one_arg]
    rw [show -((n : ℂ) * (w₀ : ℂ)) = (n : ℂ) * (-(w₀ : ℂ)) by ring,
      Complex.exp_nat_mul, cexp_neg_w₀]
    push_cast; rfl
  rw [h1, h2]
  have hreal : (4 : ℂ) * ((ρ₀ : ℂ) + ((∑' n : ℕ, (mNat n : ℝ) * ρ₀ ^ n : ℝ) : ℂ)) = (1 : ℂ) := by
    rw [← Complex.ofReal_add, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
      eq_four_mul_ρ₀_add_M, Complex.ofReal_one]
  rw [hreal, sub_self]

/-- Existence of a uniform contraction radius `η₀` and angle threshold `δ₀` for `TMap`. -/
lemma exists_contraction_params :
    ∃ η₀ δ₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 20 ∧ 0 < δ₀ ∧
      (∀ θ : ℝ, |θ| ≤ δ₀ → ∀ w₁ w₂ : ℂ,
        w₁ ∈ Metric.closedBall (w₀ : ℂ) η₀ → w₂ ∈ Metric.closedBall (w₀ : ℂ) η₀ →
        ‖TMap θ w₁ - TMap θ w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖) ∧
      (∀ θ : ℝ, |θ| ≤ δ₀ → ‖TMap θ (w₀ : ℂ) - (w₀ : ℂ)‖ ≤ η₀ / 2) := by
  have hr2p := r₂_pos
  have hM2 := summable_poly_mNat 2 r₂_pos.le r₂_lt_sqrt_ρ₀
  have hM1 : Summable fun n : ℕ => (n : ℝ) * (mNat n : ℝ) * r₂ ^ n := by
    simpa [pow_one] using summable_poly_mNat 1 r₂_pos.le r₂_lt_sqrt_ρ₀
  set S2 : ℝ := r₂ + ∑' n : ℕ, (n : ℝ) ^ 2 * (mNat n : ℝ) * r₂ ^ n
  set S1 : ℝ := r₂ + ∑' n : ℕ, (n : ℝ) * (mNat n : ℝ) * r₂ ^ n
  have hS2_pos : 0 < S2 := by
    dsimp [S2]
    have hnn : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ 2 * (mNat n : ℝ) * r₂ ^ n := tsum_nonneg fun _ => by positivity
    linarith
  have hS1_pos : 0 < S1 := by
    dsimp [S1]
    have hnn : 0 ≤ ∑' n : ℕ, (n : ℝ) * (mNat n : ℝ) * r₂ ^ n := tsum_nonneg fun _ => by positivity
    linarith
  set η₀ : ℝ := min (1 / 20) (AVal / (16 * S2))
  have hη₀_pos : 0 < η₀ := lt_min (by norm_num) (div_pos AVal_pos (by positivity))
  have hη₀_le : η₀ ≤ 1 / 20 := min_le_left _ _
  set δ₀ : ℝ := min η₀ (η₀ * AVal / (8 * S1))
  have hδ₀_pos : 0 < δ₀ := lt_min hη₀_pos (div_pos (mul_pos hη₀_pos AVal_pos) (by positivity))
  refine ⟨η₀, δ₀, hη₀_pos, hη₀_le, hδ₀_pos, ?_, ?_⟩
  · intro θ hθ w₁ w₂ hw₁ hw₂
    have hθ_le_η : |θ| ≤ η₀ := hθ.trans (min_le_left _ _)
    have hs1 := (summable_Φ_terms θ hw₁ hη₀_le).of_norm
    have hs2 := (summable_Φ_terms θ hw₂ hη₀_le).of_norm
    have hA_sum : Summable fun n : ℕ => (n : ℂ) * (mNat n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂) := by
      refine Summable.of_norm ?_
      have hdom := (summable_poly_mNat 1 ρ₀_pos.le ρ₀_lt_sqrt_ρ₀).mul_right ‖w₁ - w₂‖
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom
      simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ρ₀_pos]
      exact le_of_eq (by ring)
    have hA_val : (AVal : ℂ) * (w₁ - w₂) =
        4 * ((ρ₀ : ℂ) * (w₁ - w₂) +
          ∑' n : ℕ, (n : ℂ) * (mNat n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂)) := by
      unfold AVal
      push_cast
      rw [mul_assoc, add_mul, tsum_mul_right]
    have hdiff_eq : TMap θ w₁ - TMap θ w₂ =
        (AVal : ℂ)⁻¹ * (4 * (
          (Complex.exp (Complex.I * (θ : ℂ)) - 1) * (Complex.exp (-w₁) - Complex.exp (-w₂)) +
          ((Complex.exp (-w₁) - Complex.exp (-w₂)) + (ρ₀ : ℂ) * (w₁ - w₂)) +
          ∑' n : ℕ, (
            (mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) *
              (Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
            (mNat n : ℂ) * ((Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
              (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂))))) := by
      unfold TMap ΦFun
      have hA_ne : (AVal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr AVal_pos.ne'
      have htsum_eq :
          (∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * w₁))) -
          (∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * w₂))) +
          (∑' n : ℕ, (n : ℂ) * (mNat n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂)) =
          ∑' n : ℕ, (
            (mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) *
              (Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
            (mNat n : ℂ) * ((Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
              (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂))) := by
        rw [← hs1.tsum_sub hs2, ← (hs1.sub hs2).tsum_add hA_sum]
        apply tsum_congr; intro n; ring
      have hexp1 : Complex.exp (Complex.I * (θ : ℂ) - w₁) =
          Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-w₁) := by
        rw [sub_eq_add_neg, Complex.exp_add]
      have hexp2 : Complex.exp (Complex.I * (θ : ℂ) - w₂) =
          Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-w₂) := by
        rw [sub_eq_add_neg, Complex.exp_add]
      calc
        w₁ + (AVal : ℂ)⁻¹ * (4 * (Complex.exp (Complex.I * (θ : ℂ) - w₁) +
            ∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * w₁))) - 1) -
          (w₂ + (AVal : ℂ)⁻¹ * (4 * (Complex.exp (Complex.I * (θ : ℂ) - w₂) +
            ∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * w₂))) - 1))
          = (AVal : ℂ)⁻¹ * ((AVal : ℂ) * (w₁ - w₂) +
              4 * ((Complex.exp (Complex.I * (θ : ℂ) - w₁) - Complex.exp (Complex.I * (θ : ℂ) - w₂)) +
              ((∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * w₁))) -
               (∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * w₂)))))) := by
            field_simp; ring
        _ = (AVal : ℂ)⁻¹ * (4 * (
              (Complex.exp (Complex.I * (θ : ℂ)) - 1) * (Complex.exp (-w₁) - Complex.exp (-w₂)) +
              ((Complex.exp (-w₁) - Complex.exp (-w₂)) + (ρ₀ : ℂ) * (w₁ - w₂)) +
              ((∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * w₁))) -
               (∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * w₂))) +
               ∑' n : ℕ, (n : ℂ) * (mNat n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂)))) := by
            rw [hA_val, hexp1, hexp2]; ring
        _ = _ := by rw [htsum_eq]
    rw [hdiff_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos AVal_pos,
      norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    -- Bound each piece by `S2 * (η₀ + |θ|) * ‖w₁ - w₂‖`.
    have h1 : ‖(Complex.exp (Complex.I * (θ : ℂ)) - 1) * (Complex.exp (-w₁) - Complex.exp (-w₂))‖ ≤
        |θ| * r₂ * ‖w₁ - w₂‖ := by
      rw [norm_mul]
      have ha := norm_cexp_I_mul_sub_one_le θ
      have hb := norm_cexp_sub_cexp_le (-w₁) (-w₂)
      have hmax : Real.exp (max (-w₁).re (-w₂).re) ≤ r₂ := by
        rcases le_total (-w₁).re (-w₂).re with hle | hle
        · rw [max_eq_right hle]; simpa using norm_cexp_neg_le hw₂ hη₀_le
        · rw [max_eq_left hle]; simpa using norm_cexp_neg_le hw₁ hη₀_le
      have hsub : ‖-w₁ - -w₂‖ = ‖w₁ - w₂‖ := by rw [show -w₁ - -w₂ = -(w₁ - w₂) by ring, norm_neg]
      rw [hsub] at hb
      calc
        ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ * ‖Complex.exp (-w₁) - Complex.exp (-w₂)‖
          ≤ |θ| * (‖w₁ - w₂‖ * r₂) :=
            mul_le_mul ha (hb.trans (mul_le_mul_of_nonneg_left hmax (norm_nonneg _)))
              (norm_nonneg _) (abs_nonneg _)
        _ = |θ| * r₂ * ‖w₁ - w₂‖ := by ring
    have h2 : ‖(Complex.exp (-w₁) - Complex.exp (-w₂)) + (ρ₀ : ℂ) * (w₁ - w₂)‖ ≤
        η₀ * r₂ * ‖w₁ - w₂‖ := by
      have := norm_cexp_neg_mul_linear_rem (n := 1) hη₀_pos.le hη₀_le hw₁ hw₂
      simpa using this
    have hterm_le : ∀ n : ℕ,
        ‖(mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) *
            (Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
          (mNat n : ℂ) * ((Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
            (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂))‖ ≤
        ((|θ| + η₀) * ‖w₁ - w₂‖) * ((n : ℝ) ^ 2 * (mNat n : ℝ) * r₂ ^ n) := by
      intro n
      have ha1 := norm_mSeq_sub_mNat_le θ n
      have ha2 : ‖Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))‖ ≤
          (n : ℝ) * ‖w₁ - w₂‖ * r₂ ^ n := by
        have hlip := norm_cexp_sub_cexp_le (-((n : ℂ) * w₁)) (-((n : ℂ) * w₂))
        have hsub : ‖-((n : ℂ) * w₁) - -((n : ℂ) * w₂)‖ = (n : ℝ) * ‖w₁ - w₂‖ := by
          rw [show -((n : ℂ) * w₁) - -((n : ℂ) * w₂) = -(n : ℂ) * (w₁ - w₂) by ring,
            norm_mul, norm_neg, Complex.norm_natCast]
        rw [hsub] at hlip
        have hmax : Real.exp (max (-((n : ℂ) * w₁)).re (-((n : ℂ) * w₂)).re) ≤ r₂ ^ n := by
          have hb1 : Real.exp (-((n : ℂ) * w₁)).re ≤ r₂ ^ n := by
            rw [show (-((n : ℂ) * w₁)).re = (n : ℝ) * (-w₁.re) by simp, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (Real.exp_nonneg _) (norm_cexp_neg_le hw₁ hη₀_le) n
          have hb2 : Real.exp (-((n : ℂ) * w₂)).re ≤ r₂ ^ n := by
            rw [show (-((n : ℂ) * w₂)).re = (n : ℝ) * (-w₂.re) by simp, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (Real.exp_nonneg _) (norm_cexp_neg_le hw₂ hη₀_le) n
          rcases le_total (-((n : ℂ) * w₁)).re (-((n : ℂ) * w₂)).re with hle | hle
          · rwa [max_eq_right hle]
          · rwa [max_eq_left hle]
        exact hlip.trans (mul_le_mul_of_nonneg_left hmax (by positivity))
      have hb := norm_cexp_neg_mul_linear_rem (n := n) hη₀_pos.le hη₀_le hw₁ hw₂
      calc
        _ ≤ ‖(mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) *
              (Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂)))‖ +
            ‖(mNat n : ℂ) * ((Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
              (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂))‖ := norm_add_le _ _
        _ ≤ (|θ| * (n : ℝ) * (mNat n : ℝ)) * ((n : ℝ) * ‖w₁ - w₂‖ * r₂ ^ n) +
            (mNat n : ℝ) * (η₀ * (n : ℝ) ^ 2 * r₂ ^ n * ‖w₁ - w₂‖) := by
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          exact add_le_add (mul_le_mul ha1 ha2 (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
        _ = ((|θ| + η₀) * ‖w₁ - w₂‖) * ((n : ℝ) ^ 2 * (mNat n : ℝ) * r₂ ^ n) := by ring
    have htsum_norm : Summable fun n : ℕ =>
        ‖(mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) *
            (Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
          (mNat n : ℂ) * ((Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
            (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂))‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le (hM2.mul_left _)
    have h3 : ‖∑' n : ℕ, ((mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) *
          (Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
        (mNat n : ℂ) * ((Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
          (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂)))‖ ≤
        ((|θ| + η₀) * ‖w₁ - w₂‖) * ∑' n : ℕ, (n : ℝ) ^ 2 * (mNat n : ℝ) * r₂ ^ n := by
      calc
        _ ≤ ∑' n : ℕ, ‖(mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) *
              (Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
            (mNat n : ℂ) * ((Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
              (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂))‖ := norm_tsum_le_tsum_norm htsum_norm
        _ ≤ ∑' n : ℕ, ((|θ| + η₀) * ‖w₁ - w₂‖) * ((n : ℝ) ^ 2 * (mNat n : ℝ) * r₂ ^ n) :=
          htsum_norm.tsum_le_tsum hterm_le (hM2.mul_left _)
        _ = _ := tsum_mul_left
    have htot : ‖(Complex.exp (Complex.I * (θ : ℂ)) - 1) * (Complex.exp (-w₁) - Complex.exp (-w₂)) +
        ((Complex.exp (-w₁) - Complex.exp (-w₂)) + (ρ₀ : ℂ) * (w₁ - w₂)) +
        ∑' n : ℕ, ((mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) *
            (Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
          (mNat n : ℂ) * ((Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
            (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂)))‖ ≤
        (|θ| + η₀) * S2 * ‖w₁ - w₂‖ := by
      calc
        _ ≤ ‖(Complex.exp (Complex.I * (θ : ℂ)) - 1) * (Complex.exp (-w₁) - Complex.exp (-w₂))‖ +
            ‖(Complex.exp (-w₁) - Complex.exp (-w₂)) + (ρ₀ : ℂ) * (w₁ - w₂)‖ +
            ‖∑' n : ℕ, ((mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) *
                (Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
              (mNat n : ℂ) * ((Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
                (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂)))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ |θ| * r₂ * ‖w₁ - w₂‖ + η₀ * r₂ * ‖w₁ - w₂‖ +
            ((|θ| + η₀) * ‖w₁ - w₂‖) * ∑' n : ℕ, (n : ℝ) ^ 2 * (mNat n : ℝ) * r₂ ^ n :=
          add_le_add (add_le_add h1 h2) h3
        _ = (|θ| + η₀) * S2 * ‖w₁ - w₂‖ := by dsimp [S2]; ring
    have hη_bound : 4 * (|θ| + η₀) * S2 ≤ (1 / 2 : ℝ) * AVal := by
      have hle_a : η₀ ≤ AVal / (16 * S2) := min_le_right _ _
      have hmul : 16 * S2 * η₀ ≤ AVal := by
        have := (le_div_iff₀ (show (0 : ℝ) < 16 * S2 by positivity)).mp hle_a
        linarith
      nlinarith
    have hAp := AVal_pos
    calc
      AVal⁻¹ * (4 * ‖_‖) ≤ AVal⁻¹ * (4 * ((|θ| + η₀) * S2 * ‖w₁ - w₂‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htot (by norm_num)) (by positivity)
      _ = AVal⁻¹ * (4 * (|θ| + η₀) * S2) * ‖w₁ - w₂‖ := by ring
      _ ≤ AVal⁻¹ * ((1 / 2 : ℝ) * AVal) * ‖w₁ - w₂‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_bound (by positivity)) (norm_nonneg _)
      _ = (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by field_simp [AVal_pos.ne']
  · intro θ hθ
    have hθ_le : |θ| ≤ η₀ * AVal / (8 * S1) := hθ.trans (min_le_right _ _)
    have hsub : TMap θ (w₀ : ℂ) - (w₀ : ℂ) = (AVal : ℂ)⁻¹ * (ΦFun (w₀ : ℂ) θ - ΦFun (w₀ : ℂ) 0) := by
      unfold TMap; rw [ΦFun_at_zero]; ring
    rw [hsub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos AVal_pos]
    have hsθ := (summable_Φ_terms θ (Metric.mem_closedBall_self hη₀_pos.le) hη₀_le).of_norm
    have hs0 := (summable_Φ_terms 0 (Metric.mem_closedBall_self hη₀_pos.le) hη₀_le).of_norm
    have hΦ_diff : ΦFun (w₀ : ℂ) θ - ΦFun (w₀ : ℂ) 0 =
        4 * ((Complex.exp (Complex.I * (θ : ℂ)) - 1) * (ρ₀ : ℂ) +
          ∑' n : ℕ, (mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) * (ρ₀ : ℂ) ^ n) := by
      unfold ΦFun
      have hts : (∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * (w₀ : ℂ)))) -
          (∑' n : ℕ, mSeq (Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) n * Complex.exp (-((n : ℂ) * (w₀ : ℂ)))) =
          ∑' n : ℕ, (mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) * (ρ₀ : ℂ) ^ n := by
        rw [← hsθ.tsum_sub hs0]
        apply tsum_congr
        intro n
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mSeq_one_arg]
        rw [show -((n : ℂ) * (w₀ : ℂ)) = (n : ℂ) * (-(w₀ : ℂ)) by ring,
          Complex.exp_nat_mul, cexp_neg_w₀]
        ring
      have h1 : Complex.exp (Complex.I * (θ : ℂ) - (w₀ : ℂ)) - Complex.exp (Complex.I * ((0 : ℝ) : ℂ) - (w₀ : ℂ)) =
          (Complex.exp (Complex.I * (θ : ℂ)) - 1) * (ρ₀ : ℂ) := by
        rw [sub_eq_add_neg (Complex.I * (θ : ℂ)) (w₀ : ℂ), Complex.exp_add, cexp_neg_w₀]
        simp [cexp_neg_w₀]; ring
      linear_combination (4 : ℂ) * h1 + (4 : ℂ) * hts
    rw [hΦ_diff, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    have hterm : ∀ n : ℕ,
        ‖(mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) * (ρ₀ : ℂ) ^ n‖ ≤
        |θ| * ((n : ℝ) * (mNat n : ℝ) * r₂ ^ n) := by
      intro n
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ρ₀_pos]
      have h1 := norm_mSeq_sub_mNat_le θ n
      have h2 : ρ₀ ^ n ≤ r₂ ^ n := pow_le_pow_left₀ ρ₀_pos.le (by unfold r₂; linarith [ρ₀_pos]) n
      calc
        ‖mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)‖ * ρ₀ ^ n
          ≤ (|θ| * (n : ℝ) * (mNat n : ℝ)) * r₂ ^ n :=
            mul_le_mul h1 h2 (pow_nonneg ρ₀_pos.le n) (by positivity)
        _ = |θ| * ((n : ℝ) * (mNat n : ℝ) * r₂ ^ n) := by ring
    have htnorm : Summable fun n : ℕ =>
        ‖(mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) * (ρ₀ : ℂ) ^ n‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hM1.mul_left _)
    have hsum_le : ‖∑' n : ℕ, (mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) * (ρ₀ : ℂ) ^ n‖ ≤
        |θ| * ∑' n : ℕ, (n : ℝ) * (mNat n : ℝ) * r₂ ^ n := by
      calc
        _ ≤ ∑' n : ℕ, ‖(mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) * (ρ₀ : ℂ) ^ n‖ :=
          norm_tsum_le_tsum_norm htnorm
        _ ≤ ∑' n : ℕ, |θ| * ((n : ℝ) * (mNat n : ℝ) * r₂ ^ n) :=
          htnorm.tsum_le_tsum hterm (hM1.mul_left _)
        _ = _ := tsum_mul_left
    have hfirst : ‖(Complex.exp (Complex.I * (θ : ℂ)) - 1) * (ρ₀ : ℂ)‖ ≤ |θ| * r₂ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ρ₀_pos]
      exact mul_le_mul (norm_cexp_I_mul_sub_one_le θ) (by unfold r₂; linarith [ρ₀_pos])
        ρ₀_pos.le (abs_nonneg _)
    have hinner : ‖(Complex.exp (Complex.I * (θ : ℂ)) - 1) * (ρ₀ : ℂ) +
        ∑' n : ℕ, (mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) * (ρ₀ : ℂ) ^ n‖ ≤
        |θ| * S1 := by
      calc
        _ ≤ |θ| * r₂ + |θ| * ∑' n : ℕ, (n : ℝ) * (mNat n : ℝ) * r₂ ^ n :=
          (norm_add_le _ _).trans (add_le_add hfirst hsum_le)
        _ = |θ| * S1 := by dsimp [S1]; ring
    have hθ_bound : 4 * |θ| * S1 ≤ η₀ * AVal / 2 := by
      have := (le_div_iff₀ (show (0 : ℝ) < 8 * S1 by positivity)).mp hθ_le
      linarith
    have hAp := AVal_pos
    calc
      AVal⁻¹ * (4 * ‖_‖) ≤ AVal⁻¹ * (4 * (|θ| * S1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner (by norm_num)) (by positivity)
      _ = AVal⁻¹ * (4 * |θ| * S1) := by ring
      _ ≤ AVal⁻¹ * (η₀ * AVal / 2) := mul_le_mul_of_nonneg_left hθ_bound (by positivity)
      _ = η₀ / 2 := by field_simp [AVal_pos.ne']

/-- The fixed contraction parameters and the unique complex root `wRoot θ`. -/
def η₀ : ℝ := exists_contraction_params.choose
def δ₀ : ℝ := exists_contraction_params.choose_spec.choose

lemma η₀_pos : 0 < η₀ := exists_contraction_params.choose_spec.choose_spec.1
lemma η₀_le : η₀ ≤ 1 / 20 := exists_contraction_params.choose_spec.choose_spec.2.1
lemma δ₀_pos : 0 < δ₀ := exists_contraction_params.choose_spec.choose_spec.2.2.1

lemma TMap_lip {θ : ℝ} (hθ : |θ| ≤ δ₀) {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ Metric.closedBall (w₀ : ℂ) η₀) (hw₂ : w₂ ∈ Metric.closedBall (w₀ : ℂ) η₀) :
    ‖TMap θ w₁ - TMap θ w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ :=
  exists_contraction_params.choose_spec.choose_spec.2.2.2.1 θ hθ w₁ w₂ hw₁ hw₂

lemma TMap_center_le {θ : ℝ} (hθ : |θ| ≤ δ₀) :
    ‖TMap θ (w₀ : ℂ) - (w₀ : ℂ)‖ ≤ η₀ / 2 :=
  exists_contraction_params.choose_spec.choose_spec.2.2.2.2 θ hθ

lemma TMap_mapsTo {θ : ℝ} (hθ : |θ| ≤ δ₀) {w : ℂ}
    (hw : w ∈ Metric.closedBall (w₀ : ℂ) η₀) :
    TMap θ w ∈ Metric.closedBall (w₀ : ℂ) η₀ := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
  calc
    ‖TMap θ w - (w₀ : ℂ)‖ = ‖(TMap θ w - TMap θ (w₀ : ℂ)) + (TMap θ (w₀ : ℂ) - (w₀ : ℂ))‖ := by
      congr 1; ring
    _ ≤ ‖TMap θ w - TMap θ (w₀ : ℂ)‖ + ‖TMap θ (w₀ : ℂ) - (w₀ : ℂ)‖ := norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) * ‖w - (w₀ : ℂ)‖ + η₀ / 2 :=
      add_le_add (TMap_lip hθ (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw)
        (Metric.mem_closedBall_self η₀_pos.le)) (TMap_center_le hθ)
    _ ≤ (1 / 2 : ℝ) * η₀ + η₀ / 2 := by linarith
    _ = η₀ := by ring

def TMapBall (θ : ℝ) (hθ : |θ| ≤ δ₀) :
    Metric.closedBall (w₀ : ℂ) η₀ → Metric.closedBall (w₀ : ℂ) η₀ :=
  fun w => ⟨TMap θ w.1, TMap_mapsTo hθ w.2⟩

lemma TMapBall_contracting {θ : ℝ} (hθ : |θ| ≤ δ₀) :
    ContractingWith (1 / 2 : NNReal) (TMapBall θ hθ) := by
  refine ⟨by norm_num, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa [TMapBall, Subtype.dist_eq, dist_eq_norm] using TMap_lip hθ x.2 y.2

def wRoot (θ : ℝ) : ℂ :=
  if hθ : |θ| ≤ δ₀ then
    haveI : Nonempty (Metric.closedBall (w₀ : ℂ) η₀) := ⟨⟨(w₀ : ℂ), Metric.mem_closedBall_self η₀_pos.le⟩⟩
    haveI : CompleteSpace (Metric.closedBall (w₀ : ℂ) η₀) :=
      Metric.isClosed_closedBall.completeSpace_coe
    ((TMapBall_contracting hθ).fixedPoint (TMapBall θ hθ)).1
  else (w₀ : ℂ)

lemma wRoot_mem {θ : ℝ} (hθ : |θ| ≤ δ₀) : wRoot θ ∈ Metric.closedBall (w₀ : ℂ) η₀ := by
  unfold wRoot
  rw [dif_pos hθ]
  exact Subtype.coe_prop _

lemma ΦFun_wRoot {θ : ℝ} (hθ : |θ| ≤ δ₀) : ΦFun (wRoot θ) θ = 0 := by
  have hfix : TMap θ (wRoot θ) = wRoot θ := by
    unfold wRoot
    rw [dif_pos hθ]
    have : Nonempty (Metric.closedBall (w₀ : ℂ) η₀) := ⟨⟨(w₀ : ℂ), Metric.mem_closedBall_self η₀_pos.le⟩⟩
    have : CompleteSpace (Metric.closedBall (w₀ : ℂ) η₀) :=
      Metric.isClosed_closedBall.completeSpace_coe
    exact congrArg Subtype.val ((TMapBall_contracting hθ).fixedPoint_isFixedPt)
  unfold TMap at hfix
  have hA : (AVal : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr AVal_pos.ne')
  have h0 : (AVal : ℂ)⁻¹ * ΦFun (wRoot θ) θ = 0 := by linear_combination hfix
  exact (mul_eq_zero.mp h0).resolve_left hA

lemma wRoot_zero : wRoot 0 = (w₀ : ℂ) := by
  have h0 : |(0 : ℝ)| ≤ δ₀ := by simpa using δ₀_pos.le
  have hfix : TMap 0 (w₀ : ℂ) = (w₀ : ℂ) := by unfold TMap; rw [ΦFun_at_zero]; ring
  unfold wRoot
  rw [dif_pos h0]
  have : Nonempty (Metric.closedBall (w₀ : ℂ) η₀) := ⟨⟨(w₀ : ℂ), Metric.mem_closedBall_self η₀_pos.le⟩⟩
  have : CompleteSpace (Metric.closedBall (w₀ : ℂ) η₀) :=
    Metric.isClosed_closedBall.completeSpace_coe
  have huniq := (TMapBall_contracting h0).fixedPoint_unique
    (x := ⟨(w₀ : ℂ), Metric.mem_closedBall_self η₀_pos.le⟩) (by
      show TMapBall 0 h0 ⟨(w₀ : ℂ), _⟩ = ⟨(w₀ : ℂ), _⟩
      exact Subtype.ext hfix)
  exact (congrArg Subtype.val huniq).symm

/-- Quadratic Taylor approximation `wApprox θ = w₀ + I * μVal * θ - (σSqVal / 2) * θ^2`. -/
def wApprox (θ : ℝ) : ℂ :=
  (w₀ : ℂ) + Complex.I * (μVal : ℂ) * (θ : ℂ) - ((σSqVal / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2

lemma wRoot_taylor_cubic :
    ∃ δ₁ K₃ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧ 0 ≤ K₃ ∧
      ∀ θ : ℝ, |θ| ≤ δ₁ → ‖wRoot θ - wApprox θ‖ ≤ K₃ * |θ| ^ 3 := by
  have hρ := ρ₀_pos
  have hr2p := r₂_pos
  have hAp := AVal_pos
  have hμp := μVal_pos
  have hσp := σSqVal_pos
  set M_c : ℝ := 1 + μVal + σSqVal / 2
  have hMc_pos : 0 < M_c := by dsimp [M_c]; linarith
  set δ₁ : ℝ := min δ₀ (min 1 (min (η₀ / (2 * M_c)) (1 / (20 * M_c))))
  have hδ₁_pos : 0 < δ₁ := by
    refine lt_min δ₀_pos (lt_min zero_lt_one (lt_min ?_ ?_))
    · exact div_pos η₀_pos (by positivity)
    · exact div_pos zero_lt_one (by positivity)
  have hδ₁_le : δ₁ ≤ δ₀ := min_le_left _ _
  have hM3 := summable_poly_mNat 3 r₂_pos.le r₂_lt_sqrt_ρ₀
  have hM2 := summable_poly_mNat 2 r₂_pos.le r₂_lt_sqrt_ρ₀
  set E_c : ℝ := M_c ^ 3 + (1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2
  have hEc_nn : 0 ≤ E_c := by dsimp [E_c]; positivity
  set K₃ : ℝ := 8 * AVal⁻¹ * E_c * (r₂ + ∑' n : ℕ, (n : ℝ) ^ 3 * (mNat n : ℝ) * r₂ ^ n)
  have hK3_nn : 0 ≤ K₃ := by
    dsimp [K₃]
    have hnn : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ 3 * (mNat n : ℝ) * r₂ ^ n := tsum_nonneg fun _ => by positivity
    positivity
  refine ⟨δ₁, K₃, hδ₁_pos, hδ₁_le, hK3_nn, ?_⟩
  intro θ hθ
  have hθ_δ₀ : |θ| ≤ δ₀ := hθ.trans hδ₁_le
  have hθ_1 : |θ| ≤ 1 := hθ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθ_η : |θ| ≤ η₀ / (2 * M_c) :=
    hθ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hθ_20 : |θ| ≤ 1 / (20 * M_c) :=
    hθ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have happrox_mem : wApprox θ ∈ Metric.closedBall (w₀ : ℂ) η₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : wApprox θ - (w₀ : ℂ) =
        Complex.I * (μVal : ℂ) * (θ : ℂ) - ((σSqVal / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2 := by
      unfold wApprox; ring
    rw [hsub]
    calc
      ‖Complex.I * (μVal : ℂ) * (θ : ℂ) - ((σSqVal / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2‖
        ≤ ‖Complex.I * (μVal : ℂ) * (θ : ℂ)‖ + ‖((σSqVal / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2‖ :=
          norm_sub_le _ _
      _ = μVal * |θ| + (σSqVal / 2) * |θ| ^ 2 := by
        simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos μVal_pos, abs_of_pos (half_pos σSqVal_pos)]
      _ ≤ M_c * |θ| := by
        have hsq : |θ| ^ 2 ≤ |θ| := by nlinarith [abs_nonneg θ]
        dsimp [M_c]; nlinarith [abs_nonneg θ, σSqVal_pos]
      _ ≤ η₀ := by
        have := (le_div_iff₀ (show (0 : ℝ) < 2 * M_c by positivity)).mp hθ_η
        linarith [η₀_pos]
  -- By the contraction property, `‖wRoot θ - wApprox θ‖ ≤ 2 * AVal⁻¹ * ‖ΦFun (wApprox θ) θ‖`.
  have hcontr : ‖wRoot θ - wApprox θ‖ ≤ 2 * AVal⁻¹ * ‖ΦFun (wApprox θ) θ‖ := by
    have : Nonempty (Metric.closedBall (w₀ : ℂ) η₀) := ⟨⟨(w₀ : ℂ), Metric.mem_closedBall_self η₀_pos.le⟩⟩
    have : CompleteSpace (Metric.closedBall (w₀ : ℂ) η₀) :=
      Metric.isClosed_closedBall.completeSpace_coe
    have hdist := (TMapBall_contracting hθ_δ₀).dist_fixedPoint_le ⟨wApprox θ, happrox_mem⟩
    have h1 : ‖wRoot θ - wApprox θ‖ =
        dist (⟨wApprox θ, happrox_mem⟩ : Metric.closedBall (w₀ : ℂ) η₀)
          ((TMapBall_contracting hθ_δ₀).fixedPoint (TMapBall θ hθ_δ₀)) := by
      rw [Subtype.dist_eq, dist_comm, dist_eq_norm]
      unfold wRoot; rw [dif_pos hθ_δ₀]
    rw [h1]
    have h2 : dist (⟨wApprox θ, happrox_mem⟩ : Metric.closedBall (w₀ : ℂ) η₀)
        (TMapBall θ hθ_δ₀ ⟨wApprox θ, happrox_mem⟩) = AVal⁻¹ * ‖ΦFun (wApprox θ) θ‖ := by
      rw [Subtype.dist_eq, dist_eq_norm]
      dsimp [TMapBall, TMap]
      rw [show wApprox θ - (wApprox θ + (AVal : ℂ)⁻¹ * ΦFun (wApprox θ) θ) =
        -((AVal : ℂ)⁻¹ * ΦFun (wApprox θ) θ) by ring, norm_neg, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos AVal_pos]
    rw [h2] at hdist
    have hden : (1 - ((1 / 2 : NNReal) : ℝ)) = 1 / 2 := by norm_num
    rw [hden] at hdist
    linarith
  -- Helper: bound the cubic remainder of `e^{I * k * θ - n * (wApprox θ - w₀)}`.
  have hrem_single : ∀ (n k : ℕ), k ≤ n →
      ‖Complex.exp (Complex.I * ((k : ℝ) - (n : ℝ) * μVal : ℝ) * (θ : ℂ) +
          (((n : ℝ) * (σSqVal / 2) : ℝ) : ℂ) * (θ : ℂ) ^ 2) -
        (1 + Complex.I * ((k : ℝ) - (n : ℝ) * μVal : ℝ) * (θ : ℂ) +
          ((((n : ℝ) * σSqVal - ((k : ℝ) - (n : ℝ) * μVal) ^ 2) / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2)‖ *
        ρ₀ ^ n ≤ E_c * |θ| ^ 3 * ((n : ℝ) ^ 3 * r₂ ^ n) := by
    intro n k hkn
    set a : ℝ := (k : ℝ) - (n : ℝ) * μVal
    set b : ℝ := (n : ℝ) * (σSqVal / 2)
    set z : ℂ := Complex.I * (a : ℂ) * (θ : ℂ) + (b : ℂ) * (θ : ℂ) ^ 2
    have ha_le : |a| ≤ (1 + μVal) * (n : ℝ) := by
      dsimp [a]
      calc
        |(k : ℝ) - (n : ℝ) * μVal| ≤ |(k : ℝ)| + |(n : ℝ) * μVal| := abs_sub _ _
        _ = (k : ℝ) + (n : ℝ) * μVal := by
          rw [abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_pos μVal_pos]
        _ ≤ (n : ℝ) + (n : ℝ) * μVal := by
          have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
          linarith
        _ = (1 + μVal) * (n : ℝ) := by ring
    have hz_le : ‖z‖ ≤ M_c * (n : ℝ) * |θ| := by
      dsimp [z]
      calc
        ‖Complex.I * (a : ℂ) * (θ : ℂ) + (b : ℂ) * (θ : ℂ) ^ 2‖
          ≤ ‖Complex.I * (a : ℂ) * (θ : ℂ)‖ + ‖(b : ℂ) * (θ : ℂ) ^ 2‖ := norm_add_le _ _
        _ = |a| * |θ| + b * |θ| ^ 2 := by
          have hb_nn : 0 ≤ b := by dsimp [b]; positivity
          simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hb_nn]
        _ ≤ (1 + μVal) * (n : ℝ) * |θ| + (n : ℝ) * (σSqVal / 2) * |θ| := by
          have hsq : |θ| ^ 2 ≤ |θ| := by nlinarith [abs_nonneg θ]
          have h1 : |a| * |θ| ≤ (1 + μVal) * (n : ℝ) * |θ| :=
            mul_le_mul_of_nonneg_right ha_le (abs_nonneg θ)
          have h2 : b * |θ| ^ 2 ≤ (n : ℝ) * (σSqVal / 2) * |θ| := by
            dsimp [b]
            exact mul_le_mul_of_nonneg_left hsq (by positivity)
          linarith
        _ = M_c * (n : ℝ) * |θ| := by dsimp [M_c]; ring
    have hsplit_z :
        (1 + z + z ^ 2 / 2) -
        (1 + Complex.I * (a : ℂ) * (θ : ℂ) +
          ((((n : ℝ) * σSqVal - a ^ 2) / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) =
        Complex.I * (a : ℂ) * (b : ℂ) * (θ : ℂ) ^ 3 + ((b : ℂ) ^ 2 / 2) * (θ : ℂ) ^ 4 := by
      dsimp [z, b]; push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination ((a : ℂ) ^ 2 * (θ : ℂ) ^ 2 / 2) * hI2
    have hpoly_le : ‖(1 + z + z ^ 2 / 2) -
        (1 + Complex.I * (a : ℂ) * (θ : ℂ) +
          ((((n : ℝ) * σSqVal - a ^ 2) / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2)‖ ≤
        ((1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2) * (n : ℝ) ^ 2 * |θ| ^ 3 := by
      rw [hsplit_z]
      have hb_nn : 0 ≤ b := by dsimp [b]; positivity
      have h43 : |θ| ^ 4 ≤ |θ| ^ 3 := by
        rw [show |θ| ^ 4 = |θ| ^ 3 * |θ| by ring]
        exact mul_le_of_le_one_right (by positivity) hθ_1
      calc
        ‖Complex.I * (a : ℂ) * (b : ℂ) * (θ : ℂ) ^ 3 + ((b : ℂ) ^ 2 / 2) * (θ : ℂ) ^ 4‖
          ≤ ‖Complex.I * (a : ℂ) * (b : ℂ) * (θ : ℂ) ^ 3‖ + ‖((b : ℂ) ^ 2 / 2) * (θ : ℂ) ^ 4‖ :=
            norm_add_le _ _
        _ = |a| * b * |θ| ^ 3 + (b ^ 2 / 2) * |θ| ^ 4 := by
          simp only [norm_mul, norm_pow, norm_div, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hb_nn, show ‖(2 : ℂ)‖ = 2 by norm_num]
        _ ≤ ((1 + μVal) * (n : ℝ)) * ((n : ℝ) * (σSqVal / 2)) * |θ| ^ 3 +
            (((n : ℝ) * (σSqVal / 2)) ^ 2 / 2) * |θ| ^ 3 := by
          dsimp [b]
          have h1 : |a| * ((n : ℝ) * (σSqVal / 2)) * |θ| ^ 3 ≤
              ((1 + μVal) * (n : ℝ)) * ((n : ℝ) * (σSqVal / 2)) * |θ| ^ 3 := by
            gcongr
          have h2 : (((n : ℝ) * (σSqVal / 2)) ^ 2 / 2) * |θ| ^ 4 ≤
              (((n : ℝ) * (σSqVal / 2)) ^ 2 / 2) * |θ| ^ 3 := by
            gcongr
          linarith
        _ = ((1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2) * (n : ℝ) ^ 2 * |θ| ^ 3 := by ring
    have hexp_bound : Real.exp ‖z‖ * ρ₀ ^ n ≤ r₂ ^ n := by
      have h1 : ‖z‖ ≤ (n : ℝ) * (1 / 20 : ℝ) := by
        have := (le_div_iff₀ (show (0 : ℝ) < 20 * M_c by positivity)).mp hθ_20
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : Real.exp (1 / 20 : ℝ) ≤ 11 / 10 := by
        have hb := Real.exp_bound (x := (1 / 20 : ℝ)) (n := 2) (by norm_num) (by norm_num)
        rw [Finset.sum_range_succ, Finset.sum_range_one] at hb
        simp only [pow_zero, Nat.factorial, div_one, pow_one, Nat.cast_one] at hb
        norm_num at hb
        linarith [(abs_le.mp hb).2]
      calc
        Real.exp ‖z‖ * ρ₀ ^ n ≤ Real.exp ((n : ℝ) * (1 / 20 : ℝ)) * ρ₀ ^ n :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) (by positivity)
        _ = (Real.exp (1 / 20 : ℝ) * ρ₀) ^ n := by rw [Real.exp_nat_mul, mul_pow]
        _ ≤ ((11 / 10 : ℝ) * ρ₀) ^ n :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h2 ρ₀_pos.le) n
        _ = r₂ ^ n := rfl
    have htri : ‖Complex.exp z -
        (1 + Complex.I * (a : ℂ) * (θ : ℂ) +
          ((((n : ℝ) * σSqVal - a ^ 2) / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2)‖ ≤
        ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ +
        ‖(1 + z + z ^ 2 / 2) -
          (1 + Complex.I * (a : ℂ) * (θ : ℂ) +
            ((((n : ℝ) * σSqVal - a ^ 2) / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2)‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub (Complex.exp z) (1 + z + z ^ 2 / 2) _
    have hz3 : ‖z‖ ^ 3 ≤ M_c ^ 3 * (n : ℝ) ^ 3 * |θ| ^ 3 := by
      have := pow_le_pow_left₀ (norm_nonneg z) hz_le 3
      simpa [mul_pow] using this
    have hρ_le_r2 : ρ₀ ^ n ≤ r₂ ^ n :=
      pow_le_pow_left₀ ρ₀_pos.le (by unfold r₂; linarith [ρ₀_pos]) n
    have hn2_le_n3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
      cases n with
      | zero => simp
      | succ m =>
        have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith [sq_nonneg ((m + 1 : ℕ) : ℝ)]
    calc
      ‖Complex.exp z - _‖ * ρ₀ ^ n
        ≤ (‖z‖ ^ 3 * Real.exp ‖z‖ +
            ((1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2) * (n : ℝ) ^ 2 * |θ| ^ 3) * ρ₀ ^ n := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact htri.trans (add_le_add (norm_cexp_sub_quad_le z) hpoly_le)
      _ = ‖z‖ ^ 3 * (Real.exp ‖z‖ * ρ₀ ^ n) +
          ((1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2) * (n : ℝ) ^ 2 * |θ| ^ 3 * ρ₀ ^ n := by ring
      _ ≤ (M_c ^ 3 * (n : ℝ) ^ 3 * |θ| ^ 3) * r₂ ^ n +
          ((1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2) * (n : ℝ) ^ 3 * |θ| ^ 3 * r₂ ^ n := by
        apply add_le_add
        · exact mul_le_mul hz3 hexp_bound (by positivity) (by positivity)
        · have h1 : (n : ℝ) ^ 2 * ρ₀ ^ n ≤ (n : ℝ) ^ 3 * r₂ ^ n :=
            mul_le_mul hn2_le_n3 hρ_le_r2 (by positivity) (by positivity)
          have hcoef : 0 ≤ ((1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2) * |θ| ^ 3 := by
            positivity
          calc
            ((1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2) * (n : ℝ) ^ 2 * |θ| ^ 3 * ρ₀ ^ n
              = (((1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2) * |θ| ^ 3) * ((n : ℝ) ^ 2 * ρ₀ ^ n) := by ring
            _ ≤ (((1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2) * |θ| ^ 3) * ((n : ℝ) ^ 3 * r₂ ^ n) :=
                mul_le_mul_of_nonneg_left h1 hcoef
            _ = ((1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2) * (n : ℝ) ^ 3 * |θ| ^ 3 * r₂ ^ n := by ring
      _ = E_c * |θ| ^ 3 * ((n : ℝ) ^ 3 * r₂ ^ n) := by dsimp [E_c]; ring
  -- Now express `ΦFun (wApprox θ) θ` as 4 times the sum of those cubic remainders!
  have hΦ_bound : ‖ΦFun (wApprox θ) θ‖ ≤
      4 * (E_c * |θ| ^ 3 * (r₂ + ∑' n : ℕ, (n : ℝ) ^ 3 * (mNat n : ℝ) * r₂ ^ n)) := by
    let rem (n k : ℕ) : ℂ :=
      (Complex.exp (Complex.I * ((k : ℝ) - (n : ℝ) * μVal : ℝ) * (θ : ℂ) +
          (((n : ℝ) * (σSqVal / 2) : ℝ) : ℂ) * (θ : ℂ) ^ 2) -
        (1 + Complex.I * ((k : ℝ) - (n : ℝ) * μVal : ℝ) * (θ : ℂ) +
          ((((n : ℝ) * σSqVal - ((k : ℝ) - (n : ℝ) * μVal) ^ 2) / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2)) *
        (ρ₀ : ℂ) ^ n
    have hrem_norm : ∀ (n k : ℕ), k ≤ n →
        ‖rem n k‖ ≤ E_c * |θ| ^ 3 * ((n : ℝ) ^ 3 * r₂ ^ n) := by
      intro n k hkn
      dsimp [rem]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ρ₀_pos]
      exact hrem_single n k hkn
    have hΦ_eq : ΦFun (wApprox θ) θ =
        4 * (rem 1 1 + ∑' n : ℕ, ∑ p ∈ mulPairs n, rem n (leaves p.1 + leaves p.2)) := by
      have hM0_ρ : Summable fun n : ℕ => (mNat n : ℝ) * ρ₀ ^ n := by
        simpa using summable_poly_mNat 0 ρ₀_pos.le ρ₀_lt_sqrt_ρ₀
      have hM1_ρ : Summable fun n : ℕ => (n : ℝ) * (mNat n : ℝ) * ρ₀ ^ n := by
        simpa [pow_one] using summable_poly_mNat 1 ρ₀_pos.le ρ₀_lt_sqrt_ρ₀
      let c0 (n : ℕ) : ℝ := (mNat n : ℝ) * ρ₀ ^ n
      let c1 (n : ℕ) : ℝ := ((mlNat n : ℝ) - (n : ℝ) * (mNat n : ℝ) * μVal) * ρ₀ ^ n
      let c2 (n : ℕ) : ℝ :=
        ((n : ℝ) * (mNat n : ℝ) * σSqVal -
          ∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal) ^ 2) * ρ₀ ^ n
      have hs_exp := (summable_Φ_terms θ happrox_mem η₀_le).of_norm
      have hs_c0 : Summable fun n : ℕ => (c0 n : ℂ) := Complex.ofRealCLM.summable hM0_ρ
      have hs_c1_real : Summable c1 := by
        have h1 := summable_mlNat_at_r ρ₀_pos.le ρ₀_lt_sqrt_ρ₀
        have h2 := hM1_ρ.mul_right μVal
        exact (h1.sub h2).congr fun n => by dsimp [c1]; ring
      have hs_c1 : Summable fun n : ℕ => Complex.I * (θ : ℂ) * (c1 n : ℂ) :=
        (Complex.ofRealCLM.summable hs_c1_real).mul_left _
      have hs_c2_real : Summable c2 := by
        have h1 := hM1_ρ.mul_right σSqVal
        have h2 := summable_var_terms
        exact (h1.sub h2).congr fun n => by dsimp [c2]; ring
      have hs_c2 : Summable fun n : ℕ => ((θ : ℂ) ^ 2 / 2) * (c2 n : ℂ) :=
        (Complex.ofRealCLM.summable hs_c2_real).mul_left _
      have hterm_id : ∀ n : ℕ,
          (∑ p ∈ mulPairs n, rem n (leaves p.1 + leaves p.2)) =
          mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * wApprox θ)) -
          (c0 n : ℂ) - Complex.I * (θ : ℂ) * (c1 n : ℂ) - ((θ : ℂ) ^ 2 / 2) * (c2 n : ℂ) := by
        intro n
        dsimp [rem, c0, c1, c2]
        rw [← Finset.sum_mul]
        have h1 : (∑ p ∈ mulPairs n,
            Complex.exp (Complex.I * (((leaves p.1 + leaves p.2 : ℕ) : ℝ) - (n : ℝ) * μVal : ℝ) * (θ : ℂ) +
              (((n : ℝ) * (σSqVal / 2) : ℝ) : ℂ) * (θ : ℂ) ^ 2)) * (ρ₀ : ℂ) ^ n =
            mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * wApprox θ)) := by
          unfold mSeq
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro p _
          rw [← Complex.exp_nat_mul, ← cexp_neg_w₀, ← Complex.exp_nat_mul, ← Complex.exp_add,
            ← Complex.exp_add]
          congr 1
          unfold wApprox; push_cast; ring
        have h2 : (∑ p ∈ mulPairs n, (1 : ℂ)) = (mNat n : ℂ) := by simp [mNat]
        have h3 : (∑ p ∈ mulPairs n,
            Complex.I * (((leaves p.1 + leaves p.2 : ℕ) : ℝ) - (n : ℝ) * μVal : ℝ) * (θ : ℂ)) =
            Complex.I * (θ : ℂ) * ((mlNat n : ℂ) - (n : ℂ) * (mNat n : ℂ) * (μVal : ℂ)) := by
          have hml : (∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℕ) : ℂ)) = (mlNat n : ℂ) := by
            unfold mlNat; push_cast; rfl
          have hterm3 : ∀ p : Formula × Formula,
              Complex.I * (((leaves p.1 + leaves p.2 : ℕ) : ℝ) - (n : ℝ) * μVal : ℝ) * (θ : ℂ) =
              Complex.I * (θ : ℂ) * (((leaves p.1 + leaves p.2 : ℕ) : ℂ) - (n : ℂ) * (μVal : ℂ)) := by
            intro p; push_cast; ring
          rw [Finset.sum_congr rfl (fun p _ => hterm3 p), ← Finset.mul_sum,
            Finset.sum_sub_distrib, hml, Finset.sum_const, nsmul_eq_mul]
          unfold mNat; ring
        have h4 : (∑ p ∈ mulPairs n,
            ((((n : ℝ) * σSqVal - (((leaves p.1 + leaves p.2 : ℕ) : ℝ) - (n : ℝ) * μVal) ^ 2) / 2 : ℝ) : ℂ) *
              (θ : ℂ) ^ 2) =
            ((θ : ℂ) ^ 2 / 2) *
              ((((n : ℝ) * (mNat n : ℝ) * σSqVal -
                ∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal) ^ 2) : ℝ) : ℂ) := by
          rw [← Finset.sum_mul]
          have hs4 : (∑ p ∈ mulPairs n,
              ((((n : ℝ) * σSqVal - (((leaves p.1 + leaves p.2 : ℕ) : ℝ) - (n : ℝ) * μVal) ^ 2) / 2 : ℝ) : ℂ)) =
              (((((n : ℝ) * (mNat n : ℝ) * σSqVal -
                ∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal) ^ 2) / 2) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_sum]
            congr 1
            rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
            unfold mNat; push_cast; ring
          rw [hs4, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          sub_mul, add_mul, add_mul, h1, h2, h3, h4]
        simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_natCast]
        ring
      have hts_rem : (∑' n : ℕ, ∑ p ∈ mulPairs n, rem n (leaves p.1 + leaves p.2)) =
          (∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * wApprox θ))) -
          (∑' n : ℕ, (c0 n : ℂ)) -
          (∑' n : ℕ, Complex.I * (θ : ℂ) * (c1 n : ℂ)) -
          (∑' n : ℕ, ((θ : ℂ) ^ 2 / 2) * (c2 n : ℂ)) := by
        rw [tsum_congr hterm_id,
          ((hs_exp.sub hs_c0).sub hs_c1).tsum_sub hs_c2,
          (hs_exp.sub hs_c0).tsum_sub hs_c1,
          hs_exp.tsum_sub hs_c0]
      have hrem1 : rem 1 1 =
          Complex.exp (Complex.I * (θ : ℂ) - wApprox θ) - (ρ₀ : ℂ) -
          Complex.I * (θ : ℂ) * ((((1 : ℝ) - μVal) * ρ₀ : ℝ) : ℂ) -
          ((θ : ℂ) ^ 2 / 2) * (((σSqVal - (1 - μVal) ^ 2) * ρ₀ : ℝ) : ℂ) := by
        dsimp [rem]
        simp only [Nat.cast_one]
        have hexp : Complex.exp (Complex.I * ((1 : ℝ) - (1 : ℝ) * μVal : ℝ) * (θ : ℂ) +
            (((1 : ℝ) * (σSqVal / 2) : ℝ) : ℂ) * (θ : ℂ) ^ 2) * (ρ₀ : ℂ) ^ 1 =
            Complex.exp (Complex.I * (θ : ℂ) - wApprox θ) := by
          rw [pow_one, ← cexp_neg_w₀, ← Complex.exp_add]
          congr 1; unfold wApprox; push_cast; ring
        rw [sub_mul, hexp]
        simp only [pow_one, Complex.ofReal_mul, Complex.ofReal_sub,
          Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
        ring
      -- Zero cancellations for `θ^0`, `θ^1`, `θ^2`:
      have hc0_zero : 4 * ((ρ₀ : ℂ) + ∑' n : ℕ, (c0 n : ℂ)) = 1 := by
        rw [← Complex.ofReal_tsum, ← Complex.ofReal_add,
          show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul]
        dsimp [c0]
        rw [eq_four_mul_ρ₀_add_M, Complex.ofReal_one]
      have hc1_zero : ((((1 : ℝ) - μVal) * ρ₀ : ℝ) : ℂ) + ∑' n : ℕ, (c1 n : ℂ) = 0 := by
        rw [← Complex.ofReal_tsum, ← Complex.ofReal_add, ← Complex.ofReal_zero]
        congr 1
        have h1 := summable_mlNat_at_r ρ₀_pos.le ρ₀_lt_sqrt_ρ₀
        have h2 := hM1_ρ.mul_right μVal
        have heq : (∑' n : ℕ, c1 n) =
            (∑' n : ℕ, (mlNat n : ℝ) * ρ₀ ^ n) - μVal * ∑' n : ℕ, (n : ℝ) * (mNat n : ℝ) * ρ₀ ^ n := by
          rw [tsum_congr (fun n => by dsimp [c1]; ring : ∀ n, c1 n =
            (mlNat n : ℝ) * ρ₀ ^ n - (n : ℝ) * (mNat n : ℝ) * ρ₀ ^ n * μVal),
            h1.tsum_sub h2, tsum_mul_right, mul_comm]
        rw [heq]
        have hμ : μVal * AVal = BVal := div_mul_cancel₀ BVal AVal_pos.ne'
        unfold AVal BVal at hμ
        linarith
      have hc2_zero : (((σSqVal - (1 - μVal) ^ 2) * ρ₀ : ℝ) : ℂ) + ∑' n : ℕ, (c2 n : ℂ) = 0 := by
        rw [← Complex.ofReal_tsum, ← Complex.ofReal_add, ← Complex.ofReal_zero]
        congr 1
        have h1 := hM1_ρ.mul_right σSqVal
        have h2 := summable_var_terms
        have heq : (∑' n : ℕ, c2 n) =
            σSqVal * (∑' n : ℕ, (n : ℝ) * (mNat n : ℝ) * ρ₀ ^ n) -
            ∑' n : ℕ, (∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal) ^ 2) * ρ₀ ^ n := by
          rw [tsum_congr (fun n => by dsimp [c2]; ring : ∀ n, c2 n =
            (n : ℝ) * (mNat n : ℝ) * ρ₀ ^ n * σSqVal -
            (∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal) ^ 2) * ρ₀ ^ n),
            h1.tsum_sub h2, tsum_mul_right, mul_comm]
        rw [heq]
        have hσ : σSqVal * AVal = CVal := div_mul_cancel₀ CVal AVal_pos.ne'
        unfold AVal CVal at hσ
        linarith
      rw [hrem1, hts_rem, tsum_mul_left, tsum_mul_left]
      unfold ΦFun
      linear_combination hc0_zero + (4 : ℂ) * (Complex.I * (θ : ℂ)) * hc1_zero +
        (4 : ℂ) * ((θ : ℂ) ^ 2 / 2) * hc2_zero
    rw [hΦ_eq, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    have hrem1_le : ‖rem 1 1‖ ≤ E_c * |θ| ^ 3 * r₂ := by
      simpa using hrem_norm 1 1 le_rfl
    have hremn_le : ∀ n : ℕ, ‖∑ p ∈ mulPairs n, rem n (leaves p.1 + leaves p.2)‖ ≤
        (E_c * |θ| ^ 3) * ((n : ℝ) ^ 3 * (mNat n : ℝ) * r₂ ^ n) := by
      intro n
      calc
        ‖∑ p ∈ mulPairs n, rem n (leaves p.1 + leaves p.2)‖
          ≤ ∑ p ∈ mulPairs n, ‖rem n (leaves p.1 + leaves p.2)‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ mulPairs n, (E_c * |θ| ^ 3 * ((n : ℝ) ^ 3 * r₂ ^ n)) :=
          Finset.sum_le_sum fun p hp => hrem_norm n _ (mulPairs_leaves_le hp)
        _ = ((mulPairs n).card : ℝ) * (E_c * |θ| ^ 3 * ((n : ℝ) ^ 3 * r₂ ^ n)) := by simp
        _ = (E_c * |θ| ^ 3) * ((n : ℝ) ^ 3 * (mNat n : ℝ) * r₂ ^ n) := by unfold mNat; ring
    have hts_norm : Summable fun n : ℕ => ‖∑ p ∈ mulPairs n, rem n (leaves p.1 + leaves p.2)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hremn_le (hM3.mul_left _)
    have hsum_le : ‖∑' n : ℕ, ∑ p ∈ mulPairs n, rem n (leaves p.1 + leaves p.2)‖ ≤
        (E_c * |θ| ^ 3) * ∑' n : ℕ, (n : ℝ) ^ 3 * (mNat n : ℝ) * r₂ ^ n := by
      calc
        _ ≤ ∑' n : ℕ, ‖∑ p ∈ mulPairs n, rem n (leaves p.1 + leaves p.2)‖ :=
          norm_tsum_le_tsum_norm hts_norm
        _ ≤ ∑' n : ℕ, (E_c * |θ| ^ 3) * ((n : ℝ) ^ 3 * (mNat n : ℝ) * r₂ ^ n) :=
          hts_norm.tsum_le_tsum hremn_le (hM3.mul_left _)
        _ = _ := tsum_mul_left
    calc
      4 * ‖rem 1 1 + ∑' n : ℕ, ∑ p ∈ mulPairs n, rem n (leaves p.1 + leaves p.2)‖
        ≤ 4 * (E_c * |θ| ^ 3 * r₂ +
            (E_c * |θ| ^ 3) * ∑' n : ℕ, (n : ℝ) ^ 3 * (mNat n : ℝ) * r₂ ^ n) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hrem1_le hsum_le)) (by norm_num)
      _ = 4 * (E_c * |θ| ^ 3 * (r₂ + ∑' n : ℕ, (n : ℝ) ^ 3 * (mNat n : ℝ) * r₂ ^ n)) := by ring
  calc
    ‖wRoot θ - wApprox θ‖ ≤ 2 * AVal⁻¹ * ‖ΦFun (wApprox θ) θ‖ := hcontr
    _ ≤ 2 * AVal⁻¹ * (4 * (E_c * |θ| ^ 3 * (r₂ + ∑' n : ℕ, (n : ℝ) ^ 3 * (mNat n : ℝ) * r₂ ^ n))) :=
      mul_le_mul_of_nonneg_left hΦ_bound (by positivity)
    _ = K₃ * |θ| ^ 3 := by dsimp [K₃]; ring

/- ### Section 4: Binomial series, uniform `ℓ¹_{r₁}` factorization, and square root `SSeries θ` -/

def cCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((2 * (n : ℝ) - 1) / (2 * ((n : ℝ) + 1))) * cCoeff n

def dCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) * dCoeff n

lemma cCoeff_neg {n : ℕ} (hn : 1 ≤ n) : cCoeff n < 0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp only [cCoeff]; norm_num
    | succ m =>
      have hm : cCoeff (m + 1) < 0 := ih (by omega)
      simp only [cCoeff]
      have hpos : 0 < (2 * ((m + 1 : ℕ) : ℝ) - 1) / (2 * (((m + 1 : ℕ) : ℝ) + 1)) := by
        apply div_pos <;> push_cast <;> linarith
      exact mul_neg_of_pos_of_neg hpos hm

lemma abs_cCoeff_le_one (n : ℕ) : |cCoeff n| ≤ 1 := by
  induction n with
  | zero => simp [cCoeff]
  | succ k ih =>
    rw [cCoeff, abs_mul]
    have hfac : |(2 * (k : ℝ) - 1) / (2 * ((k : ℝ) + 1))| ≤ 1 := by
      rw [abs_le]
      have hd : 0 < 2 * ((k : ℝ) + 1) := by positivity
      constructor
      · rw [le_div_iff₀ hd]; linarith
      · rw [div_le_iff₀ hd]; linarith
    calc
      |(2 * (k : ℝ) - 1) / (2 * ((k : ℝ) + 1))| * |cCoeff k| ≤ 1 * 1 :=
        mul_le_mul hfac ih (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma dCoeff_nonneg (n : ℕ) : 0 ≤ dCoeff n := by
  induction n with
  | zero => simp [dCoeff]
  | succ k ih => rw [dCoeff]; exact mul_nonneg (by positivity) ih

lemma dCoeff_pos (n : ℕ) : 0 < dCoeff n := by
  induction n with
  | zero => simp [dCoeff]
  | succ k ih => rw [dCoeff]; exact mul_pos (by positivity) ih

lemma dCoeff_le_one (n : ℕ) : dCoeff n ≤ 1 := by
  induction n with
  | zero => simp [dCoeff]
  | succ k ih =>
    rw [dCoeff]
    have hfac : (2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc
      (2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) * dCoeff k ≤ 1 * 1 :=
        mul_le_mul hfac ih (dCoeff_nonneg k) zero_le_one
      _ = 1 := one_mul 1

lemma dCoeff_eq_mul_neg_cCoeff {n : ℕ} (hn : 1 ≤ n) :
    dCoeff n = (2 * (n : ℝ) - 1) * (-cCoeff n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [dCoeff, cCoeff]; norm_num
    | succ m =>
      have hm := ih (by omega)
      rw [dCoeff, cCoeff, hm]
      push_cast
      have hd : (2 * ((m : ℝ) + 1 + 1)) ≠ 0 := by positivity
      field_simp
      ring

lemma neg_cCoeff_mul_sq_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (-cCoeff m) * (m : ℝ) ^ 2 ≤ (-cCoeff n) * (n : ℝ) ^ 2 := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    have hk : 1 ≤ k := le_trans hm hmk
    have hc : 0 < -cCoeff k := neg_pos.mpr (cCoeff_neg hk)
    have hstep : (-cCoeff k) * (k : ℝ) ^ 2 ≤ (-cCoeff (k + 1)) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [cCoeff, neg_mul_eq_mul_neg]
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hd : 0 < 2 * ((k : ℝ) + 1) := by positivity
      have hratio : (k : ℝ) ^ 2 ≤
          ((2 * (k : ℝ) - 1) / (2 * ((k : ℝ) + 1))) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; rw [div_mul_eq_mul_div, le_div_iff₀ hd]; nlinarith
      nlinarith
    exact ih.trans hstep

lemma neg_cCoeff_lower {n : ℕ} (hn : 1 ≤ n) : 1 / (2 * (n : ℝ) ^ 2) ≤ -cCoeff n := by
  have h := neg_cCoeff_mul_sq_mono (le_refl 1) hn
  have hc1 : -cCoeff 1 = 1 / 2 := by simp [cCoeff]; norm_num
  rw [hc1] at h
  have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma abs_cCoeff_ratio_le_four {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n / 2) :
    |cCoeff (n - k) / cCoeff n| ≤ 4 := by
  have hnk : 1 ≤ n - k := by omega
  have h1 := neg_cCoeff_mul_sq_mono hnk (Nat.sub_le n k)
  have hcn : 0 < -cCoeff n := neg_pos.mpr (cCoeff_neg (by omega))
  have hcnk : 0 < -cCoeff (n - k) := neg_pos.mpr (cCoeff_neg hnk)
  have h2 : |cCoeff (n - k) / cCoeff n| = (-cCoeff (n - k)) / (-cCoeff n) := by
    rw [← neg_div_neg_eq, abs_of_pos (div_pos hcnk hcn)]
  rw [h2, div_le_iff₀ hcn]
  have hhalf : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by
    have : n ≤ 2 * (n - k) := by omega
    exact_mod_cast this
  have hsq : (n : ℝ) ^ 2 ≤ 4 * ((n - k : ℕ) : ℝ) ^ 2 := by nlinarith
  have hpos_nk : 0 < ((n - k : ℕ) : ℝ) ^ 2 := by positivity
  nlinarith

lemma tendsto_cCoeff_ratio (k : ℕ) :
    Tendsto (fun n : ℕ => cCoeff (n - k) / cCoeff n) atTop (𝓝 1) := by
  induction k with
  | zero =>
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [div_self (cCoeff_neg hn).ne]
  | succ k ih =>
    have hstep : Tendsto (fun n : ℕ => cCoeff (n - (k + 1)) / cCoeff (n - k)) atTop (𝓝 1) := by
      have hlim : Tendsto (fun m : ℕ => (2 * ((m : ℝ) + 1)) / (2 * (m : ℝ) - 1)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun m : ℕ => (2 + 2 / (m : ℝ)) / (2 - 1 / (m : ℝ))) atTop
            (𝓝 ((2 + 2 * 0) / (2 - 1 * 0))) := by
          refine Tendsto.div ?_ ?_ (by norm_num)
          · exact tendsto_const_nhds.add (tendsto_const_nhds.mul
              (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
          · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul
              (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
        have h2 : (2 + 2 * (0 : ℝ)) / (2 - 1 * 0) = 1 := by norm_num
        rw [h2] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hden : 2 * (m : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        field_simp
      have hcomp := hlim.comp (tendsto_sub_atTop_nat (k + 1))
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop (k + 2)] with n hn
      have hnk : n - k = (n - (k + 1)) + 1 := by omega
      have hcnk : cCoeff (n - (k + 1)) ≠ 0 := (cCoeff_neg (by omega)).ne
      have hnum : (2 * ((n - (k + 1) : ℕ) : ℝ) - 1) ≠ 0 := by
        have : (1 : ℝ) ≤ ((n - (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ n - (k + 1) by omega)
        linarith
      have hden : (2 * (((n - (k + 1) : ℕ) : ℝ) + 1)) ≠ 0 := by positivity
      dsimp only [Function.comp_def]
      rw [hnk, cCoeff]
      field_simp
    have hmul := hstep.mul ih
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 2)] with n hn
    have hne : cCoeff (n - k) ≠ 0 := (cCoeff_neg (by omega)).ne
    field_simp

lemma dCoeff_lower {n : ℕ} (hn : 1 ≤ n) : 1 / (2 * (n : ℝ) ^ 2) ≤ dCoeff n := by
  rw [dCoeff_eq_mul_neg_cCoeff hn]
  have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h2 := neg_cCoeff_lower hn
  have h3 : 0 < -cCoeff n := neg_pos.mpr (cCoeff_neg hn)
  nlinarith

lemma abs_dCoeff_ratio_le_four {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n / 2) :
    |dCoeff (n - k) / dCoeff n| ≤ 4 := by
  have hnk : 1 ≤ n - k := by omega
  rw [dCoeff_eq_mul_neg_cCoeff hnk, dCoeff_eq_mul_neg_cCoeff (by omega)]
  have hnum_le : 2 * ((n - k : ℕ) : ℝ) - 1 ≤ 2 * (n : ℝ) - 1 := by
    have : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
    linarith
  have hnum_pos : 0 < 2 * ((n - k : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hnk
    linarith
  have hden_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hfac : (2 * ((n - k : ℕ) : ℝ) - 1) / (2 * (n : ℝ) - 1) ≤ 1 :=
    (div_le_one hden_pos).mpr hnum_le
  have hrew : (2 * ((n - k : ℕ) : ℝ) - 1) * -cCoeff (n - k) / ((2 * (n : ℝ) - 1) * -cCoeff n) =
      ((2 * ((n - k : ℕ) : ℝ) - 1) / (2 * (n : ℝ) - 1)) * (cCoeff (n - k) / cCoeff n) := by
    have hcn : cCoeff n ≠ 0 := (cCoeff_neg (by omega)).ne
    field_simp
  rw [hrew, abs_mul, abs_of_pos (div_pos hnum_pos hden_pos)]
  calc
    _ ≤ 1 * 4 := mul_le_mul hfac (abs_cCoeff_ratio_le_four hn hk) (abs_nonneg _) zero_le_one
    _ = 4 := one_mul 4

lemma tendsto_dCoeff_ratio (k : ℕ) :
    Tendsto (fun n : ℕ => dCoeff (n - k) / dCoeff n) atTop (𝓝 1) := by
  have hlin : Tendsto (fun n : ℕ => (2 * ((n - k : ℕ) : ℝ) - 1) / (2 * (n : ℝ) - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (2 - (2 * (k : ℝ) + 1) / (n : ℝ)) / (2 - 1 / (n : ℝ))) atTop
        (𝓝 ((2 - (2 * (k : ℝ) + 1) * 0) / (2 - 1 * 0))) := by
      refine Tendsto.div ?_ ?_ (by norm_num)
      · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
      · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    have h2 : (2 - (2 * (k : ℝ) + 1) * 0) / (2 - 1 * 0) = 1 := by norm_num
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden : 2 * (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      linarith
    rw [hsub]; field_simp; ring
  have hmul := hlin.mul (tendsto_cCoeff_ratio k)
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  rw [dCoeff_eq_mul_neg_cCoeff (by omega), dCoeff_eq_mul_neg_cCoeff (by omega)]
  have hcn : cCoeff n ≠ 0 := (cCoeff_neg (by omega)).ne
  have hden : 2 * (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  field_simp

lemma coeff_mul_range {R : Type*} [Semiring R] (f g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n

lemma coeff_X_mul {R : Type*} [Semiring R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * f) = if n = 0 then 0 else PowerSeries.coeff (n - 1) f := by
  cases n with
  | zero => simp [coeff_mul_range, PowerSeries.coeff_X]
  | succ m =>
    rw [coeff_mul_range]
    have h1 : 1 ∈ Finset.range (m + 1 + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro k _ hk; simp [PowerSeries.coeff_X, hk]
    · intro h; exact absurd h1 h

lemma coeff_rescale_eq {R : Type*} [CommSemiring R] (a : R) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.rescale a f) = PowerSeries.coeff n f * a ^ n := by
  rw [PowerSeries.coeff_rescale, mul_comm]

def cSeriesR : PowerSeries ℝ := PowerSeries.mk cCoeff
def dSeriesR : PowerSeries ℝ := PowerSeries.mk dCoeff
def cSeriesC : PowerSeries ℂ := PowerSeries.mk fun n => (cCoeff n : ℂ)
def dSeriesC : PowerSeries ℂ := PowerSeries.mk fun n => (dCoeff n : ℂ)

lemma cSeriesR_sq : cSeriesR * cSeriesR = 1 - PowerSeries.X := by
  have hdiff : PowerSeries.C (2 : ℝ) * (1 - PowerSeries.X) * PowerSeries.derivative ℝ cSeriesR = -cSeriesR := by
    apply PowerSeries.ext
    intro n
    rw [mul_assoc, PowerSeries.coeff_C_mul, sub_mul, one_mul, map_sub, map_neg]
    simp only [PowerSeries.coeff_derivative, coeff_X_mul, cSeriesR, PowerSeries.coeff_mk]
    cases n with
    | zero => simp only [ite_true, sub_zero, Nat.cast_zero, zero_add, mul_one, cCoeff]; ring
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, cCoeff]
      push_cast
      have hden : (2 * ((m : ℝ) + 1 + 1)) ≠ 0 := by positivity
      field_simp; ring
  have hP : (1 - PowerSeries.X) * PowerSeries.derivative ℝ (cSeriesR * cSeriesR) = -(cSeriesR * cSeriesR) := by
    have hleib := (PowerSeries.derivative ℝ).leibniz cSeriesR cSeriesR
    have h2 : PowerSeries.derivative ℝ (cSeriesR * cSeriesR) =
        PowerSeries.C (2 : ℝ) * PowerSeries.derivative ℝ cSeriesR * cSeriesR := by
      rw [hleib, smul_eq_mul]
      have hC2 : PowerSeries.C (2 : ℝ) = (2 : PowerSeries ℝ) := map_ofNat (PowerSeries.C (R := ℝ)) 2
      rw [hC2]; ring
    rw [h2]
    calc
      (1 - PowerSeries.X) * (PowerSeries.C (2 : ℝ) * PowerSeries.derivative ℝ cSeriesR * cSeriesR)
        = (PowerSeries.C (2 : ℝ) * (1 - PowerSeries.X) * PowerSeries.derivative ℝ cSeriesR) * cSeriesR := by ring
      _ = (-cSeriesR) * cSeriesR := by rw [hdiff]
      _ = -(cSeriesR * cSeriesR) := by ring
  set P : PowerSeries ℝ := cSeriesR * cSeriesR
  have hP_rec (n : ℕ) : (n + 1 : ℝ) * PowerSeries.coeff (n + 1) P = ((n : ℝ) - 1) * PowerSeries.coeff n P := by
    have h := congrArg (PowerSeries.coeff n) hP
    rw [sub_mul, one_mul, map_sub, map_neg, PowerSeries.coeff_derivative, coeff_X_mul] at h
    cases n with
    | zero => simp only [ite_true, sub_zero, Nat.cast_zero, zero_add] at h ⊢; linarith
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
        PowerSeries.coeff_derivative] at h ⊢
      push_cast at h ⊢; linarith
  have hP0 : PowerSeries.coeff 0 P = 1 := by simp [P, coeff_mul_range, cSeriesR, cCoeff]
  have hP1 : PowerSeries.coeff 1 P = -1 := by
    have h := hP_rec 0; simp only [Nat.cast_zero, zero_add, zero_sub, hP0] at h; linarith
  have hP2 : PowerSeries.coeff 2 P = 0 := by
    have h := hP_rec 1; simp only [Nat.cast_one, sub_self, zero_mul] at h; linarith
  have hP_ge2 : ∀ m : ℕ, PowerSeries.coeff (m + 2) P = 0 := by
    intro m
    induction m with
    | zero => exact hP2
    | succ m ih =>
      have h := hP_rec (m + 2); rw [ih, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (by positivity)
  apply PowerSeries.ext; intro n
  cases n with
  | zero => simp [hP0]
  | succ m =>
    cases m with
    | zero => simp [hP1, PowerSeries.coeff_X]
    | succ k => simp [hP_ge2 k, PowerSeries.coeff_X]

lemma dSeriesR_sq_coeff (n : ℕ) : PowerSeries.coeff n (dSeriesR * dSeriesR) = 1 := by
  have hdiff : PowerSeries.C (2 : ℝ) * (1 - PowerSeries.X) * PowerSeries.derivative ℝ dSeriesR = dSeriesR := by
    apply PowerSeries.ext; intro n
    rw [mul_assoc, PowerSeries.coeff_C_mul, sub_mul, one_mul, map_sub]
    simp only [PowerSeries.coeff_derivative, coeff_X_mul, dSeriesR, PowerSeries.coeff_mk]
    cases n with
    | zero => simp only [ite_true, sub_zero, Nat.cast_zero, zero_add, mul_one, dCoeff]; ring
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, dCoeff]
      push_cast
      have hden : (2 * ((m : ℝ) + 1 + 1)) ≠ 0 := by positivity
      field_simp; ring
  have hQ : (1 - PowerSeries.X) * PowerSeries.derivative ℝ (dSeriesR * dSeriesR) = dSeriesR * dSeriesR := by
    have hleib := (PowerSeries.derivative ℝ).leibniz dSeriesR dSeriesR
    have h2 : PowerSeries.derivative ℝ (dSeriesR * dSeriesR) =
        PowerSeries.C (2 : ℝ) * PowerSeries.derivative ℝ dSeriesR * dSeriesR := by
      rw [hleib, smul_eq_mul]
      have hC2 : PowerSeries.C (2 : ℝ) = (2 : PowerSeries ℝ) := map_ofNat (PowerSeries.C (R := ℝ)) 2
      rw [hC2]; ring
    rw [h2]
    calc
      (1 - PowerSeries.X) * (PowerSeries.C (2 : ℝ) * PowerSeries.derivative ℝ dSeriesR * dSeriesR)
        = (PowerSeries.C (2 : ℝ) * (1 - PowerSeries.X) * PowerSeries.derivative ℝ dSeriesR) * dSeriesR := by ring
      _ = dSeriesR * dSeriesR := by rw [hdiff]
  set Q : PowerSeries ℝ := dSeriesR * dSeriesR
  induction n with
  | zero => simp [Q, coeff_mul_range, dSeriesR, dCoeff]
  | succ m ih =>
    have h := congrArg (PowerSeries.coeff m) hQ
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative, coeff_X_mul] at h
    cases m with
    | zero => simp only [ite_true, sub_zero, Nat.cast_zero, zero_add] at h; rw [ih] at h; linarith
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
        PowerSeries.coeff_derivative] at h
      rw [ih] at h; push_cast at h
      have hpos : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
      nlinarith

lemma eq_of_sq_eq_of_const_one {f g : PowerSeries ℂ}
    (hf0 : PowerSeries.coeff 0 f = 1) (hg0 : PowerSeries.coeff 0 g = 1)
    (hsq : f * f = g * g) : f = g := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [hf0, hg0]
    | succ m =>
      have h := congrArg (PowerSeries.coeff (m + 1)) hsq
      rw [coeff_mul_range, coeff_mul_range] at h
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ,
        Finset.sum_range_succ'] at h
      have hmid : (∑ k ∈ Finset.range m, PowerSeries.coeff (k + 1) f * PowerSeries.coeff (m + 1 - (k + 1)) f) =
          ∑ k ∈ Finset.range m, PowerSeries.coeff (k + 1) g * PowerSeries.coeff (m + 1 - (k + 1)) g := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [ih (k + 1) (by omega), ih (m + 1 - (k + 1)) (by omega)]
      simp only [Nat.sub_self, Nat.sub_zero, hf0, hg0, one_mul, mul_one] at h
      rw [hmid] at h
      have h2 : (2 : ℂ) * (PowerSeries.coeff (m + 1) f - PowerSeries.coeff (m + 1) g) = 0 := by
        linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))

lemma cSeriesC_sq : cSeriesC * cSeriesC = 1 - PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  have h := congrArg (fun x : ℝ => (x : ℂ)) (congrArg (PowerSeries.coeff n) cSeriesR_sq)
  rw [coeff_mul_range] at h
  rw [coeff_mul_range]
  simp only [cSeriesR, cSeriesC, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_X] at h ⊢
  push_cast at h
  by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> simp [h0, h1] at h ⊢ <;> exact h

lemma dSeriesC_sq_coeff (n : ℕ) : PowerSeries.coeff n (dSeriesC * dSeriesC) = 1 := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (dSeriesR_sq_coeff n)
  rw [coeff_mul_range] at h
  rw [coeff_mul_range]
  simp only [dSeriesR, dSeriesC, PowerSeries.coeff_mk] at h ⊢
  push_cast at h
  exact h

lemma cSeriesC_mul_dSeriesC : cSeriesC * dSeriesC = 1 := by
  apply eq_of_sq_eq_of_const_one
  · simp [coeff_mul_range, cSeriesC, dSeriesC, cCoeff, dCoeff]
  · simp
  · rw [show (cSeriesC * dSeriesC) * (cSeriesC * dSeriesC) =
        (cSeriesC * cSeriesC) * (dSeriesC * dSeriesC) by ring, cSeriesC_sq, one_mul]
    apply PowerSeries.ext
    intro n
    rw [sub_mul, one_mul, map_sub, coeff_X_mul, dSeriesC_sq_coeff]
    cases n with
    | zero => simp
    | succ m => simp [dSeriesC_sq_coeff]

lemma rescale_cSeriesC_sq (μ : ℂ) :
    PowerSeries.rescale μ cSeriesC * PowerSeries.rescale μ cSeriesC =
      1 - PowerSeries.C μ * PowerSeries.X := by
  rw [← map_mul, cSeriesC_sq, map_sub, map_one, PowerSeries.rescale_X]

lemma rescale_cSeriesC_mul_dSeriesC (μ : ℂ) :
    PowerSeries.rescale μ cSeriesC * PowerSeries.rescale μ dSeriesC = 1 := by
  rw [← map_mul, cSeriesC_mul_dSeriesC, map_one]

/-- Complex generating series `GSeries u`, `MSeries u`, `QSeries θ`, `HSeries θ`, `WSeries θ`. -/
def GSeries (u : ℂ) : PowerSeries ℂ := PowerSeries.mk (gSeq u)
def MSeries (u : ℂ) : PowerSeries ℂ := PowerSeries.mk (mSeq u)
def LSeriesC : PowerSeries ℂ := PowerSeries.mk fun n => (lNat n : ℂ)
def MLSeriesC : PowerSeries ℂ := PowerSeries.mk fun n => (mlNat n : ℂ)

lemma GSeries_eq (u : ℂ) :
    GSeries u = PowerSeries.C u * PowerSeries.X + GSeries u * GSeries u + MSeries u := by
  apply PowerSeries.ext
  intro n
  rw [map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, coeff_mul_range]
  simp only [GSeries, MSeries, PowerSeries.coeff_mk]
  cases n with
  | zero =>
    simp [gSeq_zero, mSeq_eq_zero_of_lt_four u (by omega : 0 < 4)]
  | succ m =>
    cases m with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [gSeq_zero, gSeq_one, mSeq_eq_zero_of_lt_four u (by omega : 1 < 4)]
    | succ k =>
      have hne : ¬ (k + 1 + 1 = 1) := by omega
      simp only [hne, ite_false, mul_zero, zero_add]
      exact gSeq_rec u (n := k + 2) (by omega)

lemma GSeries_quad (u : ℂ) :
    (1 - PowerSeries.C (2 : ℂ) * GSeries u) * (1 - PowerSeries.C (2 : ℂ) * GSeries u) =
      1 - PowerSeries.C (4 * u) * PowerSeries.X - PowerSeries.C (4 : ℂ) * MSeries u := by
  have h := GSeries_eq u
  have hC2 : PowerSeries.C (2 : ℂ) = (2 : PowerSeries ℂ) := map_ofNat (PowerSeries.C (R := ℂ)) 2
  have hC4 : PowerSeries.C (4 : ℂ) = (4 : PowerSeries ℂ) := map_ofNat (PowerSeries.C (R := ℂ)) 4
  have hC4u : PowerSeries.C (4 * u) = (4 : PowerSeries ℂ) * PowerSeries.C u := by
    rw [map_mul, hC4]
  rw [hC2, hC4, hC4u]
  linear_combination -(4 : PowerSeries ℂ) * h

lemma LSeriesC_eq :
    (1 - PowerSeries.C (2 : ℂ) * GSeries 1) * LSeriesC = PowerSeries.X + MLSeriesC := by
  have hL : LSeriesC = PowerSeries.X + PowerSeries.C (2 : ℂ) * (GSeries 1 * LSeriesC) + MLSeriesC := by
    apply PowerSeries.ext
    intro n
    rw [map_add, map_add, PowerSeries.coeff_X, PowerSeries.coeff_C_mul, coeff_mul_range]
    simp only [GSeries, LSeriesC, MLSeriesC, PowerSeries.coeff_mk, gSeq_one_arg]
    cases n with
    | zero =>
      simp [lNat_zero, mlNat_eq_zero_of_lt_four (by omega : 0 < 4)]
    | succ m =>
      cases m with
      | zero =>
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [gNat_zero, lNat_zero, lNat_one, mlNat_eq_zero_of_lt_four (by omega : 1 < 4)]
      | succ k =>
        have hrec := lNat_rec (n := k + 2) (by omega)
        have hcast : (lNat (k + 2) : ℂ) =
            2 * (∑ j ∈ Finset.range (k + 2 + 1), (lNat j : ℂ) * (gNat (k + 2 - j) : ℂ)) +
              (mlNat (k + 2) : ℂ) := by
          exact_mod_cast hrec
        have hrev : (∑ j ∈ Finset.range (k + 2 + 1), (gNat j : ℂ) * (lNat (k + 2 - j) : ℂ)) =
            ∑ j ∈ Finset.range (k + 2 + 1), (lNat j : ℂ) * (gNat (k + 2 - j) : ℂ) := by
          rw [← Finset.sum_range_reflect (fun j => (gNat j : ℂ) * (lNat (k + 2 - j) : ℂ)) (k + 2 + 1)]
          apply Finset.sum_congr rfl
          intro j hj
          have hj' := Finset.mem_range.mp hj
          rw [show k + 2 + 1 - 1 - j = k + 2 - j by omega,
            show k + 2 - (k + 2 - j) = j by omega, mul_comm]
        have hne : ¬ (k + 1 + 1 = 1) := by omega
        simp only [hne, ite_false, zero_add]
        rw [show k + 1 + 1 = k + 2 by omega, hrev, hcast]
  have hC2 : PowerSeries.C (2 : ℂ) = (2 : PowerSeries ℂ) := map_ofNat (PowerSeries.C (R := ℂ)) 2
  rw [hC2] at hL ⊢
  linear_combination hL

def ρRoot (θ : ℝ) : ℂ := Complex.exp (-wRoot θ)
def invρRoot (θ : ℝ) : ℂ := Complex.exp (wRoot θ)

lemma ρRoot_mul_invρRoot (θ : ℝ) : ρRoot θ * invρRoot θ = 1 := by
  unfold ρRoot invρRoot; rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

lemma ρRoot_zero : ρRoot 0 = (ρ₀ : ℂ) := by
  unfold ρRoot; rw [wRoot_zero, cexp_neg_w₀]

lemma invρRoot_zero : invρRoot 0 = (ρ₀⁻¹ : ℂ) := by
  have h := ρRoot_mul_invρRoot 0
  rw [ρRoot_zero] at h
  exact eq_inv_of_mul_eq_one_right h

def QSeries (θ : ℝ) : PowerSeries ℂ :=
  1 - PowerSeries.C (4 * Complex.exp (Complex.I * (θ : ℂ))) * PowerSeries.X -
    PowerSeries.C (4 : ℂ) * MSeries (Complex.exp (Complex.I * (θ : ℂ)))

def hCoeff (θ : ℝ) (j : ℕ) : ℂ :=
  ∑' k : ℕ, (-PowerSeries.coeff (k + j + 1) (QSeries θ)) * ρRoot θ ^ (k + 1)

def HSeries (θ : ℝ) : PowerSeries ℂ := PowerSeries.mk (hCoeff θ)
def WSeries (θ : ℝ) : PowerSeries ℂ := HSeries θ - 1

lemma coeff_QSeries_ge_two (θ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    PowerSeries.coeff n (QSeries θ) = -4 * mSeq (Complex.exp (Complex.I * (θ : ℂ))) n := by
  unfold QSeries MSeries
  simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    PowerSeries.coeff_mk]
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp only [h0, h1, ite_false, mul_zero, sub_zero, zero_sub]
  ring

lemma coeff_QSeries_one (θ : ℝ) :
    PowerSeries.coeff 1 (QSeries θ) = -4 * Complex.exp (Complex.I * (θ : ℂ)) := by
  unfold QSeries MSeries
  simp [PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
    mSeq_eq_zero_of_lt_four _ (by omega : 1 < 4)]

lemma coeff_QSeries_zero (θ : ℝ) : PowerSeries.coeff 0 (QSeries θ) = 1 := by
  unfold QSeries MSeries
  simp [mSeq_eq_zero_of_lt_four _ (by omega : 0 < 4)]

lemma summable_hCoeff_terms {θ : ℝ} (hθ : |θ| ≤ δ₀) (j : ℕ) :
    Summable fun k : ℕ => ‖(-PowerSeries.coeff (k + j + 1) (QSeries θ)) * ρRoot θ ^ (k + 1)‖ := by
  rw [← summable_nat_add_iff 1]
  have hM0 : Summable fun n : ℕ => (mNat n : ℝ) * r₂ ^ n := by
    simpa using summable_poly_mNat 0 r₂_pos.le r₂_lt_sqrt_ρ₀
  have hM : Summable fun k : ℕ => (mNat (k + 1 + j + 1) : ℝ) * r₂ ^ (k + 1 + j + 1) :=
    hM0.comp_injective (show Function.Injective (fun k : ℕ => k + 1 + j + 1) from fun a b h => by dsimp at h; omega)
  have hdom : Summable fun k : ℕ => (4 * r₂⁻¹ ^ j) * ((mNat (k + 1 + j + 1) : ℝ) * r₂ ^ (k + 1 + j + 1)) :=
    hM.mul_left _
  have hr2p := r₂_pos
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
  rw [coeff_QSeries_ge_two θ (by omega), norm_mul, norm_neg, norm_mul, norm_neg,
    show ‖(4 : ℂ)‖ = 4 by norm_num, norm_pow]
  have hu : ‖Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 1 := by rw [Complex.norm_exp]; simp
  have hρle : ‖ρRoot θ‖ ≤ r₂ := by
    unfold ρRoot; rw [Complex.norm_exp]
    simpa using norm_cexp_neg_le (wRoot_mem hθ) η₀_le
  have hpow_rw : r₂ ^ (k + 1 + 1) = r₂⁻¹ ^ j * r₂ ^ (k + 1 + j + 1) := by
    rw [show k + 1 + j + 1 = j + (k + 1 + 1) by omega, pow_add r₂ j (k + 1 + 1), ← mul_assoc,
      ← mul_pow, inv_mul_cancel₀ r₂_pos.ne', one_pow, one_mul]
  calc
    4 * ‖mSeq (Complex.exp (Complex.I * (θ : ℂ))) (k + 1 + j + 1)‖ * ‖ρRoot θ‖ ^ (k + 1 + 1)
      ≤ 4 * (mNat (k + 1 + j + 1) : ℝ) * r₂ ^ (k + 1 + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (norm_mSeq_le hu _) (by norm_num))
          (pow_le_pow_left₀ (norm_nonneg _) hρle _) (by positivity) (by positivity)
    _ = (4 * r₂⁻¹ ^ j) * ((mNat (k + 1 + j + 1) : ℝ) * r₂ ^ (k + 1 + j + 1)) := by
        rw [hpow_rw]; ring

lemma hCoeff_zero {θ : ℝ} (hθ : |θ| ≤ δ₀) : hCoeff θ 0 = 1 := by
  unfold hCoeff
  have hsum := (summable_hCoeff_terms hθ 0).of_norm
  rw [hsum.tsum_eq_zero_add]
  have h0 : (-PowerSeries.coeff (0 + 0 + 1) (QSeries θ)) * ρRoot θ ^ (0 + 1) =
      4 * Complex.exp (Complex.I * (θ : ℂ) - wRoot θ) := by
    rw [show 0 + 0 + 1 = 1 by rfl, coeff_QSeries_one, pow_one, sub_eq_add_neg, Complex.exp_add]
    unfold ρRoot; ring
  have htail : (∑' k : ℕ, (-PowerSeries.coeff (k + 1 + 0 + 1) (QSeries θ)) * ρRoot θ ^ (k + 1 + 1)) =
      4 * ∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * wRoot θ)) := by
    have hs := (summable_Φ_terms θ (wRoot_mem hθ) η₀_le).of_norm
    rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add]
    simp only [mSeq_eq_zero_of_lt_four _ (by omega : 0 < 4),
      mSeq_eq_zero_of_lt_four _ (by omega : 1 < 4), zero_mul, zero_add]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [show k + 1 + 0 + 1 = k + 2 by omega, show k + 1 + 1 = k + 2 by omega,
      coeff_QSeries_ge_two θ (by omega)]
    unfold ρRoot
    rw [← Complex.exp_nat_mul, show ((k + 2 : ℕ) : ℂ) * -wRoot θ = -(((k + 2 : ℕ) : ℂ) * wRoot θ) by ring]
    ring
  rw [h0, htail]
  have hΦ := ΦFun_wRoot hθ
  unfold ΦFun at hΦ
  linear_combination hΦ

lemma HSeries_factor {θ : ℝ} (hθ : |θ| ≤ δ₀) :
    (1 - PowerSeries.C (invρRoot θ) * PowerSeries.X) * HSeries θ = QSeries θ := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul]
  simp only [HSeries, PowerSeries.coeff_mk]
  cases n with
  | zero =>
    simp [hCoeff_zero hθ, coeff_QSeries_zero]
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    have hs := (summable_hCoeff_terms hθ m).of_norm
    have hshift : hCoeff θ m =
        (-PowerSeries.coeff (m + 1) (QSeries θ)) * ρRoot θ +
        ρRoot θ * hCoeff θ (m + 1) := by
      unfold hCoeff
      rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
      congr 1
      · simp
      · apply tsum_congr
        intro k
        rw [show k + 1 + m + 1 = k + (m + 1) + 1 by omega, pow_succ']
        ring
    rw [hshift]
    have hmul : invρRoot θ * ρRoot θ = 1 := by rw [mul_comm, ρRoot_mul_invρRoot]
    linear_combination (PowerSeries.coeff (m + 1) (QSeries θ) - hCoeff θ (m + 1)) * hmul

/-- Uniform `θ`-independent majorant `wBound` on `WSeries θ` for `|θ| ≤ δ₂`, with `‖wBound‖_{r₁} ≤ 1/2`. -/
def wBound (j : ℕ) : ℝ :=
  if j = 0 then 0 else 4 * ∑' k : ℕ, (mNat (k + j + 1) : ℝ) * r₁ ^ (k + 1)

def WBoundSeries : PowerSeries ℝ := PowerSeries.mk wBound

lemma wBound_nonneg (j : ℕ) : 0 ≤ wBound j := by
  unfold wBound
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg r₁_pos.le _))

lemma wBound_factor_le_one {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hne22 : ¬(a = 2 ∧ b = 2)) (hne23 : ¬(a = 2 ∧ b = 3)) (hne32 : ¬(a = 3 ∧ b = 2)) :
    ((a * b : ℝ) - 1) * (21 / 20 : ℝ) ^ (a * b) * (1 / 4 : ℝ) ^ (a * b - a - b) ≤ 1 := by
  have h2b : ∀ m : ℕ, 4 ≤ m → ((2 * (m : ℝ) - 1) * (21 / 20 : ℝ) ^ (2 * m) * (1 / 4 : ℝ) ^ (m - 2)) ≤ 1 := by
    intro m hm
    have hbase : ∀ k : ℕ, 16 * (2 * ((k + 4 : ℕ) : ℝ) - 1) * (3 / 10 : ℝ) ^ (k + 4) ≤ 1 := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        have hstep : 16 * (2 * ((k + 1 + 4 : ℕ) : ℝ) - 1) * (3 / 10 : ℝ) ^ (k + 1 + 4) ≤
            16 * (2 * ((k + 4 : ℕ) : ℝ) - 1) * (3 / 10 : ℝ) ^ (k + 4) := by
          rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]
          have h1 : (2 * (((k + 4 : ℕ) : ℝ) + 1) - 1) * (3 / 10 : ℝ) ≤ 2 * ((k + 4 : ℕ) : ℝ) - 1 := by
            push_cast; linarith
          have hnn : (0 : ℝ) ≤ (3 / 10 : ℝ) ^ (k + 4) := by positivity
          push_cast at h1 ⊢
          nlinarith
        exact hstep.trans ih
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hrew : (1 / 4 : ℝ) ^ (k + 4 - 2) = 16 * (1 / 4 : ℝ) ^ (k + 4) := by
      have h1 : k + 4 = (k + 4 - 2) + 2 := by omega
      conv_rhs => rw [h1, pow_add]
      ring
    rw [hrew, pow_mul]
    have hrat : ((21 / 20 : ℝ) ^ 2 * (1 / 4 : ℝ)) ≤ 3 / 10 := by norm_num
    calc
      (2 * ((k + 4 : ℕ) : ℝ) - 1) * ((21 / 20 : ℝ) ^ 2) ^ (k + 4) * (16 * (1 / 4 : ℝ) ^ (k + 4))
        = 16 * (2 * ((k + 4 : ℕ) : ℝ) - 1) * (((21 / 20 : ℝ) ^ 2 * (1 / 4 : ℝ)) ^ (k + 4)) := by
          rw [mul_pow]; ring
      _ ≤ 16 * (2 * ((k + 4 : ℕ) : ℝ) - 1) * (3 / 10 : ℝ) ^ (k + 4) := by
          apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hrat _)
          have : (4 : ℝ) ≤ ((k + 4 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ k + 4 by omega)
          linarith
      _ ≤ 1 := hbase k
  by_cases ha2 : a = 2
  · subst ha2
    have hb4 : 4 ≤ b := by omega
    have hsub : 2 * b - 2 - b = b - 2 := by omega
    rw [hsub]
    simpa [Nat.cast_mul] using h2b b hb4
  by_cases hb2 : b = 2
  · subst hb2
    have ha4 : 4 ≤ a := by omega
    have hsub : a * 2 - a - 2 = a - 2 := by omega
    rw [hsub, mul_comm a 2]
    simpa [Nat.cast_mul, mul_comm] using h2b a ha4
  have ha3 : 3 ≤ a := by omega
  have hb3 : 3 ≤ b := by omega
  have hexp : a * b ≤ 3 * (a * b - a - b) := by
    have h1 : a + b ≤ a * b := by nlinarith
    have h2 : 3 * (a + b) ≤ 2 * (a * b) := by nlinarith
    omega
  have hN9 : 9 ≤ a * b := by nlinarith
  have hcube : ∀ N : ℕ, 9 ≤ N → ((N : ℝ) - 1) ^ 3 * (1 / 3 : ℝ) ^ N ≤ 1 := by
    intro N hN
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
    clear hN
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hstep : (((k + 1 + 9 : ℕ) : ℝ) - 1) ^ 3 * (1 / 3 : ℝ) ^ (k + 1 + 9) ≤
          (((k + 9 : ℕ) : ℝ) - 1) ^ 3 * (1 / 3 : ℝ) ^ (k + 9) := by
        rw [show k + 1 + 9 = (k + 9) + 1 by omega, pow_succ]
        have hbase : (((k + 9 : ℕ) : ℝ) + 1 - 1) ^ 3 * (1 / 3 : ℝ) ≤ (((k + 9 : ℕ) : ℝ) - 1) ^ 3 := by
          have hk : (9 : ℝ) ≤ ((k + 9 : ℕ) : ℝ) := by exact_mod_cast (show 9 ≤ k + 9 by omega)
          nlinarith [sq_nonneg (((k + 9 : ℕ) : ℝ) - 9)]
        have hnn : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (k + 9) := by positivity
        push_cast
        calc
          ((k : ℝ) + 9 + 1 - 1) ^ 3 * ((1 / 3 : ℝ) ^ (k + 9) * (1 / 3))
            = (((k + 9 : ℕ) : ℝ) + 1 - 1) ^ 3 * (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 9) := by push_cast; ring
          _ ≤ (((k + 9 : ℕ) : ℝ) - 1) ^ 3 * (1 / 3 : ℝ) ^ (k + 9) :=
              mul_le_mul_of_nonneg_right hbase hnn
          _ = ((k : ℝ) + 9 - 1) ^ 3 * (1 / 3 : ℝ) ^ (k + 9) := by push_cast; ring
      exact hstep.trans ih
  have hpow3 : (((a * b : ℝ) - 1) * (21 / 20 : ℝ) ^ (a * b) * (1 / 4 : ℝ) ^ (a * b - a - b)) ^ 3 ≤ 1 := by
    have hq : ((21 / 20 : ℝ) ^ 3 * (1 / 4 : ℝ)) ≤ 1 / 3 := by norm_num
    have h4le : (1 / 4 : ℝ) ^ (3 * (a * b - a - b)) ≤ (1 / 4 : ℝ) ^ (a * b) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
    calc
      (((a * b : ℝ) - 1) * (21 / 20 : ℝ) ^ (a * b) * (1 / 4 : ℝ) ^ (a * b - a - b)) ^ 3
        = ((a * b : ℝ) - 1) ^ 3 * ((21 / 20 : ℝ) ^ 3) ^ (a * b) * (1 / 4 : ℝ) ^ (3 * (a * b - a - b)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (a * b) 3, pow_mul, mul_comm (a * b - a - b) 3]
      _ ≤ ((a * b : ℝ) - 1) ^ 3 * ((21 / 20 : ℝ) ^ 3) ^ (a * b) * (1 / 4 : ℝ) ^ (a * b) := by
          apply mul_le_mul_of_nonneg_left h4le
          have h1 : (1 : ℝ) ≤ (a * b : ℝ) := by exact_mod_cast (show 1 ≤ a * b by omega)
          have : (0 : ℝ) ≤ (a * b : ℝ) - 1 := by linarith
          positivity
      _ = ((a * b : ℝ) - 1) ^ 3 * ((21 / 20 : ℝ) ^ 3 * (1 / 4 : ℝ)) ^ (a * b) := by
          rw [mul_pow]; ring
      _ ≤ ((a * b : ℝ) - 1) ^ 3 * (1 / 3 : ℝ) ^ (a * b) := by
          apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hq _)
          have h1 : (1 : ℝ) ≤ (a * b : ℝ) := by exact_mod_cast (show 1 ≤ a * b by omega)
          have : (0 : ℝ) ≤ (a * b : ℝ) - 1 := by linarith
          positivity
      _ ≤ 1 := by simpa [Nat.cast_mul] using hcube (a * b) hN9
  by_contra hgt
  push Not at hgt
  have : 1 ^ 3 < (((a * b : ℝ) - 1) * (21 / 20 : ℝ) ^ (a * b) * (1 / 4 : ℝ) ^ (a * b - a - b)) ^ 3 :=
    pow_lt_pow_left₀ hgt zero_le_one (by norm_num)
  linarith

lemma wBound_l1_le_half :
    Summable (fun j : ℕ => wBound j * r₁ ^ j) ∧ (∑' j : ℕ, wBound j * r₁ ^ j) ≤ 1 / 2 := by
  have hr1p := r₁_pos
  have hM1 : Summable fun k : ℕ => (k : ℝ) * (mNat k : ℝ) * r₁ ^ k := by
    simpa [pow_one] using summable_poly_mNat 1 r₁_pos.le r₁_lt_sqrt_ρ₀
  -- First bound `∑_{k < N} ((k : ℝ) - 1) * mNat k * r₁ ^ k ≤ 1 / 8`.
  have hM_bound : ∀ N : ℕ, (∑ k ∈ Finset.Ico 4 N, ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k) ≤ 1 / 8 := by
    intro N
    let S2 := (Finset.Ico 2 N) ×ˢ (Finset.Ico 2 N)
    let g : ℕ × ℕ → ℝ := fun p => ((p.1 * p.2 : ℝ) - 1) * (gNat p.1 : ℝ) * (gNat p.2 : ℝ) * r₁ ^ (p.1 * p.2)
    have hlhs :
        (∑ k ∈ Finset.Ico 4 N, ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k) =
        ∑ p ∈ (Finset.Ico 4 N).biUnion (fun k =>
          (k.divisors.filter fun d => 1 < d ∧ d < k).image fun d => (d, k / d)), g p := by
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro k _
        rw [mNat_eq_sum_divisors, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro d hd
          have hdiv := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
          have hprod : d * (k / d) = k := Nat.mul_div_cancel' hdiv
          dsimp [g]
          rw [hprod, Nat.cast_mul]
          have hc : ((d : ℝ) * ((k / d : ℕ) : ℝ)) = (k : ℝ) := by exact_mod_cast hprod
          rw [hc]; ring
        · intro d₁ _ d₂ _ h; exact congrArg Prod.fst h
      · intro k₁ _ k₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨d₂, hd₂, heq⟩ := Finset.mem_image.mp hp2
        have hdiv1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1
        have hdiv2 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂).1).1
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        dsimp at h1 h2
        have hn1 : d₁ * (k₁ / d₁) = k₁ := Nat.mul_div_cancel' hdiv1
        have hn2 : d₂ * (k₂ / d₂) = k₂ := Nat.mul_div_cancel' hdiv2
        rw [h1] at hn2 h2
        rw [h2] at hn2
        exact hne (hn1.symm.trans hn2)
    have hsub : (Finset.Ico 4 N).biUnion (fun k =>
        (k.divisors.filter fun d => 1 < d ∧ d < k).image fun d => (d, k / d)) ⊆ S2 := by
      intro p hp
      obtain ⟨k, hk, hp'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp'
      have hk' := Finset.mem_Ico.mp hk
      obtain ⟨hddiv, h1d, hdk⟩ := Finset.mem_filter.mp hd
      have hprod : d * (k / d) = k := Nat.mul_div_cancel' (Nat.mem_divisors.mp hddiv).1
      have h2q : 2 ≤ k / d := by nlinarith
      have hqk : k / d < k := by nlinarith
      exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨h1d, by omega⟩,
        Finset.mem_Ico.mpr ⟨h2q, by omega⟩⟩
    have hS2_sum : (∑ a ∈ Finset.Ico 2 N, (gNat a : ℝ) * ρ₀ ^ a) ≤ 27 / 100 := by
      have h1 : (∑ a ∈ Finset.Ico 2 N, (gNat a : ℝ) * ρ₀ ^ a) =
          ∑ k ∈ Finset.range (N - 2), (gNat (k + 2) : ℝ) * ρ₀ ^ (k + 2) := by
        apply Finset.sum_nbij (fun a => a - 2)
        · intro a ha; rw [Finset.mem_Ico] at ha; exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp only at hab; omega
        · intro k hk
          rw [Finset.mem_coe, Finset.mem_range] at hk
          exact ⟨k + 2, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
        · intro a ha
          rw [Finset.mem_Ico] at ha
          rw [Nat.sub_add_cancel ha.1]
      rw [h1]
      have htail_sum : Summable fun k : ℕ => (gNat (k + 2) : ℝ) * ρ₀ ^ (k + 2) :=
        (summable_nat_add_iff 2).mpr summable_gNat_at_ρ₀
      exact (htail_sum.sum_le_tsum _ (fun _ _ => mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg ρ₀_pos.le _))).trans tsum_gNat_tail_at_ρ₀_le
    have hpoint : ∀ p ∈ S2,
        g p ≤ (if p = (2, 2) then 3 * (21 / 20 : ℝ) ^ 4 * (1 / 4 : ℝ) ^ 4 else 0) +
              (if p = (2, 3) then 10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 else 0) +
              (if p = (3, 2) then 10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 else 0) +
              ((gNat p.1 : ℝ) * ρ₀ ^ p.1) * ((gNat p.2 : ℝ) * ρ₀ ^ p.2) := by
      intro p hp
      have hp' := Finset.mem_product.mp hp
      have ha := (Finset.mem_Ico.mp hp'.1).1
      have hb := (Finset.mem_Ico.mp hp'.2).1
      have hρ := ρ₀_pos
      have hρq := ρ₀_lt_quarter
      dsimp [g]
      by_cases h22 : p = (2, 2)
      · rw [if_pos h22, h22]
        have hn1 : ((2, 2) : ℕ × ℕ) ≠ (2, 3) := by decide
        have hn2 : ((2, 2) : ℕ × ℕ) ≠ (3, 2) := by decide
        rw [if_neg hn1, if_neg hn2, add_zero, add_zero]
        simp only [gNat_two, Nat.cast_one, one_mul, Nat.cast_ofNat]
        have hr1_le : r₁ ^ (2 * 2) ≤ (21 / 20 : ℝ) ^ 4 * (1 / 4 : ℝ) ^ 4 := by
          unfold r₁; rw [show 2 * 2 = 4 by rfl, mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ρ₀_pos.le ρ₀_lt_quarter.le 4) (by norm_num)
        have hnn : 0 ≤ ρ₀ ^ 2 * ρ₀ ^ 2 := by positivity
        linarith
      by_cases h23 : p = (2, 3)
      · rw [if_neg h22, if_pos h23, h23]
        have hn2 : ((2, 3) : ℕ × ℕ) ≠ (3, 2) := by decide
        rw [if_neg hn2, zero_add, add_zero]
        simp only [gNat_two, gNat_three, Nat.cast_one, Nat.cast_ofNat, one_mul]
        have hr1_le : r₁ ^ (2 * 3) ≤ (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 := by
          unfold r₁; rw [show 2 * 3 = 6 by rfl, mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ρ₀_pos.le ρ₀_lt_quarter.le 6) (by norm_num)
        have hnn : 0 ≤ ρ₀ ^ 2 * (2 * ρ₀ ^ 3) := by positivity
        linarith
      by_cases h32 : p = (3, 2)
      · rw [if_neg h22, if_neg h23, if_pos h32, h32]
        simp only [zero_add, gNat_two, gNat_three, Nat.cast_one, Nat.cast_ofNat, mul_one]
        have hr1_le : r₁ ^ (3 * 2) ≤ (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 := by
          unfold r₁; rw [show 3 * 2 = 6 by rfl, mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ρ₀_pos.le ρ₀_lt_quarter.le 6) (by norm_num)
        have hnn : 0 ≤ 2 * ρ₀ ^ 3 * ρ₀ ^ 2 := by positivity
        linarith
      rw [if_neg h22, if_neg h23, if_neg h32, zero_add, zero_add, zero_add]
      have hne22 : ¬(p.1 = 2 ∧ p.2 = 2) := fun ⟨h1, h2⟩ => h22 (Prod.ext h1 h2)
      have hne23 : ¬(p.1 = 2 ∧ p.2 = 3) := fun ⟨h1, h2⟩ => h23 (Prod.ext h1 h2)
      have hne32 : ¬(p.1 = 3 ∧ p.2 = 2) := fun ⟨h1, h2⟩ => h32 (Prod.ext h1 h2)
      have hfac := wBound_factor_le_one ha hb hne22 hne23 hne32
      have hab_ge : p.1 + p.2 ≤ p.1 * p.2 := by nlinarith
      have hpow_split : r₁ ^ (p.1 * p.2) =
          (21 / 20 : ℝ) ^ (p.1 * p.2) * ρ₀ ^ (p.1 * p.2 - p.1 - p.2) * (ρ₀ ^ p.1 * ρ₀ ^ p.2) := by
        unfold r₁
        rw [mul_pow, mul_assoc, ← pow_add, ← pow_add,
          show p.1 * p.2 - p.1 - p.2 + (p.1 + p.2) = p.1 * p.2 by omega]
      have hρ_pow : ρ₀ ^ (p.1 * p.2 - p.1 - p.2) ≤ (1 / 4 : ℝ) ^ (p.1 * p.2 - p.1 - p.2) :=
        pow_le_pow_left₀ ρ₀_pos.le ρ₀_lt_quarter.le _
      have hfac' : ((p.1 * p.2 : ℝ) - 1) * (21 / 20 : ℝ) ^ (p.1 * p.2) * ρ₀ ^ (p.1 * p.2 - p.1 - p.2) ≤ 1 := by
        have h1 : 0 ≤ ((p.1 * p.2 : ℝ) - 1) * (21 / 20 : ℝ) ^ (p.1 * p.2) := by
          have : (4 : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) := by
            have ha' : (2 : ℝ) ≤ p.1 := by exact_mod_cast ha
            have hb' : (2 : ℝ) ≤ p.2 := by exact_mod_cast hb
            nlinarith
          have : (0 : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) - 1 := by linarith
          positivity
        exact (mul_le_mul_of_nonneg_left hρ_pow h1).trans hfac
      rw [hpow_split]
      calc
        ((p.1 * p.2 : ℝ) - 1) * (gNat p.1 : ℝ) * (gNat p.2 : ℝ) *
            ((21 / 20 : ℝ) ^ (p.1 * p.2) * ρ₀ ^ (p.1 * p.2 - p.1 - p.2) * (ρ₀ ^ p.1 * ρ₀ ^ p.2))
          = (((p.1 * p.2 : ℝ) - 1) * (21 / 20 : ℝ) ^ (p.1 * p.2) * ρ₀ ^ (p.1 * p.2 - p.1 - p.2)) *
            (((gNat p.1 : ℝ) * ρ₀ ^ p.1) * ((gNat p.2 : ℝ) * ρ₀ ^ p.2)) := by ring
        _ ≤ 1 * (((gNat p.1 : ℝ) * ρ₀ ^ p.1) * ((gNat p.2 : ℝ) * ρ₀ ^ p.2)) :=
            mul_le_mul_of_nonneg_right hfac' (by positivity)
        _ = ((gNat p.1 : ℝ) * ρ₀ ^ p.1) * ((gNat p.2 : ℝ) * ρ₀ ^ p.2) := one_mul _
    calc
      (∑ k ∈ Finset.Ico 4 N, ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k)
        ≤ ∑ p ∈ S2, g p := by
          rw [hlhs]
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => ?_)
          have hp' := Finset.mem_product.mp hp
          have ha' : (2 : ℝ) ≤ p.1 := by exact_mod_cast (Finset.mem_Ico.mp hp'.1).1
          have hb' : (2 : ℝ) ≤ p.2 := by exact_mod_cast (Finset.mem_Ico.mp hp'.2).1
          dsimp [g]
          have : (0 : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) - 1 := by nlinarith
          positivity
      _ ≤ ∑ p ∈ S2, ((if p = (2, 2) then 3 * (21 / 20 : ℝ) ^ 4 * (1 / 4 : ℝ) ^ 4 else 0) +
            (if p = (2, 3) then 10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 else 0) +
            (if p = (3, 2) then 10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 else 0) +
            ((gNat p.1 : ℝ) * ρ₀ ^ p.1) * ((gNat p.2 : ℝ) * ρ₀ ^ p.2)) :=
          Finset.sum_le_sum hpoint
      _ = (∑ p ∈ S2, if p = (2, 2) then 3 * (21 / 20 : ℝ) ^ 4 * (1 / 4 : ℝ) ^ 4 else 0) +
          (∑ p ∈ S2, if p = (2, 3) then 10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 else 0) +
          (∑ p ∈ S2, if p = (3, 2) then 10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 else 0) +
          (∑ a ∈ Finset.Ico 2 N, (gNat a : ℝ) * ρ₀ ^ a) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            sq, Finset.sum_mul_sum, ← Finset.sum_product']
      _ ≤ 3 * (21 / 20 : ℝ) ^ 4 * (1 / 4 : ℝ) ^ 4 +
          10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 +
          10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 +
          (27 / 100 : ℝ) ^ 2 := by
          have hi1 : (∑ p ∈ S2, if p = (2, 2) then 3 * (21 / 20 : ℝ) ^ 4 * (1 / 4 : ℝ) ^ 4 else 0) ≤
              3 * (21 / 20 : ℝ) ^ 4 * (1 / 4 : ℝ) ^ 4 := by
            rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
          have hi2 : (∑ p ∈ S2, if p = (2, 3) then 10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 else 0) ≤
              10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 := by
            rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
          have hi3 : (∑ p ∈ S2, if p = (3, 2) then 10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 else 0) ≤
              10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 := by
            rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
          have hnn : 0 ≤ ∑ a ∈ Finset.Ico 2 N, (gNat a : ℝ) * ρ₀ ^ a :=
            Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ρ₀_pos.le _)
          have hsq := pow_le_pow_left₀ hnn hS2_sum 2
          linarith
      _ ≤ 1 / 8 := by norm_num
  -- Now relate `∑_{j < M} wBound j * r₁^j` to `4 * ∑_{k ≥ 4} (k - 1) * mNat k * r₁^k ≤ 1 / 2`.
  have hM_sum_sub : Summable fun k : ℕ => ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k := by
    have h0 : Summable fun k : ℕ => (mNat k : ℝ) * r₁ ^ k := by
      simpa using summable_poly_mNat 0 r₁_pos.le r₁_lt_sqrt_ρ₀
    exact (hM1.sub h0).congr fun k => by ring
  have hM_tsum_le : (∑' k : ℕ, ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k) ≤ 1 / 8 := by
    have hpart : ∀ N : ℕ, (∑ k ∈ Finset.range N, ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k) ≤ 1 / 8 := by
      intro N
      by_cases hN4 : N ≤ 4
      · have h0 : (∑ k ∈ Finset.range N, ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k) = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          have hk' := Finset.mem_range.mp hk
          rw [mNat_eq_zero_of_lt_four (by omega)]; simp
        rw [h0]; norm_num
      · have heq : (∑ k ∈ Finset.range N, ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k) =
            ∑ k ∈ Finset.Ico 4 N, ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k := by
          symm
          apply Finset.sum_subset
          · intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr hk.2
          · intro k hk hnot
            rw [Finset.mem_range] at hk; rw [Finset.mem_Ico] at hnot
            rw [mNat_eq_zero_of_lt_four (by omega)]; simp
        rw [heq]; exact hM_bound N
    exact hM_sum_sub.tsum_le_of_sum_range_le hpart
  have hw_part : ∀ M : ℕ, (∑ j ∈ Finset.range M, wBound j * r₁ ^ j) ≤ 1 / 2 := by
    intro M
    have hj_eq : ∀ j ∈ Finset.Ico 1 M,
        wBound j * r₁ ^ j = 4 * ∑' k : ℕ, (if j < k then (mNat k : ℝ) * r₁ ^ k else 0) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      unfold wBound
      rw [if_neg (by omega), mul_assoc, ← tsum_mul_right]
      congr 1
      have hs0 : Summable fun k : ℕ => (mNat k : ℝ) * r₁ ^ k := by
        simpa using summable_poly_mNat 0 r₁_pos.le r₁_lt_sqrt_ρ₀
      have hs_ite : Summable fun k : ℕ => if j < k then (mNat k : ℝ) * r₁ ^ k else 0 :=
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by split_ifs; exact le_rfl; positivity) hs0
      rw [← hs_ite.sum_add_tsum_nat_add (j + 1)]
      have hzero : (∑ k ∈ Finset.range (j + 1), if j < k then (mNat k : ℝ) * r₁ ^ k else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        rw [Finset.mem_range] at hk; rw [if_neg (by omega)]
      rw [hzero, zero_add]
      apply tsum_congr
      intro k
      rw [if_pos (by omega), mul_assoc, ← pow_add, show k + 1 + j = k + (j + 1) by omega,
        show k + j + 1 = k + (j + 1) by omega]
    have hsplit : (∑ j ∈ Finset.range M, wBound j * r₁ ^ j) =
        ∑ j ∈ Finset.Ico 1 M, wBound j * r₁ ^ j := by
      cases M with
      | zero => simp
      | succ m =>
        symm
        apply Finset.sum_subset
        · intro j hj; rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr hj.2
        · intro j hj hnot
          rw [Finset.mem_range] at hj; rw [Finset.mem_Ico] at hnot
          have hj0 : j = 0 := by omega
          subst hj0; simp [wBound]
    rw [hsplit, Finset.sum_congr rfl hj_eq, ← Finset.mul_sum]
    have hs0 : Summable fun k : ℕ => (mNat k : ℝ) * r₁ ^ k := by
      simpa using summable_poly_mNat 0 r₁_pos.le r₁_lt_sqrt_ρ₀
    have hsum_comm :
        (∑ j ∈ Finset.Ico 1 M, ∑' k : ℕ, (if j < k then (mNat k : ℝ) * r₁ ^ k else 0)) =
        ∑' k : ℕ, ∑ j ∈ Finset.Ico 1 M, (if j < k then (mNat k : ℝ) * r₁ ^ k else 0) := by
      rw [Summable.tsum_finsetSum]
      intro j _
      exact Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs; exact le_rfl; positivity) hs0
    rw [hsum_comm]
    have hpoint_k : ∀ k : ℕ,
        (∑ j ∈ Finset.Ico 1 M, (if j < k then (mNat k : ℝ) * r₁ ^ k else 0)) ≤
        ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k := by
      intro k
      by_cases hk4 : k < 4
      · rw [mNat_eq_zero_of_lt_four hk4]; simp
      have hcard : ((Finset.Ico 1 M).filter (· < k)).card ≤ k - 1 := by
        have hsub : (Finset.Ico 1 M).filter (· < k) ⊆ Finset.Ico 1 k := by
          intro j hj
          obtain ⟨hjm, hjk⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hjm).1, hjk⟩
        exact (Finset.card_le_card hsub).trans_eq (Nat.card_Ico 1 k)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (((Finset.Ico 1 M).filter (· < k)).card : ℝ) ≤ (k : ℝ) - 1 := by
        have h1 : (((Finset.Ico 1 M).filter (· < k)).card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast hcard
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at h1
      calc
        _ ≤ ((k : ℝ) - 1) * ((mNat k : ℝ) * r₁ ^ k) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k := by ring
    have hs_lhs : Summable fun k : ℕ =>
        ∑ j ∈ Finset.Ico 1 M, (if j < k then (mNat k : ℝ) * r₁ ^ k else 0) :=
      Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        hpoint_k hM_sum_sub
    have hle := (hs_lhs.tsum_le_tsum hpoint_k hM_sum_sub).trans hM_tsum_le
    linarith
  have hsum : Summable fun j : ℕ => wBound j * r₁ ^ j :=
    summable_of_sum_range_le (fun j => mul_nonneg (wBound_nonneg j) (pow_nonneg r₁_pos.le j)) hw_part
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hw_part⟩

/-- Choose `δ₂ ≤ δ₁` so that for all `|θ| ≤ δ₂`, `‖ρRoot θ‖ ≤ r₁` and `103/100 ≤ ‖invρRoot θ‖ * r₁`. -/
lemma exists_δ₂ :
    ∃ δ₂ : ℝ, 0 < δ₂ ∧ δ₂ ≤ δ₀ ∧
      (∀ θ : ℝ, |θ| ≤ δ₂ → ‖ρRoot θ‖ ≤ r₁) ∧
      (∀ θ : ℝ, |θ| ≤ δ₂ → (103 / 100 : ℝ) ≤ ‖invρRoot θ‖ * r₁) ∧
      (∃ K₃ : ℝ, 0 ≤ K₃ ∧ ∀ θ : ℝ, |θ| ≤ δ₂ → ‖wRoot θ - wApprox θ‖ ≤ K₃ * |θ| ^ 3) := by
  obtain ⟨δ₁, K₃, hδ₁_pos, hδ₁_le, hK3_nn, htaylor⟩ := wRoot_taylor_cubic
  set M_w : ℝ := μVal + (σSqVal / 2) + K₃
  have hMw_pos : 0 < M_w := by dsimp [M_w]; linarith [μVal_pos, σSqVal_pos]
  -- For `|wRoot θ - w₀| ≤ 1/100`, `exp(1/100) ≤ 102/100` and `exp(-1/100) ≥ 99/100`.
  set δ₂ : ℝ := min δ₁ (min 1 (1 / (100 * M_w)))
  have hδ₂_pos : 0 < δ₂ := lt_min hδ₁_pos (lt_min zero_lt_one (div_pos zero_lt_one (by positivity)))
  have hδ₂_le1 : δ₂ ≤ δ₁ := min_le_left _ _
  refine ⟨δ₂, hδ₂_pos, hδ₂_le1.trans hδ₁_le, ?_, ?_, ⟨K₃, hK3_nn, fun θ hθ => htaylor θ (hθ.trans hδ₂_le1)⟩⟩
  · intro θ hθ
    have hθ1 : |θ| ≤ 1 := hθ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hθM : |θ| ≤ 1 / (100 * M_w) := hθ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hw_dist : ‖wRoot θ - (w₀ : ℂ)‖ ≤ 1 / 100 := by
      have h1 := htaylor θ (hθ.trans hδ₂_le1)
      have h2 : ‖wApprox θ - (w₀ : ℂ)‖ ≤ (μVal + σSqVal / 2) * |θ| := by
        have hsub : wApprox θ - (w₀ : ℂ) =
            Complex.I * (μVal : ℂ) * (θ : ℂ) - ((σSqVal / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2 := by
          unfold wApprox; ring
        rw [hsub]
        have hsq : |θ| ^ 2 ≤ |θ| := by nlinarith [abs_nonneg θ]
        calc
          _ ≤ ‖Complex.I * (μVal : ℂ) * (θ : ℂ)‖ + ‖((σSqVal / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2‖ :=
            norm_sub_le _ _
          _ = μVal * |θ| + (σSqVal / 2) * |θ| ^ 2 := by
            simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos μVal_pos, abs_of_pos (half_pos σSqVal_pos)]
          _ ≤ (μVal + σSqVal / 2) * |θ| := by nlinarith [σSqVal_pos]
      have h3 : |θ| ^ 3 ≤ |θ| := by
        have hsq : |θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg θ]
        nlinarith [abs_nonneg θ]
      have htri : ‖wRoot θ - (w₀ : ℂ)‖ ≤ ‖wRoot θ - wApprox θ‖ + ‖wApprox θ - (w₀ : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hMle : M_w * |θ| ≤ 1 / 100 := by
        have := (le_div_iff₀ (show (0 : ℝ) < 100 * M_w by positivity)).mp hθM
        linarith
      dsimp [M_w] at hMle
      nlinarith
    have hre : w₀ - 1 / 100 ≤ (wRoot θ).re := by
      have h1 : |(wRoot θ).re - w₀| ≤ 1 / 100 := by
        calc
          |(wRoot θ).re - w₀| = |(wRoot θ - (w₀ : ℂ)).re| := by simp
          _ ≤ ‖wRoot θ - (w₀ : ℂ)‖ := Complex.abs_re_le_norm _
          _ ≤ 1 / 100 := hw_dist
      linarith [(abs_le.mp h1).1]
    unfold ρRoot
    rw [Complex.norm_exp, Complex.neg_re]
    calc
      Real.exp (-(wRoot θ).re) ≤ Real.exp (-(w₀ - 1 / 100)) := Real.exp_le_exp.mpr (by linarith)
      _ = ρ₀ * Real.exp (1 / 100) := by
        rw [neg_sub, sub_eq_add_neg, add_comm, Real.exp_add, exp_neg_w₀]
      _ ≤ ρ₀ * (21 / 20 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ ρ₀_pos.le
        have hb := Real.exp_bound (x := (1 / 100 : ℝ)) (n := 2) (by norm_num) (by norm_num)
        rw [Finset.sum_range_succ, Finset.sum_range_one] at hb
        simp only [pow_zero, Nat.factorial, div_one, pow_one, Nat.cast_one] at hb
        norm_num at hb
        linarith [(abs_le.mp hb).2]
      _ = r₁ := by unfold r₁; ring
  · intro θ hθ
    have hθ1 : |θ| ≤ 1 := hθ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hθM : |θ| ≤ 1 / (100 * M_w) := hθ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hw_dist : ‖wRoot θ - (w₀ : ℂ)‖ ≤ 1 / 100 := by
      have h1 := htaylor θ (hθ.trans hδ₂_le1)
      have h2 : ‖wApprox θ - (w₀ : ℂ)‖ ≤ (μVal + σSqVal / 2) * |θ| := by
        have hsub : wApprox θ - (w₀ : ℂ) =
            Complex.I * (μVal : ℂ) * (θ : ℂ) - ((σSqVal / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2 := by
          unfold wApprox; ring
        rw [hsub]
        have hsq : |θ| ^ 2 ≤ |θ| := by nlinarith [abs_nonneg θ]
        calc
          _ ≤ ‖Complex.I * (μVal : ℂ) * (θ : ℂ)‖ + ‖((σSqVal / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2‖ :=
            norm_sub_le _ _
          _ = μVal * |θ| + (σSqVal / 2) * |θ| ^ 2 := by
            simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos μVal_pos, abs_of_pos (half_pos σSqVal_pos)]
          _ ≤ (μVal + σSqVal / 2) * |θ| := by nlinarith [σSqVal_pos]
      have h3 : |θ| ^ 3 ≤ |θ| := by
        have hsq : |θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg θ]
        nlinarith [abs_nonneg θ]
      have htri : ‖wRoot θ - (w₀ : ℂ)‖ ≤ ‖wRoot θ - wApprox θ‖ + ‖wApprox θ - (w₀ : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hMle : M_w * |θ| ≤ 1 / 100 := by
        have := (le_div_iff₀ (show (0 : ℝ) < 100 * M_w by positivity)).mp hθM
        linarith
      dsimp [M_w] at hMle
      nlinarith
    have hre : w₀ - 1 / 100 ≤ (wRoot θ).re := by
      have h1 : |(wRoot θ).re - w₀| ≤ 1 / 100 := by
        calc
          |(wRoot θ).re - w₀| = |(wRoot θ - (w₀ : ℂ)).re| := by simp
          _ ≤ ‖wRoot θ - (w₀ : ℂ)‖ := Complex.abs_re_le_norm _
          _ ≤ 1 / 100 := hw_dist
      linarith [(abs_le.mp h1).1]
    unfold invρRoot
    rw [Complex.norm_exp]
    have hexp_ge : Real.exp (-(1 / 100 : ℝ)) ≥ 99 / 100 := by
      have h1 := Real.add_one_le_exp (-(1 / 100 : ℝ))
      linarith
    have hexp_w0 : Real.exp w₀ = ρ₀⁻¹ := by
      unfold w₀; rw [Real.exp_neg, Real.exp_log ρ₀_pos]
    calc
      (103 / 100 : ℝ) ≤ (99 / 100 : ℝ) * (21 / 20 : ℝ) := by norm_num
      _ = (ρ₀⁻¹ * (99 / 100 : ℝ)) * r₁ := by unfold r₁; field_simp [ρ₀_pos.ne']
      _ ≤ (ρ₀⁻¹ * Real.exp (-(1 / 100 : ℝ))) * r₁ := by
          apply mul_le_mul_of_nonneg_right _ r₁_pos.le
          exact mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.mpr ρ₀_pos.le)
      _ = Real.exp (w₀ - 1 / 100) * r₁ := by
          rw [sub_eq_add_neg, Real.exp_add, hexp_w0]
      _ ≤ Real.exp (wRoot θ).re * r₁ :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) r₁_pos.le

def δ₂ : ℝ := exists_δ₂.choose

lemma δ₂_pos : 0 < δ₂ := exists_δ₂.choose_spec.1
lemma δ₂_le_δ₀ : δ₂ ≤ δ₀ := exists_δ₂.choose_spec.2.1
lemma norm_ρRoot_le_r₁ {θ : ℝ} (hθ : |θ| ≤ δ₂) : ‖ρRoot θ‖ ≤ r₁ :=
  exists_δ₂.choose_spec.2.2.1 θ hθ
lemma norm_invρRoot_mul_r₁_ge {θ : ℝ} (hθ : |θ| ≤ δ₂) : (103 / 100 : ℝ) ≤ ‖invρRoot θ‖ * r₁ :=
  exists_δ₂.choose_spec.2.2.2.1 θ hθ
lemma wRoot_taylor_on_δ₂ :
    ∃ K₃ : ℝ, 0 ≤ K₃ ∧ ∀ θ : ℝ, |θ| ≤ δ₂ → ‖wRoot θ - wApprox θ‖ ≤ K₃ * |θ| ^ 3 :=
  exists_δ₂.choose_spec.2.2.2.2

lemma norm_coeff_WSeries_le {θ : ℝ} (hθ : |θ| ≤ δ₂) (j : ℕ) :
    ‖PowerSeries.coeff j (WSeries θ)‖ ≤ wBound j := by
  have hθ0 : |θ| ≤ δ₀ := hθ.trans δ₂_le_δ₀
  unfold WSeries HSeries
  simp only [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases j with
  | zero =>
    simp [hCoeff_zero hθ0, wBound]
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, sub_zero]
    unfold hCoeff wBound
    rw [if_neg (by omega)]
    have hnorm := summable_hCoeff_terms hθ0 (m + 1)
    have hM_shift : Summable fun k : ℕ => 4 * ((mNat (k + (m + 1) + 1) : ℝ) * r₁ ^ (k + 1)) := by
      have h0 : Summable fun n : ℕ => (mNat n : ℝ) * r₁ ^ n := by
        simpa using summable_poly_mNat 0 r₁_pos.le r₁_lt_sqrt_ρ₀
      have h1 := (summable_nat_add_iff (m + 2)).mpr h0
      have h2 := h1.mul_left (4 * r₁⁻¹ ^ (m + 1))
      refine h2.congr fun k => ?_
      have hr : r₁ ^ (k + (m + 2)) = r₁ ^ (m + 1) * r₁ ^ (k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hr, show k + (m + 2) = k + (m + 1) + 1 by omega]
      have hne : r₁ ^ (m + 1) ≠ 0 := pow_ne_zero _ r₁_pos.ne'
      rw [inv_pow]; field_simp
    have hle : ∀ k : ℕ, ‖(-PowerSeries.coeff (k + (m + 1) + 1) (QSeries θ)) * ρRoot θ ^ (k + 1)‖ ≤
        4 * ((mNat (k + (m + 1) + 1) : ℝ) * r₁ ^ (k + 1)) := by
      intro k
      rw [coeff_QSeries_ge_two θ (by omega), norm_mul, norm_neg, norm_mul, norm_neg,
        show ‖(4 : ℂ)‖ = 4 by norm_num, norm_pow]
      have hu : ‖Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 1 := by rw [Complex.norm_exp]; simp
      have h1 := norm_mSeq_le hu (k + (m + 1) + 1)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_ρRoot_le_r₁ hθ) (k + 1)
      calc
        4 * ‖mSeq (Complex.exp (Complex.I * (θ : ℂ))) (k + (m + 1) + 1)‖ * ‖ρRoot θ‖ ^ (k + 1)
          ≤ 4 * (mNat (k + (m + 1) + 1) : ℝ) * r₁ ^ (k + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity) (by positivity)
        _ = 4 * ((mNat (k + (m + 1) + 1) : ℝ) * r₁ ^ (k + 1)) := by ring
    calc
      ‖∑' k : ℕ, (-PowerSeries.coeff (k + (m + 1) + 1) (QSeries θ)) * ρRoot θ ^ (k + 1)‖
        ≤ ∑' k : ℕ, ‖(-PowerSeries.coeff (k + (m + 1) + 1) (QSeries θ)) * ρRoot θ ^ (k + 1)‖ :=
          norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' k : ℕ, 4 * ((mNat (k + (m + 1) + 1) : ℝ) * r₁ ^ (k + 1)) :=
          hnorm.tsum_le_tsum hle hM_shift
      _ = 4 * ∑' k : ℕ, (mNat (k + (m + 1) + 1) : ℝ) * r₁ ^ (k + 1) := tsum_mul_left

lemma coeff_pow_eq_zero_of_const_zero {R : Type*} [CommRing R] {U : PowerSeries R}
    (hU0 : PowerSeries.coeff 0 U = 0) {m n : ℕ} (hmn : n < m) :
    PowerSeries.coeff n (U ^ m) = 0 := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, coeff_mul_range]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    by_cases hkn : k = n
    · subst hkn; rw [Nat.sub_self, hU0, mul_zero]
    · rw [ih (by omega), zero_mul]

/-- Formal square root `SSeries θ = ∑ cCoeff m * (-WSeries θ)^m` and inverse square root `InvSSeries0`. -/
def SSeries (θ : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.range (n + 1), (cCoeff m : ℂ) * PowerSeries.coeff n ((-WSeries θ) ^ m)

def InvSSeries0 : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.range (n + 1), (dCoeff m : ℂ) * PowerSeries.coeff n ((-WSeries 0) ^ m)

def geomW0 : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff n ((-WSeries 0) ^ m)

lemma coeff_zero_neg_WSeries {θ : ℝ} (hθ : |θ| ≤ δ₀) :
    PowerSeries.coeff 0 (-WSeries θ) = 0 := by
  simp [WSeries, HSeries, hCoeff_zero hθ]

lemma SSeries_sq {θ : ℝ} (hθ : |θ| ≤ δ₀) : SSeries θ * SSeries θ = HSeries θ := by
  set U : PowerSeries ℂ := -WSeries θ
  have hU0 : PowerSeries.coeff 0 U = 0 := coeff_zero_neg_WSeries hθ
  apply PowerSeries.ext
  intro n
  rw [coeff_mul_range]
  simp only [SSeries, PowerSeries.coeff_mk]
  have hext (k : ℕ) (hk : k ≤ n) :
      (∑ i ∈ Finset.range (k + 1), (cCoeff i : ℂ) * PowerSeries.coeff k (U ^ i)) =
        ∑ i ∈ Finset.range (n + 1), (cCoeff i : ℂ) * PowerSeries.coeff k (U ^ i) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    rw [Finset.mem_range] at hi
    rw [coeff_pow_eq_zero_of_const_zero hU0 (by omega), mul_zero]
  have h1 :
      (∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (k + 1), (cCoeff i : ℂ) * PowerSeries.coeff k (U ^ i)) *
        (∑ j ∈ Finset.range (n - k + 1), (cCoeff j : ℂ) * PowerSeries.coeff (n - k) (U ^ j))) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n + 1), (cCoeff i : ℂ) * PowerSeries.coeff k (U ^ i)) *
        (∑ j ∈ Finset.range (n + 1), (cCoeff j : ℂ) * PowerSeries.coeff (n - k) (U ^ j)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [hext k (by omega), hext (n - k) (by omega)]
  rw [h1]
  have h2 :
      (∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n + 1), (cCoeff i : ℂ) * PowerSeries.coeff k (U ^ i)) *
        (∑ j ∈ Finset.range (n + 1), (cCoeff j : ℂ) * PowerSeries.coeff (n - k) (U ^ j))) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (cCoeff i : ℂ) * (cCoeff j : ℂ) * PowerSeries.coeff n (U ^ (i + j)) := by
    have hmul_sum (k : ℕ) :
        (∑ i ∈ Finset.range (n + 1), (cCoeff i : ℂ) * PowerSeries.coeff k (U ^ i)) *
        (∑ j ∈ Finset.range (n + 1), (cCoeff j : ℂ) * PowerSeries.coeff (n - k) (U ^ j)) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (cCoeff i : ℂ) * (cCoeff j : ℂ) *
            (PowerSeries.coeff k (U ^ i) * PowerSeries.coeff (n - k) (U ^ j)) := by
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    simp_rw [hmul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.mul_sum, ← coeff_mul_range, ← pow_add]
  rw [h2]
  have h3 :
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (cCoeff i : ℂ) * (cCoeff j : ℂ) * PowerSeries.coeff n (U ^ (i + j))) =
      ∑ m ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (m + 1), (cCoeff i : ℂ) * (cCoeff (m - i) : ℂ)) *
          PowerSeries.coeff n (U ^ m) := by
    have hdiag :
        (∑ m ∈ Finset.range (n + 1),
          (∑ i ∈ Finset.range (m + 1), (cCoeff i : ℂ) * (cCoeff (m - i) : ℂ)) *
            PowerSeries.coeff n (U ^ m)) =
        ∑ m ∈ Finset.range (n + 1),
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
            (cCoeff p.1 : ℂ) * (cCoeff p.2 : ℂ) * PowerSeries.coeff n (U ^ (p.1 + p.2)) := by
      apply Finset.sum_congr rfl; intro m _
      rw [Finset.sum_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => (cCoeff i : ℂ) * (cCoeff j : ℂ) * PowerSeries.coeff n (U ^ (i + j))) m]
      apply Finset.sum_congr rfl; intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [Nat.add_sub_cancel' (by omega)]
    rw [hdiag, ← Finset.sum_biUnion]
    · symm
      rw [← Finset.sum_product']
      apply Finset.sum_subset
      · intro ⟨i, j⟩ hij
        obtain ⟨m, hm, hijm⟩ := Finset.mem_biUnion.mp hij
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hijm
        rw [Finset.mem_range] at hm
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      · intro ⟨i, j⟩ _ hnot
        have hgt : n < i + j := by
          by_contra hle; push Not at hle; apply hnot
          exact Finset.mem_biUnion.mpr ⟨i + j, Finset.mem_range.mpr (by omega),
            Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
        rw [coeff_pow_eq_zero_of_const_zero hU0 hgt, mul_zero]
    · intro m₁ _ m₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp1 hp2
      exact hne (hp1.symm.trans hp2)
  rw [h3]
  have hc_conv : ∀ m : ℕ, (∑ i ∈ Finset.range (m + 1), (cCoeff i : ℂ) * (cCoeff (m - i) : ℂ)) =
      if m = 0 then 1 else if m = 1 then -1 else 0 := by
    intro m
    have h := congrArg (PowerSeries.coeff m) cSeriesC_sq
    rw [coeff_mul_range] at h
    simp only [cSeriesC, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_X] at h
    rw [h]
    cases m with
    | zero => simp
    | succ k => cases k <;> simp
  simp_rw [hc_conv]
  cases n with
  | zero =>
    rw [Finset.sum_range_one]
    simp [HSeries, hCoeff_zero hθ]
  | succ k =>
    rw [Finset.sum_range_succ']
    have hrest : (∑ m ∈ Finset.range (k + 1),
        (if m + 1 = 0 then (1 : ℂ) else if m + 1 = 1 then -1 else 0) *
          PowerSeries.coeff (k + 1) (U ^ (m + 1))) = -PowerSeries.coeff (k + 1) U := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m _ hm; simp [hm]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
    rw [hrest]
    simp only [ite_true, pow_zero, one_mul, PowerSeries.coeff_one, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ite_false, add_zero]
    dsimp [U]; unfold WSeries
    simp [PowerSeries.coeff_one]

lemma InvSSeries0_sq : InvSSeries0 * InvSSeries0 = geomW0 := by
  have h0 : |(0 : ℝ)| ≤ δ₀ := by simpa using δ₀_pos.le
  set U : PowerSeries ℂ := -WSeries 0
  have hU0 : PowerSeries.coeff 0 U = 0 := coeff_zero_neg_WSeries h0
  apply PowerSeries.ext; intro n
  rw [coeff_mul_range]
  simp only [InvSSeries0, geomW0, PowerSeries.coeff_mk]
  have hext (k : ℕ) (hk : k ≤ n) :
      (∑ i ∈ Finset.range (k + 1), (dCoeff i : ℂ) * PowerSeries.coeff k (U ^ i)) =
        ∑ i ∈ Finset.range (n + 1), (dCoeff i : ℂ) * PowerSeries.coeff k (U ^ i) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    rw [Finset.mem_range] at hi
    rw [coeff_pow_eq_zero_of_const_zero hU0 (by omega), mul_zero]
  have h1 :
      (∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (k + 1), (dCoeff i : ℂ) * PowerSeries.coeff k (U ^ i)) *
        (∑ j ∈ Finset.range (n - k + 1), (dCoeff j : ℂ) * PowerSeries.coeff (n - k) (U ^ j))) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n + 1), (dCoeff i : ℂ) * PowerSeries.coeff k (U ^ i)) *
        (∑ j ∈ Finset.range (n + 1), (dCoeff j : ℂ) * PowerSeries.coeff (n - k) (U ^ j)) := by
    apply Finset.sum_congr rfl; intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [hext k (by omega), hext (n - k) (by omega)]
  rw [h1]
  have h2 :
      (∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n + 1), (dCoeff i : ℂ) * PowerSeries.coeff k (U ^ i)) *
        (∑ j ∈ Finset.range (n + 1), (dCoeff j : ℂ) * PowerSeries.coeff (n - k) (U ^ j))) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (dCoeff i : ℂ) * (dCoeff j : ℂ) * PowerSeries.coeff n (U ^ (i + j)) := by
    have hmul_sum (k : ℕ) :
        (∑ i ∈ Finset.range (n + 1), (dCoeff i : ℂ) * PowerSeries.coeff k (U ^ i)) *
        (∑ j ∈ Finset.range (n + 1), (dCoeff j : ℂ) * PowerSeries.coeff (n - k) (U ^ j)) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (dCoeff i : ℂ) * (dCoeff j : ℂ) *
            (PowerSeries.coeff k (U ^ i) * PowerSeries.coeff (n - k) (U ^ j)) := by
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    simp_rw [hmul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.mul_sum, ← coeff_mul_range, ← pow_add]
  rw [h2]
  have h3 :
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (dCoeff i : ℂ) * (dCoeff j : ℂ) * PowerSeries.coeff n (U ^ (i + j))) =
      ∑ m ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (m + 1), (dCoeff i : ℂ) * (dCoeff (m - i) : ℂ)) *
          PowerSeries.coeff n (U ^ m) := by
    have hdiag :
        (∑ m ∈ Finset.range (n + 1),
          (∑ i ∈ Finset.range (m + 1), (dCoeff i : ℂ) * (dCoeff (m - i) : ℂ)) *
            PowerSeries.coeff n (U ^ m)) =
        ∑ m ∈ Finset.range (n + 1),
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
            (dCoeff p.1 : ℂ) * (dCoeff p.2 : ℂ) * PowerSeries.coeff n (U ^ (p.1 + p.2)) := by
      apply Finset.sum_congr rfl; intro m _
      rw [Finset.sum_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => (dCoeff i : ℂ) * (dCoeff j : ℂ) * PowerSeries.coeff n (U ^ (i + j))) m]
      apply Finset.sum_congr rfl; intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [Nat.add_sub_cancel' (by omega)]
    rw [hdiag, ← Finset.sum_biUnion]
    · symm; rw [← Finset.sum_product']
      apply Finset.sum_subset
      · intro ⟨i, j⟩ hij
        obtain ⟨m, hm, hijm⟩ := Finset.mem_biUnion.mp hij
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hijm
        rw [Finset.mem_range] at hm
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      · intro ⟨i, j⟩ _ hnot
        have hgt : n < i + j := by
          by_contra hle; push Not at hle; apply hnot
          exact Finset.mem_biUnion.mpr ⟨i + j, Finset.mem_range.mpr (by omega),
            Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
        rw [coeff_pow_eq_zero_of_const_zero hU0 hgt, mul_zero]
    · intro m₁ _ m₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp1 hp2
      exact hne (hp1.symm.trans hp2)
  rw [h3]
  apply Finset.sum_congr rfl; intro m _
  have hd : ∑ i ∈ Finset.range (m + 1), (dCoeff i : ℂ) * (dCoeff (m - i) : ℂ) = 1 := by
    simpa [coeff_mul_range, dSeriesC] using dSeriesC_sq_coeff m
  rw [hd, one_mul]

lemma HSeries0_mul_geomW0 : HSeries 0 * geomW0 = 1 := by
  have h0 : |(0 : ℝ)| ≤ δ₀ := by simpa using δ₀_pos.le
  set U : PowerSeries ℂ := -WSeries 0
  have hU0 : PowerSeries.coeff 0 U = 0 := coeff_zero_neg_WSeries h0
  have hH : HSeries 0 = 1 - U := by dsimp [U]; unfold WSeries; ring
  rw [hH]
  apply PowerSeries.ext; intro n
  rw [sub_mul, one_mul, map_sub, coeff_mul_range]
  simp only [geomW0, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  have hext (k : ℕ) (hk : k ≤ n) :
      (∑ m ∈ Finset.range (n - k + 1), PowerSeries.coeff (n - k) (U ^ m)) =
        ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - k) (U ^ m) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro m _ hm; rw [Finset.mem_range] at hm
    exact coeff_pow_eq_zero_of_const_zero hU0 (by omega)
  have h1 :
      (∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k U *
        ∑ m ∈ Finset.range (n - k + 1), PowerSeries.coeff (n - k) (U ^ m)) =
      ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff n (U ^ (m + 1)) := by
    have h1a :
        (∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k U *
          ∑ m ∈ Finset.range (n - k + 1), PowerSeries.coeff (n - k) (U ^ m)) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff k U * PowerSeries.coeff (n - k) (U ^ m) := by
      apply Finset.sum_congr rfl; intro k hk
      rw [hext k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), Finset.mul_sum]
    rw [h1a, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _
    rw [← coeff_mul_range, ← pow_succ']
  rw [h1, Finset.sum_range_succ (fun m => PowerSeries.coeff n (U ^ (m + 1))) n,
    coeff_pow_eq_zero_of_const_zero hU0 (Nat.lt_succ_self n), add_zero,
    Finset.sum_range_succ' (fun m => PowerSeries.coeff n (U ^ m)) n]
  simp only [pow_zero, PowerSeries.coeff_one]; ring

lemma SSeries0_mul_InvSSeries0 : SSeries 0 * InvSSeries0 = 1 := by
  have h0 : |(0 : ℝ)| ≤ δ₀ := by simpa using δ₀_pos.le
  apply eq_of_sq_eq_of_const_one
  · simp [coeff_mul_range, SSeries, InvSSeries0, cCoeff, dCoeff]
  · simp
  · rw [show (SSeries 0 * InvSSeries0) * (SSeries 0 * InvSSeries0) =
        (SSeries 0 * SSeries 0) * (InvSSeries0 * InvSSeries0) by ring,
      SSeries_sq h0, InvSSeries0_sq, HSeries0_mul_geomW0, one_mul]

lemma GSeries_factor {θ : ℝ} (hθ : |θ| ≤ δ₀) :
    1 - PowerSeries.C (2 : ℂ) * GSeries (Complex.exp (Complex.I * (θ : ℂ))) =
      PowerSeries.rescale (invρRoot θ) cSeriesC * SSeries θ := by
  apply eq_of_sq_eq_of_const_one
  · simp [GSeries, gSeq_zero]
  · simp [coeff_mul_range, cSeriesC, SSeries, cCoeff]
  · rw [GSeries_quad,
      show (PowerSeries.rescale (invρRoot θ) cSeriesC * SSeries θ) *
          (PowerSeries.rescale (invρRoot θ) cSeriesC * SSeries θ) =
        (PowerSeries.rescale (invρRoot θ) cSeriesC * PowerSeries.rescale (invρRoot θ) cSeriesC) *
          (SSeries θ * SSeries θ) by ring,
      rescale_cSeriesC_sq, SSeries_sq hθ, HSeries_factor hθ]
    rfl

lemma LSeriesC_factor :
    LSeriesC = PowerSeries.rescale (ρ₀⁻¹ : ℂ) dSeriesC *
      (InvSSeries0 * (PowerSeries.X + MLSeriesC)) := by
  have h0 : |(0 : ℝ)| ≤ δ₀ := by simpa using δ₀_pos.le
  have hG := GSeries_factor h0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, invρRoot_zero] at hG
  have hL := LSeriesC_eq
  rw [hG] at hL
  have hmul := congrArg (fun p => PowerSeries.rescale (ρ₀⁻¹ : ℂ) dSeriesC * InvSSeries0 * p) hL
  have hid : PowerSeries.rescale (ρ₀⁻¹ : ℂ) dSeriesC * InvSSeries0 *
      (PowerSeries.rescale (ρ₀⁻¹ : ℂ) cSeriesC * SSeries 0) = 1 := by
    calc
      _ = (PowerSeries.rescale (ρ₀⁻¹ : ℂ) cSeriesC * PowerSeries.rescale (ρ₀⁻¹ : ℂ) dSeriesC) *
          (SSeries 0 * InvSSeries0) := by ring
      _ = 1 * 1 := by rw [rescale_cSeriesC_mul_dSeriesC, SSeries0_mul_InvSSeries0]
      _ = 1 := one_mul 1
  rw [← mul_assoc, hid, one_mul] at hmul
  rw [hmul]; ring

/- ### Section 5: Uniform `ℓ¹_{r₁}` bounds, transfer lemmas, and Part 1 (linear mean) -/

def L1SummableC (r : ℝ) (f : PowerSeries ℂ) : Prop :=
  Summable fun n : ℕ => ‖PowerSeries.coeff n f‖ * r ^ n

lemma l1C_eval_summable_norm {r : ℝ} {f : PowerSeries ℂ} {z : ℂ}
    (hf : L1SummableC r f) (hz : ‖z‖ ≤ r) :
    Summable fun n : ℕ => ‖PowerSeries.coeff n f * z ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hf
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz n) (norm_nonneg _)

lemma l1C_eval_summable {r : ℝ} {f : PowerSeries ℂ} {z : ℂ}
    (hf : L1SummableC r f) (hz : ‖z‖ ≤ r) :
    Summable fun n : ℕ => PowerSeries.coeff n f * z ^ n :=
  (l1C_eval_summable_norm hf hz).of_norm

lemma l1C_mul {r : ℝ} (hr : 0 ≤ r) {f g : PowerSeries ℂ}
    (hf : L1SummableC r f) (hg : L1SummableC r g) :
    L1SummableC r (f * g) := by
  refine summable_of_sum_range_le (fun _ => by positivity) (c :=
    (∑' i : ℕ, ‖PowerSeries.coeff i f‖ * r ^ i) * (∑' j : ℕ, ‖PowerSeries.coeff j g‖ * r ^ j)) ?_
  intro N
  have h1 : (∑ n ∈ Finset.range N, ‖PowerSeries.coeff n (f * g)‖ * r ^ n) ≤
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
        (‖PowerSeries.coeff k f‖ * r ^ k) * (‖PowerSeries.coeff (n - k) g‖ * r ^ (n - k)) := by
    apply Finset.sum_le_sum; intro n _
    rw [coeff_mul_range]
    calc
      ‖∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g‖ * r ^ n
        ≤ (∑ k ∈ Finset.range (n + 1), ‖PowerSeries.coeff k f * PowerSeries.coeff (n - k) g‖) * r ^ n :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr n)
      _ = ∑ k ∈ Finset.range (n + 1),
            (‖PowerSeries.coeff k f‖ * r ^ k) * (‖PowerSeries.coeff (n - k) g‖ * r ^ (n - k)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k hk
          have hk' := Finset.mem_range.mp hk
          rw [norm_mul, show r ^ n = r ^ k * r ^ (n - k) by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
          ring
  have h2 : (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
        (‖PowerSeries.coeff k f‖ * r ^ k) * (‖PowerSeries.coeff (n - k) g‖ * r ^ (n - k))) ≤
      (∑ i ∈ Finset.range N, ‖PowerSeries.coeff i f‖ * r ^ i) *
      (∑ j ∈ Finset.range N, ‖PowerSeries.coeff j g‖ * r ^ j) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hbi : (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
          (‖PowerSeries.coeff k f‖ * r ^ k) * (‖PowerSeries.coeff (n - k) g‖ * r ^ (n - k))) =
        ∑ p ∈ (Finset.range N).biUnion (fun n => Finset.HasAntidiagonal.antidiagonal n),
          (‖PowerSeries.coeff p.1 f‖ * r ^ p.1) * (‖PowerSeries.coeff p.2 g‖ * r ^ p.2) := by
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl; intro n _
        exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => (‖PowerSeries.coeff i f‖ * r ^ i) * (‖PowerSeries.coeff j g‖ * r ^ j)) n).symm
      · intro n₁ _ n₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp1 hp2
        exact hne (hp1.symm.trans hp2)
    rw [hbi]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨n, hn, hpn⟩ := Finset.mem_biUnion.mp hp
      rw [Finset.mem_range] at hn
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpn
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    · intro _ _ _; positivity
  have h3 : (∑ i ∈ Finset.range N, ‖PowerSeries.coeff i f‖ * r ^ i) *
      (∑ j ∈ Finset.range N, ‖PowerSeries.coeff j g‖ * r ^ j) ≤
      (∑' i : ℕ, ‖PowerSeries.coeff i f‖ * r ^ i) * (∑' j : ℕ, ‖PowerSeries.coeff j g‖ * r ^ j) := by
    exact mul_le_mul (hf.sum_le_tsum _ fun _ _ => by positivity)
      (hg.sum_le_tsum _ fun _ _ => by positivity)
      (Finset.sum_nonneg fun _ _ => by positivity)
      (tsum_nonneg fun _ => by positivity)
  exact h1.trans (h2.trans h3)

lemma l1C_eval_mul {r : ℝ} {f g : PowerSeries ℂ} {z : ℂ}
    (hf : L1SummableC r f) (hg : L1SummableC r g) (hz : ‖z‖ ≤ r) :
    (∑' n : ℕ, PowerSeries.coeff n (f * g) * z ^ n) =
      (∑' i : ℕ, PowerSeries.coeff i f * z ^ i) * (∑' j : ℕ, PowerSeries.coeff j g * z ^ j) := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (l1C_eval_summable_norm hf hz) (l1C_eval_summable_norm hg hz)]
  apply tsum_congr; intro n
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add]; ring

lemma l1C_one (r : ℝ) : L1SummableC r (1 : PowerSeries ℂ) := by
  refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
  simp only [Finset.mem_singleton] at hn
  simp [PowerSeries.coeff_one, hn]

lemma l1C_X (r : ℝ) : L1SummableC r (PowerSeries.X : PowerSeries ℂ) := by
  refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
  simp only [Finset.mem_singleton] at hn
  simp [PowerSeries.coeff_X, hn]

lemma l1C_add {r : ℝ} (hr : 0 ≤ r) {f g : PowerSeries ℂ}
    (hf : L1SummableC r f) (hg : L1SummableC r g) :
    L1SummableC r (f + g) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hf.add hg)
  rw [map_add]
  calc
    ‖PowerSeries.coeff n f + PowerSeries.coeff n g‖ * r ^ n
      ≤ (‖PowerSeries.coeff n f‖ + ‖PowerSeries.coeff n g‖) * r ^ n :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr n)
    _ = ‖PowerSeries.coeff n f‖ * r ^ n + ‖PowerSeries.coeff n g‖ * r ^ n := add_mul _ _ _

lemma l1C_MLSeriesC : L1SummableC r₁ MLSeriesC := by
  unfold L1SummableC MLSeriesC
  simpa [PowerSeries.coeff_mk] using summable_mlNat_at_r r₁_pos.le r₁_lt_sqrt_ρ₀

lemma coeff_WBoundSeries_pow_nonneg (m n : ℕ) :
    0 ≤ PowerSeries.coeff n (WBoundSeries ^ m) := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ, coeff_mul_range]
    apply Finset.sum_nonneg; intro k _
    exact mul_nonneg (ih k) (by simpa [WBoundSeries] using wBound_nonneg (n - k))

lemma norm_coeff_neg_WSeries_pow_le {θ : ℝ} (hθ : |θ| ≤ δ₂) (m n : ℕ) :
    ‖PowerSeries.coeff n ((-WSeries θ) ^ m)‖ ≤ PowerSeries.coeff n (WBoundSeries ^ m) := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero, pow_zero, PowerSeries.coeff_one, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, pow_succ, coeff_mul_range, coeff_mul_range]
    calc
      ‖∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k ((-WSeries θ) ^ m) * PowerSeries.coeff (n - k) (-WSeries θ)‖
        ≤ ∑ k ∈ Finset.range (n + 1),
            ‖PowerSeries.coeff k ((-WSeries θ) ^ m) * PowerSeries.coeff (n - k) (-WSeries θ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            PowerSeries.coeff k (WBoundSeries ^ m) * PowerSeries.coeff (n - k) WBoundSeries := by
          apply Finset.sum_le_sum; intro k _
          rw [norm_mul, map_neg, norm_neg]
          exact mul_le_mul (ih k) (by simpa [WBoundSeries] using norm_coeff_WSeries_le hθ (n - k))
            (norm_nonneg _) (coeff_WBoundSeries_pow_nonneg m k)

lemma l1_WBoundSeries_pow (m : ℕ) :
    Summable (fun n : ℕ => PowerSeries.coeff n (WBoundSeries ^ m) * r₁ ^ n) ∧
      (∑' n : ℕ, PowerSeries.coeff n (WBoundSeries ^ m) * r₁ ^ n) ≤ (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero =>
    have hsum : Summable (fun n : ℕ => PowerSeries.coeff n (WBoundSeries ^ 0) * r₁ ^ n) := by
      refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      simp only [Finset.mem_singleton] at hn
      simp [pow_zero, PowerSeries.coeff_one, hn]
    refine ⟨hsum, ?_⟩
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [pow_zero, PowerSeries.coeff_one, hn]
  | succ m ih =>
    obtain ⟨hsum_m, hle_m⟩ := ih
    have hsum_w : Summable (fun j : ℕ => PowerSeries.coeff j WBoundSeries * r₁ ^ j) := by
      simpa [WBoundSeries] using wBound_l1_le_half.1
    have hle_w : (∑' j : ℕ, PowerSeries.coeff j WBoundSeries * r₁ ^ j) ≤ 1 / 2 := by
      simpa [WBoundSeries] using wBound_l1_le_half.2
    have hpart (N : ℕ) :
        (∑ n ∈ Finset.range N, PowerSeries.coeff n (WBoundSeries ^ (m + 1)) * r₁ ^ n) ≤
          (1 / 2 : ℝ) ^ (m + 1) := by
      have h1 : (∑ n ∈ Finset.range N, PowerSeries.coeff n (WBoundSeries ^ (m + 1)) * r₁ ^ n) =
          ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
            (PowerSeries.coeff k (WBoundSeries ^ m) * r₁ ^ k) *
              (PowerSeries.coeff (n - k) WBoundSeries * r₁ ^ (n - k)) := by
        apply Finset.sum_congr rfl; intro n _
        rw [pow_succ, coeff_mul_range, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [show r₁ ^ n = r₁ ^ k * r₁ ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
        ring
      have h2 : (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
            (PowerSeries.coeff k (WBoundSeries ^ m) * r₁ ^ k) *
              (PowerSeries.coeff (n - k) WBoundSeries * r₁ ^ (n - k))) ≤
          (∑ i ∈ Finset.range N, PowerSeries.coeff i (WBoundSeries ^ m) * r₁ ^ i) *
          (∑ j ∈ Finset.range N, PowerSeries.coeff j WBoundSeries * r₁ ^ j) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        have hbi : (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
              (PowerSeries.coeff k (WBoundSeries ^ m) * r₁ ^ k) *
                (PowerSeries.coeff (n - k) WBoundSeries * r₁ ^ (n - k))) =
            ∑ p ∈ (Finset.range N).biUnion (fun n => Finset.HasAntidiagonal.antidiagonal n),
              (PowerSeries.coeff p.1 (WBoundSeries ^ m) * r₁ ^ p.1) *
                (PowerSeries.coeff p.2 WBoundSeries * r₁ ^ p.2) := by
          rw [Finset.sum_biUnion]
          · apply Finset.sum_congr rfl; intro n _
            exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => (PowerSeries.coeff i (WBoundSeries ^ m) * r₁ ^ i) *
                (PowerSeries.coeff j WBoundSeries * r₁ ^ j)) n).symm
          · intro n₁ _ n₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro p hp1 hp2
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp1 hp2
            exact hne (hp1.symm.trans hp2)
        rw [hbi]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨n, hn, hpn⟩ := Finset.mem_biUnion.mp hp
          rw [Finset.mem_range] at hn
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpn
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
        · intro p _ _
          exact mul_nonneg
            (mul_nonneg (coeff_WBoundSeries_pow_nonneg m p.1) (pow_nonneg r₁_pos.le _))
            (mul_nonneg (by simpa [WBoundSeries] using wBound_nonneg p.2) (pow_nonneg r₁_pos.le _))
      have h3 : (∑ i ∈ Finset.range N, PowerSeries.coeff i (WBoundSeries ^ m) * r₁ ^ i) *
          (∑ j ∈ Finset.range N, PowerSeries.coeff j WBoundSeries * r₁ ^ j) ≤
          (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) := by
        have hm1 : (∑ i ∈ Finset.range N, PowerSeries.coeff i (WBoundSeries ^ m) * r₁ ^ i) ≤
            (1 / 2 : ℝ) ^ m :=
          (hsum_m.sum_le_tsum _ fun i _ =>
            mul_nonneg (coeff_WBoundSeries_pow_nonneg m i) (pow_nonneg r₁_pos.le _)).trans hle_m
        have hw1 : (∑ j ∈ Finset.range N, PowerSeries.coeff j WBoundSeries * r₁ ^ j) ≤ 1 / 2 :=
          (hsum_w.sum_le_tsum _ fun j _ =>
            mul_nonneg (by simpa [WBoundSeries] using wBound_nonneg j) (pow_nonneg r₁_pos.le _)).trans hle_w
        exact mul_le_mul hm1 hw1
          (Finset.sum_nonneg fun j _ =>
            mul_nonneg (by simpa [WBoundSeries] using wBound_nonneg j) (pow_nonneg r₁_pos.le _))
          (by positivity)
      rw [h1, pow_succ]
      exact h2.trans h3
    have hsum_succ : Summable (fun n : ℕ => PowerSeries.coeff n (WBoundSeries ^ (m + 1)) * r₁ ^ n) :=
      summable_of_sum_range_le
        (fun n => mul_nonneg (coeff_WBoundSeries_pow_nonneg (m + 1) n) (pow_nonneg r₁_pos.le _))
        hpart
    exact ⟨hsum_succ, hsum_succ.tsum_le_of_sum_range_le hpart⟩

lemma abs_cCoeff_le_dCoeff (m : ℕ) : |cCoeff m| ≤ dCoeff m := by
  cases m with
  | zero => simp [cCoeff, dCoeff]
  | succ k =>
    have hk : 1 ≤ k + 1 := by omega
    rw [abs_of_neg (cCoeff_neg hk), dCoeff_eq_mul_neg_cCoeff hk]
    have h1 : (1 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) - 1 := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hk
      linarith
    have h2 : 0 < -cCoeff (k + 1) := neg_pos.mpr (cCoeff_neg hk)
    nlinarith

def sBound (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), |cCoeff m| * PowerSeries.coeff n (WBoundSeries ^ m)

def dBound (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), dCoeff m * PowerSeries.coeff n (WBoundSeries ^ m)

lemma sBound_nonneg (n : ℕ) : 0 ≤ sBound n :=
  Finset.sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (coeff_WBoundSeries_pow_nonneg m n)

lemma dBound_nonneg (n : ℕ) : 0 ≤ dBound n :=
  Finset.sum_nonneg fun m _ => mul_nonneg (dCoeff_pos m).le (coeff_WBoundSeries_pow_nonneg m n)

lemma sBound_le_dBound (n : ℕ) : sBound n ≤ dBound n :=
  Finset.sum_le_sum fun m _ =>
    mul_le_mul_of_nonneg_right (abs_cCoeff_le_dCoeff m) (coeff_WBoundSeries_pow_nonneg m n)

lemma sum_dBound_r₁_le (N : ℕ) : (∑ n ∈ Finset.range N, dBound n * r₁ ^ n) ≤ 2 := by
  have h1 : (∑ n ∈ Finset.range N, dBound n * r₁ ^ n) ≤
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        PowerSeries.coeff n (WBoundSeries ^ m) * r₁ ^ n := by
    apply Finset.sum_le_sum; intro n hn
    have hn' := Finset.mem_range.mp hn
    unfold dBound
    rw [Finset.sum_mul]
    calc
      ∑ m ∈ Finset.range (n + 1), dCoeff m * PowerSeries.coeff n (WBoundSeries ^ m) * r₁ ^ n
        ≤ ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff n (WBoundSeries ^ m) * r₁ ^ n := by
          apply Finset.sum_le_sum; intro m _
          have hnn : 0 ≤ PowerSeries.coeff n (WBoundSeries ^ m) * r₁ ^ n :=
            mul_nonneg (coeff_WBoundSeries_pow_nonneg m n) (pow_nonneg r₁_pos.le _)
          have := mul_le_mul_of_nonneg_right (dCoeff_le_one m) hnn
          simpa [mul_assoc] using this
      _ ≤ ∑ m ∈ Finset.range N, PowerSeries.coeff n (WBoundSeries ^ m) * r₁ ^ n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun m _ _ => mul_nonneg (coeff_WBoundSeries_pow_nonneg m n) (pow_nonneg r₁_pos.le _)
  calc
    (∑ n ∈ Finset.range N, dBound n * r₁ ^ n)
      ≤ ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          PowerSeries.coeff n (WBoundSeries ^ m) * r₁ ^ n := by
        rw [Finset.sum_comm]; exact h1
    _ ≤ ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m := by
        apply Finset.sum_le_sum; intro m _
        obtain ⟨hsm, hlem⟩ := l1_WBoundSeries_pow m
        exact (hsm.sum_le_tsum _ fun n _ =>
          mul_nonneg (coeff_WBoundSeries_pow_nonneg m n) (pow_nonneg r₁_pos.le _)).trans hlem
    _ ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ m :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _ fun _ _ => by positivity
    _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

lemma summable_dBound_r₁ : Summable fun n : ℕ => dBound n * r₁ ^ n :=
  summable_of_sum_range_le (fun n => mul_nonneg (dBound_nonneg n) (pow_nonneg r₁_pos.le _))
    sum_dBound_r₁_le

lemma summable_sBound_r₁ : Summable fun n : ℕ => sBound n * r₁ ^ n :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (sBound_nonneg n) (pow_nonneg r₁_pos.le _))
    (fun n => mul_le_mul_of_nonneg_right (sBound_le_dBound n) (pow_nonneg r₁_pos.le _))
    summable_dBound_r₁

lemma tsum_sBound_r₁_le : (∑' n : ℕ, sBound n * r₁ ^ n) ≤ 2 :=
  (summable_sBound_r₁.tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_right (sBound_le_dBound n) (pow_nonneg r₁_pos.le _))
    summable_dBound_r₁).trans (summable_dBound_r₁.tsum_le_of_sum_range_le sum_dBound_r₁_le)

lemma norm_coeff_SSeries_le {θ : ℝ} (hθ : |θ| ≤ δ₂) (n : ℕ) :
    ‖PowerSeries.coeff n (SSeries θ)‖ ≤ sBound n := by
  unfold SSeries sBound
  rw [PowerSeries.coeff_mk]
  calc
    ‖∑ m ∈ Finset.range (n + 1), (cCoeff m : ℂ) * PowerSeries.coeff n ((-WSeries θ) ^ m)‖
      ≤ ∑ m ∈ Finset.range (n + 1), ‖(cCoeff m : ℂ) * PowerSeries.coeff n ((-WSeries θ) ^ m)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range (n + 1), |cCoeff m| * PowerSeries.coeff n (WBoundSeries ^ m) := by
        apply Finset.sum_le_sum; intro m _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_coeff_neg_WSeries_pow_le hθ m n) (abs_nonneg _)

lemma l1C_SSeries {θ : ℝ} (hθ : |θ| ≤ δ₂) : L1SummableC r₁ (SSeries θ) := by
  have hr1 := r₁_pos
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun n => mul_le_mul_of_nonneg_right (norm_coeff_SSeries_le hθ n) (pow_nonneg r₁_pos.le _))
    summable_sBound_r₁

lemma l1C_InvSSeries0 : L1SummableC r₁ InvSSeries0 := by
  have hr1 := r₁_pos
  have h0 : |(0 : ℝ)| ≤ δ₂ := by simpa using δ₂_pos.le
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) summable_dBound_r₁
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg r₁_pos.le _)
  unfold InvSSeries0 dBound
  rw [PowerSeries.coeff_mk]
  calc
    ‖∑ m ∈ Finset.range (n + 1), (dCoeff m : ℂ) * PowerSeries.coeff n ((-WSeries 0) ^ m)‖
      ≤ ∑ m ∈ Finset.range (n + 1), ‖(dCoeff m : ℂ) * PowerSeries.coeff n ((-WSeries 0) ^ m)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range (n + 1), dCoeff m * PowerSeries.coeff n (WBoundSeries ^ m) := by
        apply Finset.sum_le_sum; intro m _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (dCoeff_pos m)]
        exact mul_le_mul_of_nonneg_left (norm_coeff_neg_WSeries_pow_le h0 m n) (dCoeff_pos m).le

lemma l1C_HSeries0 : L1SummableC r₁ (HSeries 0) := by
  have hr1 := r₁_pos
  have h0 : |(0 : ℝ)| ≤ δ₂ := by simpa using δ₂_pos.le
  have hW : L1SummableC r₁ (WSeries 0) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun n => mul_le_mul_of_nonneg_right (norm_coeff_WSeries_le h0 n) (pow_nonneg r₁_pos.le _))
      wBound_l1_le_half.1
  have hH : HSeries 0 = 1 + WSeries 0 := by unfold WSeries; ring
  rw [hH]
  exact l1C_add r₁_pos.le (l1C_one r₁) hW

lemma double_tsum_add_one_eq {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsum : Summable fun m : ℕ => (m : ℝ) * a m) :
    (∑' j : ℕ, ∑' k : ℕ, a (k + j + 1)) = ∑' m : ℕ, (m : ℝ) * a m := by
  have hrow_sum (j : ℕ) : Summable fun k : ℕ => a (k + j + 1) := by
    have h1 : Summable fun m : ℕ => a (m + 1) := by
      refine Summable.of_nonneg_of_le (fun _ => ha _) (fun m => ?_)
        ((summable_nat_add_iff 1).mpr hsum)
      have hge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
      nlinarith [ha (m + 1)]
    have h2 := (summable_nat_add_iff j).mpr h1
    refine h2.congr fun k => rfl
  have hupper_row (N : ℕ) :
      (∑ j ∈ Finset.range N, ∑' k : ℕ, a (k + j + 1)) ≤ ∑' m : ℕ, (m : ℝ) * a m := by
    rw [← Summable.tsum_finsetSum (fun j _ => hrow_sum j)]
    refine (summable_sum fun j _ => hrow_sum j).tsum_le_of_sum_range_le fun K => ?_
    rw [Finset.sum_comm]
    have hsub : (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range K, a (k + j + 1)) ≤
        ∑ m ∈ Finset.range (N + K + 1), (m : ℝ) * a m := by
      have hfib : (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range K, a (k + j + 1)) =
          ∑ m ∈ Finset.range (N + K + 1),
            ∑ p ∈ ((Finset.range N).product (Finset.range K)).filter (fun p => p.2 + p.1 + 1 = m),
              a m := by
        rw [← Finset.sum_product', ← Finset.product_eq_sprod]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.2 + p.1 + 1)
          (t := Finset.range (N + K + 1))]
        · apply Finset.sum_congr rfl; intro m _
          apply Finset.sum_congr rfl; intro p hp
          rw [(Finset.mem_filter.mp hp).2]
        · intro p hp
          rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
          exact Finset.mem_range.mpr (by omega)
      rw [hfib]
      apply Finset.sum_le_sum; intro m _
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (ha m)
      have hcard : (((Finset.range N).product (Finset.range K)).filter
          (fun p => p.2 + p.1 + 1 = m)).card ≤ m := by
        have hsub' : ((Finset.range N).product (Finset.range K)).filter (fun p => p.2 + p.1 + 1 = m) ⊆
            (Finset.range m).image (fun j => (j, m - 1 - j)) := by
          intro ⟨j, k⟩ hp
          have hpm := (Finset.mem_filter.mp hp).2
          exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega),
            Prod.ext rfl (by omega)⟩
        exact (Finset.card_le_card hsub').trans (Finset.card_image_le.trans (by simp))
      exact_mod_cast hcard
    exact hsub.trans (hsum.sum_le_tsum _ fun m _ => mul_nonneg (Nat.cast_nonneg _) (ha m))
  have houter_sum : Summable fun j : ℕ => ∑' k : ℕ, a (k + j + 1) :=
    summable_of_sum_range_le (fun j => tsum_nonneg fun k => ha _) hupper_row
  apply le_antisymm
  · exact houter_sum.tsum_le_of_sum_range_le hupper_row
  · refine hsum.tsum_le_of_sum_range_le fun M => ?_
    have hlow : (∑ m ∈ Finset.range M, (m : ℝ) * a m) =
        ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range (M - 1 - j), a (k + j + 1) := by
      have h1 : (∑ m ∈ Finset.range M, (m : ℝ) * a m) =
          ∑ m ∈ Finset.range M, ∑ _j ∈ Finset.range m, a m := by
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [h1]
      have h2 : (∑ m ∈ Finset.range M, ∑ _j ∈ Finset.range m, a m) =
          ∑ p ∈ ((Finset.range M).product (Finset.range M)).filter (fun p => p.1 < p.2), a p.2 := by
        rw [Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m hm
        have hm' := Finset.mem_range.mp hm
        rw [← Finset.sum_filter]
        congr 1
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      have h3 : (∑ j ∈ Finset.range M, ∑ k ∈ Finset.range (M - 1 - j), a (k + j + 1)) =
          ∑ p ∈ ((Finset.range M).product (Finset.range M)).filter (fun p => p.1 < p.2), a p.2 := by
        rw [Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
        apply Finset.sum_congr rfl; intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij (fun k => k + j + 1) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_range] at hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
        · intro k₁ _ k₂ _ h; dsimp at h; omega
        · intro m hm
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
          exact ⟨m - 1 - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
        · intro k _; rfl
      rw [h2, h3]
    rw [hlow]
    calc
      ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range (M - 1 - j), a (k + j + 1)
        ≤ ∑ j ∈ Finset.range M, ∑' k : ℕ, a (k + j + 1) :=
          Finset.sum_le_sum fun j _ => (hrow_sum j).sum_le_tsum _ fun _ _ => ha _
      _ ≤ ∑' j : ℕ, ∑' k : ℕ, a (k + j + 1) :=
          houter_sum.sum_le_tsum _ fun _ _ => tsum_nonneg fun _ => ha _

lemma HSeries0_eval :
    (∑' j : ℕ, PowerSeries.coeff j (HSeries 0) * (ρ₀ : ℂ) ^ j) = (AVal : ℂ) := by
  have hρp := ρ₀_pos
  let qPos : ℕ → ℝ := fun m => if m = 1 then 4 else if 2 ≤ m then 4 * (mNat m : ℝ) else 0
  have hqPos_nn : ∀ m, 0 ≤ qPos m * ρ₀ ^ m := by
    intro m; dsimp [qPos]; split_ifs <;> positivity
  have hqPos_eq : ∀ m, 1 ≤ m → -PowerSeries.coeff m (QSeries 0) = (qPos m : ℂ) := by
    intro m hm
    by_cases hm1 : m = 1
    · subst hm1
      rw [coeff_QSeries_one 0]; dsimp [qPos]; simp
    · have hm2 : 2 ≤ m := by omega
      rw [coeff_QSeries_ge_two 0 hm2]; dsimp [qPos]
      simp only [hm1, hm2, ite_false, ite_true, mul_zero, Complex.exp_zero, mSeq_one_arg]
      push_cast; ring
  have hM1 : Summable fun m : ℕ => (m : ℝ) * (mNat m : ℝ) * ρ₀ ^ m := by
    simpa [pow_one] using summable_poly_mNat 1 ρ₀_pos.le ρ₀_lt_sqrt_ρ₀
  have hqSum : Summable fun m : ℕ => (m : ℝ) * (qPos m * ρ₀ ^ m) := by
    have hdom : Summable fun m : ℕ =>
        (if m = 1 then 4 * ρ₀ else 0) + 4 * ((m : ℝ) * (mNat m : ℝ) * ρ₀ ^ m) := by
      refine Summable.add ?_ (hM1.mul_left 4)
      refine summable_of_ne_finset_zero (s := {1}) fun m hm => ?_
      simp only [Finset.mem_singleton] at hm
      simp [hm]
    refine hdom.congr fun m => ?_
    dsimp [qPos]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · by_cases hm1 : m = 1
      · subst hm1; simp [mNat_eq_zero_of_lt_four (by omega : 1 < 4)]
      · have hm2 : 2 ≤ m := by omega
        simp only [hm1, hm2, ite_false, ite_true, zero_add]
        ring
  have hterm (j : ℕ) :
      PowerSeries.coeff j (HSeries 0) * (ρ₀ : ℂ) ^ j =
        ((∑' k : ℕ, qPos (k + j + 1) * ρ₀ ^ (k + j + 1) : ℝ) : ℂ) := by
    unfold HSeries
    rw [PowerSeries.coeff_mk, hCoeff, ← tsum_mul_right, Complex.ofReal_tsum]
    apply tsum_congr; intro k
    rw [ρRoot_zero, hqPos_eq (k + j + 1) (by omega)]
    rw [show (k + j + 1 : ℕ) = (k + 1) + j by omega, pow_add]
    push_cast; ring
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, double_tsum_add_one_eq hqPos_nn hqSum]
  congr 1
  have hsplit : (∑' m : ℕ, (m : ℝ) * (qPos m * ρ₀ ^ m)) =
      (∑' m : ℕ, (if m = 1 then 4 * ρ₀ else 0)) +
      (∑' m : ℕ, 4 * ((m : ℝ) * (mNat m : ℝ) * ρ₀ ^ m)) := by
    rw [← Summable.tsum_add]
    · apply tsum_congr; intro m; dsimp [qPos]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · by_cases hm1 : m = 1
        · subst hm1; simp [mNat_eq_zero_of_lt_four (by omega : 1 < 4)]
        · have hm2 : 2 ≤ m := by omega
          simp only [hm1, hm2, ite_false, ite_true, zero_add]; ring
    · refine summable_of_ne_finset_zero (s := {1}) fun m hm => ?_
      simp only [Finset.mem_singleton] at hm; simp [hm]
    · exact hM1.mul_left 4
  have hpt1 : (∑' m : ℕ, (if m = 1 then 4 * ρ₀ else 0)) = 4 * ρ₀ := by
    rw [tsum_eq_single 1]
    · simp
    · intro m hm; simp [hm]
  rw [hsplit, hpt1, tsum_mul_left]
  unfold AVal; ring

def S0Eval : ℂ := ∑' n : ℕ, PowerSeries.coeff n (SSeries 0) * (ρ₀ : ℂ) ^ n
def InvS0Eval : ℂ := ∑' n : ℕ, PowerSeries.coeff n InvSSeries0 * (ρ₀ : ℂ) ^ n

lemma norm_ρ₀_le_r₁ : ‖(ρ₀ : ℂ)‖ ≤ r₁ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ρ₀_pos]
  unfold r₁; linarith [ρ₀_pos]

lemma S0Eval_mul_InvS0Eval : S0Eval * InvS0Eval = 1 := by
  have h0 : |(0 : ℝ)| ≤ δ₂ := by simpa using δ₂_pos.le
  unfold S0Eval InvS0Eval
  rw [← l1C_eval_mul (l1C_SSeries h0) l1C_InvSSeries0 norm_ρ₀_le_r₁, SSeries0_mul_InvSSeries0]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [PowerSeries.coeff_one, hn]

lemma S0Eval_ne_zero : S0Eval ≠ 0 :=
  left_ne_zero_of_mul_eq_one S0Eval_mul_InvS0Eval

lemma S0Eval_sq : S0Eval * S0Eval = (AVal : ℂ) := by
  have h0 : |(0 : ℝ)| ≤ δ₂ := by simpa using δ₂_pos.le
  have h0' : |(0 : ℝ)| ≤ δ₀ := h0.trans δ₂_le_δ₀
  unfold S0Eval
  rw [← l1C_eval_mul (l1C_SSeries h0) (l1C_SSeries h0) norm_ρ₀_le_r₁, SSeries_sq h0', HSeries0_eval]

lemma X_add_MLSeriesC_eval :
    (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.X + MLSeriesC) * (ρ₀ : ℂ) ^ n) =
      ((BVal / 4 : ℝ) : ℂ) := by
  have hsumX := l1C_eval_summable (l1C_X r₁) norm_ρ₀_le_r₁
  have hsumM := l1C_eval_summable l1C_MLSeriesC norm_ρ₀_le_r₁
  have hadd : (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.X + MLSeriesC) * (ρ₀ : ℂ) ^ n) =
      (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * (ρ₀ : ℂ) ^ n) +
      (∑' n : ℕ, PowerSeries.coeff n MLSeriesC * (ρ₀ : ℂ) ^ n) := by
    rw [← hsumX.tsum_add hsumM]
    apply tsum_congr; intro n
    rw [map_add, add_mul]
  rw [hadd]
  have hX : (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * (ρ₀ : ℂ) ^ n) = (ρ₀ : ℂ) := by
    rw [tsum_eq_single 1]
    · simp
    · intro n hn; simp [PowerSeries.coeff_X, hn]
  have hM : (∑' n : ℕ, PowerSeries.coeff n MLSeriesC * (ρ₀ : ℂ) ^ n) =
      ((∑' n : ℕ, (mlNat n : ℝ) * ρ₀ ^ n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr; intro n
    unfold MLSeriesC; simp
  rw [hX, hM]
  unfold BVal
  push_cast; ring

lemma tendsto_sq_mul_pow_half_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * q ^ (n / 2)) atTop (𝓝 0) := by
  have hinv : 1 < q⁻¹ := (one_lt_inv₀ hq0).mpr hq1
  have hbase : Tendsto (fun k : ℕ => (k : ℝ) ^ 2 / (q⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 hinv
  have hdiv : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b; exact ⟨2 * b, fun n hn => by omega⟩
  have hcomp := (hbase.comp hdiv).const_mul (9 : ℝ)
  rw [mul_zero] at hcomp
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hcomp
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_le : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 3 * (n / 2) by omega)
  have hsq : (n : ℝ) ^ 2 ≤ 9 * ((n / 2 : ℕ) : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 2
    nlinarith
  have hqpow : q ^ (n / 2) = ((q⁻¹) ^ (n / 2))⁻¹ := by rw [inv_pow, inv_inv]
  dsimp [Function.comp]
  rw [hqpow, div_eq_mul_inv, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsq (by positivity)

lemma tendsto_mul_rescale_dSeriesC {g : PowerSeries ℂ} (hg : L1SummableC r₁ g) :
    Tendsto (fun n : ℕ =>
        PowerSeries.coeff n (PowerSeries.rescale (ρ₀⁻¹ : ℂ) dSeriesC * g) /
          ((dCoeff n : ℂ) * (ρ₀⁻¹ : ℂ) ^ n))
      atTop (𝓝 (∑' k : ℕ, PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k)) := by
  let head : ℕ → ℕ → ℂ := fun n k =>
    if k ≤ n / 2 then
      ((dCoeff (n - k) / dCoeff n : ℝ) : ℂ) * (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k)
    else 0
  let tail : ℕ → ℂ := fun n =>
    ∑ k ∈ Finset.Ioc (n / 2) n,
      ((dCoeff (n - k) / dCoeff n : ℝ) : ℂ) * (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k)
  have hhead_tendsto : Tendsto (fun n : ℕ => ∑' k : ℕ, head n k) atTop
      (𝓝 (∑' k : ℕ, PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k)) := by
    refine tendsto_tsum_of_dominated_convergence (hg.mul_left 4) ?_ ?_
    · intro k
      have h1 : Tendsto (fun n : ℕ => ((dCoeff (n - k) / dCoeff n : ℝ) : ℂ) *
          (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k)) atTop
          (𝓝 (((1 : ℝ) : ℂ) * (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k))) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_dCoeff_ratio k)).mul
          tendsto_const_nhds
      rw [Complex.ofReal_one, one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (2 * k)] with n hn
      dsimp [head]; rw [if_pos (by omega)]
    · filter_upwards [eventually_ge_atTop 2] with n hn k
      have hr1 := r₁_pos
      have hρp := ρ₀_pos
      dsimp [head]
      split_ifs with hk
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos ρ₀_pos]
        have h1 := abs_dCoeff_ratio_le_four hn hk
        have h2 : ρ₀ ^ k ≤ r₁ ^ k := pow_le_pow_left₀ ρ₀_pos.le (by unfold r₁; linarith [ρ₀_pos]) k
        exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (by positivity) (by norm_num)
      · rw [norm_zero]; positivity
  have htail_tendsto : Tendsto tail atTop (𝓝 0) := by
    have hr1 := r₁_pos
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set M : ℝ := ∑' k : ℕ, ‖PowerSeries.coeff k g‖ * r₁ ^ k
    have hM_nn : 0 ≤ M := tsum_nonneg fun _ => by positivity
    have hq0 : (0 : ℝ) < 20 / 21 := by norm_num
    have hq1 : (20 / 21 : ℝ) < 1 := by norm_num
    have hlim : Tendsto (fun n : ℕ => (2 * M) * ((n : ℝ) ^ 2 * (20 / 21 : ℝ) ^ (n / 2))) atTop (𝓝 0) := by
      simpa using (tendsto_sq_mul_pow_half_zero hq0 hq1).const_mul (2 * M)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 2] with n hn
    dsimp [tail]
    have hdn : 1 / (2 * (n : ℝ) ^ 2) ≤ dCoeff n := dCoeff_lower (by omega)
    have hinv_dn : (dCoeff n)⁻¹ ≤ 2 * (n : ℝ) ^ 2 := by
      rw [inv_le_comm₀ (dCoeff_pos n) (by positivity)]
      simpa [one_div] using hdn
    have hρr : ρ₀ = (20 / 21 : ℝ) * r₁ := by unfold r₁; ring
    calc
      ‖∑ k ∈ Finset.Ioc (n / 2) n,
          ((dCoeff (n - k) / dCoeff n : ℝ) : ℂ) * (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k)‖
        ≤ ∑ k ∈ Finset.Ioc (n / 2) n,
            ‖((dCoeff (n - k) / dCoeff n : ℝ) : ℂ) * (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ioc (n / 2) n,
            (2 * (n : ℝ) ^ 2 * (20 / 21 : ℝ) ^ (n / 2)) * (‖PowerSeries.coeff k g‖ * r₁ ^ k) := by
          apply Finset.sum_le_sum; intro k hk
          have hk' := Finset.mem_Ioc.mp hk
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos ρ₀_pos, hρr, mul_pow]
          have hrat : |dCoeff (n - k) / dCoeff n| ≤ 2 * (n : ℝ) ^ 2 := by
            rw [abs_of_pos (div_pos (dCoeff_pos _) (dCoeff_pos _)), div_eq_mul_inv]
            calc
              dCoeff (n - k) * (dCoeff n)⁻¹ ≤ 1 * (2 * (n : ℝ) ^ 2) :=
                mul_le_mul (dCoeff_le_one _) hinv_dn (inv_nonneg.mpr (dCoeff_pos _).le) zero_le_one
              _ = 2 * (n : ℝ) ^ 2 := one_mul _
          have hpow : (20 / 21 : ℝ) ^ k ≤ (20 / 21 : ℝ) ^ (n / 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          calc
            |dCoeff (n - k) / dCoeff n| * (‖PowerSeries.coeff k g‖ * ((20 / 21 : ℝ) ^ k * r₁ ^ k))
              = (|dCoeff (n - k) / dCoeff n| * (20 / 21 : ℝ) ^ k) * (‖PowerSeries.coeff k g‖ * r₁ ^ k) := by ring
            _ ≤ (2 * (n : ℝ) ^ 2 * (20 / 21 : ℝ) ^ (n / 2)) * (‖PowerSeries.coeff k g‖ * r₁ ^ k) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hrat hpow (by positivity) (by positivity)) (by positivity)
      _ = (2 * (n : ℝ) ^ 2 * (20 / 21 : ℝ) ^ (n / 2)) *
            ∑ k ∈ Finset.Ioc (n / 2) n, ‖PowerSeries.coeff k g‖ * r₁ ^ k := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * (n : ℝ) ^ 2 * (20 / 21 : ℝ) ^ (n / 2)) * M :=
          mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
      _ = (2 * M) * ((n : ℝ) ^ 2 * (20 / 21 : ℝ) ^ (n / 2)) := by ring
  have hsum := hhead_tendsto.add htail_tendsto
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hhead_fin : (∑' k : ℕ, head n k) = ∑ k ∈ Finset.range (n / 2 + 1),
      ((dCoeff (n - k) / dCoeff n : ℝ) : ℂ) * (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k) := by
    rw [tsum_eq_sum (s := Finset.range (n / 2 + 1))]
    · apply Finset.sum_congr rfl; intro k hk
      dsimp [head]; rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    · intro k hk
      dsimp [head]; rw [if_neg (by rw [Finset.mem_range] at hk; omega)]
  rw [hhead_fin]
  dsimp [tail]
  have hsplit : (∑ k ∈ Finset.range (n / 2 + 1),
        ((dCoeff (n - k) / dCoeff n : ℝ) : ℂ) * (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k)) +
      (∑ k ∈ Finset.Ioc (n / 2) n,
        ((dCoeff (n - k) / dCoeff n : ℝ) : ℂ) * (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k)) =
      ∑ k ∈ Finset.range (n + 1),
        ((dCoeff (n - k) / dCoeff n : ℝ) : ℂ) * (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k) := by
    rw [← Finset.sum_union]
    · congr 1; ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]; omega
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ioc] at hk2; omega
  rw [hsplit]
  rw [coeff_mul_range, Finset.sum_div]
  rw [← Finset.sum_range_reflect (fun k => PowerSeries.coeff k (PowerSeries.rescale (ρ₀⁻¹ : ℂ) dSeriesC) *
    PowerSeries.coeff (n - k) g / ((dCoeff n : ℂ) * (ρ₀⁻¹ : ℂ) ^ n)) (n + 1)]
  apply Finset.sum_congr rfl; intro k hk
  have hk' := Finset.mem_range.mp hk
  have hsub1 : n + 1 - 1 - k = n - k := by omega
  have hsub2 : n - (n - k) = k := by omega
  rw [hsub1, hsub2, coeff_rescale_eq]
  simp only [dSeriesC, PowerSeries.coeff_mk, Complex.ofReal_div]
  have hdn0 : (dCoeff n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (dCoeff_pos n).ne'
  have hρ0 : (ρ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ρ₀_pos.ne'
  have hpow : (ρ₀⁻¹ : ℂ) ^ (n - k) / (ρ₀⁻¹ : ℂ) ^ n = (ρ₀ : ℂ) ^ k := by
    rw [show (ρ₀⁻¹ : ℂ) ^ n = (ρ₀⁻¹ : ℂ) ^ (n - k) * (ρ₀⁻¹ : ℂ) ^ k by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]]
    have h1 : (ρ₀⁻¹ : ℂ) ^ (n - k) ≠ 0 := pow_ne_zero _ (inv_ne_zero hρ0)
    have h2 : (ρ₀⁻¹ : ℂ) ^ k = ((ρ₀ : ℂ) ^ k)⁻¹ := inv_pow (ρ₀ : ℂ) k
    rw [div_mul_eq_div_div, div_self h1, h2, one_div, inv_inv]
  symm
  calc
    (dCoeff (n - k) : ℂ) * (ρ₀⁻¹ : ℂ) ^ (n - k) * PowerSeries.coeff k g /
        ((dCoeff n : ℂ) * (ρ₀⁻¹ : ℂ) ^ n)
      = ((dCoeff (n - k) : ℂ) / (dCoeff n : ℂ)) *
          (PowerSeries.coeff k g * ((ρ₀⁻¹ : ℂ) ^ (n - k) / (ρ₀⁻¹ : ℂ) ^ n)) := by ring
    _ = ((dCoeff (n - k) : ℂ) / (dCoeff n : ℂ)) * (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k) := by
          rw [hpow]

lemma tendsto_wRoot_of_tendsto_zero {θSeq : ℕ → ℝ} (hθ : Tendsto θSeq atTop (𝓝 0)) :
    Tendsto (fun n => wRoot (θSeq n)) atTop (𝓝 (w₀ : ℂ)) := by
  obtain ⟨K₃, hK3_nn, htaylor⟩ := wRoot_taylor_on_δ₂
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n => (K₃ + μVal + σSqVal / 2) * |θSeq n|) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => |θSeq n|) atTop (𝓝 0) := by
      have h := continuous_abs.continuousAt.tendsto.comp hθ
      simpa [Function.comp_def] using h
    simpa using h0.const_mul (K₃ + μVal + σSqVal / 2)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hev : ∀ᶠ n in atTop, |θSeq n| ≤ min δ₂ 1 := by
    have hball : Metric.ball (0 : ℝ) (min δ₂ 1) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (lt_min δ₂_pos zero_lt_one)
    filter_upwards [hθ hball] with n hn
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hn
    exact hn.le
  filter_upwards [hev] with n hn
  have hδ : |θSeq n| ≤ δ₂ := hn.trans (min_le_left _ _)
  have h1 : |θSeq n| ≤ 1 := hn.trans (min_le_right _ _)
  have hsq : |θSeq n| ^ 2 ≤ |θSeq n| := by nlinarith [abs_nonneg (θSeq n)]
  have hcub : |θSeq n| ^ 3 ≤ |θSeq n| := by nlinarith [abs_nonneg (θSeq n)]
  have happrox : ‖wApprox (θSeq n) - (w₀ : ℂ)‖ ≤ (μVal + σSqVal / 2) * |θSeq n| := by
    have hsub : wApprox (θSeq n) - (w₀ : ℂ) =
        Complex.I * (μVal : ℂ) * (θSeq n : ℂ) - ((σSqVal / 2 : ℝ) : ℂ) * (θSeq n : ℂ) ^ 2 := by
      unfold wApprox; ring
    rw [hsub]
    calc
      _ ≤ ‖Complex.I * (μVal : ℂ) * (θSeq n : ℂ)‖ + ‖((σSqVal / 2 : ℝ) : ℂ) * (θSeq n : ℂ) ^ 2‖ :=
        norm_sub_le _ _
      _ = μVal * |θSeq n| + (σSqVal / 2) * |θSeq n| ^ 2 := by
        simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos μVal_pos, abs_of_pos (half_pos σSqVal_pos)]
      _ ≤ (μVal + σSqVal / 2) * |θSeq n| := by nlinarith [σSqVal_pos]
  calc
    ‖wRoot (θSeq n) - (w₀ : ℂ)‖
      ≤ ‖wRoot (θSeq n) - wApprox (θSeq n)‖ + ‖wApprox (θSeq n) - (w₀ : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ K₃ * |θSeq n| ^ 3 + (μVal + σSqVal / 2) * |θSeq n| :=
        add_le_add (htaylor _ hδ) happrox
    _ ≤ (K₃ + μVal + σSqVal / 2) * |θSeq n| := by nlinarith

lemma tendsto_ρRoot_of_tendsto_zero {θSeq : ℕ → ℝ} (hθ : Tendsto θSeq atTop (𝓝 0)) :
    Tendsto (fun n => ρRoot (θSeq n)) atTop (𝓝 (ρ₀ : ℂ)) := by
  have h := (Complex.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp
    (tendsto_wRoot_of_tendsto_zero hθ)
  simpa [ρRoot, cexp_neg_w₀, Function.comp_def] using h

lemma tendsto_mSeq_of_tendsto_zero {θSeq : ℕ → ℝ} (hθ : Tendsto θSeq atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun n => mSeq (Complex.exp (Complex.I * (θSeq n : ℂ))) m) atTop (𝓝 (mNat m : ℂ)) := by
  have hexp : Tendsto (fun n => Complex.exp (Complex.I * (θSeq n : ℂ))) atTop (𝓝 (1 : ℂ)) := by
    have hc : Continuous fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    simpa [Function.comp_def] using hc.continuousAt.tendsto.comp hθ
  rw [← mSeq_one_arg]
  unfold mSeq
  exact tendsto_finsetSum (mulPairs m) fun p _ => hexp.pow _

lemma tendsto_hCoeff_of_tendsto_zero {θSeq : ℕ → ℝ} (hθ : Tendsto θSeq atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun n => hCoeff (θSeq n) j) atTop (𝓝 (hCoeff 0 j)) := by
  unfold hCoeff
  let bound : ℕ → ℝ := fun k =>
    4 * (if k + j + 1 = 1 then 1 else (mNat (k + j + 1) : ℝ)) * r₁ ^ (k + 1)
  have hsum_bound : Summable bound := by
    have hM0 : Summable fun m : ℕ => (mNat m : ℝ) * r₁ ^ m := by
      simpa using summable_poly_mNat 0 r₁_pos.le r₁_lt_sqrt_ρ₀
    have hM1 : Summable fun k : ℕ => 4 * ((mNat (k + j + 1) : ℝ) * r₁ ^ (k + 1)) := by
      have hshift := (summable_nat_add_iff (j + 1)).mpr hM0
      refine (hshift.mul_left (4 * r₁⁻¹ ^ j)).congr fun k => ?_
      have hr : r₁ ^ (k + (j + 1)) = r₁ ^ j * r₁ ^ (k + 1) := by rw [← pow_add]; congr 1; omega
      rw [hr, show k + (j + 1) = k + j + 1 by omega, inv_pow]
      have hne : r₁ ^ j ≠ 0 := pow_ne_zero _ r₁_pos.ne'
      field_simp
    have hpt : Summable fun k : ℕ => if k + j + 1 = 1 then 4 * r₁ ^ (k + 1) else 0 := by
      refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
      simp only [Finset.mem_singleton] at hk
      rw [if_neg (by omega)]
    refine (hpt.add hM1).congr fun k => ?_
    dsimp [bound]
    split_ifs with h1
    · have hm : mNat (k + j + 1) = 0 := by rw [h1]; exact mNat_eq_zero_of_lt_four (by omega)
      simp [hm]
    · ring
  refine tendsto_tsum_of_dominated_convergence hsum_bound ?_ ?_
  · intro k
    have hρ := (tendsto_ρRoot_of_tendsto_zero hθ).pow (k + 1)
    rw [← ρRoot_zero] at hρ
    have hQ : Tendsto (fun n => -PowerSeries.coeff (k + j + 1) (QSeries (θSeq n))) atTop
        (𝓝 (-PowerSeries.coeff (k + j + 1) (QSeries 0))) := by
      by_cases h1 : k + j + 1 = 1
      · simp only [h1, coeff_QSeries_one]
        have hexp : Tendsto (fun n => Complex.exp (Complex.I * (θSeq n : ℂ))) atTop (𝓝 (1 : ℂ)) := by
          have hc : Continuous fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)) :=
            Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
          simpa [Function.comp_def] using hc.continuousAt.tendsto.comp hθ
        simpa using (hexp.const_mul (-4 : ℂ)).neg
      · have h2 : 2 ≤ k + j + 1 := by omega
        simp only [coeff_QSeries_ge_two _ h2]
        have hm := tendsto_mSeq_of_tendsto_zero hθ (k + j + 1)
        simpa [mSeq_one_arg] using (hm.const_mul (-4 : ℂ)).neg
    exact hQ.mul hρ
  · have hev : ∀ᶠ n in atTop, |θSeq n| ≤ δ₂ := by
      have hball : Metric.ball (0 : ℝ) δ₂ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 δ₂_pos
      filter_upwards [hθ hball] with n hn
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hn
      exact hn.le
    filter_upwards [hev] with n hn k
    rw [norm_mul, norm_neg, norm_pow]
    dsimp [bound]
    have hρle : ‖ρRoot (θSeq n)‖ ^ (k + 1) ≤ r₁ ^ (k + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_ρRoot_le_r₁ hn) _
    have hu : ‖Complex.exp (Complex.I * (θSeq n : ℂ))‖ ≤ 1 := by rw [Complex.norm_exp]; simp
    split_ifs with h1
    · rw [h1, coeff_QSeries_one, norm_mul, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num]
      have hu1 : ‖Complex.exp (Complex.I * (θSeq n : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
      rw [hu1, mul_one]
      exact mul_le_mul_of_nonneg_left hρle (by norm_num)
    · have h2 : 2 ≤ k + j + 1 := by omega
      rw [coeff_QSeries_ge_two _ h2, norm_mul, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_mSeq_le hu _) (by norm_num))
        hρle (by positivity) (by positivity)

lemma tendsto_coeff_SSeries_of_tendsto_zero {θSeq : ℕ → ℝ} (hθ : Tendsto θSeq atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => PowerSeries.coeff k (SSeries (θSeq n))) atTop
      (𝓝 (PowerSeries.coeff k (SSeries 0))) := by
  have hW (j : ℕ) : Tendsto (fun n => PowerSeries.coeff j (-WSeries (θSeq n))) atTop
      (𝓝 (PowerSeries.coeff j (-WSeries 0))) := by
    unfold WSeries HSeries
    simp only [map_neg, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    exact ((tendsto_hCoeff_of_tendsto_zero hθ j).sub tendsto_const_nhds).neg
  have hpow (m : ℕ) : ∀ j : ℕ,
      Tendsto (fun n => PowerSeries.coeff j ((-WSeries (θSeq n)) ^ m)) atTop
        (𝓝 (PowerSeries.coeff j ((-WSeries 0) ^ m))) := by
    induction m with
    | zero => intro j; simp [pow_zero]
    | succ m ih =>
      intro j
      simp_rw [pow_succ, coeff_mul_range]
      exact tendsto_finsetSum (Finset.range (j + 1)) fun i _ => (ih i).mul (hW (j - i))
  unfold SSeries
  simp only [PowerSeries.coeff_mk]
  exact tendsto_finsetSum (Finset.range (k + 1)) fun m _ => (hpow m k).const_mul _

lemma tendsto_mul_rescale_cSeriesC_uniform {θSeq : ℕ → ℝ} (hθ : Tendsto θSeq atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
        PowerSeries.coeff n (PowerSeries.rescale (invρRoot (θSeq n)) cSeriesC * SSeries (θSeq n)) /
          ((cCoeff n : ℂ) * invρRoot (θSeq n) ^ n))
      atTop (𝓝 S0Eval) := by
  let head : ℕ → ℕ → ℂ := fun n k =>
    if k ≤ n / 2 then
      ((cCoeff (n - k) / cCoeff n : ℝ) : ℂ) *
        (PowerSeries.coeff k (SSeries (θSeq n)) * ρRoot (θSeq n) ^ k)
    else 0
  let tail : ℕ → ℂ := fun n =>
    ∑ k ∈ Finset.Ioc (n / 2) n,
      ((cCoeff (n - k) / cCoeff n : ℝ) : ℂ) *
        (PowerSeries.coeff k (SSeries (θSeq n)) * ρRoot (θSeq n) ^ k)
  have hev_δ : ∀ᶠ n in atTop, |θSeq n| ≤ δ₂ := by
    have hball : Metric.ball (0 : ℝ) δ₂ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 δ₂_pos
    filter_upwards [hθ hball] with n hn
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hn
    exact hn.le
  have hhead_tendsto : Tendsto (fun n : ℕ => ∑' k : ℕ, head n k) atTop (𝓝 S0Eval) := by
    unfold S0Eval
    refine tendsto_tsum_of_dominated_convergence (summable_sBound_r₁.mul_left 4) ?_ ?_
    · intro k
      have h1 : Tendsto (fun n : ℕ =>
          ((cCoeff (n - k) / cCoeff n : ℝ) : ℂ) *
            (PowerSeries.coeff k (SSeries (θSeq n)) * ρRoot (θSeq n) ^ k)) atTop
          (𝓝 (((1 : ℝ) : ℂ) * (PowerSeries.coeff k (SSeries 0) * (ρ₀ : ℂ) ^ k))) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_cCoeff_ratio k)).mul
          ((tendsto_coeff_SSeries_of_tendsto_zero hθ k).mul
            ((tendsto_ρRoot_of_tendsto_zero hθ).pow k))
      rw [Complex.ofReal_one, one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (2 * k)] with n hn
      dsimp [head]; rw [if_pos (by omega)]
    · filter_upwards [eventually_ge_atTop 2, hev_δ] with n hn hδ k
      dsimp [head]
      split_ifs with hk
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow]
        have h1 := abs_cCoeff_ratio_le_four hn hk
        have h2 := norm_coeff_SSeries_le hδ k
        have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_ρRoot_le_r₁ hδ) k
        exact mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (sBound_nonneg k))
          (by positivity) (by norm_num)
      · rw [norm_zero]; exact mul_nonneg (by norm_num)
          (mul_nonneg (sBound_nonneg k) (pow_nonneg r₁_pos.le k))
  have htail_tendsto : Tendsto tail atTop (𝓝 0) := by
    have hr1 := r₁_pos
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set M : ℝ := ∑' k : ℕ, sBound k * r₁ ^ k
    have hM_nn : 0 ≤ M := tsum_nonneg fun k => mul_nonneg (sBound_nonneg k) (pow_nonneg r₁_pos.le k)
    have hq0 : (0 : ℝ) < 100 / 103 := by norm_num
    have hq1 : (100 / 103 : ℝ) < 1 := by norm_num
    have hlim : Tendsto (fun n : ℕ => (2 * M) * ((n : ℝ) ^ 2 * (100 / 103 : ℝ) ^ (n / 2)))
        atTop (𝓝 0) := by
      simpa using (tendsto_sq_mul_pow_half_zero hq0 hq1).const_mul (2 * M)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 2, hev_δ] with n hn hδ
    dsimp [tail]
    have hcn_pos : 0 < |cCoeff n| := abs_pos.mpr (cCoeff_neg (by omega)).ne
    have hcn_low : 1 / (2 * (n : ℝ) ^ 2) ≤ |cCoeff n| := by
      rw [abs_of_neg (cCoeff_neg (by omega))]
      exact neg_cCoeff_lower (by omega)
    have hinv_cn : |cCoeff n|⁻¹ ≤ 2 * (n : ℝ) ^ 2 := by
      rw [inv_le_comm₀ hcn_pos (by positivity)]
      simpa [one_div] using hcn_low
    have hρ_ratio : ‖ρRoot (θSeq n)‖ ≤ (100 / 103 : ℝ) * r₁ := by
      have hmul : ‖ρRoot (θSeq n)‖ * ‖invρRoot (θSeq n)‖ = 1 := by
        rw [← norm_mul, ρRoot_mul_invρRoot, norm_one]
      have hge := norm_invρRoot_mul_r₁_ge hδ
      have hinv_pos : 0 < ‖invρRoot (θSeq n)‖ := by
        unfold invρRoot; rw [Complex.norm_exp]; exact Real.exp_pos _
      have h1 : ‖ρRoot (θSeq n)‖ = ‖invρRoot (θSeq n)‖⁻¹ := eq_inv_of_mul_eq_one_left hmul
      rw [h1]
      have h2 : (103 / 100 : ℝ) * ‖invρRoot (θSeq n)‖⁻¹ ≤ r₁ := by
        have := mul_le_mul_of_nonneg_right hge (inv_nonneg.mpr hinv_pos.le)
        rw [mul_comm (‖invρRoot (θSeq n)‖) r₁, mul_assoc, mul_inv_cancel₀ hinv_pos.ne', mul_one] at this
        exact this
      linarith
    calc
      ‖∑ k ∈ Finset.Ioc (n / 2) n,
          ((cCoeff (n - k) / cCoeff n : ℝ) : ℂ) *
            (PowerSeries.coeff k (SSeries (θSeq n)) * ρRoot (θSeq n) ^ k)‖
        ≤ ∑ k ∈ Finset.Ioc (n / 2) n,
            ‖((cCoeff (n - k) / cCoeff n : ℝ) : ℂ) *
              (PowerSeries.coeff k (SSeries (θSeq n)) * ρRoot (θSeq n) ^ k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ioc (n / 2) n,
            (2 * (n : ℝ) ^ 2 * (100 / 103 : ℝ) ^ (n / 2)) * (sBound k * r₁ ^ k) := by
          apply Finset.sum_le_sum; intro k hk
          have hk' := Finset.mem_Ioc.mp hk
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow]
          have hrat : |cCoeff (n - k) / cCoeff n| ≤ 2 * (n : ℝ) ^ 2 := by
            rw [abs_div, div_eq_mul_inv]
            calc
              |cCoeff (n - k)| * |cCoeff n|⁻¹ ≤ 1 * (2 * (n : ℝ) ^ 2) :=
                mul_le_mul (abs_cCoeff_le_one _) hinv_cn (inv_nonneg.mpr hcn_pos.le) zero_le_one
              _ = 2 * (n : ℝ) ^ 2 := one_mul _
          have hpow : ‖ρRoot (θSeq n)‖ ^ k ≤ (100 / 103 : ℝ) ^ (n / 2) * r₁ ^ k := by
            have hr1 := r₁_pos
            calc
              ‖ρRoot (θSeq n)‖ ^ k ≤ ((100 / 103 : ℝ) * r₁) ^ k :=
                pow_le_pow_left₀ (norm_nonneg _) hρ_ratio k
              _ = (100 / 103 : ℝ) ^ k * r₁ ^ k := mul_pow _ _ _
              _ ≤ (100 / 103 : ℝ) ^ (n / 2) * r₁ ^ k :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
          calc
            |cCoeff (n - k) / cCoeff n| * (‖PowerSeries.coeff k (SSeries (θSeq n))‖ * ‖ρRoot (θSeq n)‖ ^ k)
              ≤ (2 * (n : ℝ) ^ 2) * (sBound k * ((100 / 103 : ℝ) ^ (n / 2) * r₁ ^ k)) :=
                mul_le_mul hrat
                  (mul_le_mul (norm_coeff_SSeries_le hδ k) hpow (by positivity) (sBound_nonneg k))
                  (by positivity) (by positivity)
            _ = (2 * (n : ℝ) ^ 2 * (100 / 103 : ℝ) ^ (n / 2)) * (sBound k * r₁ ^ k) := by ring
      _ = (2 * (n : ℝ) ^ 2 * (100 / 103 : ℝ) ^ (n / 2)) *
            ∑ k ∈ Finset.Ioc (n / 2) n, sBound k * r₁ ^ k := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * (n : ℝ) ^ 2 * (100 / 103 : ℝ) ^ (n / 2)) * M :=
          mul_le_mul_of_nonneg_left
            (summable_sBound_r₁.sum_le_tsum _ fun k _ => mul_nonneg (sBound_nonneg k) (pow_nonneg r₁_pos.le k))
            (by positivity)
      _ = (2 * M) * ((n : ℝ) ^ 2 * (100 / 103 : ℝ) ^ (n / 2)) := by ring
  have hsum := hhead_tendsto.add htail_tendsto
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hhead_fin : (∑' k : ℕ, head n k) = ∑ k ∈ Finset.range (n / 2 + 1),
      ((cCoeff (n - k) / cCoeff n : ℝ) : ℂ) *
        (PowerSeries.coeff k (SSeries (θSeq n)) * ρRoot (θSeq n) ^ k) := by
    rw [tsum_eq_sum (s := Finset.range (n / 2 + 1))]
    · apply Finset.sum_congr rfl; intro k hk
      dsimp [head]; rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    · intro k hk
      dsimp [head]; rw [if_neg (by rw [Finset.mem_range] at hk; omega)]
  rw [hhead_fin]
  dsimp [tail]
  have hsplit : (∑ k ∈ Finset.range (n / 2 + 1),
        ((cCoeff (n - k) / cCoeff n : ℝ) : ℂ) *
          (PowerSeries.coeff k (SSeries (θSeq n)) * ρRoot (θSeq n) ^ k)) +
      (∑ k ∈ Finset.Ioc (n / 2) n,
        ((cCoeff (n - k) / cCoeff n : ℝ) : ℂ) *
          (PowerSeries.coeff k (SSeries (θSeq n)) * ρRoot (θSeq n) ^ k)) =
      ∑ k ∈ Finset.range (n + 1),
        ((cCoeff (n - k) / cCoeff n : ℝ) : ℂ) *
          (PowerSeries.coeff k (SSeries (θSeq n)) * ρRoot (θSeq n) ^ k) := by
    rw [← Finset.sum_union]
    · congr 1; ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]; omega
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ioc] at hk2; omega
  rw [hsplit]
  rw [coeff_mul_range, Finset.sum_div]
  rw [← Finset.sum_range_reflect (fun k =>
    PowerSeries.coeff k (PowerSeries.rescale (invρRoot (θSeq n)) cSeriesC) *
      PowerSeries.coeff (n - k) (SSeries (θSeq n)) /
      ((cCoeff n : ℂ) * invρRoot (θSeq n) ^ n)) (n + 1)]
  apply Finset.sum_congr rfl; intro k hk
  have hk' := Finset.mem_range.mp hk
  have hsub1 : n + 1 - 1 - k = n - k := by omega
  have hsub2 : n - (n - k) = k := by omega
  rw [hsub1, hsub2, coeff_rescale_eq]
  simp only [cSeriesC, PowerSeries.coeff_mk, Complex.ofReal_div]
  have hinv0 : invρRoot (θSeq n) ≠ 0 := by unfold invρRoot; exact Complex.exp_ne_zero _
  have hpow : invρRoot (θSeq n) ^ (n - k) / invρRoot (θSeq n) ^ n = ρRoot (θSeq n) ^ k := by
    rw [show invρRoot (θSeq n) ^ n = invρRoot (θSeq n) ^ (n - k) * invρRoot (θSeq n) ^ k by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]]
    have h1 : invρRoot (θSeq n) ^ (n - k) ≠ 0 := pow_ne_zero _ hinv0
    have h2 : (invρRoot (θSeq n))⁻¹ = ρRoot (θSeq n) :=
      (eq_inv_of_mul_eq_one_left (ρRoot_mul_invρRoot (θSeq n))).symm
    rw [div_mul_eq_div_div, div_self h1, one_div, ← inv_pow, h2]
  symm
  calc
    (cCoeff (n - k) : ℂ) * invρRoot (θSeq n) ^ (n - k) * PowerSeries.coeff k (SSeries (θSeq n)) /
        ((cCoeff n : ℂ) * invρRoot (θSeq n) ^ n)
      = ((cCoeff (n - k) : ℂ) / (cCoeff n : ℂ)) *
          (PowerSeries.coeff k (SSeries (θSeq n)) *
            (invρRoot (θSeq n) ^ (n - k) / invρRoot (θSeq n) ^ n)) := by ring
    _ = ((cCoeff (n - k) : ℂ) / (cCoeff n : ℂ)) *
          (PowerSeries.coeff k (SSeries (θSeq n)) * ρRoot (θSeq n) ^ k) := by rw [hpow]

lemma mean_leaves_tendsto :
    Tendsto (fun n : ℕ => mean (fiber value n) leaves / (n : ℝ)) atTop (𝓝 μVal) := by
  have hL1_rhs : L1SummableC r₁ (InvSSeries0 * (PowerSeries.X + MLSeriesC)) :=
    l1C_mul r₁_pos.le l1C_InvSSeries0 (l1C_add r₁_pos.le (l1C_X r₁) l1C_MLSeriesC)
  have hnum : Tendsto (fun n : ℕ =>
      (lNat n : ℂ) / ((dCoeff n : ℂ) * (ρ₀⁻¹ : ℂ) ^ n)) atTop
      (𝓝 (InvS0Eval * ((BVal / 4 : ℝ) : ℂ))) := by
    have htr := tendsto_mul_rescale_dSeriesC hL1_rhs
    have heval : (∑' k : ℕ, PowerSeries.coeff k (InvSSeries0 * (PowerSeries.X + MLSeriesC)) * (ρ₀ : ℂ) ^ k) =
        InvS0Eval * ((BVal / 4 : ℝ) : ℂ) := by
      rw [l1C_eval_mul l1C_InvSSeries0 (l1C_add r₁_pos.le (l1C_X r₁) l1C_MLSeriesC) norm_ρ₀_le_r₁,
        X_add_MLSeriesC_eval]
      rfl
    rw [heval] at htr
    refine htr.congr fun n => ?_
    rw [← LSeriesC_factor]
    simp [LSeriesC]
  have hden : Tendsto (fun n : ℕ =>
      (-(2 : ℂ) * (gNat n : ℂ)) / ((cCoeff n : ℂ) * (ρ₀⁻¹ : ℂ) ^ n)) atTop (𝓝 S0Eval) := by
    have htr := tendsto_mul_rescale_cSeriesC_uniform (θSeq := fun _ => (0 : ℝ)) tendsto_const_nhds
    refine htr.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h0 : |(0 : ℝ)| ≤ δ₀ := by simpa using δ₀_pos.le
    have hG := GSeries_factor h0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, invρRoot_zero] at hG
    rw [invρRoot_zero, ← hG, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul]
    have hn0 : n ≠ 0 := by omega
    simp [GSeries, gSeq_one_arg, hn0]
  have hlin : Tendsto (fun n : ℕ => ((((2 * (2 * (n : ℝ) - 1) / (n : ℝ) : ℝ) : ℂ)))) atTop (𝓝 (4 : ℂ)) := by
    have hreal : Tendsto (fun n : ℕ => 2 * (2 * (n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 4) := by
      have h1 : Tendsto (fun n : ℕ => (4 : ℝ) - 2 * (n : ℝ)⁻¹) atTop (𝓝 (4 - 2 * 0)) :=
        tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul 2)
      rw [mul_zero, sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp; ring
    have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    simpa [Function.comp_def] using h2
  have hquot : Tendsto (fun n : ℕ =>
      (((lNat n : ℂ) / ((dCoeff n : ℂ) * (ρ₀⁻¹ : ℂ) ^ n)) /
        ((-(2 : ℂ) * (gNat n : ℂ)) / ((cCoeff n : ℂ) * (ρ₀⁻¹ : ℂ) ^ n))) *
      ((((2 * (2 * (n : ℝ) - 1) / (n : ℝ) : ℝ) : ℂ))))
      atTop (𝓝 ((InvS0Eval * ((BVal / 4 : ℝ) : ℂ) / S0Eval) * (4 : ℂ))) :=
    (hnum.div hden S0Eval_ne_zero).mul hlin
  have hlim_eq : (InvS0Eval * ((BVal / 4 : ℝ) : ℂ) / S0Eval) * (4 : ℂ) = (μVal : ℂ) := by
    have hA : (AVal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr AVal_pos.ne'
    have hinv : InvS0Eval = S0Eval⁻¹ := eq_inv_of_mul_eq_one_right S0Eval_mul_InvS0Eval
    rw [hinv]
    unfold μVal
    push_cast
    calc
      S0Eval⁻¹ * ((BVal : ℂ) / 4) / S0Eval * 4 = (BVal : ℂ) / (S0Eval * S0Eval) := by
        field_simp [S0Eval_ne_zero]
      _ = (BVal : ℂ) / (AVal : ℂ) := by rw [S0Eval_sq]
  rw [hlim_eq] at hquot
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hquot
  simp only [Complex.ofReal_re] at hre
  refine hre.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hg0 : (gNat n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := gNat_pos hn; omega)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcn0 : (cCoeff n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cCoeff_neg hn).ne
  have hdn0 : (dCoeff n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (dCoeff_pos n).ne'
  have hρn0 : (ρ₀⁻¹ : ℂ) ^ n ≠ 0 := pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr ρ₀_pos.ne'))
  have hdc : (dCoeff n : ℂ) = (2 * (n : ℂ) - 1) * (-(cCoeff n : ℂ)) := by
    have h := dCoeff_eq_mul_neg_cCoeff hn
    exact_mod_cast h
  have hmean_eq : ((mean (fiber value n) leaves / (n : ℝ) : ℝ) : ℂ) =
      (lNat n : ℂ) / ((gNat n : ℂ) * (n : ℂ)) := by
    unfold mean
    have hl : (∑ t ∈ fiber value n, (leaves t : ℝ)) = (lNat n : ℝ) := by
      unfold lNat; push_cast; rfl
    have hg : ((fiber value n).card : ℝ) = (gNat n : ℝ) := by rw [card_fiber_value]
    rw [hl, hg, div_div]
    push_cast; rfl
  have halg :
      (((lNat n : ℂ) / ((dCoeff n : ℂ) * (ρ₀⁻¹ : ℂ) ^ n)) /
        ((-(2 : ℂ) * (gNat n : ℂ)) / ((cCoeff n : ℂ) * (ρ₀⁻¹ : ℂ) ^ n))) *
      ((((2 * (2 * (n : ℝ) - 1) / (n : ℝ) : ℝ) : ℂ))) =
      ((mean (fiber value n) leaves / (n : ℝ) : ℝ) : ℂ) := by
    rw [hmean_eq, hdc]
    have h2n : (2 * (n : ℂ) - 1) ≠ 0 := by
      have h : (2 * (n : ℝ) - 1) ≠ 0 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact_mod_cast h
    push_cast
    field_simp [hg0, hn0, hcn0, hρn0, h2n]
    exact mul_div_cancel_right₀ _ (by simpa [one_div] using hρn0)
  dsimp [Function.comp]
  rw [halg, Complex.ofReal_re]

/- ### Section 6: Characteristic function limit, Lévy continuity, Portmanteau, and Part 2 (CLT) -/

def aSeq (n : ℕ) : ℝ := if n = 0 then 1 else σVal * Real.sqrt (n : ℝ)
def bSeq (n : ℕ) : ℝ := μVal * (n : ℝ)

lemma aSeq_pos (n : ℕ) : 0 < aSeq n := by
  unfold aSeq
  split_ifs with h
  · exact zero_lt_one
  · exact mul_pos σVal_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)))

lemma aSeq_eq_of_pos {n : ℕ} (hn : 1 ≤ n) : aSeq n = σVal * Real.sqrt (n : ℝ) := by
  unfold aSeq; rw [if_neg (by omega)]

def stdLeaf (n : ℕ) (t : Formula) : ℝ := ((leaves t : ℝ) - bSeq n) / aSeq n

def empMeasure (n : ℕ) : MeasureTheory.Measure ℝ :=
  if n = 0 then MeasureTheory.Measure.dirac 0
  else ((gNat n : ENNReal)⁻¹) • ∑ t ∈ fiber value n, MeasureTheory.Measure.dirac (stdLeaf n t)

lemma empMeasure_isProb (n : ℕ) : MeasureTheory.IsProbabilityMeasure (empMeasure n) := by
  unfold empMeasure
  split_ifs with h0
  · exact MeasureTheory.Measure.dirac.isProbabilityMeasure
  · constructor
    simp only [MeasureTheory.Measure.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.finsetSum_apply,
      MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_fiber_value]
    exact ENNReal.inv_mul_cancel
      (Nat.cast_ne_zero.mpr (by have := gNat_pos (Nat.pos_of_ne_zero h0); omega))
      (ENNReal.natCast_ne_top _)

def empProb (n : ℕ) : MeasureTheory.ProbabilityMeasure ℝ :=
  ⟨empMeasure n, empMeasure_isProb n⟩

lemma empProb_Iic_eq_cdf {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ((empProb n (Set.Iic x) : NNReal) : ℝ) =
      cdf (fiber value n) leaves (bSeq n + aSeq n * x) := by
  classical
  have hmeas_val : (empMeasure n) (Set.Iic x) =
      ENNReal.ofReal (cdf (fiber value n) leaves (bSeq n + aSeq n * x)) := by
    unfold empMeasure
    rw [if_neg (by omega)]
    simp only [MeasureTheory.Measure.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.finsetSum_apply,
      MeasureTheory.Measure.dirac_apply' _ measurableSet_Iic]
    have hind : (∑ t ∈ fiber value n, (Set.Iic x).indicator (1 : ℝ → ENNReal) (stdLeaf n t)) =
        (((fiber value n).filter fun t => (leaves t : ℝ) ≤ bSeq n + aSeq n * x).card : ENNReal) := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro t _
      have hiff : stdLeaf n t ∈ Set.Iic x ↔ (leaves t : ℝ) ≤ bSeq n + aSeq n * x := by
        unfold stdLeaf
        rw [Set.mem_Iic, div_le_iff₀ (aSeq_pos n)]
        constructor <;> intro h <;> linarith
      by_cases h : (leaves t : ℝ) ≤ bSeq n + aSeq n * x
      · rw [if_pos h, Set.indicator_of_mem (hiff.mpr h)]; simp
      · rw [if_neg h, Set.indicator_of_notMem (fun hm => h (hiff.mp hm))]; simp
    rw [hind]
    unfold OMA.S_mo_281138.cdf
    rw [card_fiber_value]
    have hcard_nn : 0 ≤ ((((fiber value n).filter fun t =>
        (leaves t : ℝ) ≤ bSeq n + aSeq n * x).card : ℝ)) := Nat.cast_nonneg _
    have hg_pos : (0 : ℝ) < (gNat n : ℝ) := Nat.cast_pos.mpr (by have := gNat_pos hn; omega)
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hg_pos.le),
      ENNReal.ofReal_inv_of_pos hg_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hreal : ((empProb n (Set.Iic x) : NNReal) : ℝ) = ((empMeasure n) (Set.Iic x)).toReal := rfl
  rw [hreal, hmeas_val, ENNReal.toReal_ofReal]
  unfold OMA.S_mo_281138.cdf; positivity

lemma charFun_empMeasure {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    MeasureTheory.charFun (empMeasure n) t =
      Complex.exp (-Complex.I * ((t / aSeq n : ℝ) : ℂ) * (bSeq n : ℂ)) *
        (gSeq (Complex.exp (Complex.I * ((t / aSeq n : ℝ) : ℂ))) n / (gNat n : ℂ)) := by
  unfold empMeasure
  rw [if_neg (by omega), MeasureTheory.charFun_apply, MeasureTheory.integral_smul_measure]
  rw [MeasureTheory.integral_finsetSum_measure (fun f _ => MeasureTheory.integrable_dirac (by simp))]
  simp only [MeasureTheory.integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  unfold gSeq
  rw [mul_div_assoc', mul_comm (Complex.exp _), ← div_eq_inv_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl; intro f _
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  unfold stdLeaf
  simp only [RCLike.inner_apply, conj_trivial]
  have ha0 : (aSeq n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (aSeq_pos n).ne'
  push_cast
  field_simp [ha0]
  ring

lemma tendsto_charFun_empProb (t : ℝ) :
    Tendsto (fun n : ℕ => MeasureTheory.charFun (empProb n : MeasureTheory.Measure ℝ) t)
      atTop (𝓝 (MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 1) t)) := by
  let θSeq : ℕ → ℝ := fun n => t / aSeq n
  have hθ_zero : Tendsto θSeq atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ => σVal * Real.sqrt (n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop σVal_pos
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hinv : Tendsto (fun n : ℕ => t * (σVal * Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 (t * 0)) :=
      (tendsto_inv_atTop_zero.comp hsqrt).const_mul t
    rw [mul_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp [θSeq]; rw [aSeq_eq_of_pos hn, div_eq_mul_inv]
  have hev_δ : ∀ᶠ n in atTop, |θSeq n| ≤ δ₂ := by
    have hball : Metric.ball (0 : ℝ) δ₂ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 δ₂_pos
    filter_upwards [hθ_zero hball] with n hn
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hn
    exact hn.le
  have hnum := tendsto_mul_rescale_cSeriesC_uniform hθ_zero
  have hden := tendsto_mul_rescale_cSeriesC_uniform (θSeq := fun _ => (0 : ℝ)) tendsto_const_nhds
  have hrat : Tendsto (fun n : ℕ =>
      (PowerSeries.coeff n (PowerSeries.rescale (invρRoot (θSeq n)) cSeriesC * SSeries (θSeq n)) /
        ((cCoeff n : ℂ) * invρRoot (θSeq n) ^ n)) /
      (PowerSeries.coeff n (PowerSeries.rescale (invρRoot 0) cSeriesC * SSeries 0) /
        ((cCoeff n : ℂ) * invρRoot 0 ^ n))) atTop (𝓝 1) := by
    have h := hnum.div hden S0Eval_ne_zero
    rwa [div_self S0Eval_ne_zero] at h
  obtain ⟨K₃, hK3_nn, htaylor⟩ := wRoot_taylor_on_δ₂
  have hexp_arg : Tendsto (fun n : ℕ =>
      (n : ℂ) * (wRoot (θSeq n) - (w₀ : ℂ) - Complex.I * (μVal : ℂ) * (θSeq n : ℂ)))
      atTop (𝓝 (-(t : ℂ) ^ 2 / 2)) := by
    have hrem : Tendsto (fun n : ℕ => (n : ℂ) * (wRoot (θSeq n) - wApprox (θSeq n))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsqrt_inv : Tendsto (fun n : ℕ => (K₃ * |t| ^ 3 / σVal ^ 3) * (Real.sqrt (n : ℝ))⁻¹)
          atTop (𝓝 ((K₃ * |t| ^ 3 / σVal ^ 3) * 0)) :=
        (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul _
      rw [mul_zero] at hsqrt_inv
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsqrt_inv
      filter_upwards [eventually_ge_atTop 1, hev_δ] with n hn hδ
      rw [norm_mul, Complex.norm_natCast]
      have h1 := htaylor (θSeq n) hδ
      have hθn : |θSeq n| = |t| / (σVal * Real.sqrt (n : ℝ)) := by
        dsimp [θSeq]
        rw [aSeq_eq_of_pos hn, abs_div, abs_of_pos (mul_pos σVal_pos
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))))]
      have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      calc
        (n : ℝ) * ‖wRoot (θSeq n) - wApprox (θSeq n)‖
          ≤ (n : ℝ) * (K₃ * |θSeq n| ^ 3) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
        _ = (Real.sqrt (n : ℝ)) ^ 2 * (K₃ * (|t| / (σVal * Real.sqrt (n : ℝ))) ^ 3) := by
            rw [hsq, hθn]
        _ = (K₃ * |t| ^ 3 / σVal ^ 3) * (Real.sqrt (n : ℝ))⁻¹ := by
            have hs0 : Real.sqrt (n : ℝ) ≠ 0 := hsq_pos.ne'
            have hσ0 : σVal ≠ 0 := σVal_pos.ne'
            field_simp [hs0, hσ0]
    have hshift := hrem.sub (tendsto_const_nhds (x := ((t : ℂ) ^ 2 / 2)))
    have hneg : -((t : ℂ) ^ 2 / 2) = -(t : ℂ) ^ 2 / 2 := by ring
    rw [zero_sub, hneg] at hshift
    refine hshift.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hdiff : wRoot (θSeq n) - (w₀ : ℂ) - Complex.I * (μVal : ℂ) * (θSeq n : ℂ) =
        (wRoot (θSeq n) - wApprox (θSeq n)) - ((σSqVal / 2 : ℝ) : ℂ) * (θSeq n : ℂ) ^ 2 := by
      unfold wApprox; ring
    rw [hdiff, mul_sub]
    have hθ_eq : (θSeq n : ℂ) = (t : ℂ) / ((σVal : ℂ) * (Real.sqrt (n : ℝ) : ℂ)) := by
      dsimp [θSeq]; rw [aSeq_eq_of_pos hn]; push_cast; rfl
    have hσ2 : (σVal : ℂ) ^ 2 = (σSqVal : ℂ) := by
      have : σVal ^ 2 = σSqVal := Real.sq_sqrt σSqVal_pos.le
      exact_mod_cast this
    have hn_sq : (Real.sqrt (n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
      have : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      exact_mod_cast this
    have hσ0 : (σVal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr σVal_pos.ne'
    have hsq0 : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
    rw [hθ_eq, div_pow, mul_pow, hσ2, hn_sq]
    have hσsq0 : (σSqVal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr σSqVal_pos.ne'
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hσsq0, hn0]
  have hexp_lim : Tendsto (fun n : ℕ =>
      Complex.exp ((n : ℂ) * (wRoot (θSeq n) - (w₀ : ℂ) - Complex.I * (μVal : ℂ) * (θSeq n : ℂ))))
      atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp hexp_arg
  have hprod := hrat.mul hexp_lim
  rw [one_mul] at hprod
  have hgauss : MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 1) t =
      Complex.exp (-(t : ℂ) ^ 2 / 2) := by
    rw [ProbabilityTheory.charFun_gaussianReal]
    simp [neg_div]
  rw [hgauss]
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hev_δ] with n hn hδ
  have hδ0 : |θSeq n| ≤ δ₀ := hδ.trans δ₂_le_δ₀
  have h0 : |(0 : ℝ)| ≤ δ₀ := by simpa using δ₀_pos.le
  have hGθ := GSeries_factor hδ0
  have hG0 := GSeries_factor h0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hG0
  have hn0 : n ≠ 0 := by omega
  have hcθ : PowerSeries.coeff n (PowerSeries.rescale (invρRoot (θSeq n)) cSeriesC * SSeries (θSeq n)) =
      -(2 : ℂ) * gSeq (Complex.exp (Complex.I * (θSeq n : ℂ))) n := by
    rw [← hGθ, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul]
    simp [GSeries, hn0]
  have hc0 : PowerSeries.coeff n (PowerSeries.rescale (invρRoot 0) cSeriesC * SSeries 0) =
      -(2 : ℂ) * (gNat n : ℂ) := by
    rw [← hG0, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul]
    simp [GSeries, gSeq_one_arg, hn0]
  rw [hcθ, hc0]
  change _ = MeasureTheory.charFun (empMeasure n) t
  rw [charFun_empMeasure hn t]
  have hcn0 : (cCoeff n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cCoeff_neg hn).ne
  have hg0 : (gNat n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := gNat_pos hn; omega)
  have hinvθ0 : invρRoot (θSeq n) ^ n ≠ 0 := pow_ne_zero _ (by unfold invρRoot; exact Complex.exp_ne_zero _)
  have hinv00 : invρRoot 0 ^ n ≠ 0 := pow_ne_zero _ (by unfold invρRoot; exact Complex.exp_ne_zero _)
  have hexp_ratio :
      Complex.exp ((n : ℂ) * (wRoot (θSeq n) - (w₀ : ℂ) - Complex.I * (μVal : ℂ) * (θSeq n : ℂ))) =
      Complex.exp (-Complex.I * (θSeq n : ℂ) * (bSeq n : ℂ)) *
        (invρRoot (θSeq n) ^ n / invρRoot 0 ^ n) := by
    unfold invρRoot bSeq
    rw [wRoot_zero, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_sub, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hexp_ratio]
  field_simp [hcn0, hg0, hinvθ0, hinv00]
  dsimp [θSeq]; ring_nf

def stdNormProb : MeasureTheory.ProbabilityMeasure ℝ :=
  ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩

lemma tendsto_empProb : Tendsto empProb atTop (𝓝 stdNormProb) :=
  MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_charFun tendsto_charFun_empProb

lemma gaussianReal_singleton_zero (x : ℝ) :
    ProbabilityTheory.gaussianReal 0 1 ({x} : Set ℝ) = 0 :=
  ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton

lemma continuous_gaussian_cdf :
    Continuous (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) := by
  let f : StieltjesFunction ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
  rw [continuous_iff_continuousAt]
  intro a
  have hsing : f.measure ({a} : Set ℝ) = 0 := by
    dsimp [f]
    rw [ProbabilityTheory.measure_cdf]
    exact gaussianReal_singleton_zero a
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at hsing
  have hleft_le : Function.leftLim f a ≤ f a := f.mono.leftLim_le le_rfl
  have hleft_eq : Function.leftLim f a = f a := le_antisymm hleft_le (by linarith)
  have hright : ContinuousWithinAt f (Set.Ici a) a := f.right_continuous a
  have hleft : ContinuousWithinAt f (Set.Iic a) a := by
    have hIic : Set.Iic a = Set.Iio a ∪ {a} := by
      ext y; simp [le_iff_lt_or_eq]
    rw [hIic]
    have hlt : ContinuousWithinAt f (Set.Iio a) a := by
      have h := f.mono.tendsto_leftLim a
      rwa [hleft_eq] at h
    exact hlt.union continuousWithinAt_singleton
  have hunion : ContinuousWithinAt f (Set.Iic a ∪ Set.Ici a) a := hleft.union hright
  have huniv : Set.Iic a ∪ Set.Ici a = Set.univ := by
    ext y; simp
  rw [huniv, continuousWithinAt_univ] at hunion
  exact hunion

lemma tendsto_cdf_gaussian (x : ℝ) :
    Tendsto (fun n : ℕ => cdf (fiber value n) leaves (bSeq n + aSeq n * x))
      atTop (𝓝 (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x)) := by
  have hfront : stdNormProb (frontier (Set.Iic x)) = 0 := by
    rw [frontier_Iic]
    apply NNReal.coe_eq_zero.mp
    change ((ProbabilityTheory.gaussianReal 0 1 ({x} : Set ℝ)).toReal) = 0
    rw [gaussianReal_singleton_zero, ENNReal.toReal_zero]
  have hport := MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
    tendsto_empProb hfront
  have hreal : Tendsto (fun n : ℕ => ((empProb n (Set.Iic x) : NNReal) : ℝ))
      atTop (𝓝 ((stdNormProb (Set.Iic x) : NNReal) : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hport
  have hlim_eq : ((stdNormProb (Set.Iic x) : NNReal) : ℝ) =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by
    rw [ProbabilityTheory.cdf_eq_real]
    rfl
  rw [hlim_eq] at hreal
  refine hreal.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact empProb_Iic_eq_cdf hn x

theorem proof_H4 : OMA.R_mo_281138_R1.H4 := by
  refine ⟨⟨μVal, μVal_pos, mean_leaves_tendsto⟩, ?_⟩
  refine ⟨aSeq, bSeq, ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1),
    aSeq_pos,
    ProbabilityTheory.monotone_cdf _,
    continuous_gaussian_cdf,
    ProbabilityTheory.tendsto_cdf_atBot _,
    ProbabilityTheory.tendsto_cdf_atTop _,
    tendsto_cdf_gaussian⟩

end
end MO281138H4

theorem result : OMA.R_mo_281138_R1.H4 := MO281138H4.proof_H4

end Child3

theorem OMA.solution : type_of% @OMA.S_mo_281138.main := OMA.R_mo_281138_R1.main Child0.result Child1.result Child2.result Child3.result
