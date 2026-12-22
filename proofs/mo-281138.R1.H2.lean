import OMAReductions.R_mo_281138_R1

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

theorem OMA.solution : OMA.R_mo_281138_R1.H2 := ArithmeticTree.finish
