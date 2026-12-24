import OMAStatements.S_mo_234485

/-!
# Complex finite representability at the Rademacher endpoints

Credit to @Cameron-Lyons. MathOverflow question 234485, formalized by @jwr404.
This is a direct proof over ℂ. All the probability spaces used below are finite.

Write R(x) for the first moment of a signed sum of columns. The one-sided
Efron–Stein argument (Law.variance), a contraction argument on the discrete
cube (cube_contract), and a norming functional give a bound for the variance
of the norm of a sum with independent random complex coefficients
(draw_variance). Its leading term uses the second moment of one coefficient,
and its error contains the largest column norm. In particular, this works
even for the very sparse sampling used at the cotype endpoint.

For an index p different from 2 and infinity, choose almost extremizers
for a failed type or cotype inequality. Partitioning the columns at random
and using a valid inequality on the other side of the endpoint gives the
two bounds in Profile. After R(x) is normalized to 1, a random restriction
at density t has mean between c t^(1/p+d) and C t^(1/p-d). The constants do
not depend on the finite range of densities that one wants to test.

Here is the conversion from this power estimate to a complex-linear map.
For a finite net of test vectors, take the list g of all their coordinates,
replacing zeros by 1. Use a box of multi-indices k from 0 to 2N in each
coordinate. Assign each column an independent label (i,k) with probability
proportional to |g^k|^(-p), and use a null label for the unallocated mass.
The coefficient for test vector v is v_i g^k times a sign and a slowly
varying exponential taper. Multiplication by v_i ≠ 0 shifts one box index.
At every interior node the incoming masses add up to its prescribed mass
because the sum of |v_i|^p is 1 (Grid.shift_law). The taper makes the lost
boundary negligible relative to the contribution at the center. Then
variance control gives one realization for the whole net (Grid.profile_test).

For infinite cotype, maximize R over the complex polydisc. On disjoint
blocks that nearly saturate this maximum, two rotations give control of
every test vector (rotate_le, bounded_tests). For the Euclidean endpoint,
a determinant maximization gives many long columns of a contraction.
A largest separated subset of the complex unit sphere has a uniform law
approximately invariant under every isometry, by Hall's theorem. This gives
the final sampling argument (Euclid.sphere_tests). A finite net and a
rescaling give the exact lower and upper inequalities in the question.
-/

noncomputable section
namespace MP
open Finset OMA.S_mo_234485
open scoped BigOperators

section LawPart

/- Finite probability spaces. The sampling spaces may contain null points. -/
structure Law (α : Type) [Fintype α] where
  w : α → ℝ
  pos : ∀ a, 0 ≤ w a
  tot : ∑ a, w a = 1

namespace Law

variable {ι α β γ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]

def E (P : Law α) (f : α → ℝ) : ℝ := ∑ a, P.w a * f a

variable (P : Law α) (Q : Law β)

theorem mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : P.E f ≤ P.E g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (P.pos a)

theorem congr {f g : α → ℝ} (h : ∀ a, f a = g a) : P.E f = P.E g := congrArg _ (funext h)

theorem nn {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ P.E f :=
  sum_nonneg fun i _ => mul_nonneg (P.pos i) (h i)

@[simp] theorem const (c : ℝ) : P.E (fun _ => c) = c := by
  rw [E, ← sum_mul, P.tot, one_mul]

theorem le {f : α → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) : P.E f ≤ c :=
  (P.mono (g := fun _ => c) h).trans_eq (P.const c)

theorem ge {f : α → ℝ} {c : ℝ} (h : ∀ a, c ≤ f a) : c ≤ P.E f :=
  (P.const c).symm.trans_le (P.mono h)

theorem add (f g : α → ℝ) : P.E (fun i => f i + g i) = P.E f + P.E g := by
  simp only [E, mul_add, sum_add_distrib]

theorem sub (f g : α → ℝ) : P.E (fun i => f i - g i) = P.E f - P.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem mul (c : ℝ) (f : α → ℝ) : P.E (fun i => c * f i) = c * P.E f := by
  simp only [E, Finset.mul_sum, mul_left_comm c]

theorem mul' (f : α → ℝ) (c : ℝ) : P.E (fun i => f i * c) = P.E f * c := by
  simp only [E, Finset.sum_mul, mul_assoc]

theorem sum (f : α → ι → ℝ) : P.E (fun a => ∑ i, f a i) = ∑ i, P.E (fun a => f a i) := by
  simp only [E, Finset.mul_sum]
  exact sum_comm

theorem sum' {τ : Type} (s : Finset τ) (f : α → τ → ℝ) :
    P.E (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, P.E (fun a => f a i) := by
  simp only [E, Finset.mul_sum]
  exact sum_comm

theorem swap (f : α → β → ℝ) :
    P.E (fun a => Q.E (f a)) = Q.E (fun b => P.E (fun a => f a b)) := by
  simp only [E, Finset.mul_sum]
  rw [sum_comm]
  exact Fintype.sum_congr _ _ fun b => Fintype.sum_congr _ _ fun a => mul_left_comm _ _ _

theorem sq (f : α → ℝ) : P.E f ^ 2 ≤ P.E (fun i => f i ^ 2) := by
  have h := P.nn fun i => sq_nonneg (f i - P.E f)
  simp only [sub_sq, add, sub, mul', mul, const] at h
  nlinarith

theorem pick {f : α → ℝ} {c : ℝ} (h : P.E f < c) : ∃ i, f i < c := by
  by_contra! h'
  exact h.not_ge (P.ge h')

def uni (α : Type) [Fintype α] [Nonempty α] : Law α where
  w _ := (Fintype.card α : ℝ)⁻¹
  pos _ := by positivity
  tot := by simp [Fintype.card_ne_zero]

def bit : Law Bool := uni Bool

theorem bit_E (f : Bool → ℝ) : bit.E f = (f true + f false) / 2 := by
  simp [E, bit, uni]
  ring

def prod : Law (α × β) where
  w z := P.w z.1 * Q.w z.2
  pos z := mul_nonneg (P.pos _) (Q.pos _)
  tot := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, Q.tot, P.tot]

theorem prod_E (f : α × β → ℝ) :
    (P.prod Q).E f = P.E (fun a => Q.E fun b => f (a,b)) := by
  simp only [E, prod, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

def iid (ι : Type) [Fintype ι] [DecidableEq ι] : Law (ι → α) where
  w z := ∏ i, P.w (z i)
  pos z := prod_nonneg fun _ _ => P.pos _
  tot := by
    rw [← Fintype.prod_sum (fun _ : ι => P.w)]
    simp [P.tot]

variable [DecidableEq ι]

theorem iid_prod (f : (ι → α) → (ι → β) → ℝ) :
    ((P.prod Q).iid ι).E (fun z => f (fun i => (z i).1) (fun i => (z i).2)) =
      (P.iid ι).E (fun x => (Q.iid ι).E (f x)) := by
  let e := Equiv.arrowProdEquivProdArrow ι (fun _ => α) (fun _ => β)
  rw [← prod_E (P.iid ι) (Q.iid ι) (fun z => f z.1 z.2)]
  unfold E
  rw [← e.sum_comp]
  simp only [e, Equiv.arrowProdEquivProdArrow_apply, prod, iid, prod_mul_distrib]

end Law


namespace Law

variable {ι α β γ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]

variable (P : Law α) (Q : Law β)

theorem jensen {p : ℝ} (hp : 1 ≤ p) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    P.E f ^ p ≤ P.E (fun a => f a ^ p) := by
  simpa only [smul_eq_mul, E] using
    (convexOn_rpow hp).map_sum_le (fun i (_ : i ∈ univ) => P.pos i) P.tot
      (p := f) (fun i _ => hf i)

theorem invariant {f : α → ℝ} (u : α → α) (hu : Function.Involutive u)
    (hw : ∀ a, P.w (u a) = P.w a) : P.E (fun a => f (u a)) = P.E f := by
  apply Fintype.sum_equiv (hu.toPerm)
  intro a
  change P.w a * f (u a) = P.w (u a) * f (u a)
  rw [hw]

theorem same_comp {δ : Type} {f : α → δ} {g : β → δ} {e : α ≃ β}
    (hw : ∀ a, P.w a = Q.w (e a)) (hf : ∀ a, f a = g (e a)) (b : δ → ℝ) :
    P.E (fun a => b (f a)) = Q.E (fun a => b (g a)) :=
  Fintype.sum_equiv e _ _ fun a => by simp only [hw a, hf a]

variable [DecidableEq ι]

theorem refresh (f : (ι → α) → ℝ) (i : ι) :
    (P.iid ι).E (fun z => P.E (fun a => f (Function.update z i a))) = (P.iid ι).E f := by
  let u : (ι → α) × α → (ι → α) × α := fun za => (Function.update za.1 i za.2, za.1 i)
  have hu : Function.Involutive u := by
    intro z
    simp [u]
  have hw : ∀ z, ((P.iid ι).prod P).w (u z) = ((P.iid ι).prod P).w z := by
    rintro ⟨z,a⟩
    change (∏ j, P.w (Function.update z i a j)) * P.w (z i) = (∏ j, P.w (z j)) * P.w a
    rw [← Finset.mul_prod_erase univ _ (mem_univ i), ← Finset.mul_prod_erase univ (fun j => P.w (z j)) (mem_univ i)]
    have h : (∏ j ∈ univ.erase i, P.w (Function.update z i a j)) =
        ∏ j ∈ univ.erase i, P.w (z j) :=
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [h, Function.update_self]
    ring
  simpa only [prod_E, u, const] using
    ((P.iid ι).prod P).invariant (f := fun z => f z.1) u hu hw

theorem coord (i : ι) (f : α → ℝ) :
    (P.iid ι).E (fun z => f (z i)) = P.E f := by
  rw [← P.refresh (fun z => f (z i)) i]
  simp

end Law

namespace Law
variable {ι α β δ : Type} [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι]

theorem iid_same {P : Law α} {Q : Law β} {u : α → δ} {v : β → δ}
    (h : ∀ f : δ → ℝ, P.E (fun a => f (u a)) = Q.E (fun b => f (v b)))
    (g : (ι → δ) → ℝ) :
    (P.iid ι).E (fun x => g (u ∘ x)) = (Q.iid ι).E (fun y => g (v ∘ y)) := by
  let T (s : Finset ι) (x : ι → α) (y : ι → β) (j : ι) := if j ∈ s then v (y j) else u (x j)
  have hd (s : Finset ι) : (P.iid ι).E (fun x => (Q.iid ι).E (fun y => g (T s x y))) =
      (P.iid ι).E (fun x => g (u ∘ x)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [T, notMem_empty, ↓reduceIte, const, Function.comp_def]
    | @insert i s hi ih =>
      rw [← ih, (P.iid ι).swap (Q.iid ι) (fun x y => g (T s x y))]
      conv_rhs => arg 2; ext y; rw [← P.refresh (fun x => g (T s x y)) i]
      rw [(Q.iid ι).swap (P.iid ι)]
      apply (P.iid ι).congr
      intro x
      rw [← Q.refresh (fun y => g (T (insert i s) x y)) i]
      apply (Q.iid ι).congr
      intro y
      let f := fun a => g (Function.update (T s x y) i a)
      have he (a : α) : T s (Function.update x i a) y = Function.update (T s x y) i (u a) := by
        ext j
        by_cases hj : j = i
        · subst j; simp [T, hi]
        · simp [T, Function.update_of_ne hj]
      have he' (b : β) : T (insert i s) x (Function.update y i b) =
          Function.update (T s x y) i (v b) := by
        ext j
        by_cases hj : j = i
        · subst j; simp [T]
        · simp [T, hj]
      simp only [he, he']
      exact (h f).symm
  simpa only [T, mem_univ, ↓reduceIte, const, Function.comp_def] using (hd univ).symm

end Law

end LawPart

section MixPart

/- Two independent samples, with the coordinates in a given set exchanged. -/
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

def mix (s : Finset ι) (x y : ι → α) : ι → α :=
  fun i => if i ∈ s then y i else x i

omit [Fintype ι] [Fintype α] in
theorem mix_single (i : ι) (x y : ι → α) :
    mix {i} x y = Function.update x i (y i) := by
  ext j
  by_cases h : j = i
  · subst j; simp [mix]
  · simp [mix, h]

omit [Fintype ι] [Fintype α] in
theorem mix_step {s : Finset ι} {i : ι} (h : i ∉ s) (x y : ι → α) :
    mix {i} (mix s x y) (mix s y x) = mix (insert i s) x y := by
  ext j
  by_cases hj : j = i
  · subst j; simp [mix, h]
  · simp [mix, hj]

omit [Fintype ι] [Fintype α] in
theorem mix_step' {s : Finset ι} {i : ι} (_h : i ∉ s) (x y : ι → α) :
    mix s (mix {i} x y) (mix {i} y x) = mix (insert i s) x y := by
  ext j
  by_cases hj : j = i
  · subst j; simp [mix, _h]
  · simp [mix, hj]

omit [Fintype ι] [Fintype α] in
@[simp] theorem mix_twice (s : Finset ι) (x y : ι → α) :
    mix s (mix s x y) (mix s y x) = x := by
  ext j
  by_cases h : j ∈ s <;> simp [mix, h]

omit [Fintype ι] [Fintype α] in
theorem mix_back {s : Finset ι} {i : ι} (h : i ∉ s) (x y : ι → α) :
    mix (insert i s) (mix {i} x y) (mix {i} y x) = mix s x y := by
  rw [← mix_step' h, mix_twice, mix_twice]

namespace Law

variable (P : Law α)

def pair (ι : Type) [Fintype ι] [DecidableEq ι] := (P.iid ι).prod (P.iid ι)

theorem exchange (s : Finset ι) (f : (ι → α) → (ι → α) → ℝ) :
    (P.pair ι).E (fun z => f (mix s z.1 z.2) (mix s z.2 z.1)) =
      (P.pair ι).E (fun z => f z.1 z.2) := by
  let u : (ι → α) × (ι → α) → (ι → α) × (ι → α) :=
    fun z => (mix s z.1 z.2, mix s z.2 z.1)
  have hu : Function.Involutive u := by intro z; simp [u]
  have hw : ∀ z, (P.pair ι).w (u z) = (P.pair ι).w z := by
    intro z
    simp only [u, pair, prod, iid, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases h : i ∈ s <;> simp [mix, h, mul_comm]
  exact (P.pair ι).invariant (f := fun z => f z.1 z.2) u hu hw

theorem fst (f : (ι → α) → ℝ) : (P.pair ι).E (fun z => f z.1) = (P.iid ι).E f := by
  simp only [pair, prod_E, const]

theorem pair_coord (i : ι) (f : (ι → α) → α → ℝ) :
    (P.pair ι).E (fun z => f z.1 (z.2 i)) = (P.iid ι).E (fun x => P.E (f x)) := by
  simp only [pair, prod_E, coord]

end Law

namespace Law

variable (P : Law α)

private theorem cov_bound (f : (ι → α) → ℝ) (s : Finset ι) (i : ι) (hi : i ∉ s) :
    (P.pair ι).E (fun z => f z.1 * f (mix s z.1 z.2)) -
        (P.pair ι).E (fun z => f z.1 * f (mix (insert i s) z.1 z.2)) ≤
      (P.pair ι).E (fun z => max (f z.1 - f (mix {i} z.1 z.2)) 0 ^ 2) := by
  let L := P.pair ι
  let d (s : Finset ι) (z : (ι → α) × (ι → α)) := f (mix s z.1 z.2)
  let a := fun z : (ι → α) × (ι → α) => f z.1
  let b := d {i}
  let c := d s
  let e := d (insert i s)
  have hb : L.E (fun z => b z * e z) = L.E (fun z => a z * c z) := by
    simpa only [mix_step' hi] using P.exchange {i} (fun x y => f x * f (mix s x y))
  have hc : L.E (fun z => b z * c z) = L.E (fun z => a z * e z) := by
    simpa only [mix_back hi] using P.exchange {i} (fun x y => f x * f (mix (insert i s) x y))
  have he : L.E (fun z => (c z - e z)^2) = L.E (fun z => (a z - b z)^2) := by
    simpa only [mix_step hi] using P.exchange s (fun x y => (f x - f (mix {i} x y))^2)
  have hp : L.E (fun z => max (b z - a z) 0 ^ 2) = L.E (fun z => max (a z - b z) 0 ^ 2) := by
    simpa only [mix_twice] using P.exchange {i} (fun x y => max (f x - f (mix {i} x y)) 0 ^ 2)
  have hsq : L.E (fun z => (a z - b z)^2) =
      L.E (fun z => max (a z - b z) 0 ^ 2) + L.E (fun z => max (b z - a z) 0 ^ 2) := by
    rw [← add]
    apply L.congr
    intro z
    rcases le_total (a z) (b z) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  have key : L.E (fun z => 2 * ((a z * c z - a z * e z) - (b z * c z - b z * e z))) ≤
      L.E (fun z => (a z - b z)^2 + (c z - e z)^2) := by
    apply L.mono
    intro z
    nlinarith only [sq_nonneg (a z - b z - (c z - e z))]
  rw [mul, sub, sub, sub, add, hb, hc, he, hsq, hp] at key
  change L.E (fun z => a z * c z) - L.E (fun z => a z * e z) ≤
    L.E (fun z => max (a z - b z) 0 ^ 2)
  linarith only [key]

/-- One-sided Efron–Stein inequality with an independent replacement. -/
theorem variance (f : (ι → α) → ℝ) :
    (P.iid ι).E (fun x => f x ^ 2) - ((P.iid ι).E f) ^ 2 ≤
      (P.pair ι).E (fun z => ∑ i, max (f z.1 - f (mix {i} z.1 z.2)) 0 ^ 2) := by
  have h (s : Finset ι) :
      (P.iid ι).E (fun x => f x ^ 2) - (P.pair ι).E (fun z => f z.1 * f (mix s z.1 z.2)) ≤
        ∑ i ∈ s, (P.pair ι).E (fun z => max (f z.1 - f (mix {i} z.1 z.2)) 0 ^ 2) := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 (x y : ι → α) : mix ∅ x y = x := by ext; simp [mix]
      simp [h0, pair, prod_E, pow_two]
    | @insert i s hi ih =>
      rw [sum_insert hi]
      linarith only [ih, P.cov_bound f s i hi]
  have hfin : (P.pair ι).E (fun z => f z.1 * f (mix univ z.1 z.2)) =
      ((P.iid ι).E f) ^ 2 := by
    have hu (x y : ι → α) : mix univ x y = y := by ext; simp [mix]
    simp only [hu, pair, prod_E, mul, mul', pow_two]
  rw [← hfin, sum]
  exact h univ

end Law

end MixPart

section RadPart

/- Rademacher averages and elementary comparison principles. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem sg_true : sg true = 1 := rfl
@[simp] theorem sg_false : sg false = -1 := rfl
@[simp] theorem sg_sq (b : Bool) : sg b ^ 2 = 1 := by cases b <;> norm_num
@[simp] theorem sg_abs (b : Bool) : |sg b| = 1 := by cases b <;> simp
@[simp] theorem sg_norm (b : Bool) : ‖sg b‖ = 1 := by rw [Real.norm_eq_abs, sg_abs]


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def bits (ι : Type) [Fintype ι] [DecidableEq ι] := Law.bit.iid ι

def rs (x : ι → X) (z : ι → Bool) := ∑ i, sg (z i) • x i

def R (x : ι → X) := (bits ι).E (fun z => ‖rs x z‖)

/-- The parameter bounds the squared norm of the operator from Euclidean space. -/
def Weak (x : ι → X) (W : ℝ) : Prop :=
  ∀ g : X →L[ℝ] ℝ, ‖g‖ ≤ 1 → ∑ i, (g (x i)) ^ 2 ≤ W

theorem R_nn (x : ι → X) : 0 ≤ R x := (bits ι).nn fun _ => norm_nonneg _

theorem R_le_sum (x : ι → X) : R x ≤ ∑ i, ‖x i‖ := by
  apply (bits ι).le
  intro z
  exact (norm_sum_le _ _).trans_eq (by simp [norm_smul])

theorem R_add (x y : ι → X) : R (fun i => x i + y i) ≤ R x + R y := by
  unfold R
  rw [← Law.add]
  apply Law.mono
  intro z
  simp only [rs, smul_add, sum_add_distrib]
  exact norm_add_le _ _

omit [DecidableEq ι] in
theorem rs_smul (x : ι → X) (c : ℝ) (z : ι → Bool) :
    rs (fun i => c • x i) z = c • rs x z := by
  simp only [rs, Finset.smul_sum, smul_comm c]

theorem R_smul (x : ι → X) (c : ℝ) :
    R (fun i => c • x i) = |c| * R x := by
  simp only [R, rs_smul, norm_smul, Real.norm_eq_abs, Law.mul]

theorem rs_at (x : ι → X) (z : ι → Bool) (i : ι) (a : Bool) :
    rs x (Function.update z i a) =
      sg a • x i + ∑ j ∈ univ.erase i, sg (z j) • x j := by
  unfold rs
  rw [← add_sum_erase _ _ (mem_univ i), Function.update_self]
  congr 1
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem bits_at (f : (ι → Bool) → ℝ) (i : ι) :
    (bits ι).E f = (bits ι).E (fun z =>
      (f (Function.update z i true) + f (Function.update z i false)) / 2) := by
  simpa only [Law.bit_E, bits] using (Law.bit.refresh f i).symm

theorem norm_le_R (x : ι → X) (i : ι) : ‖x i‖ ≤ R x := by
  rw [R, bits_at _ i]
  apply Law.ge
  intro z
  simp only [rs_at, sg_true, one_smul, sg_false, neg_smul]
  set y := ∑ j ∈ univ.erase i, sg (z j) • x j
  have h := norm_sub_le (x i + y) (-x i + y)
  rw [add_sub_add_right_eq_sub, sub_neg_eq_add, ← two_smul ℝ (x i), norm_smul] at h
  rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  linarith

omit [DecidableEq ι] in
theorem rs_bound {c : ℝ} {x : ι → X} (h : ∀ i, ‖x i‖ ≤ c) (z : ι → Bool) :
    ‖rs x z‖ ≤ Fintype.card ι * c := by
  apply (norm_sum_le _ _).trans
  simpa [nsmul_eq_mul] using sum_le_sum (s := univ) fun i _ =>
    (show ‖sg (z i) • x i‖ ≤ c by simpa [norm_smul] using h i)


theorem pair_contract (v w : X) {a : ℝ} (ha : |a| ≤ 1) :
    ‖a • v + w‖ + ‖-(a • v) + w‖ ≤ ‖v + w‖ + ‖-v + w‖ := by
  have h (z : X) :
      ‖a • z + w‖ ≤ ((1+a)/2) * ‖z+w‖ + ((1-a)/2) * ‖-z+w‖ := by
    rw [show a • z + w = ((1+a)/2) • (z+w) + ((1-a)/2) • (-z+w) by
      simp only [smul_add, smul_neg]
      rw [add_add_add_comm, ← sub_eq_add_neg, ← sub_smul, ← add_smul,
        show (1+a)/2 - (1-a)/2 = a by ring, show (1+a)/2 + (1-a)/2 = 1 by ring, one_smul]]
    apply (norm_add_le _ _).trans_eq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [(abs_le.mp ha).1] :
      0 ≤ (1+a)/2), Real.norm_of_nonneg (by linarith [(abs_le.mp ha).2] : 0 ≤ (1-a)/2)]
  have hn := h (-v)
  rw [neg_neg, smul_neg] at hn
  linarith only [h v, hn]

theorem R_contract1 (x : ι → X) (a : ι → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    R (fun i => a i • x i) ≤ R x := by
  let y (s : Finset ι) := fun i => if i ∈ s then a i • x i else x i
  have h (s : Finset ι) : R (y s) ≤ R x := by
    induction s using Finset.induction_on with
    | empty => simp [y]
    | @insert i s hi ih =>
      apply le_trans _ ih
      unfold R
      rw [bits_at _ i, bits_at (fun z => ‖rs (y s) z‖) i]
      apply Law.mono
      intro z
      have he : (∑ j ∈ univ.erase i, sg (z j) • y (insert i s) j) =
          ∑ j ∈ univ.erase i, sg (z j) • y s j := by
        apply sum_congr rfl
        intro j hj
        simp [y, (mem_erase.mp hj).1]
      rw [rs_at, rs_at, rs_at, rs_at, he, show y (insert i s) i = a i • x i by simp [y],
        show y s i = x i by simp [y, hi]]
      simp only [sg_true, sg_false, neg_smul, one_smul]
      exact div_le_div_of_nonneg_right (pair_contract _ _ (ha i)) (by norm_num)
  simpa [y] using h univ

theorem R_contract (x : ι → X) (a : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i, |a i| ≤ c) : R (fun i => a i • x i) ≤ c * R x := by
  rcases hc.eq_or_lt with h|h
  · subst c
    simp only [abs_nonpos_iff.mp (ha _), zero_smul, R, rs, smul_zero, sum_const_zero,
      norm_zero, Law.const, zero_mul, le_refl]
  have he : (fun i => a i • x i) = fun i => c • ((a i / c) • x i) := by
    ext i
    rw [smul_smul, mul_div_cancel₀ _ h.ne']
  rw [he, R_smul, abs_of_pos h]
  apply mul_le_mul_of_nonneg_left _ h.le
  apply R_contract1
  intro i
  rw [abs_div, abs_of_pos h]
  exact (div_le_one h).mpr (ha i)


theorem R_mono (x : ι → X) (b c : ι → ℝ) (h : ∀ i, |b i| ≤ |c i|) :
    R (fun i => b i • x i) ≤ R (fun i => c i • x i) := by
  have h' (i : ι) : |b i / c i| ≤ 1 := by
    by_cases hi : c i = 0
    · simp [hi]
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr hi)).mpr (h i)
  have h'' (i : ι) : (b i / c i) • c i • x i = b i • x i := by
    by_cases hi : c i = 0
    · have hb := h i
      rw [hi, abs_zero, abs_nonpos_iff] at hb
      simp [hb]
    rw [smul_smul, div_mul_cancel₀ _ hi]
  simpa only [h''] using R_contract1 (fun i => c i • x i) _ h'

omit [DecidableEq ι] in
theorem weak_easy (x : ι → X) : Weak x (∑ i, ‖x i‖^2) := by
  intro g hg
  apply sum_le_sum
  intro i _
  have h := (g.le_opNorm (x i)).trans (mul_le_of_le_one_left (norm_nonneg _) hg)
  simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) h 2

theorem sgn_same (x : ι → X) (a : ι → Bool) (f : X → ℝ) :
    (bits ι).E (fun z => f (rs (fun i => sg (a i) • x i) z)) =
    (bits ι).E (fun z => f (rs x z)) := by
  let u := fun z : ι → Bool => fun i => if a i then z i else !(z i)
  have hu : Function.Involutive u := by
    intro z
    ext i
    cases h : a i <;> simp [u, h]
  have hw (z : ι → Bool) : (bits ι).w (u z) = (bits ι).w z := rfl
  rw [← (bits ι).invariant (f := fun z => f (rs x z)) u hu hw]
  apply Law.congr
  intro z
  congr 1
  apply sum_congr rfl
  intro i _
  cases h : a i <;> cases h' : z i <;> simp [u,h,h']

theorem bits_reindex {κ : Type} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (f : (ι → Bool) → ℝ) :
    (bits ι).E f = (bits κ).E (fun z => f (z ∘ e)) := by
  symm
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool)) _ _ ?_
  intro z
  have hw : (bits κ).w z = (bits ι).w (z ∘ e) := by
    simp only [bits, Law.iid, Law.bit, Law.uni, prod_const, card_univ, Fintype.card_congr e]
  exact congrArg (fun a => a * f (z ∘ e)) hw

theorem R_reindex {κ : Type} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (y : κ → X) :
    R (y ∘ e) = R y := by
  unfold R
  rw [bits_reindex e]
  apply Law.congr
  intro z
  exact congrArg norm (e.sum_comp (fun i => sg (z i) • y i))

end RadPart

section CRadPart

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem complex_expand (z : ℂ) (x : X) :
    z • x = z.re • x + z.im • Complex.I • x := by
  rw [← Complex.coe_smul z.re, ← Complex.coe_smul z.im, smul_smul, ← add_smul,
    Complex.re_add_im]

omit [DecidableEq ι] in
theorem rs_csmul (x : ι → X) (c : ℂ) (z : ι → Bool) :
    rs (fun i => c • x i) z = c • rs x z := by
  unfold rs
  rw [Finset.smul_sum]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

theorem R_csmul (x : ι → X) (c : ℂ) :
    R (fun i => c • x i) = ‖c‖ * R x := by
  simp only [R, rs_csmul, norm_smul, Law.mul]

theorem R_ccontract (x : ι → X) (a : ι → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i, ‖a i‖ ≤ c) : R (fun i => a i • x i) ≤ 2 * c * R x := by
  have hr := R_contract x (fun i => (a i).re) hc
    (fun i => (Complex.abs_re_le_norm _).trans (ha i))
  have hi := R_contract (fun i => Complex.I • x i) (fun i => (a i).im) hc
    (fun i => (Complex.abs_im_le_norm _).trans (ha i))
  rw [R_csmul, Complex.norm_I, one_mul] at hi
  simp_rw [complex_expand (a _) (x _)]
  exact (R_add _ _).trans (by linarith only [hr, hi])

theorem R_cmod (x : ι → X) (a : ι → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i, ‖a i‖ = c) : c * R x ≤ 2 * R (fun i => a i • x i) := by
  rcases hc.eq_or_lt with h|h
  · rw [← h, zero_mul]
    exact mul_nonneg (by norm_num) (R_nn _)
  have hh (i : ι) : ‖(c : ℂ) / a i‖ ≤ 1 := by
    rw [norm_div, ha, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h, div_self h.ne']
  have he (i : ι) : ((c : ℂ) / a i) • a i • x i = c • x i := by
    rw [smul_smul, div_mul_cancel₀ _ (norm_pos_iff.mp ((ha i).symm ▸ h : 0 < ‖a i‖)),
      Complex.coe_smul]
  simpa only [he, R_smul, abs_of_pos h, mul_one] using
    R_ccontract (fun i => a i • x i) _ zero_le_one hh

theorem R_cdiff (x : ι → X) (a b : ι → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i, ‖a i - b i‖ ≤ c) :
    R (fun i => a i • x i) ≤ R (fun i => b i • x i) + 2 * c * R x := by
  have h := R_add (fun i => b i • x i) (fun i => (a i - b i) • x i)
  simp only [sub_smul, add_sub_cancel] at h
  have hb := R_ccontract x (fun i => a i - b i) hc ha
  simp only [sub_smul] at hb
  exact h.trans (add_le_add (le_refl _) hb)

theorem rademacher_eq {n : ℕ} (x : Fin n → X) (p : ℝ) :
    rademacherAvg p x = (bits (Fin n)).E (fun z => ‖rs x z‖ ^ p) := by
  have he (i : Fin n) (b : Bool) : signC b • x i = sg b • x i := by
    cases b <;> simp [signC]
  simp only [rademacherAvg, bits, Law.E, Law.iid, Law.bit, Law.uni, rs, he, prod_const,
    card_univ, Fintype.card_bool, Fintype.card_fin, Nat.cast_ofNat, inv_pow, Finset.mul_sum]

end CRadPart

section MomentPart

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/- A finite moment comparison with constants independent of dimension. -/
theorem dnorm (x y : X) (g : X →L[ℝ] ℝ) (hg : ‖g‖ ≤ 1) (hx : g x = ‖x‖) :
    ‖x‖ - ‖y‖ ≤ g (x-y) := by
  rw [map_sub, hx]
  apply sub_le_sub_left
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
    ((g.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) hg)))

theorem support (x : X) : ∃ g : X →L[ℝ] ℝ, ‖g‖ ≤ 1 ∧ g x = ‖x‖ := by
  obtain ⟨g, hg, h⟩ := exists_dual_vector'' ℝ x
  exact ⟨g,hg,h⟩

private theorem pow_step {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) (k : ℕ) :
    a^(k+1) - b^(k+1) ≤ (k+1 : ℝ) * a^k * (a-b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_right ih (hb.trans h)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb h (k+1)) (sub_nonneg.mpr h)
    push_cast
    rw [pow_succ a (k+1), pow_succ b (k+1)]
    rw [show (k:ℝ)+1+1 = ((k:ℝ)+1)+1 by rfl, add_mul, one_mul, add_mul,
      pow_succ a k]
    rw [pow_succ a k] at h1 h2
    linarith only [h1,h2]

private theorem pos_change {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : a-b ≤ d) (k : ℕ) :
    max (a^(k+1) - b^(k+1)) 0 ≤ (k+1 : ℝ) * a^k * d := by
  apply max_le _ (by positivity)
  rcases le_total a b with h'|h'
  · exact (sub_nonpos.mpr (pow_le_pow_left₀ ha h' (k+1))).trans (by positivity)
  exact (pow_step hb h' k).trans (mul_le_mul_of_nonneg_left h (by positivity))

theorem rs_diff (x : ι → X) (i : ι) (z w : ι → Bool) :
    rs x z - rs x (mix {i} z w) = (sg (z i) - sg (w i)) • x i := by
  rw [mix_single, rs_at]
  conv_lhs => lhs; rw [rs, ← add_sum_erase _ _ (mem_univ i)]
  rw [add_sub_add_right_eq_sub, sub_smul]

theorem moment_step (x : ι → X) {W : ℝ} (hw : Weak x W) (k : ℕ) :
    (bits ι).E (fun z => (‖rs x z‖^(k+1))^2) -
      ((bits ι).E (fun z => ‖rs x z‖^(k+1)))^2 ≤
      (2*((k:ℝ)+1))^2 * W * (bits ι).E (fun z => (‖rs x z‖^k)^2) := by
  apply (Law.bit.variance (fun z => ‖rs x z‖^(k+1))).trans
  change _ ≤ _ * (Law.bit.iid ι).E _
  rw [← Law.fst, ← Law.mul]
  apply Law.mono
  intro z
  obtain ⟨g,hg,hg'⟩ := support (rs x z.1)
  have hi (i : ι) :
      max (‖rs x z.1‖^(k+1) - ‖rs x (mix {i} z.1 z.2)‖^(k+1)) 0 ^ 2 ≤
      (2*((k:ℝ)+1))^2 * (g (x i))^2 * (‖rs x z.1‖^k)^2 := by
    have h := dnorm _ (rs x (mix {i} z.1 z.2)) g hg hg'
    rw [rs_diff, map_smul, smul_eq_mul] at h
    have hb := abs_sub (sg (z.1 i)) (sg (z.2 i))
    rw [sg_abs, sg_abs, one_add_one_eq_two] at hb
    have hz := (h.trans (le_abs_self _))
    rw [abs_mul] at hz
    have hj := pos_change (norm_nonneg _) (norm_nonneg _) (by positivity)
      (hz.trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _))) k
    apply (pow_le_pow_left₀ (le_max_right _ _) hj 2).trans_eq
    simp only [mul_pow, sq_abs]
    ring
  apply (sum_le_sum fun i _ => hi i).trans
  rw [← sum_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hw g hg) (sq_nonneg _)) (sq_nonneg _)


theorem scalar_second (x : ι → ℝ) :
    (bits ι).E (fun z => ‖rs x z‖^2) = ∑ i, (x i)^2 := by
  have h (i : ι) : (bits ι).E (fun z => (sg (z i) * x i) * rs x z) = x i ^ 2 := by
    rw [bits_at _ i]
    apply le_antisymm
    · apply Law.le
      intro z
      simp only [rs_at, Function.update_self, smul_eq_mul, sg_true, sg_false]
      exact le_of_eq (by ring)
    · apply Law.ge
      intro z
      simp only [rs_at, Function.update_self, smul_eq_mul, sg_true, sg_false]
      exact le_of_eq (by ring)
  have e (z : ι → Bool) : ‖rs x z‖^2 = ∑ i, (sg (z i) * x i) * rs x z := by
    rw [Real.norm_eq_abs, sq_abs, pow_two, ← sum_mul]
    rfl
  simp_rw [e, Law.sum, h]

private theorem cauchy_E {α : Type} [Fintype α] (P : Law α) (a b : α → ℝ) :
    P.E (fun z => a z * b z) ^ 2 ≤ P.E (fun z => a z ^ 2) * P.E (fun z => b z ^ 2) := by
  let c := P.E (fun z => a z * b z)
  let d := P.E (fun z => a z ^ 2)
  let e := P.E (fun z => b z ^ 2)
  have h (t : ℝ) : 0 ≤ t^2*d - 2*t*c + e := by
    unfold d c e
    rw [← Law.mul, ← Law.mul, ← Law.sub, ← Law.add]
    exact P.nn fun i => by nlinarith only [sq_nonneg (t * a i - b i)]
  change c^2 ≤ d * e
  rcases (P.nn (fun i => sq_nonneg (a i))).eq_or_lt with hd|hd
  · have hd' : d = 0 := hd.symm
    by_contra! hn
    have hn' : c ≠ 0 := by intro hc; rw [hd',hc] at hn; norm_num at hn
    have ht := h ((e+1)/c)
    rw [hd',mul_zero, mul_assoc, div_mul_cancel₀ _ hn'] at ht
    have he : 0 ≤ e := P.nn fun i => sq_nonneg _
    linarith
  have hd' : 0 < d := hd
  have ht := h (c/d)
  field_simp at ht
  linarith

theorem scalar_lower (x : ι → ℝ) : ∑ i, (x i)^2 ≤ 17 * R x ^ 2 := by
  let f := fun z => ‖rs x z‖
  let S := ∑ i, (x i)^2
  let P := bits ι
  have h : P.E (fun z => f z ^ 2) = S := scalar_second x
  have h4 : P.E (fun z => (f z ^ 2)^2) ≤ 17*S^2 := by
    have h' := moment_step x (weak_easy x) 1
    simp only [one_add_one_eq_two, pow_one, Real.norm_eq_abs, sq_abs, Nat.cast_one] at h'
    have hx : (bits ι).E (fun z => rs x z ^ 2) = S := by
      simpa only [f,P,Real.norm_eq_abs, sq_abs] using h
    rw [hx] at h'
    simp only [f,P,Real.norm_eq_abs,sq_abs]
    linarith only [h']
  have h3 : P.E (fun z => f z ^ 3)^2 ≤ S * (17 * S^2) := by
    have h' := cauchy_E P f (fun z => f z ^ 2)
    simp only [show ∀ t : ℝ, t*t^2 = t^3 from fun _ => by ring, h] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left h4 (sum_nonneg fun _ _ => sq_nonneg _))
  have h2 : S^2 ≤ R x * P.E (fun z => f z^3) := by
    have h' := cauchy_E P (fun z => √(f z)) (fun z => √(f z) * f z)
    have hf (z) : 0 ≤ f z := norm_nonneg _
    simp only [← mul_assoc, ← pow_two, Real.sq_sqrt (hf _), mul_pow,
      show ∀ t : ℝ, t*t^2 = t^3 from fun _ => by ring] at h'
    rw [← h]
    exact h'
  rcases (show 0 ≤ S from sum_nonneg fun _ _ => sq_nonneg _).eq_or_lt with h0|h0
  · change S ≤ _
    rw [← h0]
    positivity
  have hh := (pow_le_pow_left₀ (sq_nonneg _) h2 2)
  rw [mul_pow] at hh
  have he := hh.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (pow_pos h0 3)
  change S^3 * S ≤ S^3 * (17 * R x ^ 2)
  linarith only [he]

theorem weak_R (x : ι → X) : Weak x (17 * R x ^ 2) := by
  intro g hg
  refine (scalar_lower (g ∘ x)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (R_nn _) _ 2
  apply (bits ι).mono
  intro z
  have h : rs (g ∘ x) z = g (rs x z) := by simp [rs, map_sum]
  rw [h]
  exact (g.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hg)

def momentC : ℕ → ℝ
  | 0 => 1
  | k+1 => (1+momentC k)^2 + (2*((k:ℝ)+1))^2 * 17 * momentC k

theorem momentC_nn (k : ℕ) : 0 ≤ momentC k := by
  induction k with
  | zero => rw [momentC]; norm_num
  | succ k ih => rw [momentC]; positivity

theorem norm_moment (x : ι → X) (hx : R x = 1) (k : ℕ) :
    (bits ι).E (fun z => (‖rs x z‖ ^ k)^2) ≤ momentC k := by
  induction k with
  | zero => simp [momentC]
  | succ k ih =>
    have h : (bits ι).E (fun z => ‖rs x z‖^(k+1)) ≤ 1 + momentC k := by
      by_cases hk : k = 0
      · subst k
        simp only [zero_add, pow_one, ← hx, momentC]
        exact (show R x ≤ R x + R x from le_add_of_nonneg_right (R_nn _))
      have hh := add_le_add (le_refl 1) ih
      rw [← Law.const (bits ι) 1, ← Law.add] at hh
      rw [Law.const] at hh
      apply le_trans _ hh
      apply Law.mono
      intro z
      rcases le_total ‖rs x z‖ 1 with ht|ht
      · exact (pow_le_one₀ (norm_nonneg _) ht).trans (le_add_of_nonneg_right (sq_nonneg _))
      rw [← pow_mul]
      exact (pow_le_pow_right₀ ht (by omega : k+1 ≤ k*2)).trans
        (le_add_of_nonneg_left zero_le_one)
    have h' := pow_le_pow_left₀ ((bits ι).nn (fun z => pow_nonneg (norm_nonneg (rs x z)) (k+1))) h 2
    have hs := moment_step x (weak_R x) k
    rw [hx, one_pow, mul_one] at hs
    rw [momentC]
    have hi := mul_le_mul_of_nonneg_left ih (by positivity :
      0 ≤ (2*((k:ℝ)+1))^2 * 17)
    exact (sub_le_iff_le_add'.mp hs).trans (add_le_add h' hi)


def K (p : ℝ) : ℝ := 1 + momentC ⌈p⌉₊

theorem K_pos (p : ℝ) : 0 < K p := add_pos_of_pos_of_nonneg zero_lt_one (momentC_nn _)

theorem rad_moment (x : ι → X) {p : ℝ} (hp : 0 < p) :
    (bits ι).E (fun z => ‖rs x z‖ ^ p) ≤ K p * R x ^ p := by
  rcases (R_nn x).eq_or_lt with h|h
  · have hz (i : ι) : x i = 0 := norm_le_zero_iff.mp ((norm_le_R x i).trans_eq h.symm)
    rw [← h]
    simp [rs, hz, Real.zero_rpow hp.ne']
  let y := fun i => (R x)⁻¹ • x i
  have hy : R y = 1 := by
    simp only [y, R_smul, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']
  have he : (bits ι).E (fun z => ‖rs y z‖ ^ p) ≤ K p := by
    have h1 := norm_moment y hy ⌈p⌉₊
    have h2 := add_le_add (le_refl 1) h1
    rw [← Law.const (bits ι) 1, ← Law.add, Law.const] at h2
    apply le_trans _ h2
    apply Law.mono
    intro z
    rcases le_total ‖rs y z‖ 1 with ht|ht
    · exact (Real.rpow_le_one (norm_nonneg _) ht hp.le).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    have ht' : p ≤ (↑(⌈p⌉₊ * 2) : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    rw [← pow_mul, ← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le ht ht').trans (le_add_of_nonneg_left zero_le_one)
  simp only [y, rs_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h),
    Real.mul_rpow (inv_nonneg.mpr h.le) (norm_nonneg _), Real.inv_rpow h.le, Law.mul] at he
  rw [inv_mul_le_iff₀ (Real.rpow_pos_of_pos h p)] at he
  exact he.trans_eq (mul_comm _ _)

end MomentPart

section ContractPart

/- Contraction for a random choice of a linear functional.
By exchanging the choices at two endpoints of each cube edge we can avoid
any measurability or compactness hypothesis about the set of choices. -/
variable {ι B : Type} [Fintype ι] [DecidableEq ι]

def val (H : ι → B → ℝ) (z : ι → Bool) (b : B) : ℝ :=
  ∑ i, sg (z i) * H i b

theorem val_at (H : ι → B → ℝ) (z : ι → Bool) (b : B) (i : ι) (a : Bool) :
    val H (Function.update z i a) b =
      sg a * H i b + ∑ j ∈ univ.erase i, sg (z j) * H j b := by
  unfold val
  rw [← add_sum_erase _ _ (mem_univ i), Function.update_self]
  congr 1
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem edge_step (H J : ι → B → ℝ) (i : ι)
    (h : ∀ b c, |H i b - H i c| ≤ |J i b - J i c|)
    (he : ∀ j, j ≠ i → H j = J j) (F : (ι → Bool) → B) :
    ∃ G : (ι → Bool) → B, (bits ι).E (fun z => val H z (F z)) ≤
      (bits ι).E (fun z => val J z (G z)) := by
  let a (z : ι → Bool) := F (Function.update z i true)
  let b (z : ι → Bool) := F (Function.update z i false)
  let G (z : ι → Bool) :=
    if J i (a z) < J i (b z) then (if z i then b z else a z) else F z
  refine ⟨G, ?_⟩
  rw [bits_at _ i, bits_at (fun z => val J z (G z)) i]
  apply Law.mono
  intro z
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hr (t : B) : (∑ j ∈ univ.erase i, sg (z j) * H j t) =
      ∑ j ∈ univ.erase i, sg (z j) * J j t :=
    sum_congr rfl fun j hj => by rw [he _ (mem_erase.mp hj).1]
  have hh := (le_abs_self _).trans (h (a z) (b z))
  have ht : G (Function.update z i true) =
      if J i (a z) < J i (b z) then b z else a z := by simp [G,a,b]
  have hf : G (Function.update z i false) =
      if J i (a z) < J i (b z) then a z else b z := by simp [G,a,b]
  rw [ht,hf]
  change val H _ (a z) + val H _ (b z) ≤ _
  simp only [val_at, hr, sg_true, sg_false, neg_mul, one_mul]
  by_cases h' : J i (a z) < J i (b z)
  · rw [if_pos h', if_pos h']
    rw [abs_of_neg (sub_neg.mpr h')] at hh
    linarith only [hh]
  · rw [if_neg h', if_neg h']
    rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp h'))] at hh
    linarith only [hh]

theorem cube_contract (H J : ι → B → ℝ)
    (h : ∀ i b c, |H i b - H i c| ≤ |J i b - J i c|)
    (F : (ι → Bool) → B) :
    ∃ G : (ι → Bool) → B, (bits ι).E (fun z => val H z (F z)) ≤
      (bits ι).E (fun z => val J z (G z)) := by
  let A (s : Finset ι) := fun j => if j ∈ s then J j else H j
  have ht (s : Finset ι) : ∃ G : (ι → Bool) → B,
      (bits ι).E (fun z => val H z (F z)) ≤ (bits ι).E (fun z => val (A s) z (G z)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨F, by simp [A]⟩
    | @insert i s hi ih =>
      obtain ⟨G,hG⟩ := ih
      obtain ⟨K,hK⟩ := edge_step (A s) (A (insert i s)) i
        (by simpa [A,hi] using h i) (fun j hj => by simp [A,hj]) G
      exact ⟨K,hG.trans hK⟩
  simpa [A] using ht univ


abbrev BallF (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  {g : X →L[ℝ] ℝ // ‖g‖ ≤ 1}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem ball_le (g : BallF X) (x : X) : |g.val x| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact (g.val.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) g.property)

theorem square_contract (x : ι → X) {A M : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M)
    (hx : ∀ i, ‖x i‖ ≤ M) (d : ι → ℝ) (hd : ∀ i, |d i| ≤ A)
    (F : (ι → Bool) → BallF X) :
    (bits ι).E (fun z => ∑ i, sg (z i) * (d i * ((F z).val (x i))^2)) ≤
      (A * (2*M)) * R x := by
  let H := fun i (g : BallF X) => d i * (g.val (x i))^2
  let J := fun i (g : BallF X) => A * (2*M) * g.val (x i)
  have h (i : ι) (g f : BallF X) : |H i g - H i f| ≤ |J i g - J i f| := by
    dsimp only [H,J]
    rw [← mul_sub, ← mul_sub, sq_sub_sq, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ A * (2*M) by positivity)]
    have he : |g.val (x i) + f.val (x i)| ≤ 2 * M :=
      (abs_add_le _ _).trans (by linarith [ball_le g (x i), ball_le f (x i), hx i])
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hd i) he (abs_nonneg _) ha) (abs_nonneg _)
  obtain ⟨G,hG⟩ := cube_contract H J h F
  apply hG.trans
  rw [R, ← Law.mul]
  apply Law.mono
  intro z
  have he : val J z (G z) = A * (2*M) * (G z).val (rs x z) := by
    simp only [val,J,rs,map_sum,map_smul,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (ball_le _ _)) (by positivity)

variable {α : Type} [Fintype α]
theorem symm_empirical (P : Law α) (a : α → ℝ) (x : ι → X)
    (F : (ι → α) → BallF X) {A M : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M)
    (hb : ∀ b, 0 ≤ a b ∧ a b ≤ A) (hx : ∀ i, ‖x i‖ ≤ M) :
    (P.pair ι).E (fun z => ∑ i, (a (z.1 i) - a (z.2 i)) * ((F z.1).val (x i))^2) ≤
      A * (2*M) * R x := by
  let f := fun u v : ι → α => ∑ i, (a (u i) - a (v i)) * ((F u).val (x i))^2
  let s (b : ι → Bool) := univ.filter fun i => b i = false
  let g := fun b (z : (ι → α) × (ι → α)) => f (mix (s b) z.1 z.2) (mix (s b) z.2 z.1)
  have he (b : ι → Bool) : (P.pair ι).E (g b) =
      (P.pair ι).E (fun z => f z.1 z.2) := P.exchange (s b) f
  change (P.pair ι).E (fun z => f z.1 z.2) ≤ _
  have hh := (bits ι).congr he
  rw [Law.const, Law.swap] at hh
  rw [← hh]
  apply Law.le
  intro z
  let d := fun i => a (z.1 i) - a (z.2 i)
  have hd (i : ι) : |d i| ≤ A := by
    unfold d
    exact abs_sub_le_iff.mpr ⟨by linarith [(hb (z.1 i)).2,(hb (z.2 i)).1],
      by linarith [(hb (z.2 i)).2,(hb (z.1 i)).1]⟩
  refine le_trans (le_of_eq ?_) (square_contract x ha hm hx d hd (fun b => F (mix (s b) z.1 z.2)))
  apply Law.congr
  intro b
  apply sum_congr rfl
  intro i _
  have h : a (mix (s b) z.1 z.2 i) - a (mix (s b) z.2 z.1 i) = sg (b i) * d i := by
    cases hi : b i <;> simp [mix, s, hi, d]
  rw [h, mul_assoc]


theorem empirical (P : Law α) (a : α → ℝ) (x : ι → X)
    (F : (ι → α) → BallF X) {A M W : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M)
    (hb : ∀ b, 0 ≤ a b ∧ a b ≤ A) (hx : ∀ i, ‖x i‖ ≤ M) (hw : Weak x W) :
    (P.iid ι).E (fun z => ∑ i, a (z i) * ((F z).val (x i))^2) ≤
      P.E a * W + A * (2*M) * R x := by
  have h := symm_empirical P a x F ha hm hb hx
  simp only [sub_mul, sum_sub_distrib, Law.sub] at h
  rw [P.fst (fun z => ∑ i, a (z i) * ((F z).val (x i))^2)] at h
  refine (sub_le_iff_le_add'.mp h).trans (add_le_add ?_ le_rfl)
  rw [Law.pair, Law.prod_E]
  apply Law.le
  intro z
  rw [Law.sum]
  simp only [Law.mul', Law.coord, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (hw _ (F z).property) (P.nn fun b => (hb b).1)

theorem bounded_draws (P : Law α) (u : α → ℝ) (x : ι → X) {W c : ℝ}
    (hw : Weak x W) (hu : ∀ b, |u b| ≤ c) :
    let f := fun z : ι → α => ‖∑ i, u (z i) • x i‖
    (P.iid ι).E (fun z => f z ^ 2) - ((P.iid ι).E f)^2 ≤ (2*c)^2 * W := by
  intro f
  apply (P.variance f).trans
  apply Law.le
  intro z
  let S := fun y : ι → α => ∑ i, u (y i) • x i
  obtain ⟨g,hg,he⟩ := support (S z.1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw g hg) (sq_nonneg (2*c)))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have hd : S z.1 - S (mix {i} z.1 z.2) = (u (z.1 i) - u (z.2 i)) • x i := by
    rw [sub_smul, show S z.1 - S (mix {i} z.1 z.2) =
        ∑ j, (u (z.1 j) • x j - u (mix {i} z.1 z.2 j) • x j) by rw [sum_sub_distrib],
      sum_eq_single i]
    · simp [mix]
    · intro j _ hj
      simp [mix,hj]
    · simp
  have h := dnorm _ (S (mix {i} z.1 z.2)) g hg he
  rw [hd,map_smul,smul_eq_mul] at h
  have hp := h.trans (le_abs_self _)
  rw [abs_mul] at hp
  have hle : |u (z.1 i) - u (z.2 i)| ≤ 2*c :=
    (abs_sub _ _).trans (by linarith [hu (z.1 i), hu (z.2 i)])
  have hb := mul_le_mul_of_nonneg_right hle (abs_nonneg (g (x i)))
  have hn := mul_nonneg (abs_nonneg (u (z.1 i) - u (z.2 i))) (abs_nonneg (g (x i)))
  refine (pow_le_pow_left₀ (le_max_right _ _) ((max_le hp hn).trans hb) 2).trans_eq ?_
  rw [mul_pow, sq_abs]

end ContractPart

section VariancePart

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {α : Type} [Fintype α]

def twist (f : BallF X) : BallF X :=
  ⟨f.val.comp (Complex.I • ContinuousLinearMap.id ℝ X), by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, one_mul]
    simpa only [Real.norm_eq_abs, norm_smul, Complex.norm_I, one_mul] using
      ball_le f (Complex.I • x)⟩

theorem complex_sq (f : BallF X) (x : X) (a b : ℂ) :
    (f.val ((a-b) • x))^2 ≤
    2 * (‖a‖^2 + ‖b‖^2) * ((f.val x)^2 + ((twist f).val x)^2) := by
  have h : ‖a-b‖^2 ≤ 2 * (‖a‖^2 + ‖b‖^2) := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
    nlinarith [sq_nonneg (‖a‖-‖b‖)]
  apply le_trans _ (mul_le_mul_of_nonneg_right h (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [complex_expand, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.sq_norm,
    Complex.normSq_apply]
  change ((a-b).re * f.val x + (a-b).im * f.val (Complex.I • x))^2 ≤
    ((a-b).re*(a-b).re + (a-b).im*(a-b).im) * ((f.val x)^2 + (f.val (Complex.I • x))^2)
  linarith only [sq_nonneg ((a-b).re * f.val (Complex.I • x) - (a-b).im * f.val x)]

theorem emp_two (P : Law α) (a : α → ℝ) (x : ι → X)
    (F : (ι → α) → BallF X) {A M W : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M)
    (hb : ∀ b, 0 ≤ a b ∧ a b ≤ A) (hx : ∀ i, ‖x i‖ ≤ M) (hw : Weak x W) :
    (P.pair ι).E (fun z =>
        ∑ i, (a (z.1 i)+a (z.2 i)) * ((F z.1).val (x i))^2) ≤
      2 * P.E a * W + A * (2*M) * R x := by
  simp only [add_mul, sum_add_distrib, Law.add]
  rw [P.fst (fun z => ∑ i, a (z i) * ((F z).val (x i))^2)]
  have he : (P.pair ι).E (fun z => ∑ i, a (z.2 i) * ((F z.1).val (x i))^2) ≤ P.E a * W := by
    rw [Law.pair, Law.prod_E]
    apply Law.le
    intro z
    rw [Law.sum]
    simp only [Law.mul', Law.coord, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (hw _ (F z).property) (P.nn fun b => (hb b).1)
  linarith only [he, empirical P a x F ha hm hb hx hw]

def draw (x : ι → X) (a : α → ℂ) (z : ι → α) : X := ∑ i, a (z i) • x i

omit [Fintype α] in
theorem draw_diff (x : ι → X) (a : α → ℂ) (z w : ι → α) (i : ι) :
    draw x a z - draw x a (mix {i} z w) = (a (z i) - a (w i)) • x i := by
  unfold draw
  rw [← sum_sub_distrib, sum_eq_single i, sub_smul]
  · simp [mix]
  · intro j _ hj
    simp [mix,hj]
  · simp


/-- The part of this variance bound involving the largest coefficient is multiplied
by the largest column norm. The main term depends only on the second moment. -/
theorem draw_variance (P : Law α) (a : α → ℂ) (x : ι → X)
    {A M W : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M)
    (hb : ∀ b, ‖a b‖^2 ≤ A) (hx : ∀ i, ‖x i‖ ≤ M) (hw : Weak x W) :
    (P.iid ι).E (fun z => ‖draw x a z‖ ^ 2) - ((P.iid ι).E (fun z => ‖draw x a z‖))^2 ≤
      8 * P.E (fun b => ‖a b‖^2) * W + 8 * A * M * R x := by
  choose g hg he using fun z => support (draw x a z)
  let F : (ι → α) → BallF X := fun z => ⟨g z, hg z⟩
  let G := fun z => twist (F z)
  let b (r : α) := ‖a r‖^2
  let T (f : (ι → α) → BallF X) (z : (ι → α) × (ι → α)) :=
    ∑ i, (b (z.1 i) + b (z.2 i)) * ((f z.1).val (x i))^2
  have ht (f : (ι → α) → BallF X) :
      (P.pair ι).E (T f) ≤ 2 * P.E b * W + A * (2*M) * R x :=
    emp_two P b x f ha hm (fun r => ⟨sq_nonneg _,hb r⟩) hx hw
  apply (P.variance (fun z => ‖draw x a z‖)).trans
  refine le_trans (b := (P.pair ι).E (fun z => 2 * (T F z + T G z))) ?_ ?_
  · apply Law.mono
    intro z
    unfold T
    rw [← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro i _
    have h := dnorm _ (draw x a (mix {i} z.1 z.2)) (g z.1) (hg z.1) (he z.1)
    rw [draw_diff] at h
    have hh := pow_le_pow_left₀ (le_max_right _ _)
      (max_le (h.trans (le_abs_self _)) (abs_nonneg _)) 2
    rw [sq_abs] at hh
    rw [← mul_add, ← mul_assoc]
    exact hh.trans (complex_sq (F z.1) (x i) (a (z.1 i)) (a (z.2 i)))
  · rw [Law.mul, Law.add]
    change _ ≤ 8 * P.E b * W + _
    linarith only [ht F, ht G]

def avgDraw (P : Law α) (a : α → ℂ) (x : ι → X) :=
  (P.iid ι).E (fun z => R (fun i => a (z i) • x i))

def signed (a : α → ℂ) (b : α × Bool) : ℂ := (sg b.2 : ℂ) * a b.1

omit [DecidableEq ι] [Fintype α] in
theorem signed_draw (a : α → ℂ) (x : ι → X) (z : ι → α × Bool) :
    draw x (signed a) z =
      rs (fun i => a (z i).1 • x i) (fun i => (z i).2) := by
  simp only [draw, signed, mul_smul, Complex.coe_smul, rs]

theorem avg_eq (P : Law α) (a : α → ℂ) (x : ι → X) :
    avgDraw P a x = ((P.prod Law.bit).iid ι).E (fun z => ‖draw x (signed a) z‖) := by
  rw [avgDraw]
  simp only [R,bits,signed_draw]
  exact (P.iid_prod Law.bit (fun z e => ‖rs (fun i => a (z i) • x i) e‖)).symm


theorem avg_variance (P : Law α) (a : α → ℂ) (x : ι → X)
    {A M W : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M)
    (hb : ∀ b, ‖a b‖^2 ≤ A) (hx : ∀ i, ‖x i‖ ≤ M) (hw : Weak x W) :
    ((P.prod Law.bit).iid ι).E (fun z => (‖draw x (signed a) z‖ - avgDraw P a x)^2) ≤
      8 * P.E (fun b => ‖a b‖^2) * W + 8 * A * M * R x := by
  have hn (r : α × Bool) : ‖signed a r‖ = ‖a r.1‖ := by
    simp [signed, Complex.norm_real]
  have h := draw_variance (P.prod Law.bit) (signed a) x ha hm
    (fun b => by rw [hn]; exact hb _) hx hw
  simp only [hn, Law.prod_E, Law.const, ← avg_eq] at h
  simp only [sub_sq, Law.add, Law.sub, Law.mul', Law.mul, Law.const, ← avg_eq]
  linarith only [h]

end VariancePart

section MassPart

/- Type and cotype in first moment form. -/
def mass {X ι : Type} [Norm X] [Fintype ι] (p : ℝ) (x : ι → X) := ∑ i, ‖x i‖^p

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [NormedSpace ℂ X] [DecidableEq ι] in
theorem mass_nn (p : ℝ) (x : ι → X) : 0 ≤ mass p x :=
  sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

omit [NormedSpace ℂ X] [DecidableEq ι] in
theorem part_le_mass (p : ℝ) (x : ι → X) (i : ι) : ‖x i‖^p ≤ mass p x :=
  single_le_sum (f := fun j => ‖x j‖^p) (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    (mem_univ i)

omit [DecidableEq ι] in
theorem mass_smul (p : ℝ) (a : ℝ) (x : ι → X) :
    mass p (fun i => a • x i) = |a|^p * mass p x := by
  simp only [mass, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg _) (norm_nonneg _), mul_sum]

theorem R_mass_bound (x : ι → X) {p : ℝ} (hp : 0 < p) :
    R x ^ p ≤ (Fintype.card ι : ℝ)^p * mass p x := by
  have h : R x ≤ Fintype.card ι * (mass p x) ^ p⁻¹ := by
    apply Law.le
    intro z
    apply rs_bound
    intro i
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) (Real.rpow_nonneg (mass_nn p x) _) hp).mp
    rw [Real.rpow_inv_rpow (mass_nn p x) hp.ne']
    exact part_le_mass p x i
  simpa only [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (mass_nn p x) _),
    Real.rpow_inv_rpow (mass_nn p x) hp.ne'] using Real.rpow_le_rpow (R_nn _) h hp.le

theorem mass_R_bound (x : ι → X) {p : ℝ} (hp : 0 < p) :
    mass p x ≤ (Fintype.card ι : ℝ) * R x ^ p := by
  simpa only [mass, sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => Real.rpow_le_rpow (norm_nonneg _) (norm_le_R x i) hp.le)

def TypeBound (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (p : ℝ) :=
  ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (x : Fin n → X), R x ^ p ≤ A * mass p x

def CoBound (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (p : ℝ) :=
  ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (x : Fin n → X), mass p x ≤ A * R x ^ p

theorem type_iff {p : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2) :
    HasRademacherType X p ↔ TypeBound X p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  constructor
  · rintro ⟨_,_,C,hC,h⟩
    refine ⟨C^p, by positivity, fun n x => ?_⟩
    have he := h n x
    rw [rademacher_eq] at he
    exact ((bits _).jensen hp (fun z => norm_nonneg (rs x z))).trans he
  · rintro ⟨A,hA,h⟩
    have hk := K_pos p
    refine ⟨hp,hp',(K p * A)^p⁻¹,by positivity,fun n x => ?_⟩
    rw [rademacher_eq, Real.rpow_inv_rpow (by positivity) hp0.ne', mul_assoc]
    exact (rad_moment x hp0).trans (mul_le_mul_of_nonneg_left (h n x) hk.le)

theorem co_iff {p : ℝ} (hp : 2 ≤ p) :
    HasRademacherCotype X (ENNReal.ofReal p) ↔ CoBound X p := by
  have hp0 : 0 < p := by linarith
  have h1 : 1 ≤ p := by linarith
  unfold HasRademacherCotype
  rw [ENNReal.toReal_ofReal hp0.le]
  constructor
  · rintro (he | ⟨_,_,C,hC,h⟩)
    · exact (ENNReal.ofReal_ne_top (r := p) he).elim
    have hk := K_pos p
    refine ⟨C^p*K p,by positivity,fun n x => ?_⟩
    have he := h n x
    rw [rademacher_eq] at he
    rw [mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left (rad_moment x hp0) (by positivity))
  · rintro ⟨A,hA,h⟩
    refine Or.inr ⟨?_, ENNReal.ofReal_ne_top, A^p⁻¹, by positivity, fun n x => ?_⟩
    · simpa using ENNReal.ofReal_le_ofReal hp
    rw [rademacher_eq, Real.rpow_inv_rpow hA.le hp0.ne']
    exact (h n x).trans (mul_le_mul_of_nonneg_left
      ((bits _).jensen h1 (fun z => norm_nonneg (rs x z))) hA.le)


omit [NormedSpace ℂ X] [DecidableEq ι] in
theorem mass_equiv {κ : Type} [Fintype κ] (p : ℝ) (x : ι → X) (e : κ ≃ ι) :
    mass p (x ∘ e) = mass p x := e.sum_comp (fun i => ‖x i‖ ^ p)

theorem TypeBound.all {p : ℝ} (ht : TypeBound X p) :
    ∃ A : ℝ, 0 < A ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (x : κ → X),
      R x ^ p ≤ A * mass p x := by
  obtain ⟨A,hA,h⟩ := ht
  refine ⟨A,hA,fun κ _ _ x => ?_⟩
  simpa only [R_reindex, mass_equiv] using h _ (x ∘ (Fintype.equivFin κ).symm)

theorem CoBound.all {p : ℝ} (ht : CoBound X p) :
    ∃ A : ℝ, 0 < A ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (x : κ → X),
      mass p x ≤ A * R x ^ p := by
  obtain ⟨A,hA,h⟩ := ht
  refine ⟨A,hA,fun κ _ _ x => ?_⟩
  simpa only [R_reindex, mass_equiv] using h _ (x ∘ (Fintype.equivFin κ).symm)

theorem type_one (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    HasRademacherType X 1 := by
  apply (type_iff le_rfl (by norm_num)).mpr
  refine ⟨1,zero_lt_one,fun _ x => ?_⟩
  simpa [mass] using R_le_sum x

theorem normalize (x : ι → X) (h : 0 < R x) (p : ℝ) :
    let y := fun i => (R x)⁻¹ • x i
    R y = 1 ∧ mass p y = mass p x / R x ^ p := by
  simp only [R_smul, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne',
    mass_smul, Real.inv_rpow h.le, div_eq_inv_mul, and_self]

end MassPart

section ExtremePart

/- Almost extremizers on a single finite index set. -/
theorem ratio_pick {B : Type} (f g : B → ℝ)
    (hg : ∀ x, 0 ≤ g x) {C D U : ℝ} (hC : 1 < C) (hD : 0 ≤ D)
    (hu : ∀ x, f x ≤ U * g x) (h : ∃ x, D * g x < f x) :
    ∃ x, 0 < g x ∧ D * g x < f x ∧ ∀ y, f y * g x ≤ C * f x * g y := by
  have hn (x : B) (hx : D * g x < f x) : 0 < g x := by
    rcases (hg x).eq_or_lt with hz|hz
    · have he := hx.trans_le (hu x)
      rw [← hz, mul_zero, mul_zero] at he
      exact (lt_irrefl _ he).elim
    exact hz
  let s := Set.range (fun x => f x / g x)
  obtain ⟨z,hz⟩ := h
  have hp := hn z hz
  have he : BddAbove s := by
    refine ⟨max 0 U, ?_⟩
    rintro _ ⟨x,rfl⟩
    change f x / g x ≤ max 0 U
    rcases (hg x).eq_or_lt with h0|h0
    · rw [← h0,div_zero]
      exact le_max_left _ _
    exact ((div_le_iff₀ h0).mpr (hu x)).trans (le_max_right _ _)
  have hs (x : B) : f x / g x ≤ sSup s := le_csSup he ⟨x,rfl⟩
  have hds := ((lt_div_iff₀ hp).mpr hz).trans_le (hs z)
  have hc := zero_lt_one.trans hC
  have hc' : sSup s / C < sSup s :=
    (div_lt_iff₀ hc).mpr (lt_mul_of_one_lt_right (hD.trans_lt hds) hC)
  obtain ⟨v,⟨x,rfl⟩,hx⟩ := exists_lt_of_lt_csSup (show s.Nonempty from ⟨_,z,rfl⟩)
    (max_lt hds hc')
  have hd : D < f x / g x := (le_max_left _ _).trans_lt hx
  have hx' : 0 < g x := by
    rcases (hg x).eq_or_lt with h0|h0
    · rw [← h0,div_zero] at hd
      exact (hd.not_ge hD).elim
    exact h0
  refine ⟨x,hx',(lt_div_iff₀ hx').mp hd,fun y => ?_⟩
  have hu' : f y ≤ sSup s * g y := by
    rcases (hg y).eq_or_lt with h0|h0
    · simpa only [← h0,mul_zero] using hu y
    exact (div_le_iff₀ h0).mp (hs y)
  have hh : sSup s * g x ≤ C * f x := by
    rw [← le_div_iff₀ hx',mul_div_assoc]
    exact ((div_le_iff₀ hc).mp ((le_max_right _ _).trans hx.le)).trans_eq (mul_comm _ _)
  apply (mul_le_mul_of_nonneg_right hu' hx'.le).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hh (hg y)


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem type_extreme {s : ℝ} (hs : 0 < s) (ht : ¬TypeBound X s)
    {D : ℝ} (hD : 0 < D) :
    ∃ (n : ℕ) (x : Fin n → X), R x = 1 ∧ 0 < mass s x ∧ mass s x < D ∧
      ∀ y : Fin n → X, R y ^ s * mass s x ≤ 2 * mass s y := by
  unfold TypeBound at ht
  push Not at ht
  obtain ⟨n,y,hy⟩ := ht D⁻¹ (by positivity)
  obtain ⟨x,hx,h'₁,h'₂⟩ := ratio_pick
    (fun x : Fin n → X => R x ^ s) (mass s)
    (mass_nn s)
    (by norm_num : (1 : ℝ) < 2) (inv_nonneg.mpr hD.le)
    (fun x => R_mass_bound x hs) ⟨y,hy⟩
  have hpos := (mul_pos (inv_pos.mpr hD) hx).trans h'₁
  have hR : 0 < R x := (R_nn x).lt_of_ne (by
    intro h; rw [← h, Real.zero_rpow hs.ne'] at hpos; exact lt_irrefl _ hpos)
  refine ⟨n,_,(normalize x hR s).1,?_⟩
  rw [(normalize x hR s).2]
  refine ⟨div_pos hx hpos,(div_lt_iff₀ hpos).mpr ((inv_mul_lt_iff₀ hD).mp h'₁),fun z => ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hpos]
  exact (h'₂ z).trans_eq (mul_right_comm _ _ _)


theorem co_extreme_aux {s : ℝ} (hs : 0 < s) (ht : ¬CoBound X s)
    (N : ∀ n, (Fin n → X) → ℝ) (hN : ∀ n x, R x ≤ 2 * N n x ∧ N n x ≤ 2 * R x)
    (hsm : ∀ n x (a : ℝ), N n (fun i => a • x i) = |a| * N n x)
    {D : ℝ} (hD : 0 < D) :
    ∃ (n : ℕ) (x : Fin n → X), N n x = 1 ∧ D < mass s x ∧
      ∀ y : Fin n → X, mass s y ≤ 2 * mass s x * N n y ^ s := by
  have hnn (n) (x : Fin n → X) : 0 ≤ N n x := by linarith [(hN n x).1, R_nn x]
  unfold CoBound at ht
  push Not at ht
  obtain ⟨n,y,hy⟩ := ht (D * 2^s) (by positivity)
  have hh : D * N n y ^ s < mass s y := by
    have h := Real.rpow_le_rpow (hnn n y) (hN n y).2 hs.le
    rw [Real.mul_rpow (by norm_num) (R_nn _)] at h
    rw [mul_assoc] at hy
    exact (mul_le_mul_of_nonneg_left h hD.le).trans_lt hy
  have hu (x : Fin n → X) : mass s x ≤
      ((Fintype.card (Fin n) : ℝ)*2^s) * N n x ^ s := by
    have h := Real.rpow_le_rpow (R_nn x) (hN n x).1 hs.le
    rw [Real.mul_rpow (by norm_num) (hnn _ _)] at h
    rw [mul_assoc]
    exact (mass_R_bound x hs).trans (mul_le_mul_of_nonneg_left h (by positivity))
  obtain ⟨x,hx,h1,h2⟩ := ratio_pick (mass s) (fun x => N n x ^ s)
    (fun x => Real.rpow_nonneg (hnn n x) _) (by norm_num : (1:ℝ)<2) hD.le hu ⟨y,hh⟩
  have hpos : 0 < N n x := (hnn n x).lt_of_ne (by
    intro h; rw [← h, Real.zero_rpow hs.ne'] at hx; exact lt_irrefl _ hx)
  refine ⟨n,fun i => (N n x)⁻¹ • x i,?_,?_⟩
  · rw [hsm, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  rw [mass_smul, abs_of_pos (inv_pos.mpr hpos), Real.inv_rpow hpos.le, ← div_eq_inv_mul]
  refine ⟨(lt_div_iff₀ hx).mpr h1,fun z => ?_⟩
  rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hx]
  exact h2 z

theorem co_extreme {s : ℝ} (hs : 0 < s) (ht : ¬CoBound X s) {D : ℝ} (hD : 0 < D) :
    ∃ (n : ℕ) (x : Fin n → X), R x = 1 ∧ D < mass s x ∧
      ∀ y : Fin n → X, mass s y ≤ 2 * mass s x * R y ^ s :=
  co_extreme_aux hs ht (fun _ x => R x)
    (fun _ x => by constructor <;> linarith [R_nn x]) (fun _ x c => R_smul x c) hD

theorem type_small {s : ℝ} (hs : 0 < s) (hs' : s ≤ 2) (ht : ¬TypeBound X s)
    {d : ℝ} (hd : 0 < d) :
    ∃ (n : ℕ) (x : Fin n → X), R x = 1 ∧ (∀ i, ‖x i‖ ≤ d) ∧ Weak x d ∧
      0 < mass s x ∧ ∀ y : Fin n → X, R y ^ s * mass s x ≤ 2 * mass s y := by
  obtain ⟨n,x,hx,hpos,hsmall,he⟩ :=
    type_extreme hs ht (show 0 < min d (d^s) by positivity)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hsmall
  refine ⟨n,x,hx,fun i => (Real.rpow_le_rpow_iff (norm_nonneg _) hd.le hs).mp
    ((part_le_mass _ x i).trans h2.le), ?_, hpos,he⟩
  intro g hg
  apply (weak_easy x g hg).trans
  apply le_trans _ h1.le
  apply sum_le_sum
  intro i _
  rcases (norm_nonneg (x i)).eq_or_lt with hz|hz
  · simp [← hz, Real.zero_rpow hs.ne']
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge hz ((norm_le_R x i).trans_eq hx) hs'


theorem R_mask (x : ι → X) (p : ι → Prop) [DecidablePred p] :
    R (fun i => if p i then x i else 0) ≤ R x := by
  have h (i : ι) : |if p i then (1 : ℝ) else 0| ≤ 1 := by split <;> norm_num
  simpa only [ite_smul,one_smul,zero_smul] using
    R_contract1 x (fun i => if p i then 1 else 0) h

theorem co_small {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (ht : ¬CoBound X s)
    (hc : CoBound X u) {d D : ℝ} (hd : 0 < d) (hD : 0 < D) :
    ∃ (n : ℕ) (x : Fin n → X), R x = 1 ∧ (∀ i, ‖x i‖ ≤ d) ∧
      D < mass s x ∧ ∀ y : Fin n → X, mass s y ≤ 4 * mass s x * R y ^ s := by
  obtain ⟨C,hC,hc⟩ := hc
  let a := d * (4^s⁻¹)⁻¹
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨n,x,hx,hbig,he⟩ := co_extreme hs ht
    (show 0 < 2 * (D + (a^u)⁻¹ * C) by positivity)
  let y (i : Fin n) := if ‖x i‖ ≤ a then x i else 0
  have hcut : mass s x ≤ mass s y + (a^u)⁻¹ * C := by
    have hh : mass u x ≤ C := by simpa [hx] using hc n x
    have hb := add_le_add (le_refl (mass s y))
      (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (a^u)⁻¹))
    apply le_trans _ hb
    unfold mass
    rw [Finset.mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    dsimp [y]
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rename_i h
      have hu' := Real.rpow_le_rpow ha.le (le_of_not_ge h) hu.le
      have hy := Real.rpow_le_rpow (norm_nonneg _) ((norm_le_R x i).trans_eq hx) hs.le
      rw [Real.one_rpow] at hy
      apply hy.trans
      apply le_add_of_nonneg_of_le (by positivity)
      exact (le_inv_mul_iff₀ (by positivity : 0 < a^u)).mpr (by simpa)
  have hl : mass s x < 2 * mass s y := by linarith
  have hmx : 0 < mass s x := by exact lt_trans (by positivity) hbig
  have hR : R y ≤ 1 := (R_mask x (fun i => ‖x i‖ ≤ a)).trans_eq hx
  have hp : 1 ≤ 4 * R y ^ s := by
    apply le_of_mul_le_mul_left _ hmx
    linarith only [hl,he y]
  have hp' : 0 < R y := (R_nn _).lt_of_ne (by
    intro h; rw [← h,Real.zero_rpow hs.ne'] at hp; norm_num at hp)
  have hl' : a ≤ d * R y := by
    have hh : (4^s⁻¹)⁻¹ ≤ R y := by
      apply (Real.rpow_le_rpow_iff (by positivity) hp'.le hs).mp
      rw [Real.inv_rpow (by positivity), Real.rpow_inv_rpow (by norm_num) hs.ne']
      linarith
    exact mul_le_mul_of_nonneg_left hh hd.le
  have hnorm : mass s y ≤ mass s (fun i => (R y)⁻¹ • y i) := by
    rw [(normalize y hp' s).2]
    apply le_div_iff₀ (by positivity : 0 < R y ^ s) |>.mpr
    exact mul_le_of_le_one_right (mass_nn _ _) (Real.rpow_le_one hp'.le hR hs.le)
  refine ⟨n,_,(normalize y hp' s).1,?_,by linarith,fun z => ?_⟩
  · intro i
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp'),inv_mul_le_iff₀ hp',
      mul_comm (R y)]
    apply le_trans _ hl'
    unfold y
    split
    · assumption
    · simpa using ha.le
  exact (he z).trans (mul_le_mul_of_nonneg_right (by linarith only [hl,hnorm])
    (Real.rpow_nonneg (R_nn z) s))

end ExtremePart

section CoinPart

/- Restriction of a Rademacher average to a random set of coordinates. -/
namespace Law

variable {α : Type} [Fintype α]

def coin (t : ℝ) : Law Bool where
  w b := if b then max 0 (min 1 t) else 1 - max 0 (min 1 t)
  pos b := by
    split
    · exact le_max_left _ _
    · exact sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _))
  tot := by simp

theorem coin_E {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (f : Bool → ℝ) :
    (coin t).E f = t * f true + (1-t) * f false := by
  simp [E,coin, min_eq_right ht',max_eq_right ht]

theorem event_E (P : Law α) (a : α → Bool) {t : ℝ}
    (h : P.E (fun r => if a r then 1 else 0) = t) (f : Bool → ℝ) :
    P.E (fun r => f (a r)) = (coin t).E f := by
  have ht : 0 ≤ t := h ▸ P.nn fun r => by split <;> norm_num
  have ht' : t ≤ 1 := h ▸ P.le fun r => by split <;> norm_num
  rw [coin_E ht ht', ← h]
  have he (r : α) : f (a r) = (if a r then (1:ℝ) else 0) * f true +
      (1 - (if a r then (1:ℝ) else 0)) * f false := by
    cases a r <;> simp
  exact (P.congr he).trans (by rw [add,mul',mul',sub,const])

end Law

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def cut (x : ι → X) (z : ι → Bool) (i : ι) := if z i then x i else 0

def F (x : ι → X) (t : ℝ) := ((Law.coin t).iid ι).E (fun z => R (cut x z))

theorem F_nn (x : ι → X) (t : ℝ) : 0 ≤ F x t := Law.nn _ fun _ => R_nn _

theorem F_event {α : Type} [Fintype α] (P : Law α) (a : α → Bool) {t : ℝ}
    (h : P.E (fun r => if a r then 1 else 0) = t) (x : ι → X) :
    (P.iid ι).E (fun z => R (cut x (a ∘ z))) = F x t :=
  Law.iid_same (v := id) (P.event_E a h) (fun b => R (cut x b))

theorem cut_mono (x : ι → X) (s t : ι → Bool) (h : ∀ i, s i → t i) :
    R (cut x s) ≤ R (cut x t) := by
  have he : cut x s = fun i => if s i then cut x t i else 0 := by
    ext i
    cases hi : s i
    · simp [cut,hi]
    · simp [cut,hi,h i hi]
  rw [he]
  exact R_mask _ _

theorem F_mono (x : ι → X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    F x s ≤ F x t := by
  let P : Law (Option Bool) := {
    w := fun b => match b with
      | none => 1-t
      | some true => s
      | some false => t-s
    pos := by rintro (_|(_|_)) <;> simp <;> linarith
    tot := by rw [Fintype.sum_option, Fintype.sum_bool]; dsimp; ring }
  let u := fun b : Option Bool => b.getD false
  let v := fun b : Option Bool => b.isSome
  have hu : P.E (fun r => if u r then 1 else 0) = s := by
    simp [Law.E,P,u,Fintype.sum_option]
  have hv : P.E (fun r => if v r then 1 else 0) = t := by
    simp [Law.E,P,v,Fintype.sum_option]
  rw [← F_event P u hu, ← F_event P v hv]
  apply Law.mono
  intro z
  apply cut_mono
  intro i
  cases h : z i <;> simp [u,v,h]


omit [NormedSpace ℂ X] [DecidableEq ι] in
theorem mass_cut {s : ℝ} (hs : 0 < s) (x : ι → X) (z : ι → Bool) :
    mass s (cut x z) = ∑ i, if z i then ‖x i‖^s else 0 := by
  apply sum_congr rfl
  intro i _
  cases h : z i <;> simp [cut,h,Real.zero_rpow hs.ne']

omit [NormedSpace ℂ X] in
theorem avg_mass_cut {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (ht' : t ≤ 1) (x : ι → X) :
    ((Law.coin t).iid ι).E (fun z => mass s (cut x z)) = t * mass s x := by
  simp only [mass_cut hs, Law.sum]
  rw [mass, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Law.coord _ i (fun b : Bool => if b then ‖x i‖ ^ s else 0), Law.coin_E ht ht']
  simp

theorem type_cut {s t : ℝ} (hs : 1 ≤ s) (ht : 0 ≤ t) (ht' : t ≤ 1) (x : ι → X)
    (hp : 0 < mass s x) (he : ∀ y : ι → X, R y ^ s * mass s x ≤ 2 * mass s y) :
    F x t ≤ 2^s⁻¹ * t^s⁻¹ := by
  have hs0 : 0 < s := by linarith
  have h := ((Law.coin t).iid ι).mono fun z => he (cut x z)
  rw [Law.mul', Law.mul, avg_mass_cut hs0 ht ht', ← mul_assoc] at h
  rw [← Real.mul_rpow (by norm_num) ht]
  apply (Real.rpow_le_rpow_iff (F_nn _ _) (by positivity) hs0).mp
  rw [Real.rpow_inv_rpow (by positivity) hs0.ne']
  exact (((Law.coin t).iid ι).jensen hs
    (fun z => R_nn (cut x z))).trans (le_of_mul_le_mul_right h hp)

theorem Law.var_sum {α : Type} [Fintype α] (P : Law α) (f : ι → α → ℝ)
    (b : ι → ℝ) (hb : ∀ i z w, f i z - f i w ≤ b i) :
    (P.iid ι).E (fun z => ((∑ i, f i (z i)) -
      (P.iid ι).E (fun w => ∑ i, f i (w i)))^2) ≤ ∑ i, b i ^ 2 := by
  let S := fun z : ι → α => ∑ i, f i (z i)
  have h := P.variance S
  have h' : (P.iid ι).E (fun z => (S z - (P.iid ι).E S)^2) =
      (P.iid ι).E (fun z => S z^2) - (P.iid ι).E S ^ 2 := by
    simp only [sub_sq, Law.add, Law.sub, Law.mul', Law.mul, Law.const]
    ring
  apply h'.le.trans (h.trans _)
  apply Law.le
  intro z
  apply sum_le_sum
  intro i _
  have he : S z.1 - S (mix {i} z.1 z.2) = f i (z.1 i) - f i (z.2 i) := by
    unfold S
    rw [← sum_sub_distrib,sum_eq_single i]
    · simp [mix]
    · intro j _ hj
      simp [mix,hj]
    · simp
  rw [he]
  apply pow_le_pow_left₀ (le_max_right _ _) _ 2
  exact max_le (hb _ _ _) (by simpa using hb i (z.1 i) (z.1 i))


theorem mass_var {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (x : ι → X) (hx : R x = 1) :
    ((Law.coin t).iid ι).E (fun z => (mass s (cut x z) - t * mass s x)^2) ≤ mass s x := by
  rw [← avg_mass_cut hs ht ht' x]
  simp only [mass_cut hs]
  let f (i : ι) (b : Bool) := if b then ‖x i‖ ^ s else 0
  have hh (i : ι) (z w : Bool) : f i z - f i w ≤ ‖x i‖ ^ s := by
    have h0 := Real.rpow_nonneg (norm_nonneg (x i)) s
    cases z <;> cases w <;> simp [f] <;> linarith
  refine ((Law.coin t).var_sum f _ hh).trans ?_
  apply sum_le_sum
  intro i _
  rw [pow_two]
  exact mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one (norm_nonneg _) ((norm_le_R x i).trans_eq hx) hs.le)

theorem Law.threshold {α : Type} [Fintype α] (P : Law α) {a b m : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hm : 8 * m ≤ b ^ 2)
    (f g : α → ℝ) (hf : ∀ i, 0 ≤ f i)
    (he : ∀ i, b ≤ 2 * g i → a ≤ f i)
    (hg : P.E (fun i => (g i - b)^2) ≤ m) :
    a / 2 ≤ P.E f := by
  have h (i : α) : a * b^2 ≤ f i * b^2 + 4 * a * (g i - b)^2 := by
    rcases le_total b (2 * g i) with h|h
    · exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_right (he i h) (sq_nonneg _)) (by positivity)
    · have hh : b^2 ≤ 4 * (g i - b)^2 := by
        nlinarith only [sq_le_sq' (a := b) (b := 2 * (b - g i)) (by linarith) (by linarith)]
      apply le_add_of_nonneg_of_le (mul_nonneg (hf _) (sq_nonneg _))
      linarith only [mul_le_mul_of_nonneg_left hh ha]
  have h' := P.ge h
  rw [Law.add, Law.mul', Law.mul] at h'
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hb)
  linarith only [h', mul_le_mul_of_nonneg_left hm ha,
    mul_le_mul_of_nonneg_left hg ha]

theorem co_cut {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (ht' : t ≤ 1) (x : ι → X)
    (hx : R x = 1) (hp : 8 ≤ t^2 * mass s x)
    (he : ∀ y : ι → X, mass s y ≤ 4 * mass s x * R y ^ s) :
    ((1/8 : ℝ)^s⁻¹/2) * t^s⁻¹ ≤ F x t := by
  have hm : 0 < mass s x := pos_of_mul_pos_right (by linarith : 0 < t^2 * mass s x) (sq_nonneg _)
  rw [div_mul_eq_mul_div, ← Real.mul_rpow (by norm_num) ht.le]
  apply ((Law.coin t).iid ι).threshold (by positivity) (mul_pos ht hm)
    (by rw [mul_pow,pow_two (mass s x),← mul_assoc]; exact mul_le_mul_of_nonneg_right hp hm.le)
    (fun z => R (cut x z)) (fun z => mass s (cut x z)) (fun _ => R_nn _) _ (mass_var hs ht.le ht' x hx)
  intro z hz
  apply (Real.rpow_le_rpow_iff (by positivity) (R_nn _) hs).mp
  rw [Real.rpow_inv_rpow (by positivity) hs.ne']
  apply le_of_mul_le_mul_left _ hm
  linarith only [hz,he (cut x z)]

end CoinPart

section GroupsPart

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/- Grouping the signs into boxes. -/
variable {κ : Type} [Fintype κ] [DecidableEq κ]

def bin (x : ι → X) (z : ι → κ) (j : κ) :=
  cut x (fun i => decide (z i = j))

def groups (x : ι → X) (z : ι → κ) (b : ι → Bool) (j : κ) :=
  rs (bin x z j) b

omit [NormedSpace ℂ X] [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem bin_apply (x : ι → X) (z : ι → κ) (j : κ) (i : ι) :
    bin x z j i = if z i = j then x i else 0 := by simp [bin, cut]

omit [DecidableEq ι] in
theorem group_rs (x : ι → X) (z : ι → κ) (b : ι → Bool) (e : κ → Bool) :
    rs (groups x z b) e = rs (fun i => sg (e (z i)) • x i) b := by
  simp only [groups,rs,Finset.smul_sum,bin_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (z i)]
  · rw [if_pos rfl,smul_comm]
  · intro j _ hj
    rw [if_neg (Ne.symm hj),smul_zero,smul_zero]
  · simp

theorem group_moment (x : ι → X) (z : ι → κ) (f : X → ℝ) :
    (bits ι).E (fun b => (bits κ).E (fun e => f (rs (groups x z b) e))) =
      (bits ι).E (fun b => f (rs x b)) := by
  rw [Law.swap,← (bits κ).const ((bits ι).E _)]
  apply Law.congr
  intro e
  simp only [group_rs]
  exact sgn_same x (e ∘ z) f

theorem in_boxes {p : ℝ} (hp : 1 ≤ p) (ht : TypeBound X p) :
    ∃ A : ℝ, 0 < A ∧ ∀ (α β : Type) [Fintype α] [DecidableEq α]
      [Fintype β] [DecidableEq β] (x : α → X) (z : α → β),
      R x ^ p ≤ A * ∑ j, R (bin x z j)^p := by
  obtain ⟨C,hC,h⟩ := ht.all
  have hp0 := zero_lt_one.trans_le hp
  refine ⟨C*K p, mul_pos hC (K_pos _), ?_⟩
  intro α β _ _ _ _ x z
  have hr : (bits α).E (fun b => R (groups x z b)) = R x :=
    group_moment x z norm
  rw [← hr,mul_assoc]
  apply ((bits α).jensen hp (fun b => R_nn (groups x z b))).trans
  have hh := (bits α).mono fun b => h β (groups x z b)
  rw [Law.mul] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [Finset.mul_sum]
  unfold mass
  rw [Law.sum]
  exact sum_le_sum fun j _ => rad_moment (bin x z j) hp0

theorem out_boxes {p : ℝ} (hp : 1 ≤ p) (ht : CoBound X p) :
    ∃ A : ℝ, 0 < A ∧ ∀ (α β : Type) [Fintype α] [DecidableEq α]
      [Fintype β] [DecidableEq β] (x : α → X) (z : α → β),
      ∑ j, R (bin x z j)^p ≤ A * R x ^ p := by
  obtain ⟨C,hC,h⟩ := ht.all
  have hp0 := zero_lt_one.trans_le hp
  refine ⟨C*K p, mul_pos hC (K_pos _), ?_⟩
  intro α β _ _ _ _ x z
  have he : (∑ j, R (bin x z j) ^ p) ≤ (bits α).E (fun b => mass p (groups x z b)) := by
    unfold mass
    rw [Law.sum]
    exact sum_le_sum fun j _ =>
      (bits α).jensen hp (fun b => norm_nonneg (groups x z b j))
  apply he.trans
  have hh := (bits α).mono fun b => h β (groups x z b)
  rw [Law.mul] at hh
  apply hh.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  have ht' := (bits α).mono (fun b =>
    (bits β).jensen hp (fun e => norm_nonneg (rs (groups x z b) e)))
  apply ht'.trans
  rw [group_moment _ _ (fun a => ‖a‖ ^ p)]
  exact rad_moment _ hp0


def FM (p : ℝ) (x : ι → X) (t : ℝ) :=
  ((Law.coin t).iid ι).E (fun z => R (cut x z)^p)

theorem boxes_E [Nonempty κ] (x : ι → X) (p : ℝ) :
    ((Law.uni κ).iid ι).E (fun z => ∑ j, R (bin x z j)^p) =
      (Fintype.card κ : ℝ) * FM p x (Fintype.card κ : ℝ)⁻¹ := by
  rw [Law.sum]
  have h (j : κ) : ((Law.uni κ).iid ι).E (fun z => R (bin x z j)^p) =
      FM p x (Fintype.card κ : ℝ)⁻¹ := by
    let a (i : κ) := decide (i = j)
    have he : (Law.uni κ).E (fun i => if a i then 1 else 0) = (Fintype.card κ : ℝ)⁻¹ := by
      simp [a, Law.E, Law.uni]
    exact Law.iid_same (v := id) ((Law.uni κ).event_E a he) (fun z => R (cut x z)^p)
  simp only [h, sum_const, card_univ, nsmul_eq_mul]

theorem FM_lower (x : ι → X) (t : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    F x t ^ p ≤ FM p x t := ((Law.coin t).iid ι).jensen hp (fun z => R_nn (cut x z))

theorem FM_two (x : ι → X) (t : ℝ) {w : ℝ} (hw : Weak x w) :
    FM 2 x t ≤ F x t ^ 2 + 4 * w := by
  let P := Law.coin t
  let u : Bool × Bool → ℝ := fun r => if r.1 then sg r.2 else 0
  have hu (r : Bool × Bool) : |u r| ≤ 1 := by
    unfold u
    split <;> simp
  have h := bounded_draws (P.prod Law.bit) u x hw hu
  have hf (z : ι → Bool × Bool) :
      (∑ i, u (z i) • x i) = rs (cut x (fun i => (z i).1)) (fun i => (z i).2) := by
    apply sum_congr rfl
    intro i _
    unfold u cut
    split <;> simp
  dsimp only at h
  simp only [hf] at h
  rw [P.iid_prod Law.bit (fun a b => ‖rs (cut x a) b‖^2),
    P.iid_prod Law.bit (fun a b => ‖rs (cut x a) b‖)] at h
  rw [show (2*(1:ℝ))^2 = 4 by norm_num] at h
  apply le_trans _ (sub_le_iff_le_add'.mp h)
  apply Law.mono
  intro z
  rw [Real.rpow_two]
  exact (bits ι).sq (fun b => ‖rs (cut x z) b‖)

theorem FM_le_two (x : ι → X) (t : ℝ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 2) :
    FM p x t ^ (2 / p : ℝ) ≤ FM 2 x t := by
  have hpp : 1 ≤ 2 / p := (one_le_div hp).mpr hp'
  have h := ((Law.coin t).iid ι).jensen hpp
    (fun z => Real.rpow_nonneg (R_nn (cut x z)) p)
  simp only [← Real.rpow_mul (R_nn _), mul_div_cancel₀ _ hp.ne'] at h
  exact h


theorem type_F {p : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2) (ht : TypeBound X p) :
    ∃ c : ℝ, 0 < c ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (x : α → X)
      (w t : ℝ), R x = 1 → Weak x w → 0 < t → t ≤ 1 →
        (c * t^p⁻¹)^2 ≤ F x t ^ 2 + 4 * w := by
  obtain ⟨A,hA,h⟩ := in_boxes hp ht
  have hp0 : 0 < p := by linarith
  refine ⟨(2*A)⁻¹ ^ p⁻¹,by positivity,?_⟩
  intro α _ _ x w t hR hw ht0 ht1
  let k := ⌈t⁻¹⌉₊
  have hk : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity : 0 < t⁻¹) (Nat.le_ceil _)
  have hk' : 0 < k := by exact_mod_cast hk
  let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk'
  let L := (Law.uni (Fin k)).iid α
  have he := L.ge fun z => h α (Fin k) x z
  unfold L at he
  rw [Law.mul,boxes_E,Fintype.card_fin,hR,Real.one_rpow] at he
  have hc : t * k ≤ 2 := by
    have hk2 : (k:ℝ) ≤ 2*t⁻¹ := by
      have hlt : (k:ℝ) < t⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith [(one_le_inv₀ ht0).mpr ht1]
    calc t * k ≤ t * (2*t⁻¹) := by gcongr
         _ = 2 := by field_simp
  have hl : (2*A)⁻¹*t ≤ FM p x (k:ℝ)⁻¹ := by
    apply (inv_mul_le_iff₀ (by positivity : 0 < 2*A)).mpr
    apply le_of_mul_le_mul_left _ hk
    linarith only [hc,he]
  have hm : (k:ℝ)⁻¹ ≤ t := (inv_le_comm₀ hk ht0).mpr (Nat.le_ceil _)
  rw [← Real.mul_rpow (by positivity) ht0.le,← Real.rpow_mul_natCast (by positivity),
    Nat.cast_ofNat,show p⁻¹*(2:ℝ) = 2/p by ring]
  apply (Real.rpow_le_rpow (by positivity) hl (by positivity : 0 ≤ 2/p)).trans
  apply (FM_le_two x _ hp0 hp').trans
  apply (FM_two _ _ hw).trans
  exact add_le_add (pow_le_pow_left₀ (F_nn _ _) (F_mono _ (by positivity) hm ht1) 2) le_rfl

theorem co_F {p : ℝ} (hp : 1 ≤ p) (ht : CoBound X p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (x : α → X)
      (t : ℝ), R x = 1 → 0 < t → t ≤ 1 → F x t ≤ C * t^p⁻¹ := by
  obtain ⟨A,hA,h⟩ := out_boxes hp ht
  have hp0 : 0 < p := by linarith
  refine ⟨(2*A)^p⁻¹,by positivity,?_⟩
  intro α _ _ x t hR ht0 ht1
  let k := ⌊t⁻¹⌋₊
  have hk' : 0 < k := Nat.floor_pos.mpr ((one_le_inv₀ ht0).mpr ht1)
  have hk : 0 < (k:ℝ) := by exact_mod_cast hk'
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk'
  let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk'
  let L := (Law.uni (Fin k)).iid α
  have he := L.le fun z => h α (Fin k) x z
  unfold L at he
  rw [boxes_E,Fintype.card_fin,hR,Real.one_rpow,mul_one] at he
  have hm : t ≤ (k:ℝ)⁻¹ := (le_inv_comm₀ ht0 hk).mpr (Nat.floor_le (by positivity))
  have hc : 1 ≤ 2*t*k := by
    have hle : t⁻¹ ≤ 2*(k:ℝ) := by
      have hlt : t⁻¹ < k + (1:ℝ) := Nat.lt_floor_add_one _
      linarith
    rw [inv_le_iff_one_le_mul₀ ht0] at hle
    linarith only [hle]
  apply (F_mono x ht0.le hm ((inv_le_one₀ hk).mpr hk1)).trans
  rw [← Real.mul_rpow (by positivity) ht0.le]
  apply (Real.rpow_le_rpow_iff (F_nn _ _) (by positivity) hp0).mp
  rw [Real.rpow_inv_rpow (by positivity) hp0.ne']
  apply (FM_lower _ _ hp).trans
  apply le_of_mul_le_mul_left _ hk
  linarith only [he, mul_le_mul_of_nonneg_left hc hA.le]

end GroupsPart

section EndpointsPart

/- Approaching the two indices from either side. -/
variable (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem type_range : 1 ≤ rademacherTypeSup X ∧ rademacherTypeSup X ≤ 2 := by
  constructor
  · exact le_sSup (s := {p : ENNReal | p ≠ ⊤ ∧ HasRademacherType X p.toReal})
      ⟨by simp, by simpa using type_one X⟩
  · apply sSup_le
    intro p hp
    obtain ⟨h,h'⟩ := hp
    rw [← ENNReal.ofReal_toReal h]
    simpa using ENNReal.ofReal_le_ofReal h'.2.1

theorem type_finite : rademacherTypeSup X ≠ ⊤ := by
  exact ne_top_of_le_ne_top (by simp : (2:ENNReal) ≠ ⊤) (type_range X).2

theorem cot_two : 2 ≤ rademacherCotypeInf X := by
  apply le_sInf
  intro p hp
  rcases hp with hp|hp
  · rw [hp]; exact le_top
  exact hp.1

theorem type_real : 1 ≤ (rademacherTypeSup X).toReal ∧
    (rademacherTypeSup X).toReal ≤ 2 := by
  constructor
  · simpa using ENNReal.toReal_mono (type_finite X) (type_range X).1
  · simpa using ENNReal.toReal_mono (by simp : (2:ENNReal) ≠ ⊤) (type_range X).2

theorem cot_real (h : rademacherCotypeInf X ≠ ⊤) :
    2 ≤ (rademacherCotypeInf X).toReal := by
  simpa using ENNReal.toReal_mono h (cot_two X)

theorem above_type {p : ℝ} (h : (rademacherTypeSup X).toReal < p) (hp : p ≤ 2) :
    ¬ TypeBound X p := by
  intro ht
  have h1 := (type_real X).1.trans h.le
  have h2 := (type_iff h1 hp).mpr ht
  have h3 : ENNReal.ofReal p ≤ rademacherTypeSup X := by
    apply le_sSup
    exact ⟨ENNReal.ofReal_ne_top,by rwa [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)]⟩
  have h4 := ENNReal.toReal_mono (type_finite X) h3
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] at h4
  exact h.not_ge h4

theorem below_cot {p : ℝ} (hp : 2 ≤ p)
    (h : ENNReal.ofReal p < rademacherCotypeInf X) : ¬ CoBound X p := by
  intro ht
  exact h.not_ge (sInf_le (s := {q | HasRademacherCotype X q}) ((co_iff hp).mpr ht))

theorem near_type {d : ℝ} (hd : 0 < d) : ∃ p : ℝ, 1 ≤ p ∧ p ≤ 2 ∧
    (rademacherTypeSup X).toReal - d < p ∧ TypeBound X p := by
  have hr : 0 < (rademacherTypeSup X).toReal := zero_lt_one.trans_le (type_real X).1
  have h : ENNReal.ofReal ((rademacherTypeSup X).toReal - d) < rademacherTypeSup X := by
    exact ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (sub_lt_self _ hd)).trans_eq
      (ENNReal.ofReal_toReal (type_finite X))
  obtain ⟨p,⟨hfin,hp⟩,hh⟩ := lt_sSup_iff.mp h
  have he := (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans_le hp.1)).mp
    (hh.trans_eq (ENNReal.ofReal_toReal hfin).symm)
  exact ⟨_,hp.1,hp.2.1,he,(type_iff hp.1 hp.2.1).mp hp⟩

theorem near_cot (h : rademacherCotypeInf X ≠ ⊤) {d : ℝ} (hd : 0 < d) :
    ∃ p : ℝ, 2 ≤ p ∧ p < (rademacherCotypeInf X).toReal + d ∧ CoBound X p := by
  have hr : 0 < (rademacherCotypeInf X).toReal + d := by linarith [cot_real X h]
  have hh : rademacherCotypeInf X < ENNReal.ofReal ((rademacherCotypeInf X).toReal + d) :=
    (ENNReal.ofReal_toReal h).symm.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr
      (lt_add_of_pos_right _ hd))
  obtain ⟨p,hp,hlt⟩ := sInf_lt_iff.mp hh
  have hfin : p ≠ ⊤ := ne_top_of_lt hlt
  have h2 : (2 : ENNReal) ≤ p := (cot_two X).trans (sInf_le hp)
  have h2' : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hfin h2
  refine ⟨_,h2',(ENNReal.ofReal_lt_ofReal_iff hr).mp ?_,(co_iff h2').mp ?_⟩
  · rwa [ENNReal.ofReal_toReal hfin]
  · rwa [ENNReal.ofReal_toReal hfin]

theorem inv_close {a b d : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 0 ≤ d)
    (h : a ≤ b+d) : b⁻¹ ≤ a⁻¹ + d := by
  have hp : 0 < a := by linarith
  have hq : 0 < b := by linarith
  have hab : 1 ≤ a*b := one_le_mul_of_one_le_of_one_le ha hb
  field_simp
  linarith only [h,mul_le_mul_of_nonneg_left hab hd]

end EndpointsPart

section ProfilePart

/-- For a finite window of probabilities the mean under restriction has the
right power growth up to arbitrarily small losses in the exponent. The comparison
constants are independent of the window and the allowed column size. -/
def Profile (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (p : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ T M : ℝ, 0 < T → 0 < M → ∃ (n : ℕ) (x : Fin n → X), R x = 1 ∧
      (∀ i, ‖x i‖ ≤ M) ∧ (p < 2 → Weak x M) ∧
      ∀ t : ℝ, T ≤ t → t ≤ 1 →
        c * t ^ (p⁻¹ + d) ≤ F x t ∧ F x t ≤ C * t ^ (p⁻¹ - d)

variable (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem type_profile (hp : (rademacherTypeSup X).toReal < 2) :
    Profile X (rademacherTypeSup X).toReal := by
  intro d hd
  let p := (rademacherTypeSup X).toReal
  let s := min 2 (p + d)
  have hp1 : 1 ≤ p := (type_real X).1
  have hps : p < s := lt_min hp (lt_add_of_pos_right _ hd)
  have hs1 := hp1.trans hps.le
  have hs2 : s ≤ 2 := min_le_left _ _
  have hn := above_type X hps hs2
  obtain ⟨u,hu1,hu2,hu,ht⟩ := near_type X hd
  obtain ⟨c,hc,hc'⟩ := type_F hu1 hu2 ht
  have hiu : u⁻¹ ≤ p⁻¹ + d := inv_close hp1 hu1 hd.le (by unfold p; linarith)
  have his : p⁻¹ - d ≤ s⁻¹ := sub_le_iff_le_add.mpr
    (inv_close hs1 hp1 hd.le (min_le_right _ _))
  refine ⟨c/2,2^s⁻¹,by positivity,by positivity,?_⟩
  intro T M hT hM
  let w := min M ((c * T^u⁻¹)^2/8)
  have hw : 0 < w := by unfold w; positivity
  obtain ⟨n,x,hx,hsm,hW,hpos,he⟩ := type_small (zero_lt_one.trans_le hs1) hs2 hn hw
  refine ⟨n,x,hx,fun i => (hsm i).trans (min_le_left _ _),
    fun _ g hg => (hW g hg).trans (min_le_left _ _),?_⟩
  intro t htt ht
  have ht0 := hT.trans_le htt
  constructor
  · have h1 := hc' _ x w t hx hW ht0 ht
    have h2 : 8 * w ≤ (c * t^u⁻¹)^2 := by
      have hu0 : 0 < u := by linarith
      have h' : w ≤ (c * T^u⁻¹)^2/8 := min_le_right _ _
      apply le_trans (b := (c*T^u⁻¹)^2) (by linarith only [h'])
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le htt (by positivity)) hc.le) 2
    have h3 : c/2 * t^u⁻¹ ≤ F x t := by
      apply le_of_sq_le_sq _ (F_nn _ _)
      linarith only [h1,h2,sq_nonneg (c * t^u⁻¹)]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht hiu)
      (by positivity : 0 ≤ c/2)).trans h3
  · exact (type_cut hs1 ht0.le ht x hpos he).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht his) (by positivity))

theorem co_profile (hf : rademacherCotypeInf X ≠ ⊤)
    (hp : 2 < (rademacherCotypeInf X).toReal) :
    Profile X (rademacherCotypeInf X).toReal := by
  intro d hd
  let p := (rademacherCotypeInf X).toReal
  let s := max 2 (p - d)
  have hp1 : 1 ≤ p := by unfold p; linarith
  have hps : s < p := max_lt hp (sub_lt_self _ hd)
  have hs2 : 2 ≤ s := le_max_left _ _
  have hs1 : 1 ≤ s := by linarith
  have hn := below_cot X hs2
    (((ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans_le hp1)).mpr hps).trans_eq
      (ENNReal.ofReal_toReal hf))
  obtain ⟨u,hu2,hu,hco⟩ := near_cot X hf hd
  have hu1 : 1 ≤ u := by linarith
  obtain ⟨C,hC,hC'⟩ := co_F hu1 hco
  have hiu : p⁻¹ - d ≤ u⁻¹ := sub_le_iff_le_add.mpr (inv_close hu1 hp1 hd.le hu.le)
  have his : s⁻¹ ≤ p⁻¹ + d := inv_close hp1 hs1 hd.le
    (sub_le_iff_le_add.mp (le_max_right _ _))
  refine ⟨(1/8 : ℝ)^s⁻¹/2,C,by positivity,hC,?_⟩
  intro T M hT hM
  obtain ⟨n,x,hx,hsm,hbig,he⟩ := co_small (zero_lt_one.trans_le hs1)
    (zero_lt_one.trans_le hu1) hn hco hM (show 0 < 8/T^2 by positivity)
  refine ⟨n,x,hx,hsm,fun h => (hp.not_ge h.le).elim,?_⟩
  intro t htt ht
  have ht0 := hT.trans_le htt
  have h8 : 8 ≤ t^2 * mass s x := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity : 0 < T^2)).mp hbig).le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le htt 2) (mass_nn _ _))
  exact ⟨(mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht his)
    (by positivity : 0 ≤ (1/8 : ℝ)^s⁻¹/2)).trans
    (co_cut (zero_lt_one.trans_le hs1) ht0 ht x hx h8 he),
    (hC' _ x t hx ht0 ht).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht0 ht hiu) hC.le)⟩

end ProfilePart

section AtomsPart

/- Sparse samples. Each active atom has a specified mass and the rest is zero. -/
namespace Law
variable {α : Type} [Fintype α]

def sparse (w : α → ℝ) (h : ∀ a, 0 ≤ w a) (h' : ∑ a, w a ≤ 1) :
    Law (Option α) where
  w := fun r => match r with
    | none => 1 - ∑ a, w a
    | some a => w a
  pos := by
    rintro (_|a)
    · exact sub_nonneg.mpr h'
    · exact h _
  tot := by rw [Fintype.sum_option]; exact sub_add_cancel _ _

theorem sparse_E (w : α → ℝ) (h : ∀ a, 0 ≤ w a) (h' : ∑ a, w a ≤ 1)
    (f : Option α → ℝ) :
    (sparse w h h').E f = f none + ∑ a, w a * (f (some a) - f none) := by
  rw [E, Fintype.sum_option]
  simp only [sparse, mul_sub,sum_sub_distrib,← sum_mul]
  ring

theorem sparse_zero (w : α → ℝ) (h : ∀ a, 0 ≤ w a) (h' : ∑ a, w a ≤ 1)
    (f : Option α → ℝ) (hf : f none = 0) :
    (sparse w h h').E f = ∑ a, w a * f (some a) := by
  simp [sparse_E,hf]

end Law

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {α β : Type} [Fintype α] [Fintype β]

theorem avg_same (P : Law α) (Q : Law β) (a : α → ℂ) (b : β → ℂ)
    (h : ∀ f : ℂ → ℝ, P.E (fun r => f (a r)) = Q.E (fun r => f (b r))) (x : ι → X) :
    avgDraw P a x = avgDraw Q b x :=
  Law.iid_same h (fun z => R (fun i => z i • x i))

theorem avg_add (P : Law α) (a b : α → ℂ) (x : ι → X) :
    avgDraw P (fun i => a i + b i) x ≤ avgDraw P a x + avgDraw P b x := by
  unfold avgDraw
  rw [← Law.add]
  apply Law.mono
  intro z
  simp only [add_smul]
  exact R_add _ _

theorem avg_neg (P : Law α) (a : α → ℂ) (x : ι → X) :
    avgDraw P (fun i => -a i) x = avgDraw P a x := by
  apply Law.congr
  intro z
  simpa only [one_smul, neg_smul, norm_neg, norm_one, one_mul] using
    R_csmul (fun i => a (z i) • x i) (-1)

theorem avg_sub (P : Law α) (a b : α → ℂ) (x : ι → X) :
    |avgDraw P a x - avgDraw P b x| ≤ avgDraw P (fun i => a i - b i) x := by
  have h1 := avg_add P (fun i => a i - b i) b x
  have h2 := avg_add P (fun i => -(a i - b i)) a x
  rw [avg_neg] at h2
  simp only [sub_add_cancel,neg_sub] at h1 h2
  exact abs_sub_le_iff.mpr ⟨by linarith only [h1],by linarith only [h2]⟩

theorem avg_dom (P : Law α) (a b : α → ℂ) (x : ι → X) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i, ‖a i‖ ≤ d * ‖b i‖) :
    avgDraw P a x ≤ 2 * d * avgDraw P b x := by
  have he (r : α) : ‖a r / b r‖ ≤ d := by
    by_cases hb : b r = 0
    · simpa [hb] using hd
    rw [norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hb)).mpr (h r)
  have ha (r : α) : a r / b r * b r = a r := by
    by_cases hb : b r = 0
    · have ha' : a r = 0 := norm_le_zero_iff.mp (by simpa [hb] using h r)
      simp [ha']
    exact div_mul_cancel₀ _ hb
  unfold avgDraw
  rw [← Law.mul]
  apply Law.mono
  intro z
  simpa only [smul_smul,ha] using
    R_ccontract (fun i => b (z i) • x i) (fun i => a (z i) / b (z i)) hd (fun i => he (z i))


theorem R_atom [DecidableEq α] (P : Law α) (a : α → ℂ) (x : ι → X) (r : α) :
    avgDraw P (fun b => if b = r then a b else 0) x = ‖a r‖ * F x (P.w r) := by
  let ev := fun b => decide (b = r)
  have h : P.E (fun i => if ev i then 1 else 0) = P.w r := by simp [Law.E,ev]
  rw [← F_event P ev h,avgDraw,← Law.mul]
  apply Law.congr
  intro z
  rw [← R_csmul]
  congr 1
  ext i
  by_cases hi : z i = r <;> simp [cut, ev, hi]

theorem atom_lower (P : Law α) (a : α → ℂ) (x : ι → X) (r : α) :
    ‖a r‖ * F x (P.w r) ≤ avgDraw P a x := by
  classical
  rw [← R_atom P a x r]
  apply Law.mono
  intro z
  simpa only [ite_smul, zero_smul] using
    R_mask (fun i => a (z i) • x i) (fun i => z i = r)

theorem atom_upper (P : Law α) (a : α → ℂ) (x : ι → X) :
    avgDraw P a x ≤ ∑ r, ‖a r‖ * F x (P.w r) := by
  classical
  have he (s : Finset α) : avgDraw P (fun i => if i ∈ s then a i else 0) x ≤
      ∑ r ∈ s, ‖a r‖ * F x (P.w r) := by
    induction s using Finset.induction_on with
    | empty => simp [avgDraw,R,rs]
    | @insert r s hr ih =>
      rw [sum_insert hr, ← R_atom P a x r]
      have e : (fun i => if i ∈ insert r s then a i else 0) =
          fun i => (if i = r then a i else 0) + (if i ∈ s then a i else 0) := by
        ext i
        by_cases h : i = r <;> simp [h,hr]
      rw [e]
      exact (avg_add _ _ _ _).trans (add_le_add le_rfl ih)
  simpa using he univ

theorem avg_perturb (P : Law α) (a b : α → ℂ) (x : ι → X) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i, b i ≠ 0 → ‖a i - b i‖ ≤ d * ‖b i‖) :
    |avgDraw P a x - avgDraw P b x| ≤
      2 * d * avgDraw P b x + ∑ i, (if b i = 0 then ‖a i‖ else 0) * F x (P.w i) := by
  let e (i : α) := if b i = 0 then a i else 0
  let v (i : α) := a i - b i - e i
  have he : (fun i => a i - b i) = fun i => v i + e i := by ext; simp [v]
  apply (avg_sub _ _ _ _).trans
  rw [he]
  apply (avg_add _ _ _ _).trans
  apply add_le_add
  · apply avg_dom P v b x hd
    intro i
    by_cases hb : b i = 0
    · simp [v,e,hb]
    · simpa [v,e,hb] using h i hb
  · apply (atom_upper _ _ _).trans
    apply sum_le_sum
    intro i _
    by_cases hb : b i = 0 <;> simp [e,hb]

end AtomsPart

section LatticePart

/- Finite logarithmic grids. The cyclic shift is used only as a bijection.
A wraparound lands outside the interior. -/
namespace Grid
open Real

abbrev Box (D : Type) (N : ℕ) := D → Fin (2*N+1)

variable {D : Type} [Fintype D] [DecidableEq D] {N : ℕ}

def center (D : Type) (N : ℕ) : Box D N := fun _ => ⟨N,by omega⟩

def inside (k : Box D N) := ∀ d, k d ≠ 0

instance (k : Box D N) : Decidable (inside k) := by unfold inside; infer_instance

def step (N : ℕ) (d : D) : Equiv.Perm (Box D N) :=
  Equiv.addRight (fun i => if i = d then 1 else 0)

def depth (k : Box D N) := ∑ i, |((k i).val : ℝ) - N|

def mon (g : D → ℂ) (k : Box D N) := ∏ i, g i ^ (k i).val

omit [Fintype D] [DecidableEq D] in
theorem center_in (hN : 0 < N) : inside (center D N) := by
  intro d he
  have h := congrArg Fin.val he
  exact hN.ne' h

omit [DecidableEq D] in
theorem center_depth : depth (center D N) = 0 := by
  simp [depth,center]

omit [DecidableEq D] in
theorem depth_nn (k : Box D N) : 0 ≤ depth k := sum_nonneg fun _ _ => abs_nonneg _

omit [Fintype D] in
theorem step_self (k : Box D N) (d : D) : step N d k d = k d + 1 := by
  change k d + (if d = d then 1 else 0) = _
  rw [if_pos rfl]

omit [Fintype D] in
theorem step_other (k : Box D N) (d i : D) (hi : i ≠ d) : step N d k i = k i := by
  change k i + (if i = d then 1 else 0) = _
  rw [if_neg hi, add_zero]

omit [Fintype D] in
theorem step_val (k : Box D N) (d : D) (h : inside (step N d k)) :
    (step N d k d).val = (k d).val + 1 := by
  have hh := h d
  rw [step_self] at hh ⊢
  rw [Fin.val_add_one]
  split
  · rename_i he
    exact (hh (by rw [he]; apply Fin.ext; simp)).elim
  rfl

theorem outside (k : Box D N) (d : D) (h : ¬inside (step N d k)) :
    N ≤ depth k := by
  unfold inside at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have he : (k i).val = 0 ∨ (k i).val = 2*N := by
    by_cases h' : i = d
    · subst i
      rw [step_self] at hi
      have ht := congrArg Fin.val hi
      rw [Fin.val_add_one, Fin.val_zero] at ht
      split at ht
      · rename_i hk
        right; rw [hk]; rfl
      omega
    · left; rw [step_other _ _ _ h'] at hi; rw [hi]; rfl
  have h1 : (N:ℝ) = |((k i).val:ℝ) - N| := by
    rcases he with h0|h0
    · simp [h0]
    · rw [h0]
      push_cast
      rw [show (2:ℝ)*N-N=N by ring,abs_of_nonneg (by positivity)]
  exact h1.trans_le (single_le_sum (f := fun j => |((k j).val:ℝ) - N|)
    (fun _ _ => abs_nonneg _) (mem_univ i))

theorem depth_step (k : Box D N) (d : D) (h : inside (step N d k)) :
    |depth (step N d k) - depth k| ≤ 1 := by
  unfold depth
  rw [← sum_sub_distrib, sum_eq_single d]
  · rw [step_val k d h, Nat.cast_add, Nat.cast_one]
    apply abs_sub_le_iff.mpr
    constructor <;> apply (abs_sub_abs_le_abs_sub _ _).trans
    · rw [show ((k d).val:ℝ)+1-N-((k d).val-N) = 1 by ring,abs_one]
    · rw [show ((k d).val:ℝ)-N-((k d).val+1-N) = -1 by ring,abs_neg,abs_one]
  · intro i _ hi
    rw [step_other k d i hi,sub_self]
  · simp

theorem mon_step (g : D → ℂ) (k : Box D N) (d : D) (h : inside (step N d k)) :
    mon g (step N d k) = g d * mon g k := by
  unfold mon
  rw [← mul_prod_erase _ _ (mem_univ d), ← mul_prod_erase univ (fun i => g i^(k i).val)
    (mem_univ d), step_val k d h, pow_succ', mul_assoc]
  congr 1
  congr 1
  exact prod_congr rfl fun i hi => by rw [step_other k d i (mem_erase.mp hi).1]

end Grid

end LatticePart

section WeightsPart

namespace Grid
open Real
variable {D : Type} [Fintype D] [DecidableEq D] {N : ℕ}

def B (g : D → ℂ) := 1 + ∑ i, 2 * |log ‖g i‖|

def scale (g : D → ℂ) (N : ℕ) := exp (-B g * N)

def wt (g : D → ℂ) (p : ℝ) (k : Box D N) := (scale g N / ‖mon g k‖)^p

def amp (g : D → ℂ) (r : ℝ) (k : Box D N) : ℂ :=
  (exp (-4 * r * depth k) : ℂ) * mon g k

def tiny (r : ℝ) (N : ℕ) := exp (-r * N)

variable {g : D → ℂ} {p r : ℝ}

omit [DecidableEq D] in
theorem B_one (g : D → ℂ) : 1 ≤ B g :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

omit [DecidableEq D] in
theorem B_pos (g : D → ℂ) : 0 < B g := zero_lt_one.trans_le (B_one g)

omit [DecidableEq D] in
theorem scale_pos (g : D → ℂ) (N : ℕ) : 0 < scale g N := exp_pos _

theorem tiny_pos (r : ℝ) (N : ℕ) : 0 < tiny r N := exp_pos _

theorem tiny_one (hr : 0 ≤ r) (N : ℕ) : tiny r N ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (by positivity))

omit [DecidableEq D] in
theorem mon_lo (hg : ∀ i, g i ≠ 0) (k : Box D N) :
    scale g N ≤ exp (-(N:ℝ)) * ‖mon g k‖ := by
  suffices h : exp ((-B g * N) + N) ≤ ‖mon g k‖ by
    rw [scale, ← div_le_iff₀' (exp_pos _), ← exp_sub,sub_neg_eq_add]
    exact h
  have e : -B g * N + N = ∑ i, (-(2 * |log ‖g i‖|) * N) := by
    rw [← sum_mul, sum_neg_distrib]
    unfold B
    ring
  rw [e, exp_sum,mon,norm_prod]
  apply Finset.prod_le_prod (fun i _ => (exp_pos _).le)
  intro i _
  rw [norm_pow]
  have hi : 0 < ‖g i‖ := norm_pos_iff.mpr (hg _)
  have hk : ((k i).val : ℝ) ≤ 2*N := by exact_mod_cast Nat.le_of_lt_succ (k i).isLt
  have h : -(2 * |log ‖g i‖|) * N ≤ ((k i).val:ℝ) * log ‖g i‖ := by
    have h1 := mul_le_mul_of_nonneg_left (neg_abs_le (log ‖g i‖))
      (Nat.cast_nonneg (α := ℝ) (k i).val)
    have h2 := mul_le_mul_of_nonneg_right hk (abs_nonneg (log ‖g i‖))
    linarith only [h1,h2]
  simpa only [exp_nat_mul, exp_log hi] using exp_le_exp.mpr h

omit [DecidableEq D] in
theorem mon_pos (hg : ∀ i, g i ≠ 0) (k : Box D N) : 0 < ‖mon g k‖ :=
  norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hg i))

omit [DecidableEq D] in
theorem mon_one (hg : ∀ i, ‖g i‖ ≤ 1) (k : Box D N) : ‖mon g k‖ ≤ 1 := by
  rw [mon,norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hg _)

omit [DecidableEq D] in
theorem wt_pos (hg : ∀ i, g i ≠ 0) (p : ℝ) (k : Box D N) : 0 < wt g p k :=
  Real.rpow_pos_of_pos (div_pos (scale_pos _ _) (mon_pos hg _)) _

omit [DecidableEq D] in
theorem wt_lo (hg : ∀ i, g i ≠ 0) (hg' : ∀ i, ‖g i‖ ≤ 1) (hp : 0 < p) (k : Box D N) :
    scale g N ^ p ≤ wt g p k := by
  have h := scale_pos g N
  exact Real.rpow_le_rpow h.le ((le_div_iff₀ (mon_pos hg k)).mpr
    (mul_le_of_le_one_right h.le (mon_one hg' k))) hp.le

omit [DecidableEq D] in
theorem wt_hi (hg : ∀ i, g i ≠ 0) (hp : 0 < p) (k : Box D N) :
    wt g p k ≤ exp (-p*N) := by
  have h := (div_le_iff₀ (mon_pos hg k)).mpr (mon_lo hg k)
  have he := Real.rpow_le_rpow (div_pos (scale_pos g N) (mon_pos hg k)).le h hp.le
  rwa [← exp_mul,show -(N:ℝ)*p = -p*N by ring] at he

omit [DecidableEq D] in
theorem wt_cancel (hg : ∀ i, g i ≠ 0) (hp : 0 < p) (k : Box D N) :
    ‖mon g k‖ * wt g p k ^ p⁻¹ = scale g N := by
  rw [wt,Real.rpow_rpow_inv (div_pos (scale_pos _ _) (mon_pos hg k)).le hp.ne',
    mul_div_cancel₀ _ (mon_pos hg k).ne']

theorem wt_step (hg : ∀ i, g i ≠ 0) (p : ℝ) (k : Box D N) (d : D)
    (h : inside (step N d k)) :
    wt g p k = ‖g d‖^p * wt g p (step N d k) := by
  rw [wt,wt,mon_step g k d h, norm_mul, ← Real.mul_rpow (norm_nonneg _)
    (div_pos (scale_pos _ _) (mul_pos (norm_pos_iff.mpr (hg d)) (mon_pos hg k))).le]
  rw [mul_div_assoc',mul_div_mul_left _ _ (norm_pos_iff.mpr (hg d)).ne']

end Grid

end WeightsPart

section AmpPart

namespace Grid
open Real
variable {D : Type} [Fintype D] [DecidableEq D] {N : ℕ}

variable {g : D → ℂ} {p r : ℝ}

omit [DecidableEq D] in
theorem amp_center (g : D → ℂ) (r : ℝ) : amp g r (center D N) = mon g (center D N) := by
  simp [amp,center_depth]

omit [DecidableEq D] in
theorem amp_norm (g : D → ℂ) (r : ℝ) (k : Box D N) :
    ‖amp g r k‖ = exp (-4*r*depth k) * ‖mon g k‖ := by
  rw [amp,norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]

omit [DecidableEq D] in
theorem amp_pos (hg : ∀ i, g i ≠ 0) (r : ℝ) (k : Box D N) :
    0 < ‖amp g r k‖ := by
  rw [amp_norm]
  exact mul_pos (exp_pos _) (mon_pos hg k)

omit [DecidableEq D] in
theorem amp_le (g : D → ℂ) (hr : 0 ≤ r) (k : Box D N) : ‖amp g r k‖ ≤ ‖mon g k‖ := by
  rw [amp_norm]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (depth_nn k)))

theorem amp_edge (g : D → ℂ) (hr : 0 ≤ r) (k : Box D N) (d : D)
    (h : ¬inside (step N d k)) :
    ‖amp g r k‖ ≤ tiny r N ^ 4 * ‖mon g k‖ := by
  have he : tiny r N ^ 4 = exp (-4*r*N) := by
    rw [tiny,← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [amp_norm,he]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (outside k d h) (by linarith))) (norm_nonneg _)

theorem amp_step (g : D → ℂ) (hr : 0 ≤ r) (hr' : 4*r ≤ 1) (k : Box D N) (d : D)
    (h : inside (step N d k)) :
    ‖g d * amp g r k - amp g r (step N d k)‖ ≤ 8*r * ‖amp g r (step N d k)‖ := by
  let e := 4*r * (depth (step N d k) - depth k)
  have he : |e| ≤ 4*r := by
    unfold e
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4*r)]
    exact mul_le_of_le_one_right (by positivity) (depth_step k d h)
  have eq : g d * amp g r k = (exp e : ℂ) * amp g r (step N d k) := by
    rw [amp,amp,mon_step g k d h,← mul_assoc (exp e : ℂ),← Complex.ofReal_mul,← exp_add,
      show e + -4*r*depth (step N d k) = -4*r*depth k by unfold e; ring]
    ring
  rw [eq,← sub_one_mul, norm_mul, ← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((abs_exp_sub_one_le (he.trans hr')).trans
    (by linarith)) (norm_nonneg _)

omit [DecidableEq D] in
theorem wt_floor (hg : ∀ i, g i ≠ 0) (hg' : ∀ i, ‖g i‖ ≤ 1) (hp : 0 < p)
    (hr : 0 < r) (k : Box D N) :
    tiny r N ≤ wt g p k ^ (r/(B g * p)) := by
  have hB := B_pos g
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (scale_pos _ _).le _)
    (wt_lo hg hg' hp k) (by positivity : 0 ≤ r/(B g*p))
  rw [scale,← exp_mul,← exp_mul, show -B g * N * p * (r / (B g * p)) = -r*N by
    field_simp] at h
  exact h

omit [DecidableEq D] in
theorem wt_second (hg : ∀ i, g i ≠ 0) (hp : 2 < p)
    (hr : 4*r ≤ p-2) (k : Box D N) :
    ‖mon g k‖ ^ 2 * wt g p k ≤ scale g N ^ 2 * tiny r N ^ 4 := by
  have hp0 : 0 < p := by linarith
  have he : 0 ≤ 1 - p⁻¹ * 2 := by
    field_simp; linarith
  have h := Real.rpow_le_rpow (wt_pos hg _ k).le (wt_hi hg hp0 k) he
  have hh : wt g p k ^ (1 - p⁻¹ * 2) ≤ tiny r N ^ 4 := by
    apply h.trans
    rw [← exp_mul,tiny,← exp_nat_mul,exp_le_exp]
    push_cast
    rw [show -p*N*(1-p⁻¹*2) = -(p-2)*N by field_simp]
    linarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) N)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (sq_nonneg (scale g N)))
  rw [← wt_cancel hg hp0 k, mul_pow, ← Real.rpow_mul_natCast (wt_pos hg p k).le,
    Nat.cast_ofNat,mul_assoc, ← Real.rpow_add (wt_pos hg p k), add_sub_cancel,Real.rpow_one]

end Grid

end AmpPart

section SamplesPart

namespace Grid
open Real
variable {J κ : Type} [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ]
variable {N : ℕ} {p r : ℝ}

abbrev Node (J κ : Type) (N : ℕ) := Box (J × κ) N
abbrev Tag (J κ : Type) (N : ℕ) := κ × Node J κ N

def gen (v : J → κ → ℂ) (d : J × κ) := if v d.1 d.2 = 0 then 1 else v d.1 d.2

omit [Fintype J] [Fintype κ] [DecidableEq J] [DecidableEq κ] in
theorem gen_ne (v : J → κ → ℂ) (d : J × κ) : gen v d ≠ 0 := by
  unfold gen
  split
  · exact one_ne_zero
  assumption

variable {v : J → κ → ℂ}

omit [Fintype J] [DecidableEq J] [DecidableEq κ] in
theorem gen_one (hp : 0 < p) (hv : ∀ j, mass p (v j) = 1) (d : J × κ) :
    ‖gen v d‖ ≤ 1 := by
  unfold gen
  split
  · simp
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) zero_le_one hp).mp
  rw [Real.one_rpow]
  exact (part_le_mass p (v d.1) d.2).trans_eq (hv d.1)

omit [Fintype J] [DecidableEq J] [DecidableEq κ] in
theorem test_one (hp : 0 < p) (hv : ∀ j, mass p (v j) = 1) (j : J) (i : κ) :
    ‖v j i‖ ≤ 1 := by
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) zero_le_one hp).mp
  rw [Real.one_rpow]
  exact (part_le_mass p (v j) i).trans_eq (hv j)

structure Fits (v : J → κ → ℂ) (p : ℝ) (N : ℕ) : Prop where
  alone : ∑ k : Node J κ N, wt (gen v) p k ≤ 1
  full : ∑ z : Tag J κ N, wt (gen v) p z.2 ≤ 1

def target (h : Fits v p N) := Law.sparse (wt (gen v) p)
  (fun k => (wt_pos (gen_ne v) _ k).le) h.alone

def source (h : Fits v p N) := Law.sparse (fun z : Tag J κ N => wt (gen v) p z.2)
  (fun z => (wt_pos (gen_ne v) _ z.2).le) h.full

def model (v : J → κ → ℂ) (r : ℝ) (z : Option (Node J κ N)) : ℂ :=
  match z with
  | none => 0
  | some k => if inside k then amp (gen v) r k else 0

def shifted (v : J → κ → ℂ) (r : ℝ) (j : J) (z : Option (Tag J κ N)) : ℂ :=
  match z with
  | none => 0
  | some (i,k) =>
    if v j i = 0 then 0 else model v r (some (step N (j,i) k))

def coef (v : J → κ → ℂ) (r : ℝ) (y : κ → ℂ) (z : Option (Tag J κ N)) : ℂ :=
  match z with
  | none => 0
  | some (i,k) => y i * amp (gen v) r k

theorem shift_atom (hp : 0 < p) (v : J → κ → ℂ) (r : ℝ) (j : J) (i : κ)
    (f : ℂ → ℝ) (k : Node J κ N) :
    wt (gen v) p k * (f (shifted v r j (some (i,k))) - f 0) =
    ‖v j i‖^p * (wt (gen v) p (step N (j,i) k) *
      (f (model v r (some (step N (j,i) k))) - f 0)) := by
  by_cases h : v j i = 0
  · simp [shifted,h,Real.zero_rpow hp.ne']
  by_cases hh : inside (step N (j,i) k)
  · have h' : gen v (j,i) = v j i := by simp [gen,h]
    rw [wt_step (gen_ne v) p k (j,i) hh, h',mul_assoc]
    simp [shifted,h]
  simp [shifted,h,model,hh]

theorem shift_law (hp : 0 < p) (hv : ∀ j, mass p (v j) = 1)
    (h : Fits v p N) (r : ℝ) (j : J) (f : ℂ → ℝ) :
    (source h).E (fun z => f (shifted v r j z)) = (target h).E (fun z => f (model v r z)) := by
  rw [source,target,Law.sparse_E,Law.sparse_E,Fintype.sum_prod_type]
  change f 0 + (∑ i, ∑ k : Node J κ N, wt (gen v) p k *
    (f (shifted v r j (some (i,k))) - f 0)) = f 0 + _
  congr 1
  let u := fun k : Node J κ N => wt (gen v) p k * (f (model v r (some k)) - f 0)
  have he (i : κ) : (∑ k : Node J κ N, wt (gen v) p k *
      (f (shifted v r j (some (i,k))) - f 0)) = ‖v j i‖^p * ∑ k, u k := by
    simp only [shift_atom hp, ← mul_sum]
    exact congrArg (fun a => ‖v j i‖^p * a) (Equiv.sum_comp (step N (j,i)) u)
  simp only [he,← sum_mul]
  change mass p (v j) * (∑ k, u k) = _
  rw [hv j,one_mul]
  rfl

end Grid

end SamplesPart

section ControlPart

namespace Grid
open Real
variable {J κ : Type} [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ]
variable {N : ℕ} {p r : ℝ}

variable {v : J → κ → ℂ}

omit [DecidableEq J] [DecidableEq κ] in
theorem coef_le (hp : 0 < p) (hv : ∀ j, mass p (v j) = 1) (hr : 0 < r)
    (j : J) (i : κ) (k : Node J κ N) :
    ‖coef v r (v j) (some (i,k))‖ ≤ ‖mon (gen v) k‖ := by
  rw [coef, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (test_one hp hv j i)).trans
    (amp_le _ hr.le k)

omit [DecidableEq J] [DecidableEq κ] in
theorem coef_bound (hp : 0 < p) (hv : ∀ j, mass p (v j) = 1) (hr : 0 < r)
    (j : J) (z : Option (Tag J κ N)) :
    ‖coef v r (v j) z‖^2 ≤ 1 := by
  rcases z with _ | ⟨i,k⟩
  · simp [coef]
  exact pow_le_one₀ (norm_nonneg _)
    ((coef_le hp hv hr j i k).trans (mon_one (gen_one hp hv) k))

theorem local_error (v : J → κ → ℂ) (hr : 0 < r) (hr' : 4 * r ≤ 1)
    (j : J) (z : Option (Tag J κ N)) (hz : shifted v r j z ≠ 0) :
    ‖coef v r (v j) z - shifted v r j z‖ ≤ 8*r * ‖shifted v r j z‖ := by
  rcases z with _ | ⟨i,k⟩
  · exact (hz rfl).elim
  by_cases h : v j i = 0
  · simp [shifted,h] at hz
  by_cases hh : inside (step N (j,i) k)
  · have ha := amp_step (gen v) hr.le hr' k (j,i) hh
    rw [show gen v (j,i) = v j i by simp [gen,h]] at ha
    simpa only [coef,shifted,if_neg h,model,if_pos hh] using ha
  simp [shifted,h,model,hh] at hz

theorem edge_error (hp : 0 < p) (hv : ∀ j, mass p (v j) = 1)
    (hr : 0 < r) (j : J) (z : Tag J κ N) (hz : shifted v r j (some z) = 0) :
    ‖coef v r (v j) (some z)‖ ≤ tiny r N ^ 4 * ‖mon (gen v) z.2‖ := by
  obtain ⟨i,k⟩ := z
  by_cases h : v j i = 0
  · simp [coef,h]; positivity
  have hh : ¬inside (step N (j,i) k) := by
    intro he
    simp only [shifted,if_neg h,model,if_pos he] at hz
    exact (norm_pos_iff.mp (amp_pos (gen_ne v) r _)) hz
  rw [coef,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (test_one hp hv j i)).trans
    (amp_edge _ hr.le k (j,i) hh)

theorem coef_second (hp : 2 < p) (hv : ∀ j, mass p (v j) = 1)
    (hr : 0 < r) (hr' : 4*r ≤ p-2) (h : Fits v p N) (j : J) :
    (source h).E (fun z => ‖coef v r (v j) z‖^2) ≤
      Fintype.card (Tag J κ N) * (scale (gen v) N ^ 2 * tiny r N ^ 4) := by
  have hp0 : 0 < p := by linarith
  rw [source, Law.sparse_zero _ _ _ _ (by simp [coef])]
  have he (z : Tag J κ N) : wt (gen v) p z.2 * ‖coef v r (v j) (some z)‖^2 ≤
      scale (gen v) N ^ 2 * tiny r N ^ 4 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (coef_le hp0 hv hr j z.1 z.2) 2)
      (wt_pos (gen_ne v) _ _).le).trans (wt_second (gen_ne v) hp hr' _)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) fun z _ => he z

end Grid

end ControlPart

section WindowPart

namespace Grid
open Real
variable {J κ : Type} [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ]
variable {N : ℕ} {p r : ℝ}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {v : J → κ → ℂ} {x : ι → X} {c C : ℝ}

def Window (v : J → κ → ℂ) (N : ℕ) (p r c C : ℝ) (x : ι → X) :=
  ∀ k : Node J κ N, c * scale (gen v) N * tiny r N ≤
    ‖mon (gen v) k‖ * F x (wt (gen v) p k) ∧
    ‖mon (gen v) k‖ * F x (wt (gen v) p k) * tiny r N ≤ C * scale (gen v) N

omit [DecidableEq J] [DecidableEq κ] in
theorem window_of (hp : 0 < p) (hv : ∀ j, mass p (v j) = 1)
    (hr : 0 < r) (hc : 0 < c)
    (h : ∀ t : ℝ, scale (gen v) N ^ p ≤ t → t ≤ 1 →
      c * t^(p⁻¹ + r / (B (gen v)*p)) ≤ F x t ∧
      F x t ≤ C * t^(p⁻¹ - r / (B (gen v)*p))) :
    Window v N p r c C x := by
  intro k
  let u := wt (gen v) p k
  let d := r/(B (gen v)*p)
  have hu : 0 < u := wt_pos (gen_ne v) _ _
  have h1 : u ≤ 1 := (wt_hi (gen_ne v) hp k).trans
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
  have he : tiny r N ≤ u^d := wt_floor (gen_ne v) (gen_one hp hv) hp hr k
  obtain ⟨hl,hh⟩ := h u (wt_lo (gen_ne v) (gen_one hp hv) hp k) h1
  have eq : ‖mon (gen v) k‖ * u^p⁻¹ = scale (gen v) N := wt_cancel (gen_ne v) hp k
  rw [Real.rpow_add hu] at hl
  rw [Real.rpow_sub hu] at hh
  constructor
  · rw [← eq]
    calc
      _ ≤ c * (‖mon (gen v) k‖ * u^p⁻¹) * u^d := by gcongr
      _ = ‖mon (gen v) k‖ * (c * (u^p⁻¹ * u^d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (norm_nonneg _)
  · rw [← eq]
    rw [← mul_div_assoc] at hh
    have ht := (le_div_iff₀ (by positivity : 0 < u^d)).mp hh
    have hb := (mul_le_mul_of_nonneg_left he (F_nn x u)).trans ht
    linarith only [mul_le_mul_of_nonneg_left hb (norm_nonneg (mon (gen v) k))]

def base (h : Fits v p N) (r : ℝ) (x : ι → X) := avgDraw (target h) (model v r) x

theorem base_le (hN : 0 < N) (h : Fits v p N) (hw : Window v N p r c C x) :
    c * scale (gen v) N * tiny r N ≤ base h r x := by
  have hl := atom_lower (target h) (model v r) x (some (center (J × κ) N))
  rw [model,if_pos (center_in hN),amp_center] at hl
  exact (hw _).1.trans hl

theorem edge_sum (hp : 0 < p) (hv : ∀ j, mass p (v j) = 1)
    (hr : 0 < r) (hC : 0 < C) (h : Fits v p N)
    (hw : Window v N p r c C x) (j : J) :
    (∑ z, (if shifted v r j z = 0 then ‖coef v r (v j) z‖ else 0) *
      F x ((source h).w z)) ≤
    Fintype.card (Tag J κ N) * (C * scale (gen v) N * tiny r N ^ 3) := by
  rw [Fintype.sum_option]
  simp only [coef, norm_zero,ite_self,zero_mul,zero_add]
  have hs := scale_pos (gen v) N
  have ht := tiny_pos r N
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply sum_le_sum
  intro z _
  by_cases hz : shifted v r j (some z) = 0
  · rw [if_pos hz]
    have h1 := mul_le_mul_of_nonneg_right (edge_error hp hv hr j z hz)
      (F_nn x (wt (gen v) p z.2))
    apply h1.trans
    have h2 := mul_le_mul_of_nonneg_right (hw z.2).2 (pow_nonneg ht.le 3)
    linarith only [h2]
  · rw [if_neg hz,zero_mul]
    positivity

theorem avg_local (hp : 0 < p) (hv : ∀ j, mass p (v j) = 1)
    (hr : 0 < r) (hr' : 4*r ≤ 1) (hC : 0 < C) (h : Fits v p N)
    (hw : Window v N p r c C x) (j : J) :
    |avgDraw (source h) (coef v r (v j)) x - base h r x| ≤
    2 * (8*r) * base h r x +
      Fintype.card (Tag J κ N) * (C * scale (gen v) N * tiny r N ^ 3) := by
  have he : base h r x = avgDraw (source h) (shifted v r j) x :=
    (avg_same (source h) (target h) (shifted v r j) (model v r)
      (shift_law hp hv h r j) x).symm
  rw [he]
  exact (avg_perturb _ _ _ _ (by positivity) (local_error v hr hr' j)).trans
    (add_le_add le_rfl (edge_sum hp hv hr hC h hw j))

end Grid

end WindowPart

section CountPart

namespace Grid
open Real
variable {J κ : Type} [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ]
variable {N : ℕ} {p r : ℝ}

open Filter

theorem box_limit (J κ : Type) [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ]
    (hr : 0 < r) {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, 0 < N ∧ (Fintype.card (Tag J κ N) : ℝ) * tiny r N ≤ a := by
  let d := Fintype.card (J × κ)
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one d
    (exp_pos (-r)).le (exp_lt_one_iff.mpr (neg_neg_of_pos hr))).const_mul
      ((Fintype.card κ : ℝ) * 3^d)
  rw [mul_zero] at h
  obtain ⟨N,hN,h'⟩ := ((eventually_gt_atTop 0).and (h.eventually_lt_const ha)).exists
  refine ⟨N,hN,le_trans ?_ h'.le⟩
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have ht : tiny r N = exp (-r) ^ N := by rw [tiny,mul_comm,exp_nat_mul]
  unfold Tag Node Box
  rw [ht,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  push_cast
  change (Fintype.card κ : ℝ) * (2*N+1)^d * exp (-r)^N ≤ _
  calc
    _ ≤ (Fintype.card κ : ℝ) * (3*(N:ℝ))^d * exp (-r)^N := by
      gcongr
      linarith only [h1]
    _ = _ := by rw [mul_pow]; ring

theorem fit_of [Nonempty κ] (v : J → κ → ℂ) (hp : 1 ≤ p) (hr : 4*r ≤ 1)
    (h : (Fintype.card (Tag J κ N):ℝ) * tiny r N ≤ 1) : Fits v p N := by
  have hu (k : Node J κ N) : wt (gen v) p k ≤ tiny r N := by
    apply (wt_hi (gen_ne v) (zero_lt_one.trans_le hp) k).trans
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hc : (Fintype.card (Node J κ N):ℝ) ≤ Fintype.card (Tag J κ N) := by
    unfold Tag
    rw [Fintype.card_prod,Nat.cast_mul]
    exact le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast Fintype.card_pos (α := κ))
  constructor
  · apply le_trans _ ((mul_le_mul_of_nonneg_right hc (tiny_pos r N).le).trans h)
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun z _ => hu z)
  · apply le_trans _ h
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun z : Tag J κ N => fun _ => hu z.2)

theorem choose_size (J κ : Type) [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ]
    {c C δ τ : ℝ} (hr : 0 < r) (hc : 0 < c) (hC : 0 < C) (hd : 0 < δ) (ht : 0 < τ) :
    ∃ N : ℕ, 0 < N ∧
    let m : ℝ := Fintype.card (Tag J κ N)
    m * tiny r N ≤ 1 ∧ 2*C*(m*tiny r N) ≤ δ*c ∧ 272*(m*tiny r N) ≤ τ*c^2 := by
  obtain ⟨N,hN,h⟩ := box_limit J κ hr (show
    0 < min 1 (min (δ*c/(2*C)) (τ*c^2/272)) by positivity)
  rw [le_min_iff,le_min_iff] at h
  refine ⟨N,hN,h.1,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2*C)).mp h.2.1
  · rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<272)).mp h.2.2

end Grid

end CountPart

section BalancePart

namespace Grid
open Real
variable {J κ : Type} [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ]
variable {N : ℕ} {p r : ℝ}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {v : J → κ → ℂ} {x : ι → X} {c C δ τ : ℝ}

theorem base_pos (hN : 0 < N) (hc : 0 < c) (h : Fits v p N)
    (hw : Window v N p r c C x) :
    0 < base h r x :=
  (mul_pos (mul_pos hc (scale_pos _ _)) (tiny_pos _ _)).trans_le (base_le hN h hw)

theorem mean_bound (hp : 0 < p) (hv : ∀ j, mass p (v j) = 1)
    (hr : 0 < r) (hr' : 4*r ≤ 1) (hd : 32*r ≤ δ) (hc : 0 < c) (hC : 0 < C)
    (hN : 0 < N) (h : Fits v p N) (hw : Window v N p r c C x)
    (he : 2*C*((Fintype.card (Tag J κ N):ℝ)*tiny r N) ≤ δ*c) (j : J) :
    |avgDraw (source h) (coef v r (v j)) x - base h r x| ≤ δ * base h r x := by
  have h0 := base_pos hN hc h hw
  have hs := scale_pos (gen v) N
  have hz := tiny_pos r N
  have hz' := tiny_one hr.le N
  have hd0 : 0 < δ := by linarith
  apply (avg_local hp hv hr hr' hC h hw j).trans
  have h1 := mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ scale (gen v) N * tiny r N ^ 2)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_of_le_one (tiny_pos r N).le hz'
    (by norm_num : (2:ℕ) ≠ 0)) (by positivity : 0 ≤ δ*c*scale (gen v) N)
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hd h0.le,
    mul_le_mul_of_nonneg_left (base_le hN h hw) hd0.le]

def allowance (v : J → κ → ℂ) (N : ℕ) (r τ c : ℝ) :=
  τ * (c * scale (gen v) N * tiny r N)^2 / 32

omit [DecidableEq J] [DecidableEq κ] in
theorem allow_pos (v : J → κ → ℂ) (N : ℕ) (r : ℝ) (ht : 0 < τ) (hc : 0 < c) :
    0 < allowance v N r τ c := by
  have hs := scale_pos (gen v) N
  have hz := tiny_pos r N
  unfold allowance
  positivity

theorem allow_le (ht : 0 < τ) (hc : 0 < c) (hN : 0 < N)
    (h : Fits v p N) (hw : Window v N p r c C x) :
    32 * allowance v N r τ c ≤ τ * (base h r x)^2 := by
  unfold allowance
  rw [mul_div_cancel₀ _ (by norm_num : (32:ℝ) ≠ 0)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_pos (mul_pos hc (scale_pos _ _)) (tiny_pos _ _)).le (base_le hN h hw) 2) ht.le

theorem variance_bound (hp : 1 ≤ p) (hp' : p ≠ 2) (hv : ∀ j, mass p (v j) = 1)
    (hr : 0 < r) (hr' : 2 < p → 4*r ≤ p-2) (ht : 0 < τ) (hc : 0 < c)
    (hN : 0 < N) (h : Fits v p N) (hw : Window v N p r c C x)
    (he : 272*((Fintype.card (Tag J κ N):ℝ)*tiny r N) ≤ τ*c^2)
    (hx : R x = 1) (hx' : ∀ i, ‖x i‖ ≤ allowance v N r τ c)
    (hW : p < 2 → Weak x (allowance v N r τ c)) (j : J) :
    (((source h).prod Law.bit).iid ι).E
      (fun z => (‖draw x (signed (coef v r (v j))) z‖ - avgDraw (source h) (coef v r (v j)) x)^2)
        ≤ τ * base h r x ^ 2 := by
  have hp0 := zero_lt_one.trans_le hp
  have ha := allow_pos v N r ht hc
  have h1 := allow_le ht hc hN h hw
  have hh := coef_bound hp0 hv hr (N := N) j
  rcases lt_or_gt_of_ne hp' with hlt|hgt
  · apply (avg_variance (source h) (coef v r (v j)) x zero_le_one ha.le hh hx' (hW hlt)).trans
    rw [hx]
    have hl := (source h).le hh
    linarith only [h1,ha,mul_le_mul_of_nonneg_right hl ha.le]
  · have h17 := weak_R x
    rw [hx,one_pow,mul_one] at h17
    apply (avg_variance (source h) (coef v r (v j)) x zero_le_one ha.le hh hx' h17).trans
    rw [hx]
    have hs := scale_pos (gen v) N
    have hz := tiny_pos r N
    have hz' := tiny_one hr.le N
    have hu := mul_le_mul_of_nonneg_right he
      (by positivity : 0 ≤ scale (gen v) N ^ 2 * tiny r N ^ 3)
    have hl := mul_le_mul_of_nonneg_left
      (show tiny r N ^ 3 ≤ tiny r N ^ 2 by
        rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hz')
      (by positivity : 0 ≤ τ*c^2*scale (gen v) N^2)
    unfold allowance at h1 ha ⊢
    linarith only [hu,hl,h1,ha,coef_second hgt hv hr (hr' hgt) h j]

end Grid

end BalancePart

section ChoosePart

/- Extract a single complex-linear map from the estimates. -/
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {α J : Type} [Fintype α] [Fintype J]

def tolerance (J : Type) [Fintype J] (d : ℝ) := d^2 / (Fintype.card J + 1:ℝ)

theorem tolerance_pos (J : Type) [Fintype J] {d : ℝ} (hd : 0 < d) :
    0 < tolerance J d := by unfold tolerance; positivity

theorem choose_near (P : Law α) (T : α → E →ₗ[ℂ] X) (v : J → E)
    (μ : J → ℝ) {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hμ : ∀ j, |μ j - b| ≤ d*b)
    (hv : ∀ j, P.E (fun z => (‖T z (v j)‖ - μ j)^2) ≤ tolerance J d * b ^ 2) :
    ∃ S : E →ₗ[ℂ] X, ∀ j, |‖S (v j)‖ - 1| ≤ 2*d := by
  have h : P.E (fun z => ∑ j, (‖T z (v j)‖ - μ j)^2) < (d*b)^2 := by
    rw [Law.sum]
    apply lt_of_le_of_lt (sum_le_sum (s := univ) fun j _ => hv j)
    rw [sum_const,card_univ,nsmul_eq_mul,tolerance,mul_pow]
    field_simp
    nlinarith only [sq_pos_of_pos hd]
  obtain ⟨z,hz⟩ := P.pick h
  refine ⟨(b⁻¹ : ℂ) • T z,fun j => ?_⟩
  have h1 : (‖T z (v j)‖ - μ j)^2 ≤ (d*b)^2 :=
    (single_le_sum (f := fun i => (‖T z (v i)‖ - μ i)^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans hz.le
  have h2 := sq_le_sq.mp h1
  rw [abs_of_pos (mul_pos hd hb)] at h2
  have h3 := (abs_sub_le ‖T z (v j)‖ (μ j) b).trans (add_le_add h2 (hμ j))
  rw [LinearMap.smul_apply,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,
    show b⁻¹*‖T z (v j)‖ - 1 = b⁻¹ * (‖T z (v j)‖ - b) by
      rw [mul_sub,inv_mul_cancel₀ hb.ne'],abs_mul,abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb]
  linarith only [h3]

variable {ι : Type} [Fintype ι]

def sampleMap (x : ι → X) (A : α → E →ₗ[ℂ] ℂ) (z : ι → α × Bool) :
    E →ₗ[ℂ] X :=
  ∑ i, (A (z i).1).smulRight (sg (z i).2 • x i)

omit [Fintype α] in
theorem sample_eq (x : ι → X) (A : α → E →ₗ[ℂ] ℂ) (z : ι → α × Bool) (v : E) :
    sampleMap x A z v = draw x (signed (fun a => A a v)) z := by
  simp only [sampleMap,LinearMap.sum_apply, LinearMap.smulRight_apply, signed_draw, rs]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

theorem sample_near [DecidableEq ι] (P : Law α) (v : J → E) (x : ι → X) (A : α → E →ₗ[ℂ] ℂ)
    {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hμ : ∀ j, |avgDraw P (fun a => A a (v j)) x - b| ≤ d*b)
    (hv : ∀ j, ((P.prod Law.bit).iid ι).E
      (fun z => (‖draw x (signed (fun a => A a (v j))) z‖ -
        avgDraw P (fun a => A a (v j)) x)^2) ≤ tolerance J d * b ^ 2) :
    ∃ S : E →ₗ[ℂ] X, ∀ j, |‖S (v j)‖ - 1| ≤ 2*d := by
  apply choose_near ((P.prod Law.bit).iid ι) (sampleMap x A) v
    (fun j => avgDraw P (fun a => A a (v j)) x) hb hd hμ
  simpa only [sample_eq] using hv

end ChoosePart

section FinitePart

namespace Grid
open Real
variable {J κ : Type} [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ]
variable {N : ℕ} {p r : ℝ}

def form (v : J → κ → ℂ) (N : ℕ) (r : ℝ) (z : Option (Tag J κ N)) :
    (κ → ℂ) →ₗ[ℂ] ℂ where
  toFun := fun y => coef v r y z
  map_add' := by
    intro a b
    rcases z with _|⟨i,k⟩ <;> simp [coef,add_mul]
  map_smul' := by
    intro c a
    rcases z with _|⟨i,k⟩ <;> simp [coef,mul_assoc]

theorem pick_rate (hp : p ≠ 2) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ 4*r ≤ 1 ∧ 32*r ≤ δ ∧ (2 < p → 4*r ≤ p-2) := by
  refine ⟨min (min (1/4) (δ/32)) (|p-2|/4),
    lt_min (lt_min (by norm_num) (by positivity))
      (div_pos (abs_pos.mpr (sub_ne_zero.mpr hp)) (by norm_num)), ?_⟩
  have hh := min_le_left (min ((1:ℝ)/4) (δ/32)) (|p-2|/4)
  obtain ⟨h,h'⟩ := le_min_iff.mp hh
  refine ⟨by linarith,by linarith,fun hlt => ?_⟩
  have hu := min_le_right (min ((1:ℝ)/4) (δ/32)) (|p-2|/4)
  rw [abs_of_pos (sub_pos.mpr hlt)] at hu ⊢
  linarith

theorem profile_test {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [Nonempty κ]
    (hp : 1 ≤ p) (hp' : p ≠ 2) (h : Profile X p)
    (v : J → κ → ℂ) (hv : ∀ j, mass p (v j) = 1) {ε : ℝ} (he : 0 < ε) :
    ∃ S : (κ → ℂ) →ₗ[ℂ] X, ∀ j, |‖S (v j)‖ - 1| ≤ ε := by
  let d := ε/2
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨r,hr,hr',hd',hrr⟩ := pick_rate hp' hd
  have hp0 := zero_lt_one.trans_le hp
  have hB := B_pos (gen v)
  obtain ⟨c,C,hc,hC,hprof⟩ := h (r/(B (gen v)*p)) (by positivity)
  have ht := tolerance_pos J hd
  obtain ⟨N,hN,hsize⟩ := choose_size J κ hr hc hC hd ht
  obtain ⟨hs,hh,hv'⟩ := hsize
  have fit := fit_of v hp hr' hs
  have hscale := scale_pos (gen v) N
  obtain ⟨n,x,hx,hx',hW,hwin⟩ := hprof (scale (gen v) N ^ p)
    (allowance v N r (tolerance J d) c) (by positivity) (allow_pos v N r ht hc)
  have hw := window_of hp0 hv hr hc hwin
  have hm := mean_bound hp0 hv hr hr' hd' hc hC hN fit hw hh
  have hvv := variance_bound hp hp' hv hr hrr ht hc hN fit hw hv' hx hx' hW
  rw [show ε = 2*d by unfold d;ring]
  exact sample_near (source fit) v x (form v N r) (base_pos hN hc fit hw) hd hm hvv

end Grid

end FinitePart

section NetPart

/- A finite net suffices. The estimates are made before rescaling to give
the lower inequality in the normalization used in the question. -/
def Tests (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (v : J → E), (∀ j, ‖v j‖ = 1) →
    ∀ ε : ℝ, 0 < ε → ∃ T : E →ₗ[ℂ] X, ∀ j, |‖T (v j)‖ - 1| ≤ ε

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem net_test [FiniteDimensional ℂ E] (h : Tests E X) {d : ℝ} (hd : 0 < d) (hd' : 10*d ≤ 1) :
    ∃ T : E →ₗ[ℂ] X, ∀ x, ‖x‖ = 1 → |‖T x‖ - 1| ≤ 3*d := by
  classical
  let _ := FiniteDimensional.proper ℂ E
  obtain ⟨t,ht,hft,hc⟩ := (isCompact_sphere (0 : E) 1).finite_cover_balls hd
  let _ := hft.fintype
  obtain ⟨T,hT⟩ := h t Subtype.val (fun y => mem_sphere_zero_iff_norm.mp (ht y.property)) d hd
  let S := LinearMap.toContinuousLinearMap T
  have he (x : E) (hx : ‖x‖ = 1) : |‖S x‖ - 1| ≤ ‖S‖ * d + d := by
    have hh := hc (mem_sphere_zero_iff_norm.mpr hx)
    obtain ⟨y,hy,hy'⟩ := Set.mem_iUnion₂.mp hh
    have hxy : ‖x-y‖ < d := by simpa [dist_eq_norm] using Metric.mem_ball.mp hy'
    apply (abs_sub_le ‖S x‖ ‖S y‖ 1).trans
    refine add_le_add ?_ (hT ⟨y,hy⟩)
    apply (abs_norm_sub_norm_le _ _).trans
    rw [← map_sub]
    exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxy.le (norm_nonneg _))
  have hs : ‖S‖ ≤ ‖S‖ * d + d + 1 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    linarith [(abs_le.mp (he x hx)).2]
  have hb : ‖S‖ ≤ 2 := by nlinarith [norm_nonneg S]
  refine ⟨T,fun x hx => ?_⟩
  exact (he x hx).trans (by nlinarith)

theorem tests_full [FiniteDimensional ℂ E] (h : Tests E X) {ε : ℝ} (he : 0 < ε) :
    ∃ S : E →ₗ[ℂ] X, ∀ x : E, ‖x‖ ≤ ‖S x‖ ∧ ‖S x‖ ≤ (1+ε)*‖x‖ := by
  let d := ε / (10*(1+ε))
  have hd : 0 < d := by unfold d; positivity
  have hd' : 10*d ≤ 1 := by unfold d; field_simp; linarith
  have ha : 0 < 1 - 3*d := by linarith
  have hrat : 1 + 3*d ≤ (1+ε) * (1-3*d) := by unfold d; field_simp; nlinarith
  obtain ⟨T,hT⟩ := net_test h hd hd'
  refine ⟨((1-3*d : ℝ)⁻¹ : ℂ) • T,fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hnx := norm_pos_iff.mpr hx
  have hv : ‖(‖x‖ : ℂ)⁻¹ • x‖ = 1 := norm_smul_inv_norm hx
  have hl := abs_le.mp (hT _ hv)
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hnx.le] at hl
  rw [LinearMap.smul_apply,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg ha.le,
    le_inv_mul_iff₀ ha,inv_mul_le_iff₀ ha]
  have h1 := (le_inv_mul_iff₀ hnx).mp (show 1-3*d ≤ ‖x‖⁻¹ * ‖T x‖ by linarith)
  have h2 := (inv_mul_le_iff₀ hnx).mp (show ‖x‖⁻¹ * ‖T x‖ ≤ 1+3*d by linarith)
  constructor
  · linarith only [h1]
  · linarith only [h2,mul_le_mul_of_nonneg_left hrat hnx.le]


abbrev LpC (p : ENNReal) (n : ℕ) := PiLp p (fun _ : Fin n => ℂ)

theorem lp_eq (p : ENNReal) [Fact (1 ≤ p)] {n : ℕ} (v : Fin n → ℂ) :
    lpNorm p v = ‖WithLp.toLp p v‖ := by
  by_cases hp : p = ⊤
  · subst p
    simp [lpNorm]
  rw [lpNorm,if_neg hp,PiLp.norm_eq_sum ((ENNReal.toReal_pos_iff_ne_top p).mpr hp)]

theorem rep_of_tests (p : ENNReal) [Fact (1 ≤ p)]
    (h : ∀ n : ℕ, 0 < n → Tests (LpC p n) X) : IsFinitelyRepresentableLp p X := by
  intro n ε he
  by_cases hn : n = 0
  · subst n
    refine ⟨0,fun v => ?_⟩
    rw [lp_eq]
    have hz : WithLp.toLp p v = (0 : LpC p 0) := by
      ext i
      exact Fin.elim0 i
    simp [hz]
  obtain ⟨T,hT⟩ := tests_full (h n (Nat.pos_of_ne_zero hn)) he
  refine ⟨T.comp (WithLp.linearEquiv p ℂ (Fin n → ℂ)).symm.toLinearMap,fun v => ?_⟩
  rw [lp_eq]
  exact hT _

theorem norm_one_mass {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {n : ℕ} (x : LpC p n) (hx : ‖x‖ = 1) : mass p.toReal x.ofLp = 1 := by
  have hpos := (ENNReal.toReal_pos_iff_ne_top p).mpr hp
  rw [PiLp.norm_eq_sum hpos,one_div] at hx
  change mass p.toReal x.ofLp ^ p.toReal⁻¹ = 1 at hx
  have hh := congrArg (fun a : ℝ => a^p.toReal) hx
  simpa only [Real.rpow_inv_rpow (mass_nn _ _) hpos.ne',Real.one_rpow] using hh

theorem profile_rep {p : ENNReal} (hp : 1 ≤ p) (hfin : p ≠ ⊤) (hp' : p.toReal ≠ 2)
    (h : Profile X p.toReal) : IsFinitelyRepresentableLp p X := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have h1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hfin hp
  apply rep_of_tests
  intro n hn J _ _ v hv ε he
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨T,hT⟩ := Grid.profile_test h1 hp' h (fun j => (v j).ofLp)
    (fun j => norm_one_mass hfin (v j) (hv j)) he
  exact ⟨T.comp (WithLp.linearEquiv p ℂ (Fin n → ℂ)).toLinearMap,hT⟩

end NetPart

section GaugePart

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/- Infinite cotype. Maximize the Rademacher average over the complex polydisc.
This permits separate choices of multipliers on disjoint pieces. -/
theorem best_exists (x : ι → X) : ∃ a : ι → ℂ, (∀ i, ‖a i‖ ≤ 1) ∧
    ∀ b : ι → ℂ, (∀ i, ‖b i‖ ≤ 1) →
      R (fun i => b i • x i) ≤ R (fun i => a i • x i) := by
  let f := fun a : ι → ℂ => R (fun i => a i • x i)
  have hc : Continuous f := by
    unfold f R Law.E rs
    apply continuous_finsetSum
    intro z _
    apply continuous_const.mul
    apply Continuous.norm
    apply continuous_finsetSum
    intro i _
    exact continuous_const.smul ((continuous_apply i).smul continuous_const)
  obtain ⟨a,ha,h⟩ := (isCompact_closedBall (0 : ι → ℂ) 1).exists_isMaxOn
    ⟨0,Metric.mem_closedBall_self zero_le_one⟩ hc.continuousOn
  refine ⟨a,(pi_norm_le_iff_of_nonneg zero_le_one).mp (mem_closedBall_zero_iff.mp ha),
    fun b hb => h ?_⟩
  exact mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hb)

def best (x : ι → X) := (best_exists x).choose

def gauge (x : ι → X) := R (fun i => best x i • x i)

theorem best_le (x : ι → X) (i : ι) : ‖best x i‖ ≤ 1 :=
  (best_exists x).choose_spec.1 i

theorem le_gauge (x : ι → X) (b : ι → ℂ) (hb : ∀ i, ‖b i‖ ≤ 1) :
    R (fun i => b i • x i) ≤ gauge x := (best_exists x).choose_spec.2 b hb

theorem R_gauge (x : ι → X) : R x ≤ gauge x := by
  simpa using le_gauge x (fun _ => 1) (by simp)

theorem gauge_nn (x : ι → X) : 0 ≤ gauge x := (R_nn _).trans (R_gauge _)

theorem gauge_bounds (x : ι → X) : R x ≤ 2 * gauge x ∧ gauge x ≤ 2 * R x := by
  refine ⟨by linarith [R_gauge x,gauge_nn x], ?_⟩
  simpa only [mul_one, gauge] using R_ccontract x (best x) zero_le_one (best_le x)

theorem gauge_scale (x : ι → X) (a : ℝ) : gauge (fun i => a • x i) = |a| * gauge x := by
  have he (b : ι → ℂ) :
      R (fun i => b i • a • x i) = |a| * R (fun i => b i • x i) := by
    rw [← R_smul]
    congr 1
    exact funext fun i => smul_comm _ _ _
  apply le_antisymm
  · unfold gauge
    rw [he]
    exact mul_le_mul_of_nonneg_left (le_gauge _ _ (best_le _)) (abs_nonneg _)
  · unfold gauge
    rw [← he]
    exact le_gauge _ _ (best_le _)

end GaugePart

section EqualPart

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J]

theorem bin_variance [Nonempty J] (x : ι → X) (hx : R x ≤ 1)
    {s : ℝ} (hs : 0 < s) (j : J) :
    ((Law.uni J).iid ι).E (fun z =>
      (mass s (bin x z j) - mass s x / Fintype.card J)^2) ≤ mass s x := by
  let f := fun (i : ι) (a : J) => if a = j then ‖x i‖^s else 0
  have hf (z : ι → J) : mass s (bin x z j) = ∑ i, f i (z i) := by
    apply sum_congr rfl
    intro i _
    by_cases he : z i = j <;> simp [bin_apply,f,he,Real.zero_rpow hs.ne']
  have ha : ((Law.uni J).iid ι).E (fun z => ∑ i, f i (z i)) = mass s x / Fintype.card J := by
    rw [Law.sum,mass,sum_div]
    apply sum_congr rfl
    intro i _
    rw [Law.coord _ i (f i)]
    simp [Law.E,Law.uni,f,div_eq_inv_mul]
  have hd (i : ι) (z w : J) : f i z - f i w ≤ ‖x i‖^s := by
    have h := Real.rpow_nonneg (norm_nonneg (x i)) s
    unfold f
    split_ifs <;> linarith
  simp only [hf,← ha]
  apply ((Law.uni J).var_sum f _ hd).trans
  apply sum_le_sum
  intro i _
  rw [pow_two]
  exact mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one (norm_nonneg _) ((norm_le_R x i).trans hx) hs.le)

theorem even_bins (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (x : ι → X) (hx : R x ≤ 1) {s : ℝ} (hs : 0 < s)
    (hm : 4 * (Fintype.card J : ℝ)^3 < mass s x) :
    ∃ z : ι → J, ∀ j, mass s x / (2 * Fintype.card J) ≤ mass s (bin x z j) := by
  let k : ℝ := Fintype.card J
  have hk : 0 < k := by unfold k; positivity
  have hp : 0 < mass s x := lt_trans (by positivity) hm
  let P := (Law.uni J).iid ι
  let f := fun (z : ι → J) j => (mass s (bin x z j) - mass s x / k)^2
  have hv : P.E (fun z => ∑ j, f z j) ≤ k * mass s x := by
    rw [Law.sum]
    apply le_trans (sum_le_sum (s := univ) (fun j _ => bin_variance x hx hs j))
    simp [k,nsmul_eq_mul]
  have h1 : k * mass s x < (mass s x / (2*k))^2 := by
    field_simp
    change 4 * k ^ 3 < mass s x at hm
    linarith only [hm,mul_lt_mul_of_pos_right hm hp]
  obtain ⟨z,hz⟩ := P.pick (hv.trans_lt h1)
  refine ⟨z,fun j => ?_⟩
  have hj := (single_le_sum (f := f z) (fun _ _ => sq_nonneg _) (mem_univ j)).trans hz.le
  have h2 := sq_le_sq.mp hj
  rw [abs_of_pos (div_pos hp (by positivity))] at h2
  have h3 := (abs_le.mp h2).1
  change mass s x / (2*k) ≤ _
  have he : mass s x / k = 2 * (mass s x / (2*k)) := by field_simp
  linarith only [h3,he]

open Filter in
theorem large_s {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) {k : ℝ} (hk : 0 < k) :
    ∃ s : ℝ, 2 ≤ s ∧ a^s < 1/(4*k) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one ha ha'
  obtain ⟨n,hn,h'⟩ := ((eventually_ge_atTop 2).and (h.eventually_lt_const
    (by positivity : 0 < 1/(4*k)))).exists
  exact ⟨(n:ℝ),by exact_mod_cast hn,by rwa [Real.rpow_natCast]⟩


theorem high_bins (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (ht : rademacherCotypeInf X = ⊤) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ (n : ℕ) (x : Fin n → X) (z : Fin n → J),
      gauge x = 1 ∧ ∀ j, a ≤ gauge (bin x z j) := by
  let k : ℝ := Fintype.card J
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨s,hs,h⟩ := large_s ha.le ha' hk
  have hs' : 0 < s := by linarith
  have hco := below_cot X hs (by rw [ht];exact ENNReal.ofReal_lt_top)
  obtain ⟨n,x,hx,hm,he⟩ := co_extreme_aux hs' hco (fun _ x => gauge x)
    (fun _ x => gauge_bounds x) (fun _ x a => gauge_scale x a)
    (show 0 < 4*k^3 by positivity)
  have hp : 0 < mass s x := lt_trans (by positivity) hm
  obtain ⟨z,hz⟩ := even_bins J x ((R_gauge x).trans_eq hx) hs' hm
  refine ⟨n,x,z,hx,fun j => ?_⟩
  apply (Real.rpow_le_rpow_iff ha.le (gauge_nn _) hs').mp
  apply h.le.trans
  have hh := (hz j).trans (he (bin x z j))
  change mass s x / (2*k) ≤ _ at hh
  rw [div_le_iff₀ (by positivity : 0 < 2*k)] at hh
  rw [div_le_iff₀ (by positivity : 0 < 4*k)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh]

omit [DecidableEq ι] in
theorem lin_groups (x : ι → X) (z : ι → J) (b : ι → Bool) (a : J → ℂ) :
    (∑ j, a j • groups x z b j) = rs (fun i => a (z i) • x i) b := by
  simp only [groups,rs,bin_apply,Finset.smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (z i)]
  · rw [if_pos rfl,smul_comm]
  · intro j _ hj
    rw [if_neg (Ne.symm hj),smul_zero,smul_zero]
  · simp

theorem high_average (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (ht : rademacherCotypeInf X = ⊤) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ (n : ℕ) (Y : (Fin n → Bool) → J → X),
      (∀ j, a ≤ (bits (Fin n)).E (fun b => ‖Y b j‖)) ∧
      (∀ c : J → ℂ, (∀ j, ‖c j‖ ≤ 1) →
        (bits (Fin n)).E (fun b => ‖∑ j, c j • Y b j‖) ≤ 1) := by
  obtain ⟨n,x,z,hx,hz⟩ := high_bins J ht ha ha'
  let u := fun i => best (bin x z (z i)) i
  let y := fun i => u i • x i
  refine ⟨n,groups y z,fun j => ?_,fun c hc => ?_⟩
  · have he : bin y z j = fun i => best (bin x z j) i • bin x z j i := by
      ext i
      by_cases h : z i = j <;> simp [bin_apply,y,u,h]
    change a ≤ R (bin y z j)
    rw [he]
    exact hz j
  · simp only [lin_groups, y, smul_smul]
    have he (i) : ‖c (z i) * u i‖ ≤ 1 := by
      rw [norm_mul]
      exact mul_le_one₀ (hc _) (norm_nonneg _) (best_le _ _)
    exact (le_gauge x _ he).trans_eq hx

end EqualPart

section RotatePart

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/- Two rotations control the change of norm. -/
theorem chord (t : ℝ) : ‖(1:ℂ) + (t:ℂ)*Complex.I‖ ≤ 1 + t^2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
    Complex.mul_re, Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im]
  nlinarith only [sq_nonneg t,sq_nonneg (t^2)]

theorem rotate_id (u w : X) (t : ℂ) :
    ((2:ℂ) + 2*t) • u =
      (2*t) • (u+w) + (1+t*Complex.I) • (u + Complex.I • w) +
        (1-t*Complex.I) • (u + (-Complex.I) • w) := by
  rw [smul_add, smul_add (1+t*Complex.I), smul_add (1-t*Complex.I),
    smul_smul, smul_smul]
  have he : (1+t*Complex.I)*Complex.I = Complex.I-t := by
    rw [add_mul,one_mul,mul_assoc,Complex.I_mul_I,mul_neg_one,sub_eq_add_neg]
  have he' : (1-t*Complex.I)*(-Complex.I) = -Complex.I-t := by
    rw [mul_neg,sub_mul,one_mul,mul_assoc,Complex.I_mul_I,mul_neg_one];ring
  rw [he,he']
  module

theorem rotate_le (u w : X) {t : ℝ} (ht : 0 ≤ t) :
    (2 + 2*t) * ‖u‖ ≤ 2*t * ‖u+w‖ +
      (1+t^2) * (‖u + Complex.I • w‖ + ‖u + (-Complex.I) • w‖) := by
  have h := congrArg norm (rotate_id u w (t:ℂ))
  rw [norm_smul,show (2:ℂ)+2*(t:ℂ) = ((2+2*t:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  rw [h]
  apply (norm_add_le _ _).trans
  rw [mul_add (1+t^2),← add_assoc]
  apply add_le_add
  · apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, norm_mul (2:ℂ), Complex.norm_real,Real.norm_of_nonneg ht,
      Complex.norm_ofNat]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (chord t) (norm_nonneg _))
  · have hc := chord (-t)
    rw [Complex.ofReal_neg,neg_mul,← sub_eq_add_neg,neg_sq] at hc
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

theorem rotate_error (u v : X) {t A : ℝ} (ht : 0 < t) (ha : ‖u‖ ≤ A) :
    t * |‖v‖ - A| ≤ t * ‖v‖ + t * A -
      (2 + 2*t) * ‖u‖ + (1 + t^2) *
        (‖u + Complex.I • (v-u)‖ + ‖u + (-Complex.I) • (v-u)‖) := by
  have h := rotate_le u (v-u) ht.le
  rw [add_sub_cancel] at h
  have h2 := norm_add_le (u + Complex.I • (v-u)) (u + (-Complex.I) • (v-u))
  rw [neg_smul,add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℝ u,
    norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)] at h2
  rcases le_total A ‖v‖ with hl|hl
  · rw [abs_of_nonneg (sub_nonneg.mpr hl),neg_smul]
    linarith only [mul_le_mul_of_nonneg_left ha ht.le,
      mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1+t^2),
      mul_nonneg (sq_nonneg t) (norm_nonneg u)]
  · rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith only [h]

variable {J : Type} [Fintype J] [DecidableEq J]

variable {α : Type} [Fintype α]

def extensionMap (Y : J → X) (f : J → E →L[ℂ] ℂ) : E →ₗ[ℂ] X :=
  ∑ j, (f j).toLinearMap.smulRight (Y j)

omit [DecidableEq J] in
theorem extension_apply (Y : J → X) (f : J → E →L[ℂ] ℂ) (v : E) :
    extensionMap Y f v = ∑ j, f j v • Y j := by
  simp [extensionMap, LinearMap.sum_apply]

theorem ext_rot (Y : J → X) (f : J → E →L[ℂ] ℂ) (v : E) (j : J)
    (hf : f j v = 1) (c : ℂ) :
    Y j + c • (extensionMap Y f v - Y j) =
      ∑ i, (if i = j then 1 else c * f i v) • Y i := by
  rw [extension_apply, ← add_sum_erase _ _ (mem_univ j), hf, one_smul, add_sub_cancel_left,
    ← add_sum_erase univ (fun i => (if i = j then 1 else c * f i v) • Y i) (mem_univ j),
    if_pos rfl, one_smul, Finset.smul_sum]
  congr 1
  exact sum_congr rfl fun i hi => by rw [if_neg (mem_erase.mp hi).1,smul_smul]

theorem avg_error (P : Law α) (A : α → ℝ) (u v : α → X)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hA : ∀ z, ‖u z‖ ≤ A z)
    (hA' : P.E A ≤ 1) (hu : 1-t^2 ≤ P.E (fun z => ‖u z‖))
    (hv : P.E (fun z => ‖v z‖) ≤ 1)
    (hw : ∀ c : ℂ, ‖c‖ = 1 → P.E (fun z => ‖u z + c • (v z - u z)‖) ≤ 1) :
    P.E (fun z => |‖v z‖ - A z|) ≤ 6*t := by
  have h := P.mono fun z => rotate_error (u z) (v z) ht (hA z)
  simp only [Law.add, Law.sub, Law.mul] at h
  have h1 := hw Complex.I Complex.norm_I
  have h2 := hw (-Complex.I) (by simp)
  apply le_of_mul_le_mul_left _ ht
  linarith only [h,mul_le_mul_of_nonneg_left hA' ht.le,mul_le_mul_of_nonneg_left hv ht.le,
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2+2*t),
    mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 1 + t^2),
    mul_le_mul_of_nonneg_left ht' (sq_nonneg t)]

omit [DecidableEq J] in
theorem relative_pick (P : Law α) (T : α → E →ₗ[ℂ] X) (v : J → E) (A : α → ℝ)
    {t ε : ℝ} (he : 0 < ε) (hsmall : 12 * Fintype.card J * t < ε)
    (ha : 1/2 ≤ P.E A) (h : ∀ j, P.E (fun z => |‖T z (v j)‖ - A z|) ≤ 6*t) :
    ∃ S : E →ₗ[ℂ] X, ∀ j, |‖S (v j)‖ - 1| ≤ ε := by
  have hh : P.E (fun z => ∑ j, |‖T z (v j)‖ - A z|) < P.E (fun z => ε * A z) := by
    rw [Law.sum,Law.mul]
    apply lt_of_le_of_lt (sum_le_sum (s := univ) fun j _ => h j)
    rw [sum_const,card_univ,nsmul_eq_mul]
    linarith only [hsmall, mul_le_mul_of_nonneg_left ha he.le]
  have hz : ∃ z, (∑ j, |‖T z (v j)‖ - A z|) < ε * A z := by
    by_contra! neg
    exact hh.not_ge (P.mono neg)
  obtain ⟨z,hz⟩ := hz
  have hp := pos_of_mul_pos_right
    (lt_of_le_of_lt (sum_nonneg fun _ _ => abs_nonneg _) hz) he.le
  refine ⟨(A z : ℂ)⁻¹ • T z,fun j => ?_⟩
  rw [LinearMap.smul_apply,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le,
    show (A z)⁻¹*‖T z (v j)‖ - 1 = (A z)⁻¹ * (‖T z (v j)‖ - A z) by
      rw [mul_sub,inv_mul_cancel₀ hp.ne'], abs_mul,abs_of_pos (inv_pos.mpr hp),
      inv_mul_le_iff₀ hp,mul_comm]
  exact (single_le_sum (f := fun i => |‖T z (v i)‖ - A z|) (fun _ _ => abs_nonneg _)
    (mem_univ j)).trans hz.le

end RotatePart

section InfinityPart

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem bounded_tests (ht : rademacherCotypeInf X = ⊤) : Tests E X := by
  intro J _ _ v hv ε he
  cases isEmpty_or_nonempty J with
  | inl h => exact ⟨0,fun j => isEmptyElim j⟩
  | inr h =>
    let k := (Fintype.card J : ℝ)
    have hk : 0 < k := by unfold k; positivity
    let t := min (1/2) (ε/(24*k))
    have hp : 0 < t := by unfold t; positivity
    have ht1 : t ≤ 1/2 := min_le_left _ _
    have ha : 1/2 ≤ 1 - t^2 := by nlinarith
    have hsmall : 12*k*t < ε := by
      have hh : t ≤ ε/(24*k) := min_le_right _ _
      rw [le_div_iff₀ (by positivity : 0 < 24*k)] at hh
      linarith
    obtain ⟨n,Y,hY,hY'⟩ := high_average J ht (by linarith : 0 < 1-t^2)
      (sub_lt_self _ (sq_pos_of_pos hp))
    let P := bits (Fin n)
    choose f hf hf' using fun j => exists_dual_vector'' ℂ (v j)
    have hfe (j : J) : f j (v j) = 1 := by
      rw [hf',hv]
      simp
    have hfb (i j : J) : ‖f i (v j)‖ ≤ 1 :=
      ((f i).le_opNorm (v j)).trans (by rw [hv,mul_one]; exact hf _)
    let A (z : Fin n → Bool) := R (Y z)
    let T := fun z => extensionMap (Y z) f
    have hau : P.E A ≤ 1 := by
      unfold A R
      rw [Law.swap]
      apply Law.le
      intro e
      have hh := hY' (fun i => (sg (e i) : ℂ)) (fun i => by simp [Complex.norm_real])
      simpa only [rs,Complex.coe_smul,P] using hh
    have hal : 1/2 ≤ P.E A := by
      obtain ⟨j⟩ := h
      exact (ha.trans (hY j)).trans (P.mono fun z => norm_le_R (Y z) j)
    refine relative_pick P T v A he hsmall hal (fun j => ?_)
    refine avg_error P A (fun z => Y z j) (fun z => T z (v j)) hp (by linarith)
      (fun z => norm_le_R _ _) hau (hY j) ?_ ?_
    · simp only [T,extension_apply]
      exact hY' (fun i => f i (v j)) (fun i => hfb i j)
    · intro c hc
      simp only [T,ext_rot _ _ _ j (hfe j)]
      apply hY'
      intro i
      split
      · simp
      rw [norm_mul,hc,one_mul]
      exact hfb i j

theorem unbounded_rep (ht : rademacherCotypeInf X = ⊤)
    {p : ENNReal} (hp : 1 ≤ p) : IsFinitelyRepresentableLp p X := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  exact rep_of_tests p (fun _ _ => bounded_tests ht)

end InfinityPart

section MaxPart

/- The Hilbertian endpoint. First we prove the needed elementary form of
the Dvoretzky–Rogers lemma by maximizing volume in finite dimensions. -/

namespace Euclid
variable {H E : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def vol (e : E ≃L[ℝ] H) (T : H →L[ℝ] E) : ℝ :=
  |(e.toContinuousLinearMap.comp T).det|

theorem vol_cont (e : E ≃L[ℝ] H) : Continuous (vol e) := by
  exact (ContinuousLinearMap.continuous_det.comp
    ((ContinuousLinearMap.compL ℝ H E H) e.toContinuousLinearMap).continuous).abs

theorem vol_comp (e : E ≃L[ℝ] H) (T : H →L[ℝ] E) (U : H →L[ℝ] H) :
    vol e (T.comp U) = vol e T * |U.det| := by
  have he : (e.toContinuousLinearMap.comp (T.comp U)).toLinearMap =
      ((e.toContinuousLinearMap.comp T).toLinearMap).comp U.toLinearMap := rfl
  unfold vol ContinuousLinearMap.det
  rw [he,LinearMap.det_comp,abs_mul]

theorem pos_vol (e : E ≃L[ℝ] H) : ∃ T : H →L[ℝ] E, ‖T‖ ≤ 1 ∧ 0 < vol e T := by
  let a := (1 + ‖e.symm.toContinuousLinearMap‖)⁻¹
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a • e.symm.toContinuousLinearMap,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg ha.le]
    exact (inv_mul_le_iff₀ (by positivity : 0 < 1+‖e.symm.toContinuousLinearMap‖)).mpr
      (by linarith)
  · have he : (e.toContinuousLinearMap.comp
        (a • e.symm.toContinuousLinearMap)).toLinearMap = a • LinearMap.id := by
      ext x
      simp
    unfold vol ContinuousLinearMap.det
    rw [he,LinearMap.det_smul,LinearMap.det_id]
    positivity

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ E]

theorem max_vol (e : E ≃L[ℝ] H) (k : (H →L[ℝ] E) → ℕ) (m : ℕ) (hk : ∀ T, k T ≤ m) :
    ∃ T : H →L[ℝ] E, ‖T‖ ≤ 1 ∧ ∀ U : H →L[ℝ] H, ‖T.comp U‖ ≤ 1 →
      |U.det| ≤ 1 ∧ (|U.det| = 1 → k (T.comp U) ≤ k T) := by
  classical
  obtain ⟨S,hS,hS'⟩ :=
    (isCompact_closedBall (0 : H →L[ℝ] E) 1).exists_isMaxOn
      ⟨0,Metric.mem_closedBall_self zero_le_one⟩ (vol_cont e).continuousOn
  have he (T : H →L[ℝ] E) (hT : ‖T‖ ≤ 1) : vol e T ≤ vol e S :=
    hS' (mem_closedBall_zero_iff.mpr hT)
  obtain ⟨A,hA,hA'⟩ := pos_vol e
  have hs := hA'.trans_le (he A hA)
  let P := fun n => ∃ T : H →L[ℝ] E, ‖T‖ ≤ 1 ∧ vol e T = vol e S ∧ k T = n
  have hp : P (k S) := ⟨S,mem_closedBall_zero_iff.mp hS,rfl,rfl⟩
  obtain ⟨T,hT,ht,ht'⟩ := Nat.findGreatest_spec (hk S) hp
  refine ⟨T,hT,fun U hu => ?_⟩
  have h := he _ hu
  rw [vol_comp,ht] at h
  refine ⟨(mul_le_iff_le_one_right hs).mp h,fun h1 => ?_⟩
  rw [ht']
  exact Nat.le_findGreatest (hk _) (show P (k (T.comp U)) from
    ⟨_,hu,by rw [vol_comp,ht,h1,mul_one],rfl⟩)

end Euclid

end MaxPart

section TurnPart

namespace Euclid
open scoped InnerProductSpace RealInnerProductSpace
open Submodule
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Rn (ι : Type) := EuclideanSpace ℝ ι

def axis (i : ι) : Rn ι := PiLp.single 2 i 1

def big (T : Rn ι →L[ℝ] E) := univ.filter fun i => 1/4 ≤ ‖T (axis i)‖

theorem big_mem (T : Rn ι →L[ℝ] E) (i : ι) :
    i ∈ big T ↔ 1/4 ≤ ‖T (axis i)‖ := by simp [big]

theorem reflect_into (u : Rn ι) (hu : ‖u‖ = 1) (i : ι) :
    ∃ U : Rn ι →L[ℝ] Rn ι, |U.det| = 1 ∧ (∀ z, ‖U z‖ = ‖z‖) ∧
      U (axis i) = u ∧ ∀ j, j ≠ i → u j = 0 → U (axis j) = axis j := by
  let K := (ℝ ∙ (axis i - u))ᗮ
  let U := K.reflection.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨U,?_,fun z => K.reflection.norm_map z,?_,?_⟩
  · change |LinearMap.det K.reflection.toLinearMap| = 1
    rw [K.det_reflection, abs_pow]
    simp
  · have ha : ‖axis i‖ = ‖u‖ := by rw [hu,axis,PiLp.norm_single,norm_one]
    exact Submodule.reflection_sub ha
  intro j hj he
  apply (Submodule.reflection_eq_self_iff (K := K) _).mpr
  apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
  rw [inner_sub_right]
  change inner ℝ (EuclideanSpace.single j 1) (axis i) -
    inner ℝ (EuclideanSpace.single j 1) u = 0
  rw [EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_left,he,axis,
    PiLp.single_apply,if_neg hj]
  simp

theorem no_more (T : Rn ι →L[ℝ] E) (hT : ‖T‖ ≤ 1)
    (hmax : ∀ U : Rn ι →L[ℝ] Rn ι, ‖T.comp U‖ ≤ 1 → |U.det| = 1 →
      (big (T.comp U)).card ≤ (big T).card)
    (y : Rn ι) (hy : ∀ i ∈ big T, y i = 0) :
    ‖T y‖ ≤ ‖y‖/4 := by
  by_contra! h
  have hy' : y ≠ 0 := by intro he; simp [he] at h
  let u := ‖y‖⁻¹ • y
  have hpos := norm_pos_iff.mpr hy'
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hpos).le,
      inv_mul_cancel₀ hpos.ne']
  have ht : 1/4 ≤ ‖T u‖ := by
    unfold u
    rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hpos).le,le_inv_mul_iff₀ hpos]
    linarith
  have he : ∃ i, i ∉ big T := by
    by_contra! neg
    apply hy'
    ext i
    exact hy i (neg i)
  obtain ⟨i,hi⟩ := he
  obtain ⟨U,hU,hU',hui,hfix⟩ := reflect_into u hu i
  have hn : ‖T.comp U‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [ContinuousLinearMap.comp_apply]
    exact (T.le_opNorm _).trans (by rw [hU'];gcongr)
  have hh : big T ⊂ big (T.comp U) := by
    refine ⟨?_,fun hn' => hi (hn' ((big_mem _ i).mpr ?_))⟩
    · intro j hj
      have hji : j ≠ i := by rintro rfl;exact hi hj
      have huj : u j = 0 := by simp [u,hy j hj]
      rw [big_mem,ContinuousLinearMap.comp_apply,hfix _ hji huj]
      exact (big_mem _ _).mp hj
    · rw [ContinuousLinearMap.comp_apply,hui]
      exact ht
  exact (card_lt_card hh).not_ge (hmax U hn hU)

end Euclid

end TurnPart

section ExpandPart

namespace Euclid
open scoped InnerProductSpace RealInnerProductSpace
open Submodule
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def diagonal (a : ι → ℝ) : Rn ι →L[ℝ] Rn ι :=
  let e := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  let f := LinearMap.pi fun i => (a i • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).comp (LinearMap.proj i)
  LinearMap.toContinuousLinearMap (e.toLinearMap.comp (f.comp e.symm.toLinearMap))

omit [DecidableEq ι] in
theorem diagonal_apply (a : ι → ℝ) (x : Rn ι) (i : ι) : diagonal a x i = a i * x i := rfl

omit [DecidableEq ι] in
theorem det_diag (a : ι → ℝ) : (diagonal a).det = ∏ i, a i := by
  let e := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  let f (i : ι) := a i • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  let g := LinearMap.pi fun i => (f i).comp (LinearMap.proj i)
  change LinearMap.det (e.toLinearMap.comp (g.comp e.symm.toLinearMap)) = _
  rw [LinearMap.det_conj]
  unfold g
  rw [LinearMap.det_pi f]
  simp [f,LinearMap.det_ring]

def stretch (s : Finset ι) := diagonal fun i => if i ∈ s then (2:ℝ)⁻¹ else 2

theorem stretch_count (s : Finset ι) (h : |(stretch s).det| ≤ 1) :
    Fintype.card ι ≤ 2*s.card := by
  have he : (univ.filter fun i => i ∈ s) = s := by ext i; simp
  have he' : (univ.filter fun i => i ∉ s) = sᶜ := by ext i; simp
  rw [stretch,det_diag,prod_ite,he,he',prod_const,prod_const,card_compl,inv_pow] at h
  have hh := (inv_mul_le_iff₀ (by positivity : 0 < (2:ℝ)^s.card)).mp
    ((le_abs_self _).trans h)
  rw [mul_one] at hh
  have : Fintype.card ι - s.card ≤ s.card := by
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hh
  omega

def trim (s : Finset ι) (x : Rn ι) : Rn ι :=
  WithLp.toLp 2 (fun i => if i ∈ s then x i else 0)

theorem trim_norm (s : Finset ι) (x : Rn ι) : ‖trim s x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  apply sum_le_sum
  intro i _
  by_cases h : i ∈ s <;> simp [trim,h,sq_nonneg]

theorem stretch_eq (s : Finset ι) (x : Rn ι) :
    stretch s x = (2:ℝ)⁻¹ • trim s x + (2:ℝ) • trim sᶜ x := by
  ext i
  by_cases h : i ∈ s <;> simp [stretch,diagonal_apply,trim,h]

theorem stretch_bound (T : Rn ι →L[ℝ] E) (hT : ‖T‖ ≤ 1)
    (h : ∀ y : Rn ι, (∀ i ∈ big T, y i = 0) → ‖T y‖ ≤ ‖y‖/4) :
    ‖T.comp (stretch (big T))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [ContinuousLinearMap.comp_apply,stretch_eq,map_add,map_smul,map_smul,one_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)⁻¹),
      Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  have he := h (trim (big T)ᶜ x) (fun i hi => by simp [trim,hi])
  have hl := (T.le_opNorm (trim (big T) x)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hT)
  linarith only [he,hl,trim_norm (big T)ᶜ x,trim_norm (big T) x]

theorem many_axes [FiniteDimensional ℝ E] (e : E ≃L[ℝ] Rn ι) :
    ∃ T : Rn ι →L[ℝ] E, ‖T‖ ≤ 1 ∧ Fintype.card ι ≤ 2*(big T).card := by
  obtain ⟨T,hT,hmax⟩ := max_vol e (fun T => (big T).card) (Fintype.card ι)
    (fun _ => Finset.card_le_univ _)
  have h := no_more T hT (fun U hu => (hmax U hu).2)
  exact ⟨T,hT,stretch_count _ (hmax _ (stretch_bound T hT h)).1⟩

end Euclid

end ExpandPart

section RogersPart

namespace Euclid
open scoped InnerProductSpace RealInnerProductSpace
open Submodule
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem weak_axes (T : Rn ι →L[ℝ] E) (hT : ‖T‖ ≤ 1) :
    Weak (fun i => T (axis i)) 1 := by
  intro g hg
  let v : Rn ι := WithLp.toLp 2 (fun i => g (T (axis i)))
  have h1 : ∑ i, v i • axis i = v := by
    simpa only [axis,EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
      using (EuclideanSpace.basisFun ι ℝ).sum_repr v
  have h2 : g (T v) = ‖v‖^2 := by
    conv_lhs => rw [← h1]
    rw [map_sum,map_sum,EuclideanSpace.real_norm_sq_eq]
    apply sum_congr rfl
    intro i _
    rw [map_smul,map_smul,smul_eq_mul,pow_two]
  have h3 : ‖v‖^2 ≤ ‖v‖ := by
    rw [← h2]
    exact (le_abs_self _).trans ((ball_le ⟨g,hg⟩ (T v)).trans
      ((T.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hT)))
  have h4 : ‖v‖^2 ≤ 1 := by nlinarith
  rw [EuclideanSpace.real_norm_sq_eq] at h4
  exact h4

theorem rog (n : ℕ) (h : ¬FiniteDimensional ℝ E) :
    ∃ x : Fin (2*n) → E, Weak x 1 ∧ (∀ i, ‖x i‖ ≤ 1) ∧
      n ≤ (univ.filter fun i => 1/4 ≤ ‖x i‖).card := by
  let H' := Rn (Fin (2*n))
  have hdim : Module.rank ℝ H' < Module.rank ℝ E :=
    (Module.rank_lt_aleph0 ℝ H').trans_le
      (le_of_not_gt (fun he => h (Module.rank_lt_aleph0_iff.mp he)))
  obtain ⟨f,hf⟩ := Module.Free.exists_linearMap_injective_of_rank_lt hdim
  let e := LinearEquiv.ofInjective f hf
  let _ : FiniteDimensional ℝ (LinearMap.range f) := e.finiteDimensional
  obtain ⟨T,hT,hb⟩ := many_axes e.symm.toContinuousLinearEquiv
  let U := (LinearMap.range f).subtypeL.comp T
  have hu : ‖U‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖T x‖ ≤ _
    exact (T.le_opNorm x).trans (by gcongr)
  refine ⟨fun i => U (axis i),weak_axes U hu,fun i => ?_,?_⟩
  · have he : ‖axis i‖ = 1 := by simp [axis,PiLp.norm_single]
    exact (U.le_opNorm _).trans (by rw [he,mul_one];exact hu)
  · rw [Fintype.card_fin] at hb
    change n ≤ (big T).card
    omega

end Euclid


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem weak_array (h : ¬FiniteDimensional ℂ X) {u : ℝ} (hu : 0 < u) (hc : CoBound X u)
    {L : ℝ} (_hl : 0 < L) : ∃ (n : ℕ) (x : Fin n → X), Weak x 1 ∧
      (∀ i, ‖x i‖ ≤ 1) ∧ L < R x := by
  obtain ⟨C,hC,hc⟩ := hc
  have hd : ¬FiniteDimensional ℝ X := fun hf => h (Module.Finite.of_restrictScalars_finite ℝ ℂ X)
  obtain ⟨m,hm⟩ := exists_nat_gt (C*L^u / (1/4 : ℝ)^u)
  rw [div_lt_iff₀ (by positivity : 0 < (1/4 : ℝ)^u)] at hm
  obtain ⟨x,hx,hx',hk⟩ := Euclid.rog m hd
  refine ⟨_,x,hx,hx',?_⟩
  have h1 : (m:ℝ)*(1/4:ℝ)^u ≤ mass u x := by
    let s := univ.filter fun i => 1/4 ≤ ‖x i‖
    apply le_trans (b := ∑ _i ∈ s, (1/4:ℝ)^u)
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)
    exact (sum_le_sum (fun i hi => Real.rpow_le_rpow (by norm_num)
      (mem_filter.mp hi).2 hu.le)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))
  have h2 := lt_of_mul_lt_mul_left (hm.trans_le (h1.trans (hc _ x))) hC.le
  by_contra! hneg
  exact h2.not_ge (Real.rpow_le_rpow (R_nn x) hneg hu.le)

theorem weak_tiny (h : ¬FiniteDimensional ℂ X) (hc : rademacherCotypeInf X ≠ ⊤)
    {d : ℝ} (hd : 0 < d) :
    ∃ (n : ℕ) (x : Fin n → X), R x = 1 ∧ (∀ i, ‖x i‖ ≤ d) ∧ Weak x d := by
  obtain ⟨u,hu,_,hco⟩ := near_cot X hc zero_lt_one
  obtain ⟨n,x,hx,hle,hl⟩ := weak_array h (by linarith : 0 < u) hco
    (show 0 < max 1 d⁻¹ by positivity)
  have hr := (zero_lt_one.trans_le (le_max_left _ _)).trans hl
  have ha := inv_pos.mpr hr
  have h1 : (R x)⁻¹ ≤ 1 := (inv_le_one₀ hr).mpr ((le_max_left _ _).trans hl.le)
  have h2 : (R x)⁻¹ ≤ d := (inv_le_comm₀ hr hd).mpr ((le_max_right _ _).trans hl.le)
  refine ⟨n,_,(normalize x hr u).1,fun i => ?_,fun g hg => ?_⟩
  · rw [norm_smul,Real.norm_of_nonneg ha.le]
    exact (mul_le_of_le_one_right ha.le (hle i)).trans h2
  simp only [map_smul, smul_eq_mul,mul_pow,← mul_sum]
  exact (mul_le_of_le_one_right (sq_nonneg _) (hx g hg)).trans
    ((pow_le_of_le_one ha.le h1 (by norm_num : (2:ℕ) ≠ 0)).trans h2)

end RogersPart

section PackPart

/- A finite substitute for rotational invariance. Two largest separated
sets admit a matching of short edges by Hall's theorem. -/

namespace Euclid
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {α : Type} [Fintype α] [DecidableEq α]

theorem unit_move [FiniteDimensional ℂ H] {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ L : H →ₗᵢ[ℂ] H, L x = y := by
  let A := LinearIsometry.toSpanSingleton ℂ H hx
  let B := LinearIsometry.toSpanSingleton ℂ H hy
  let L := B.comp A.equivRange.symm.toLinearIsometry
  refine ⟨L.extend, ?_⟩
  have h1 : (A.equivRange 1 : H) = x := by
    change A 1 = x
    simp [A]
  rw [← h1]
  rw [L.extend_apply]
  change B (A.equivRange.symm (A.equivRange 1)) = y
  rw [LinearIsometryEquiv.symm_apply_apply]
  simp [B]

def Spaced {ι : Type} (r : ℝ) (w : ι → H) :=
  (∀ i, ‖w i‖ = 1) ∧ (∀ i j, i ≠ j → r < dist (w i) (w j))

theorem pack_limit [FiniteDimensional ℂ H] (r : ℝ) (hr : 0 < r) :
    ∃ m : ℕ, ∀ (ι : Type) [Fintype ι] (w : ι → H), Spaced r w → Fintype.card ι ≤ m := by
  classical
  let _ := FiniteDimensional.proper ℂ H
  obtain ⟨s,_,hs,hc⟩ := (isCompact_sphere (0 : H) 1).finite_cover_balls
    (show 0 < r/2 by positivity)
  let _ := hs.fintype
  refine ⟨Fintype.card s,?_⟩
  intro ι _ w hw
  have h (i : ι) : ∃ a : s, dist (w i) (a : H) < r/2 := by
    obtain ⟨a,ha,h'⟩ := Set.mem_iUnion₂.mp (hc (mem_sphere_zero_iff_norm.mpr (hw.1 i)))
    exact ⟨⟨a,ha⟩,Metric.mem_ball.mp h'⟩
  choose f hf using h
  apply Fintype.card_le_of_injective f
  intro i j he
  by_contra hne
  have h' := hf i
  rw [he] at h'
  have ht := dist_triangle_right (w i) (w j) (f j : H)
  linarith [hw.2 i j hne,hf j]

def Largest (r : ℝ) (w : α → H) :=
  Spaced r w ∧ ∀ (ι : Type) [Fintype ι] (z : ι → H), Spaced r z →
    Fintype.card ι ≤ Fintype.card α

theorem largest [FiniteDimensional ℂ H] (x : H) (hx : ‖x‖ = 1) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ ∃ w : Fin n → H, Largest r w := by
  classical
  obtain ⟨m,hm⟩ := pack_limit (H := H) r hr
  let P := fun k => ∃ w : Fin k → H, Spaced r w
  have hx' : Spaced r (fun _ : Fin 1 => x) :=
    ⟨fun _ => hx,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  have h1 : P 1 := ⟨_,hx'⟩
  have h1' : 1 ≤ m := by simpa using hm _ _ hx'
  obtain ⟨w,hw⟩ := Nat.findGreatest_spec h1' h1
  refine ⟨_,Nat.le_findGreatest h1' h1,w,hw,?_⟩
  intro ι _ z hz
  rw [Fintype.card_fin]
  apply Nat.le_findGreatest (hm _ _ hz)
  let e := (Fintype.equivFin ι).symm
  exact ⟨z ∘ e,fun _ => hz.1 _,fun i j h => hz.2 _ _ (e.injective.ne h)⟩

end Euclid


namespace Euclid
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {α : Type} [Fintype α] [DecidableEq α]

theorem match_large {r : ℝ} (w : α → H) (hw : Largest r w) (L : H →ₗᵢ[ℂ] H) :
    ∃ e : Equiv.Perm α, ∀ i, dist (L (w i)) (w (e i)) ≤ r := by
  let t := fun i => univ.filter fun j => dist (L (w i)) (w j) ≤ r
  have hh (s : Finset α) : s.card ≤ (s.biUnion t).card := by
    let u := (s.biUnion t)ᶜ
    let z : (↥s ⊕ ↥u) → H := Sum.elim (fun i => L (w i.val)) (fun i => w i.val)
    have hcross (i : s) (j : u) : r < dist (L (w i.val)) (w j.val) := by
      by_contra! hn
      exact (mem_compl.mp j.property)
        (mem_biUnion.mpr ⟨i.val,i.property,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
    have hz : Spaced r z := by
      constructor
      · rintro (i|j)
        · exact (L.norm_map _).trans (hw.1.1 _)
        · exact hw.1.1 _
      · rintro (i|i) (j|j) h
        · change r < dist (L _) (L _)
          rw [L.isometry.dist_eq]
          exact hw.1.2 _ _ (fun he => h (congrArg Sum.inl (Subtype.ext he)))
        · exact hcross i j
        · rw [dist_comm];exact hcross j i
        · exact hw.1.2 _ _ (fun he => h (congrArg Sum.inr (Subtype.ext he)))
    have h := hw.2 _ z hz
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe] at h
    unfold u at h
    rw [card_compl] at h
    omega
  obtain ⟨f,hf,h'⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hh
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩
  exact ⟨Equiv.ofBijective f hb,fun i => (mem_filter.mp (h' i)).2⟩

end Euclid

end PackPart

section MeanPart

namespace Euclid
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {α : Type} [Fintype α] [DecidableEq α]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq α] in
theorem rsum (x : α → ι → X) :
    R (fun i => ∑ a, x a i) ≤ ∑ a, R (x a) := by
  simp only [R]
  rw [← Law.sum (bits ι) (fun z a => ‖rs (x a) z‖)]
  apply Law.mono
  intro z
  simp only [rs, smul_sum]
  rw [sum_comm]
  exact norm_sum_le _ _

omit [DecidableEq α] in
theorem frame_lower (e : OrthonormalBasis α ℂ H)
    (x : ι → X) (u : ι → H) (hu : ∀ i, ‖u i‖ = 1) :
    R x ≤ ∑ j, 2 * R (fun i => inner ℂ (u i) (e j) • x i) := by
  let y (j : α) (i : ι) := inner ℂ (e j) (u i) • inner ℂ (u i) (e j) • x i
  have he : (fun i => ∑ j, y j i) = x := by
    ext i
    simp only [y,smul_smul]
    simp_rw [mul_comm (inner ℂ (e _) (u i))]
    rw [← sum_smul,e.sum_inner_mul_inner,inner_self_eq_norm_sq_to_K,hu i]
    simp
  conv_lhs => rw [← he]
  apply (rsum y).trans
  apply sum_le_sum
  intro j _
  have h (i) : ‖inner ℂ (e j) (u i)‖ ≤ 1 := (norm_inner_le_norm _ _).trans
    (by rw [hu i,e.norm_eq_one,mul_one])
  rw [← mul_one (2:ℝ)]
  exact R_ccontract _ _ zero_le_one h

variable [Nonempty α]

def sphereAvg (w : α → H) (x : ι → X) (v : H) :=
  avgDraw (Law.uni α) (fun a => inner ℂ (w a) v) x

omit [DecidableEq α] in
theorem sphere_base {κ : Type} [Fintype κ] [Nonempty κ]
    (e : OrthonormalBasis κ ℂ H) (w : α → H) (hw : ∀ i, ‖w i‖ = 1)
    (x : ι → X) (hx : R x = 1) :
    ∃ y : H, ‖y‖ = 1 ∧ (2 * (Fintype.card κ : ℝ))⁻¹ ≤ sphereAvg w x y := by
  let P := (Law.uni α).iid ι
  have h := P.ge (fun z => frame_lower e x (w ∘ z) (fun i => hw (z i)))
  rw [hx,Law.sum] at h
  simp only [Law.mul] at h
  have hk : 0 < (Fintype.card κ : ℝ) := by positivity
  have he : (∑ _ : κ, (2 * (Fintype.card κ : ℝ))⁻¹) ≤
      ∑ j, sphereAvg w x (e j) := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    rw [← Finset.mul_sum] at h
    change 1 ≤ 2 * ∑ j, sphereAvg w x (e j) at h
    rw [show (Fintype.card κ:ℝ)*(2*Fintype.card κ:ℝ)⁻¹ = 1/2 by field_simp]
    linarith
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty he
  exact ⟨e j,e.norm_eq_one _,hj⟩

theorem sphere_le [FiniteDimensional ℂ H] {r : ℝ} (hr : 0 < r)
    (w : α → H) (hw : Largest r w) (x : ι → X) (hx : R x = 1)
    {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    sphereAvg w x u ≤ sphereAvg w x v + 2*r := by
  obtain ⟨L,hL⟩ := unit_move hu hv
  obtain ⟨e,he⟩ := match_large w hw L
  let A := fun a => inner ℂ (w a) u
  let B := fun a => inner ℂ (w (e a)) v
  have hd (a) : ‖A a - B a‖ ≤ r := by
    unfold A B
    rw [← L.inner_map_map (w a) u,hL,← inner_sub_left]
    apply (norm_inner_le_norm _ _).trans
    rw [hv,mul_one,← dist_eq_norm]
    exact he a
  have hh : avgDraw (Law.uni α) B x = sphereAvg w x v := by
    apply avg_same
    intro f
    exact Law.same_comp (Law.uni α) (Law.uni α) (e := e) (f := B)
      (g := fun a => inner ℂ (w a) v) (fun _ => rfl) (fun _ => rfl) f
  rw [← hh,sphereAvg,avgDraw,avgDraw,← ((Law.uni α).iid ι).const (2*r),← Law.add]
  apply Law.mono
  intro z
  have hc := R_cdiff x (A ∘ z) (B ∘ z) hr.le (fun i => hd (z i))
  rw [hx,mul_one] at hc
  exact hc

end Euclid

end MeanPart

section TwoPart

namespace Euclid
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {α : Type} [Fintype α] [DecidableEq α]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq α] in
theorem sphere_tests [FiniteDimensional ℂ H] [Nonempty α] (e : OrthonormalBasis α ℂ H)
    (h : ¬FiniteDimensional ℂ X) (hc : rademacherCotypeInf X ≠ ⊤) : Tests H X := by
  intro J _ _ v hv ε he
  let b₀ := (2 * (Fintype.card α:ℝ))⁻¹
  have hb₀ : 0 < b₀ := by unfold b₀;positivity
  let d := ε / 2
  have hd : 0 < d := by unfold d;positivity
  let r := d * b₀ / 2
  have hr : 0 < r := by unfold r;positivity
  let τ := tolerance J d
  have ht : 0 < τ := tolerance_pos J hd
  let M := τ * b₀^2 / 16
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨m,hm',w,hw⟩ := largest (e a) (e.norm_eq_one a) hr
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm'
  obtain ⟨n,x,hx,hsm,hW⟩ := weak_tiny h hc hm
  obtain ⟨y,hy,hb⟩ := sphere_base e w hw.1.1 x hx
  let b := sphereAvg w x y
  have hb' : b₀ ≤ b := hb
  let A := fun i => innerₛₗ ℂ (w i)
  rw [show ε = 2*d by unfold d;ring]
  apply sample_near (Law.uni (Fin m)) v x A (hb₀.trans_le hb') hd
  · intro j
    change |sphereAvg w x (v j) - sphereAvg w x y| ≤ d * sphereAvg w x y
    have hh : 2*r ≤ d*b := by
      unfold r
      linarith only [mul_le_mul_of_nonneg_left hb' hd.le]
    exact (abs_sub_le_iff.mpr ⟨by linarith only [sphere_le hr w hw x hx (hv j) hy],
      by linarith only [sphere_le hr w hw x hx hy (hv j)]⟩).trans hh
  intro j
  have hn (i : Fin m) : ‖A i (v j)‖ ^ 2 ≤ 1 := by
    apply pow_le_one₀ (norm_nonneg _)
    apply (norm_inner_le_norm (w i) (v j)).trans
    rw [hw.1.1,hv j,one_mul]
  apply (avg_variance (Law.uni (Fin m)) (fun i => A i (v j)) x zero_le_one hm.le hn hsm hW).trans
  rw [hx]
  have hl := (Law.uni (Fin m)).le hn
  have h1 : 16*M ≤ tolerance J d * b^2 := by
    change 16 * (τ * b₀ ^ 2 / 16) ≤ τ * b ^ 2
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb₀.le hb' 2) ht.le]
  linarith only [h1,mul_le_mul_of_nonneg_right hl hm.le]

end Euclid

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem two_rep (h : ¬FiniteDimensional ℂ X) (hc : rademacherCotypeInf X ≠ ⊤) :
    IsFinitelyRepresentableLp 2 X := by
  apply rep_of_tests
  intro n hn
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact Euclid.sphere_tests (EuclideanSpace.basisFun (Fin n) ℂ) h hc

end TwoPart

section FinishPart

theorem conclusion (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (h : ¬FiniteDimensional ℂ X) :
    IsFinitelyRepresentableLp (rademacherTypeSup X) X ∧
      IsFinitelyRepresentableLp (rademacherCotypeInf X) X := by
  have h1 := (type_range X).1
  have h2 : 1 ≤ rademacherCotypeInf X := le_trans (by norm_num) (cot_two X)
  by_cases hc : rademacherCotypeInf X = ⊤
  · exact ⟨unbounded_rep hc h1,unbounded_rep hc h2⟩
  have two (p : ENNReal) (hfin : p ≠ ⊤) (hp : p.toReal = 2) :
      IsFinitelyRepresentableLp p X := by
    have he : p = 2 := (ENNReal.ofReal_toReal hfin).symm.trans (by rw [hp];norm_num)
    rw [he]
    exact two_rep h hc
  constructor
  · rcases (type_real X).2.eq_or_lt with he|he
    · exact two _ (type_finite X) he
    exact profile_rep h1 (type_finite X) he.ne (type_profile X he)
  · rcases (cot_real X hc).eq_or_lt with he|he
    · exact two _ hc he.symm
    exact profile_rep h2 hc he.ne' (co_profile X hc he)

end FinishPart

end MP
end

theorem OMA.solution : type_of% @OMA.S_mo_234485.main := by
  intro X _ _ _ h
  exact MP.conclusion X h
