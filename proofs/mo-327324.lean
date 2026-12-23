import OMAStatements.S_mo_327324

/-!
# Strict convexity does not suffice for peeling

Credit: @Cameron-Lyons. The formulation and the context of the octahedron
and ellipsoid cases are due to @saphitv. This construction is independent.

We construct a norm ball in dimension 18. On the positive simplex, ternary
folds reallocate mass between pairs of coordinates. The gauge pays a
successively smaller convexity cost for each fold. Quantitative control of
the remaining cost both forces strict convexity and bounds the thickness
of every sufficiently shallow cap along selected directions.

At each scale a cap containing a deep point must also contain a witness
which forgets at least one such direction. In a disjoint packing this
identifies the cap on the entire corresponding fiber. Translations then
bound the total area of the deep points. The numbers of folds are chosen
recursively to make these bounds summable, leaving positive surface
measure uncovered even for arbitrarily large finite packings.
-/

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
/-! ## The probability simplex and a ternary fold -/

abbrev Ix := Fin 3 × Fin 3 × Bool
abbrev E := Ix → ℝ
abbrev Form := E →ₗ[ℝ] ℝ

def e (i : Ix) : E := fun j => if j = i then 1 else 0

def mass : Form :=
  { toFun := fun x => ∑ i, x i
    map_add' := fun x y => by simp [Finset.sum_add_distrib]
    map_smul' := fun c x => by simp [Finset.mul_sum] }

def S : Set E := {p | 0 ≤ p ∧ mass p = 1}

lemma mass_eq (x : E) : mass x = ∑ i, x i := rfl

lemma mass_nn {x : E} (h : 0 ≤ x) : 0 ≤ mass x :=
  Finset.sum_nonneg (s := Finset.univ) fun i _ => h i

lemma le_mass {x : E} (h : 0 ≤ x) (i : Ix) : x i ≤ mass x :=
  Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)

lemma S_bounds {x : E} (h : x ∈ S) (i : Ix) : 0 ≤ x i ∧ x i ≤ 1 :=
  ⟨h.1 i, (le_mass h.1 i).trans_eq h.2⟩

lemma e_mem (i : Ix) : e i ∈ S := by
  constructor
  · intro j
    simp [e]; split <;> norm_num
  · simp [mass_eq, e]

lemma S_norm {x : E} (h : x ∈ S) : ‖x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (S_bounds h i).1]
  exact (S_bounds h i).2

lemma expand (p : E) : ∑ i, p i • e i = p := by
  ext j
  simp [Finset.sum_apply, e]

lemma eval_bounds (l : Form) {a b : ℝ}
    (h : ∀ i, l (e i) ∈ Icc a b) {p : E} (hp : p ∈ S) : l p ∈ Icc a b := by
  have z : l p = ∑ i, p i * l (e i) := by
    conv => lhs; rw [← expand p, map_sum]
    simp
  have r (c : ℝ) : ∑ i, p i * c = c := by
    rw [← Finset.sum_mul, ← mass_eq, hp.2, one_mul]
  rw [z]
  exact ⟨(r a).symm.trans_le (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i).1 (hp.1 i)),
    (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (h i).2 (hp.1 i)).trans_eq (r b)⟩

structure Gate where
  i : Ix
  j : Ix
  ne : i ≠ j

namespace Gate
variable (g : Gate)

def dir : E := e g.i - e g.j

@[simp] lemma dir_i : g.dir g.i = 1 := by simp [dir, e, g.ne]
@[simp] lemma dir_j : g.dir g.j = -1 := by simp [dir, e, g.ne.symm]
lemma dir_out {l : Ix} (hi : l ≠ g.i) (hj : l ≠ g.j) :
    g.dir l = 0 := by simp [dir, e, hi, hj]
@[simp] lemma mass_dir : mass g.dir = 0 := by
  rw [dir, map_sub, (e_mem g.i).2, (e_mem g.j).2, sub_self]

lemma norm_dir : ‖g.dir‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases hi : i = g.i
  · simp [hi]
  by_cases hj : i = g.j
  · simp [hj]
  simp [g.dir_out hi hj]

def fee (x : E) : ℝ := |x g.i - 2 * x g.j| + |2 * x g.i - x g.j|

def delta (x : E) : ℝ :=
  x g.i - x g.j + |x g.i - 2 * x g.j| - |2 * x g.i - x g.j|

def fold (x : E) : E := x + g.delta x • g.dir

@[simp] lemma fold_i (x : E) : g.fold x g.i = x g.i + g.delta x := by simp [fold]
@[simp] lemma fold_j (x : E) : g.fold x g.j = x g.j - g.delta x := by simp [fold, sub_eq_add_neg]

lemma fold_out {l : Ix} (hi : l ≠ g.i) (hj : l ≠ g.j) (x : E) : g.fold x l = x l := by
  simp [fold, g.dir_out hi hj]

@[simp] lemma mass_fold (x : E) : mass (g.fold x) = mass x := by simp [fold]

lemma delta_left {x : E} (h : 0 ≤ x) (ha : 2 * x g.i ≤ x g.j) :
    g.delta x = 2 * x g.i := by
  unfold delta
  have hi : 0 ≤ x g.i := h g.i
  rw [abs_of_nonpos (show x g.i - 2 * x g.j ≤ 0 by linarith),
      abs_of_nonpos (sub_nonpos.mpr ha)]
  ring

lemma delta_mid {x : E} (ha : x g.j ≤ 2 * x g.i) (hb : x g.i ≤ 2 * x g.j) :
    g.delta x = 2 * x g.j - 2 * x g.i := by
  rw [delta, abs_of_nonpos (sub_nonpos.mpr hb), abs_of_nonneg (sub_nonneg.mpr ha)]
  ring

lemma delta_right {x : E} (h : 0 ≤ x) (hb : 2 * x g.j ≤ x g.i) :
    g.delta x = -(2 * x g.j) := by
  unfold delta
  have hi : 0 ≤ x g.j := h g.j
  rw [abs_of_nonneg (sub_nonneg.mpr hb),
      abs_of_nonneg (show 0 ≤ 2 * x g.i - x g.j by linarith)]
  ring

lemma fold_nn {x : E} (h : 0 ≤ x) : 0 ≤ g.fold x := by
  have hi : 0 ≤ x g.i := h _
  have hj : 0 ≤ x g.j := h _
  have d : -x g.i ≤ g.delta x ∧ g.delta x ≤ x g.j := by
    rcases le_total (2 * x g.i) (x g.j) with ha|ha
    · rw [g.delta_left h ha]; constructor <;> linarith
    rcases le_total (2 * x g.j) (x g.i) with hb|hb
    · rw [g.delta_right h hb]; constructor <;> linarith
    rw [g.delta_mid ha hb]; constructor <;> linarith
  intro l
  change 0 ≤ _
  by_cases h₁ : l = g.i
  · rw [h₁, fold_i]; linarith [d.1]
  by_cases h₂ : l = g.j
  · rw [h₂, fold_j]; linarith [d.2]
  rw [g.fold_out h₁ h₂]
  exact h l

lemma fold_mem {x : E} (h : x ∈ S) : g.fold x ∈ S :=
  ⟨g.fold_nn h.1, (g.mass_fold x).trans h.2⟩

end Gate

end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
/-! ## Quantitative loss of additivity -/

lemma coord_dist (x y : E) (i : Ix) : |x i - y i| ≤ ‖x-y‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm (x-y) i

def defect (a b : ℝ) := |a| + |b| - |a+b|

lemma defect_nn (a b : ℝ) : 0 ≤ defect a b := sub_nonneg.mpr (abs_add_le _ _)

lemma defect_pos (a b : ℝ) (h : 0 ≤ a+b) :
    |(|a|-|b|) - (a-b)| ≤ defect a b := by
  rw [defect, abs_of_nonneg h]
  have ha := le_abs_self a
  have hb := le_abs_self b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma defect_neg (a b : ℝ) (h : a+b ≤ 0) :
    |(|a|-|b|) - (b-a)| ≤ defect a b := by
  rw [defect, abs_of_nonpos h]
  have ha := neg_le_abs a
  have hb := neg_le_abs b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

namespace Gate
variable (g : Gate) (x y : E)

def loss := g.fee x + g.fee y - g.fee (x+y)

lemma loss_eq : g.loss x y = defect (x g.i - 2*x g.j) (y g.i - 2*y g.j) +
    defect (2*x g.i - x g.j) (2*y g.i - y g.j) := by
  simp only [loss, fee, defect, Pi.add_apply, mul_add]
  rw [show x g.i + y g.i - (2 * x g.j + 2 * y g.j) =
      x g.i - 2*x g.j + (y g.i - 2*y g.j) by ring,
    show 2 * x g.i + 2 * y g.i - (x g.j + y g.j) =
      2*x g.i-x g.j+(2*y g.i-y g.j) by ring]
  ring

lemma loss_nn : 0 ≤ g.loss x y := by rw [loss_eq]; exact add_nonneg (defect_nn ..) (defect_nn ..)

lemma fold_defect : ‖g.fold x + g.fold y - g.fold (x+y)‖ ≤ g.loss x y := by
  let A := defect (x g.i - 2*x g.j) (y g.i - 2*y g.j)
  let B := defect (2*x g.i-x g.j) (2*y g.i-y g.j)
  have h : g.delta x + g.delta y - g.delta (x+y) = A-B := by
    simp only [delta,A,B,defect,Pi.add_apply,mul_add]
    rw [show x g.i+y g.i-(2*x g.j+2*y g.j) = x g.i-2*x g.j+(y g.i-2*y g.j) by ring,
        show 2*x g.i+2*y g.i-(x g.j+y g.j) = 2*x g.i-x g.j+(2*y g.i-y g.j) by ring]
    ring
  have ha : 0 ≤ A := defect_nn ..
  have hb : 0 ≤ B := defect_nn ..
  have hvec : g.fold x + g.fold y - g.fold (x+y) = (A-B) • g.dir := by
    rw [← h, fold, fold, fold]; module
  rw [hvec, norm_smul, Real.norm_eq_abs, loss_eq]
  exact (mul_le_of_le_one_right (abs_nonneg _) g.norm_dir).trans
    (abs_le.mpr ⟨by change -(A+B) ≤ A-B; linarith, by change A-B ≤ A+B; linarith⟩)

lemma delta_cost :
    |g.fee x - g.fee y| ≤ 6 * ‖x-y‖ ∧ |g.delta x - g.delta y| ≤ 8 * ‖x-y‖ := by
  have h := abs_le.mp (coord_dist x y g.i)
  have k := abs_le.mp (coord_dist x y g.j)
  have h₁ : abs (|x g.i-2*x g.j| - |y g.i-2*y g.j|) ≤ 3*‖x-y‖ :=
    (abs_abs_sub_abs_le _ _).trans (abs_le.mpr ⟨by linarith, by linarith⟩)
  have h₂ : abs (|2*x g.i-x g.j| - |2*y g.i-y g.j|) ≤ 3*‖x-y‖ :=
    (abs_abs_sub_abs_le _ _).trans (abs_le.mpr ⟨by linarith, by linarith⟩)
  have m := abs_le.mp h₁
  have n := abs_le.mp h₂
  unfold fee delta
  constructor <;> rw [abs_le] <;> constructor <;> linarith

lemma fold_lip : ‖g.fold x - g.fold y‖ ≤ 9 * ‖x-y‖ := by
  rw [show g.fold x - g.fold y = (x-y) + (g.delta x - g.delta y) • g.dir by
    unfold fold; module]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs]
  have h := mul_le_of_le_one_right (abs_nonneg (g.delta x - g.delta y)) g.norm_dir
  linarith [(g.delta_cost x y).2]

lemma fee_smul {c : ℝ} (hc : 0 ≤ c) : g.fee (c • x) = c * g.fee x := by
  simp only [fee,Pi.smul_apply,smul_eq_mul]
  rw [mul_left_comm 2 c, mul_left_comm 2 c, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
    abs_of_nonneg hc,mul_add]

lemma fold_smul {c : ℝ} (hc : 0 ≤ c) : g.fold (c • x) = c • g.fold x := by
  have h : g.delta (c • x) = c * g.delta x := by
    simp only [delta, Pi.smul_apply, smul_eq_mul, mul_left_comm 2 c, ← mul_sub,
      abs_mul, abs_of_nonneg hc]
    ring
  rw [fold, h, fold, smul_add, mul_smul]

lemma fee_nn : 0 ≤ g.fee x := add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma fee_le (hx : 0 ≤ x) : g.fee x ≤ 6 * mass x := by
  have a := le_mass hx g.i
  have b := le_mass hx g.j
  have c : 0 ≤ x g.i := hx _
  have d : 0 ≤ x g.j := hx _
  unfold fee
  exact (add_le_add
    (show |x g.i - 2*x g.j| ≤ 3*mass x by rw [abs_le]; constructor <;> linarith)
    (show |2*x g.i - x g.j| ≤ 3*mass x by rw [abs_le]; constructor <;> linarith)).trans
    (by linarith)

end Gate
end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
namespace Gate

variable {x y : E} (g : Gate)

/-- Distances along a folded fiber triple, up to the exact cost charged
for crossing a breakpoint. -/
lemma spread (hx : 0 ≤ x) (hy : 0 ≤ y) {t : ℝ} (ht : x - y = t • g.dir) :
    ∃ t' : ℝ, g.fold x - g.fold y = t' • g.dir ∧
      3 * |t| ≤ |t'| + g.loss x y := by
  have a : x g.i - y g.i = t := by simpa using congrFun ht g.i
  have b : x g.j - y g.j = -t := by simpa using congrFun ht g.j
  refine ⟨t + g.delta x - g.delta y, ?_, ?_⟩
  · rw [fold, fold, sub_smul, add_smul, ← ht]; module
  have hi : 0 ≤ x g.i + y g.i := add_nonneg (hx _) (hy _)
  have hj : 0 ≤ x g.j + y g.j := add_nonneg (hx _) (hy _)
  have aux (z w : ℝ) (he : |z-w| ≤ g.loss x y) : |w| ≤ |z| + g.loss x y := by
    have := abs_le.mp he
    rw [abs_le]; constructor <;> linarith [neg_le_abs z, le_abs_self z]
  rw [← abs_of_pos (show (0:ℝ)<3 by norm_num), ← abs_mul]
  rcases le_total (2 * (x g.i + y g.i)) (x g.j + y g.j) with h|h
  · apply aux
    have m := abs_le.mp (defect_neg (x g.i-2*x g.j) (y g.i-2*y g.j) (by linarith))
    have n := abs_le.mp (defect_neg (2*x g.i-x g.j) (2*y g.i-y g.j) (by linarith))
    rw [loss_eq,abs_le]; unfold delta; constructor <;> linarith
  rcases le_total (2 * (x g.j + y g.j)) (x g.i + y g.i) with h'|h'
  · apply aux
    have m := abs_le.mp (defect_pos (x g.i-2*x g.j) (y g.i-2*y g.j) (by linarith))
    have n := abs_le.mp (defect_pos (2*x g.i-x g.j) (2*y g.i-y g.j) (by linarith))
    rw [loss_eq,abs_le]; unfold delta; constructor <;> linarith
  rw [← abs_neg (3*t)]
  apply aux
  have m := abs_le.mp (defect_neg (x g.i-2*x g.j) (y g.i-2*y g.j) (by linarith))
  have n := abs_le.mp (defect_pos (2*x g.i-x g.j) (2*y g.i-y g.j) (by linarith))
  rw [loss_eq,abs_le]; unfold delta; constructor <;> linarith

end Gate
end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
/-! ## The three linear inverse branches -/

inductive Turn
  | lo | mid | hi
  deriving DecidableEq

instance : Fintype Turn where
  elems := {Turn.lo, Turn.mid, Turn.hi}
  complete := by intro b; cases b <;> simp

namespace Gate
open Turn
variable (g : Gate)

def zone (b : Turn) (x : E) : Prop :=
  match b with
  | lo => 2*x g.i ≤ x g.j
  | mid => x g.j ≤ 2*x g.i ∧ x g.i ≤ 2*x g.j
  | hi => 2*x g.j ≤ x g.i

def val (b : Turn) : Form :=
  let a : Form := LinearMap.proj g.i
  let c : Form := LinearMap.proj g.j
  match b with
  | lo => (3:ℝ) • (c-a)
  | mid => a+c
  | hi => (3:ℝ) • (a-c)

lemma val_le (b : Turn) (x : E) : g.val b x ≤ g.fee x := by
  have h := le_abs_self (x g.i - 2*x g.j)
  have k := neg_le_abs (x g.i - 2*x g.j)
  have l := le_abs_self (2*x g.i - x g.j)
  have m := neg_le_abs (2*x g.i - x g.j)
  cases b <;> simp [val, fee] <;> linarith

lemma zone_iff (b : Turn) {x : E} (hx : 0 ≤ x) : g.zone b x ↔ g.val b x = g.fee x := by
  constructor
  · have hi : 0 ≤ x g.i := hx _
    have hj : 0 ≤ x g.j := hx _
    cases b <;> simp only [zone, val, LinearMap.smul_apply, LinearMap.sub_apply,
       LinearMap.add_apply, LinearMap.proj_apply, smul_eq_mul, fee]
    · intro ha
      rw [abs_of_nonpos (show x g.i - 2*x g.j ≤ 0 by linarith), abs_of_nonpos (sub_nonpos.mpr ha)]
      ring
    · rintro ⟨ha,hb⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hb), abs_of_nonneg (sub_nonneg.mpr ha)]
      ring
    · intro hb
      rw [abs_of_nonneg (sub_nonneg.mpr hb), abs_of_nonneg (show 0 ≤ 2*x g.i-x g.j by linarith)]
      ring
  · have h := le_abs_self (x g.i - 2*x g.j)
    have k := neg_le_abs (x g.i - 2*x g.j)
    have l := le_abs_self (2*x g.i - x g.j)
    have m := neg_le_abs (2*x g.i - x g.j)
    cases b <;> simp [zone, val, fee] <;> intro he
    · linarith
    · constructor <;> linarith
    · linarith

lemma in_zone (x : E) : ∃ b, g.zone b x := by
  rcases le_total (2*x g.i) (x g.j) with h|h
  · exact ⟨lo, h⟩
  rcases le_total (2*x g.j) (x g.i) with k|k
  · exact ⟨hi, k⟩
  exact ⟨mid,h,k⟩

lemma common_zone {x y : E} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : g.loss x y = 0) :
    ∃ b, g.zone b x ∧ g.zone b y := by
  obtain ⟨b,hb⟩ := g.in_zone (x+y)
  have he := (g.zone_iff b (add_nonneg hx hy)).mp hb
  rw [map_add] at he
  rw [loss] at hz
  refine ⟨b, (g.zone_iff b hx).mpr ?_, (g.zone_iff b hy).mpr ?_⟩ <;>
    linarith [g.val_le b x, g.val_le b y]

def shift (b : Turn) : Form :=
  let a : Form := LinearMap.proj g.i
  let c : Form := LinearMap.proj g.j
  match b with
  | lo => (-2/3:ℝ) • a
  | mid => (2/3:ℝ) • (c-a)
  | hi => (2/3:ℝ) • c

def back (b : Turn) : E →ₗ[ℝ] E :=
  LinearMap.id + (g.shift b).smulRight g.dir

lemma back_eq (b : Turn) (x : E) :
    g.back b x = x + g.shift b x • g.dir := rfl

@[simp] lemma mass_back (b : Turn) (x : E) : mass (g.back b x) = mass x := by
  simp [back_eq]
@[simp] lemma back_i (b : Turn) (x : E) : g.back b x g.i = x g.i + g.shift b x := by
  simp [back_eq]
@[simp] lemma back_j (b : Turn) (x : E) : g.back b x g.j = x g.j - g.shift b x := by
  simp [back_eq, sub_eq_add_neg]

lemma back_out (b : Turn) {l : Ix} (hi : l ≠ g.i) (hj : l ≠ g.j) (x : E) :
    g.back b x l = x l := by simp [back_eq, g.dir_out hi hj]

lemma back_keep (b : Turn) {x : E} (hx : 0 ≤ x) (l : Ix) :
    x l ≤ 3 * g.back b x l := by
  have hi : 0 ≤ x g.i := hx _
  have hj : 0 ≤ x g.j := hx _
  by_cases hl : l = g.i
  · rw [hl,back_i]
    cases b <;> simp [shift] <;> linarith
  by_cases hk : l = g.j
  · rw [hk,back_j]
    cases b <;> simp [shift] <;> linarith
  rw [g.back_out b hl hk]
  linarith [show 0 ≤ x l from hx l]

lemma back_nn (b : Turn) {x : E} (hx : 0 ≤ x) : 0 ≤ g.back b x := by
  intro l
  change 0 ≤ _
  linarith [g.back_keep b hx l, show 0 ≤ x l from hx l]

lemma back_mem (b : Turn) {x : E} (hx : x ∈ S) : g.back b x ∈ S :=
  ⟨g.back_nn b hx.1, (g.mass_back b x).trans hx.2⟩

lemma back_zone (b : Turn) {x : E} (hx : 0 ≤ x) : g.zone b (g.back b x) := by
  have hi : 0 ≤ x g.i := hx _
  have hj : 0 ≤ x g.j := hx _
  cases b <;> simp [zone,shift]
  · linarith
  · constructor <;> linarith
  · linarith

lemma fold_back (b : Turn) {x : E} (hx : 0 ≤ x) : g.fold (g.back b x) = x := by
  have hz := g.back_zone b hx
  have h := g.back_nn b hx
  have eq : g.delta (g.back b x) = -g.shift b x := by
    cases b
    · rw [g.delta_left h hz, back_i]; simp [shift]; ring
    · rw [g.delta_mid hz.1 hz.2, back_i,back_j]; simp [shift]; ring
    · rw [g.delta_right h hz,back_j]; simp [shift]; ring
  rw [fold, eq, back_eq]; module

lemma back_fold {b : Turn} {x : E} (hx : 0 ≤ x) (hz : g.zone b x) :
    g.back b (g.fold x) = x := by
  have eq : g.shift b (g.fold x) = -g.delta x := by
    cases b
    · simp [shift, g.delta_left hx hz]; ring
    · simp [shift, g.delta_mid hz.1 hz.2]; ring
    · simp [shift, g.delta_right hx hz]; ring
  rw [back_eq, eq, fold]; module

lemma back_inj (b : Turn) : Function.Injective (g.back b) := by
  intro x y he
  have hm := congrArg mass he
  have ha := congrFun he g.i
  have hb := congrFun he g.j
  rw [back_i,back_i] at ha
  rw [back_j,back_j] at hb
  ext l
  by_cases hl : l = g.i
  · rw [hl]; cases b <;> simp [shift] at ha hb <;> linarith
  by_cases hk : l = g.j
  · rw [hk]; cases b <;> simp [shift] at ha hb <;> linarith
  simpa only [g.back_out b hl hk] using congrFun he l

end Gate
end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
/-! ## A reserve for all later folds

The account adds a positive fee at each kink. The drop of the current
budget dominates all nonlinearity introduced by pushing the coordinates
through that kink. Thus the part of the subadditivity gap already set
aside can never be spent by a later fold. -/

def mag (x : E) := mass |x|

structure State where
  w : ℝ
  cost : E → ℝ
  y : E → E
  pos : 0 < w
  le : w ≤ 1
  nn : ∀ x, 0 ≤ y x
  total : ∀ x, mass (y x) = mag x
  hom : ∀ {r : ℝ}, 0 ≤ r → ∀ x, cost (r • x) = r * cost x
  scaling : ∀ {r : ℝ}, 0 ≤ r → ∀ x, y (r • x) = r • y x

lemma abs_smul_vec {r : ℝ} (hr : 0 ≤ r) (x : E) : |r • x| = r • |x| := by
  ext i
  change |r * x i| = r * |x i|
  rw [abs_mul,abs_of_nonneg hr]

lemma mag_nn (x : E) : 0 ≤ mag x := mass_nn (abs_nonneg _)
lemma mag_mem {x : E} (hx : x ∈ S) : mag x = 1 := by rw [mag, abs_of_nonneg hx.1, hx.2]

def init : State where
  w := 1
  cost := mag
  y x := |x|
  pos := one_pos
  le := le_rfl
  nn x := abs_nonneg _
  total _ := rfl
  hom := by intro r hr x; rw [mag,abs_smul_vec hr, map_smul, smul_eq_mul, mag]
  scaling := by intro r hr x; exact abs_smul_vec hr x

namespace State

variable (s : State) (g : Gate) (x z : E)
lemma mem {p : E} (hp : p ∈ S) : s.y p ∈ S :=
  ⟨s.nn _, (s.total _).trans (mag_mem hp)⟩

def step : State where
  w := s.w ^ 2 / 1024
  cost x := s.cost x + s.w ^ 2 / 1024 * g.fee (s.y x)
  y x := g.fold (s.y x)
  pos := by have := s.pos; positivity
  le := by nlinarith [s.le,s.pos]
  nn x := g.fold_nn (s.nn x)
  total x := by rw [g.mass_fold, s.total]
  hom := by
    intro r hr u
    rw [s.hom hr, s.scaling hr, g.fee_smul _ hr]
    ring
  scaling := by intro r hr u; rw [s.scaling hr, g.fold_smul _ hr]

lemma w_step : (s.step g).w = s.w^2 / 1024 := rfl
lemma w_shrink : 1024 * (s.step g).w ≤ s.w := by
  rw [w_step]; nlinarith [s.pos, s.le]
lemma w_mono : (s.step g).w ≤ s.w := by linarith [s.w_shrink g, (s.step g).pos]

lemma cost_step : (s.step g).cost x = s.cost x + (s.step g).w * g.fee (s.y x) := rfl
lemma y_step : (s.step g).y x = g.fold (s.y x) := rfl

lemma cost_mono : s.cost x ≤ (s.step g).cost x := by
  rw [cost_step]
  exact le_add_of_nonneg_right (mul_nonneg (s.step g).pos.le (g.fee_nn _))

def top (s : State) (x : E) := s.cost x + s.w^2 / 100 * mag x

lemma cost_le_top : s.cost x ≤ s.top x := by
  unfold top
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (mag_nn _))

lemma top_mono : (s.step g).top x ≤ s.top x := by
  have bound : (s.step g).w^2 ≤ (s.step g).w := by
    nlinarith [(s.step g).pos, (s.step g).le]
  have hc : (s.step g).w*6 + (s.step g).w^2/100 ≤ s.w^2 / 100 := by
    linarith [s.w_step g,(s.step g).pos]
  have hf := g.fee_le _ (s.nn x)
  rw [s.total] at hf
  rw [top,top,cost_step]
  linarith [mul_le_mul_of_nonneg_right hc (mag_nn x),
    mul_le_mul_of_nonneg_left hf (s.step g).pos.le]

def gap := s.cost x + s.cost z - s.cost (x+z)
def err := ‖s.y x + s.y z - s.y (x+z)‖
def saved := s.gap x z - s.w/2 * s.err x z

lemma saved_le : s.saved x z ≤ s.gap x z :=
  sub_le_self _ (mul_nonneg (half_pos s.pos).le (norm_nonneg _))

lemma err_step : (s.step g).err x z ≤ g.loss (s.y x) (s.y z) + 9 * s.err x z := by
  simp only [err, y_step]
  rw [← sub_add_sub_cancel (g.fold (s.y x)+g.fold (s.y z))
      (g.fold (s.y x+s.y z)) (g.fold (s.y (x+z)))]
  exact (norm_add_le _ _).trans (add_le_add (g.fold_defect ..) (g.fold_lip ..))

lemma gap_step : s.gap x z + (s.step g).w * (g.loss (s.y x) (s.y z) - 6 * s.err x z) ≤
    (s.step g).gap x z := by
  have h := (abs_le.mp (g.delta_cost (s.y x+s.y z) (s.y (x+z))).1).1
  simp only [gap, cost_step, Gate.loss, err]
  linarith [mul_le_mul_of_nonneg_left h (s.step g).pos.le]

lemma save :
    s.saved x z + (s.step g).w/2 * g.loss (s.y x) (s.y z) ≤ (s.step g).saved x z := by
  have hw : 21 * (s.step g).w ≤ s.w := by linarith [s.w_shrink g,(s.step g).pos]
  have he : 0 ≤ s.err x z := norm_nonneg _
  unfold saved
  linarith [s.gap_step g x z, mul_le_mul_of_nonneg_left (s.err_step g x z) (s.step g).pos.le,
    mul_le_mul_of_nonneg_right hw he]

lemma saved_mono : s.saved x z ≤ (s.step g).saved x z :=
  (le_add_of_nonneg_right
    (mul_nonneg (half_pos (s.step g).pos).le (g.loss_nn ..))).trans (s.save g x z)

end State

lemma init_control (x z : E) :
    (mag x + mag z - mag (x+z)) / 2 ≤ init.saved x z := by
  have h : 0 ≤ |x| + |z| - |x+z| := sub_nonneg.mpr (abs_add_le ..)
  have hm : ‖|x| + |z| - |x+z|‖ ≤ mass (|x| + |z| - |x+z|) := by
    refine (pi_norm_le_iff_of_nonneg (mass_nn h)).mpr fun i => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (h i)]
    exact le_mass h i
  rw [map_sub, map_add] at hm
  change (mag x + mag z - mag (x+z))/2 ≤
    mag x + mag z - mag (x+z) - 1/2*‖|x| + |z| - |x+z|‖
  unfold mag
  linarith

lemma init_saved (x z : E) : 0 ≤ init.saved x z := by
  have h := mass_nn (sub_nonneg.mpr (abs_add_le x z))
  rw [map_sub,map_add] at h
  exact (div_nonneg h (show (0:ℝ)≤2 by norm_num)).trans (init_control x z)
end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
/-! ## Finite lists of folds -/

abbrev MapE := E →ₗ[ℝ] E

namespace State
variable (s : State) (L M : List Gate) (x z : E)

def run : State → List Gate → State
  | t, [] => t
  | t, g :: l => run (t.step g) l

@[simp] lemma run_nil : s.run [] = s := rfl
@[simp] lemma run_cons (g : Gate) : s.run (g::L) = (s.step g).run L := rfl

lemma run_append : s.run (L++M) = (s.run L).run M := by
  induction L generalizing s with
  | nil => rfl
  | cons g L ih => simpa using ih (s.step g)

lemma w_run : (s.run L).w ≤ s.w := by
  induction L generalizing s with
  | nil => exact le_rfl
  | cons g L ih => exact (ih (s.step g)).trans (s.w_mono g)

lemma cost_run : s.cost x ≤ (s.run L).cost x := by
  induction L generalizing s with
  | nil => exact le_rfl
  | cons g L ih => exact (s.cost_mono g x).trans (ih (s.step g))

lemma top_run : (s.run L).top x ≤ s.top x := by
  induction L generalizing s with
  | nil => exact le_rfl
  | cons g L ih => exact (ih (s.step g)).trans (s.top_mono g x)

lemma saved_run : s.saved x z ≤ (s.run L).saved x z := by
  induction L generalizing s with
  | nil => exact le_rfl
  | cons g L ih => exact (s.saved_mono g x z).trans (ih (s.step g))

lemma w_len : (s.run L).w * 3 ^ L.length ≤ s.w := by
  induction L generalizing s with
  | nil => simp
  | cons g L ih =>
    rw [run_cons, List.length_cons, pow_succ, ← mul_assoc]
    linarith [ih (s.step g), s.w_shrink g, (s.step g).pos]

def Chart (s : State) (U : MapE) : Prop :=
  (∀ p, 0 ≤ p → s.y (U p) = p) ∧
  ∀ p q, 0 ≤ p → 0 ≤ q → s.cost (U (p+q)) = s.cost (U p) + s.cost (U q)

lemma Chart.step {s : State} {U : MapE} (h : s.Chart U) (g : Gate) (b : Turn) :
    (s.step g).Chart (U.comp (g.back b)) := by
  constructor
  · intro p hp
    rw [LinearMap.comp_apply, y_step, h.1 _ (g.back_nn b hp), g.fold_back b hp]
  · intro p q hp hq
    have hb (r : E) (hr : 0 ≤ r) : g.fee (g.back b r) = g.val b (g.back b r) :=
      ((g.zone_iff b (g.back_nn b hr)).mp (g.back_zone b hr)).symm
    simp only [LinearMap.comp_apply, cost_step]
    rw [h.1 _ (g.back_nn b hp), h.1 _ (g.back_nn b hq), h.1 _ (g.back_nn b (add_nonneg hp hq)),
      hb _ hp, hb _ hq, hb _ (add_nonneg hp hq), map_add,
      h.2 _ _ (g.back_nn b hp) (g.back_nn b hq), map_add]
    ring

lemma chart_init : init.Chart LinearMap.id := by
  refine ⟨fun p hp => abs_of_nonneg hp, ?_⟩
  intro p q hp hq
  change mag (p+q) = mag p + mag q
  rw [mag, mag, mag, abs_of_nonneg hp, abs_of_nonneg hq,
    abs_of_nonneg (add_nonneg hp hq),map_add]

end State

inductive Back : List Gate → MapE → Prop
  | nil : Back [] LinearMap.id
  | cons {L : List Gate} {U : MapE} (g : Gate) (b : Turn) :
      Back L U → Back (g::L) ((g.back b).comp U)

namespace Back
variable {L M : List Gate} {U V : MapE}

lemma finite (L : List Gate) : {U | Back L U}.Finite := by
  induction L with
  | nil =>
    apply (finite_singleton (LinearMap.id : MapE)).subset
    rintro U (h : Back [] U)
    cases h
    exact mem_singleton _
  | cons g L ih =>
    apply (finite_iUnion (fun b : Turn => ih.image (fun U => (g.back b).comp U))).subset
    rintro U (h : Back (g::L) U)
    cases h with
    | cons _ b h => exact mem_iUnion.mpr ⟨b, _, h, rfl⟩

lemma inj (h : Back L U) : Function.Injective U := by
  induction h with
  | nil => exact Function.injective_id
  | cons g b _ ih => exact (g.back_inj b).comp ih

lemma mem (h : Back L U) {x : E} (hx : x ∈ S) : U x ∈ S := by
  induction h with
  | nil => exact hx
  | cons g b _ ih => exact g.back_mem b ih

lemma chart' (h : Back L U) {s : State} {V : MapE} (hc : s.Chart V) :
    (s.run L).Chart (V.comp U) := by
  induction h generalizing s V with
  | nil => exact hc
  | cons g b _ ih => exact ih (hc.step g b)

lemma chart (h : Back L U) : (init.run L).Chart U := h.chart' State.chart_init

lemma split (h : Back (L++M) U) :
    ∃ A B, Back L A ∧ Back M B ∧ U = A.comp B := by
  induction L generalizing U with
  | nil => exact ⟨_, _, Back.nil, h, rfl⟩
  | cons g L ih =>
    rw [List.cons_append] at h
    cases h with
    | cons _ b h =>
      obtain ⟨A,B,hA,hB,rfl⟩ := ih h
      exact ⟨_,_, Back.cons g b hA, hB, rfl⟩

lemma exists_cover (s : State) (L : List Gate) (x : E) :
    ∃ U, Back L U ∧ U ((s.run L).y x) = s.y x := by
  induction L generalizing s with
  | nil => exact ⟨_, Back.nil, rfl⟩
  | cons g L ih =>
    obtain ⟨b,hb⟩ := g.in_zone (s.y x)
    obtain ⟨U,hU,he⟩ := ih (s.step g)
    refine ⟨_, Back.cons g b hU, ?_⟩
    rw [LinearMap.comp_apply, State.run_cons, he, State.y_step, g.back_fold (s.nn x) hb]

lemma exists_common (s : State) (L : List Gate) (x z : E)
    (hz : (s.run L).saved x z ≤ s.saved x z) :
    ∃ U, Back L U ∧ U ((s.run L).y x) = s.y x ∧ U ((s.run L).y z) = s.y z := by
  induction L generalizing s with
  | nil => exact ⟨_, Back.nil, rfl, rfl⟩
  | cons g L ih =>
    rw [State.run_cons] at hz
    have he : g.loss (s.y x) (s.y z) = 0 := by
      have hc := ((s.step g).saved_run L x z).trans hz
      have hc' := s.save g x z
      refine le_antisymm ?_ (g.loss_nn ..)
      exact nonpos_of_mul_nonpos_right (by linarith) (half_pos (s.step g).pos)
    obtain ⟨b,bx,bz⟩ := g.common_zone (s.nn x) (s.nn z) he
    obtain ⟨U,hU,hx,hy⟩ := ih (s.step g) (hz.trans (s.saved_mono g x z))
    refine ⟨_, Back.cons g b hU, ?_, ?_⟩
    · rw [LinearMap.comp_apply, State.run_cons, hx, State.y_step, g.back_fold (s.nn x) bx]
    · rw [LinearMap.comp_apply, State.run_cons, hy, State.y_step, g.back_fold (s.nn z) bz]

end Back
end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
/-! ## Narrow fibers -/

namespace Gate
variable (g h : Gate)

def Away : Prop := h.i ≠ g.i ∧ h.i ≠ g.j ∧ h.j ≠ g.i ∧ h.j ≠ g.j

lemma away_fold {x z : E} {r : ℝ} (ha : g.Away h) (he : x-z = r • g.dir) :
    h.fold x - h.fold z = r • g.dir := by
  have hi : x h.i = z h.i := sub_eq_zero.mp (by
    simpa [g.dir_out ha.1 ha.2.1] using congrFun he h.i)
  have hj : x h.j = z h.j := sub_eq_zero.mp (by
    simpa [g.dir_out ha.2.2.1 ha.2.2.2] using congrFun he h.j)
  have hd : h.delta x = h.delta z := by rw [delta,delta,hi,hj]
  rw [fold,fold,hd,add_sub_add_right_eq_sub,he]

inductive Hits (g : Gate) : List Gate → ℕ → Prop
  | nil : Hits g [] 0
  | yes {L : List Gate} {n : ℕ} : Hits g L n → Hits g (g::L) (n+1)
  | no {h : Gate} {L : List Gate} {n : ℕ} : g.Away h → Hits g L n → Hits g (h::L) n

namespace Hits
variable {g h : Gate} {L M : List Gate} {n k : ℕ}

lemma append (u : g.Hits L n) (v : g.Hits M k) : g.Hits (L++M) (n+k) := by
  induction u with
  | nil => simpa
  | yes _ ih => rw [List.cons_append, Nat.succ_add]; exact yes ih
  | no ha _ ih => exact no ha ih

lemma length_le (u : g.Hits L n) : n ≤ L.length := by
  induction u with
  | nil => simp
  | yes _ ih | no _ _ ih => simp only [List.length_cons]; omega

lemma itself (g : Gate) (n : ℕ) : g.Hits (List.replicate n g) n := by
  induction n with
  | zero => exact nil
  | succ n ih => rw [List.replicate_succ]; exact yes ih

lemma other (ha : g.Away h) (n : ℕ) : g.Hits (List.replicate n h) 0 := by
  induction n with
  | zero => exact nil
  | succ n ih => rw [List.replicate_succ]; exact no ha ih

lemma transport (u : g.Hits L n) (s : State) (x z : E) {t : ℝ}
    (h : s.y x - s.y z = t • g.dir) (h₀ : 0 ≤ s.saved x z)
    (h₁ : (s.run L).saved x z ≤ (s.run L).w^2 / 4) :
    ∃ v : ℝ, (s.run L).y x - (s.run L).y z = v • g.dir ∧
      3^n * |t| ≤ |v| + (3^n-1)/2 * (s.run L).w := by
  induction u generalizing s t with
  | nil => exact ⟨t,h,by simp⟩
  | @no r M n hr _ ih =>
    exact ih (s.step r) (g.away_fold r hr h) (h₀.trans (s.saved_mono r x z)) h₁
  | @yes M n _ ih =>
    rw [State.run_cons] at h₁ ⊢
    have hw := ((s.step g).run M).pos
    have bd : g.loss (s.y x) (s.y z) ≤ ((s.step g).run M).w := by
      have hd := ((s.step g).saved_run M x z).trans h₁
      have hmul := mul_le_mul_of_nonneg_right ((s.step g).w_run M) (g.loss_nn (s.y x) (s.y z))
      apply le_of_mul_le_mul_left _ hw
      linarith [s.save g x z, sq_nonneg ((s.step g).run M).w]
    obtain ⟨u,hu,hu'⟩ := g.spread (s.nn x) (s.nn z) h
    obtain ⟨v,hv,hv'⟩ := ih (s.step g) hu (h₀.trans (s.saved_mono g x z)) h₁
    refine ⟨v,hv,?_⟩
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left (hu'.trans (add_le_add_right bd |u|))
      (show 0 ≤ (3:ℝ)^n by positivity)]

lemma narrow (u : g.Hits L n) (s : State) {x z : E} (hx : x ∈ S) (hz : z ∈ S)
    {t : ℝ} (h : s.y x - s.y z = t • g.dir) (h₀ : 0 ≤ s.saved x z)
    (h₁ : (s.run L).saved x z ≤ (s.run L).w^2 / 4) :
    3^n * |t| ≤ 2 := by
  obtain ⟨v,hv,he⟩ := u.transport s x z h h₀ h₁
  have hu : |v| ≤ 1 := by
    have hv' : (s.run L).y x g.i - (s.run L).y z g.i = v := by simpa using congrFun hv g.i
    have h₁ := S_bounds ((s.run L).mem hx) g.i
    have h₂ := S_bounds ((s.run L).mem hz) g.i
    rw [abs_le]; constructor <;> linarith
  have hw := (s.run L).pos
  have hc := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num) u.length_le) hw.le).trans (s.w_len L)
  linarith [s.le]

end Hits
end Gate
end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
/-! ## Two independent sets of coordinates -/

def mask (A : Set Ix) (p : E) : E := A.indicator p

lemma mask_add (A : Set Ix) (p : E) : mask A p + mask Aᶜ p = p := by
  ext i
  by_cases h : i ∈ A <;> simp [mask, h]

lemma mask_nn (A : Set Ix) {p : E} (hp : 0 ≤ p) : 0 ≤ mask A p := by
  intro i
  change 0 ≤ _
  by_cases h : i ∈ A
  · simpa [mask,h] using (show 0 ≤ p i from hp i)
  · simp [mask, h]

namespace Gate
variable (g : Gate) (A : Set Ix)

def Respects := g.i ∈ A ↔ g.j ∈ A
def Outside := g.i ∉ A ∧ g.j ∉ A

lemma Outside.same {g : Gate} {A : Set Ix} (h : g.Outside A) {x z : E} {t : ℝ}
    (he : x-z = t • g.dir) : mask A x = mask A z := by
  ext i
  by_cases hi : i ∈ A
  · have a : i ≠ g.i := by rintro rfl; exact h.1 hi
    have b : i ≠ g.j := by rintro rfl; exact h.2 hi
    have f : x i = z i := sub_eq_zero.mp (by simpa [g.dir_out a b] using congrFun he i)
    simp [mask,hi,f]
  · simp [mask,hi]

lemma Respects.compl {g : Gate} {A : Set Ix} (h : g.Respects A) : g.Respects Aᶜ :=
  not_congr h

lemma masked (h : g.Respects A) (x : E) :
    g.fold (mask A x) = mask A (g.fold x) ∧
    g.fee x = g.fee (mask A x) + g.fee (mask Aᶜ x) := by
  constructor
  · ext i
    by_cases ha : g.i ∈ A
    · have hb := h.mp ha
      by_cases hc : i ∈ A
      · simp [fold,delta,mask,ha,hb,hc]
      · have hi : i ≠ g.i := fun he => hc (he.symm ▸ ha)
        have hj : i ≠ g.j := fun he => hc (he.symm ▸ hb)
        simp [g.fold_out hi hj,mask,hc]
    · have hb : g.j ∉ A := mt h.mpr ha
      by_cases hc : i ∈ A
      · have hi : i ≠ g.i := by rintro rfl; exact ha hc
        have hj : i ≠ g.j := by rintro rfl; exact hb hc
        simp [g.fold_out hi hj,mask,hc]
      · simp [fold,delta,mask,ha,hb,hc]
  · by_cases ha : g.i ∈ A
    · simp [fee,mask,ha,h.mp ha]
    · simp [fee,mask,ha,mt h.mpr ha]

end Gate

lemma cost_partition {s : State} {U : MapE} (hc : s.Chart U) (A : Set Ix)
    (L : List Gate) (hr : ∀ g ∈ L, g.Respects A) (p : E) (hp : 0 ≤ p) :
    (s.run L).cost (U p) =
      (s.run L).cost (U (mask A p)) + (s.run L).cost (U (mask Aᶜ p)) := by
  have aux (t : State) (M : List Gate) (hM : ∀ g ∈ M, g.Respects A)
      (a : t.y (U (mask A p)) = mask A (t.y (U p)))
      (b : t.y (U (mask Aᶜ p)) = mask Aᶜ (t.y (U p)))
      (c : t.cost (U p) = t.cost (U (mask A p)) + t.cost (U (mask Aᶜ p))) :
      (t.run M).cost (U p) =
        (t.run M).cost (U (mask A p)) + (t.run M).cost (U (mask Aᶜ p)) := by
    induction M generalizing t with
    | nil => exact c
    | cons g M ih =>
      have h := hM g List.mem_cons_self
      have hg := g.masked A h (t.y (U p))
      apply ih (t.step g) (fun j hj => hM j (List.mem_cons_of_mem _ hj))
      · rw [State.y_step,a,hg.1,State.y_step]
      · rw [State.y_step,b,(g.masked Aᶜ h.compl _).1,State.y_step]
      · simp only [State.cost_step,a,b,c,hg.2]
        ring
  refine aux s L hr ?_ ?_ ?_
  · rw [hc.1 _ (mask_nn _ hp), hc.1 _ hp]
  · rw [hc.1 _ (mask_nn _ hp), hc.1 _ hp]
  · simpa only [mask_add] using hc.2 _ _ (mask_nn A hp) (mask_nn Aᶜ hp)

end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
/-! ## One scale of the construction

Use a single gentle fold, and arbitrarily fine folds on the three
disjoint pairs of a group not touched by the gentle fold. -/

abbrev Tag := Fin 3

def duo (a b : Tag) : Gate :=
  ⟨(a,b,false),(a,b,true),by simp⟩

def face (a b : Tag) : Set Ix := {i | i.1 = a ∧ i.2.1 = b}

lemma duo_respects (a b c d : Tag) : (duo a b).Respects (face c d) := Iff.rfl

lemma duo_away {a b c : Tag} (h : b ≠ c) : (duo a b).Away (duo a c) := by
  simp [Gate.Away,duo,h.symm]

structure Move where
  group : Tag
  small : Gate
  fst : small.i.1 ≠ group
  snd : small.j.1 ≠ group

namespace Move

variable (m : Move)

def many (k : ℕ) : List Gate :=
  List.replicate k (duo m.group 0) ++ List.replicate k (duo m.group 1) ++
  List.replicate k (duo m.group 2)

def block (k : ℕ) := m.small :: m.many k

lemma all_many {k : ℕ} {g : Gate} (hg : g ∈ m.many k) :
    ∃ i, g = duo m.group i := by
  simp only [many,List.mem_append,List.mem_replicate] at hg
  rcases hg with ((⟨_,h⟩|⟨_,h⟩)|⟨_,h⟩)
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

lemma hits (b : Tag) (k : ℕ) : (duo m.group b).Hits (m.block k) k := by
  have h : (duo m.group b).Away m.small :=
    ⟨fun he => m.fst (congrArg Prod.fst he), fun he => m.fst (congrArg Prod.fst he),
     fun he => m.snd (congrArg Prod.fst he), fun he => m.snd (congrArg Prod.fst he)⟩
  apply Gate.Hits.no h
  have a (i j : Tag) (hne : i ≠ j) := Gate.Hits.other (duo_away (a := m.group) hne) k
  have r (i : Tag) := Gate.Hits.itself (duo m.group i) k
  unfold many
  rcases (show ∀ i : Tag, i = 0 ∨ i = 1 ∨ i = 2 by decide) b with rfl|rfl|rfl
  · simpa only [Nat.add_zero] using (((r 0).append (a 0 1 (by decide))).append (a 0 2 (by decide)))
  · simpa only [Nat.zero_add,Nat.add_zero] using
      (((a 1 0 (by decide)).append (r 1)).append (a 1 2 (by decide)))
  · simpa only [Nat.zero_add] using
      (((a 2 0 (by decide)).append (a 2 1 (by decide))).append (r 2))

lemma split (m' : Move) (k k' : ℕ) :
    ∃ (A : Set Ix) (b c : Tag),
      (∀ g ∈ m.block k ++ m'.block k', g.Respects A) ∧
      (duo m.group b).Outside A ∧ (duo m.group c).Outside Aᶜ := by
  have free : ∃ i : Tag, i ≠ m'.small.i.2.1 ∧ i ≠ m'.small.j.2.1 := by
    exact (show ∀ x y : Fin 3, ∃ i, i ≠ x ∧ i ≠ y by decide) _ _
  obtain ⟨c,hi,hj⟩ := free
  obtain ⟨b,hb⟩ := exists_ne c
  refine ⟨face m.group c,b,c, ?_, by simp [Gate.Outside,duo,face,hb],
    by simp [Gate.Outside,duo,face]⟩
  intro g hg
  simp only [block, List.mem_append,List.mem_cons] at hg
  rcases hg with ((rfl|h)|(rfl|h))
  · simp [Gate.Respects,face,m.fst,m.snd]
  · obtain ⟨i,rfl⟩ := m.all_many h
    exact duo_respects ..
  · simp [Gate.Respects,face,hi.symm,hj.symm]
  · obtain ⟨i,rfl⟩ := m'.all_many h
    exact duo_respects ..

end Move
end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
/-! ## Oscillation on inverse branches -/

def RangeOn (l : Form) (a b : ℝ) := ∀ i, l (e i) ∈ Icc a b

def Ends (l : Form) (a b δ : ℝ) (i j : Ix) :=
  l (e i) ≤ a+δ ∧ b-δ ≤ l (e j)

variable {a b δ : ℝ} {l : Form} {i j : Ix} {U : MapE} {L : List Gate}

lemma Ends.widen (h : Ends l a b δ i j) {δ' : ℝ} (he : δ ≤ δ') : Ends l a b δ' i j :=
  ⟨h.1.trans (by linarith), le_trans (by linarith) h.2⟩

lemma RangeOn.back (hr : RangeOn l a b) (h : Back L U) : RangeOn (l.comp U) a b :=
  fun i => eval_bounds l hr (h.mem (e_mem i))

lemma RangeOn.scaled (hr : RangeOn l a b) {p : E} (hp : 0 ≤ p) :
    mass p * a ≤ l p ∧ l p ≤ mass p * b := by
  have h : l p = ∑ i, p i * l (e i) := by
    conv => lhs; rw [← expand p, map_sum]
    simp
  rw [h,mass_eq,Finset.sum_mul, Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i).1 (hp i),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i).2 (hp i)⟩

namespace Gate
variable (g : Gate) (t : Turn)

lemma one : Back [g] (g.back t) := Back.cons g t Back.nil

lemma near_back (hr : RangeOn l a b) (he : Ends (l.comp (g.back t)) a b δ i j) :
    Ends l a b (3*δ) i j := by
  have h (x : Ix) : 0 ≤ (3:ℝ) • g.back t (e x) - e x :=
    sub_nonneg.mpr (show e x ≤ (3:ℝ) • g.back t (e x) from g.back_keep t (e_mem x).1)
  have z (x : Ix) := hr.scaled (h x)
  simp only [map_sub,map_smul,smul_eq_mul,mass_back,(e_mem _).2] at z
  simp only [Ends, LinearMap.comp_apply] at he
  exact ⟨by linarith [(z i).1], by linarith [(z j).2]⟩

lemma shorten (hr : RangeOn l a b) (he : Ends (l.comp (g.back t)) a b δ g.i g.j) :
    b - a ≤ 3*δ := by
  have hi := hr g.i
  have hj := hr g.j
  simp only [mem_Icc] at hi hj
  simp only [Ends, LinearMap.comp_apply, back_eq, map_add, map_smul, dir, map_sub, smul_eq_mul] at he
  have eq₁ : e g.i g.i = 1 := by simp [e]
  have eq₂ : e g.j g.j = 1 := by simp [e]
  have eq₃ : e g.i g.j = 0 := by simp [e,g.ne.symm]
  have eq₄ : e g.j g.i = 0 := by simp [e,g.ne]
  cases t <;> simp only [shift,LinearMap.smul_apply,LinearMap.proj_apply,LinearMap.sub_apply,
    smul_eq_mul,eq₁,eq₂,eq₃,eq₄] at he <;> linarith

lemma back_fix (hi : i ≠ g.i) (hj : i ≠ g.j) : g.back t (e i) = e i := by
  have h : g.shift t (e i) = 0 := by cases t <;> simp [shift,e,hi.symm,hj.symm]
  simp [back_eq,h]

lemma vertex_source (k : Ix) (hk : g.i.1 = g.j.1) (l : Form) :
    (∃ u : Ix, u.1 = k.1 ∧ l (e u) ≤ l (g.back t (e k))) ∧
    (∃ u : Ix, u.1 = k.1 ∧ l (g.back t (e k)) ≤ l (e u)) := by
  by_cases h : k = g.i ∨ k = g.j
  · have hg : g.i.1 = k.1 := by rcases h with rfl|rfl; exact rfl; exact hk
    have hu : l (g.back t (e k)) ∈ Icc (min (l (e g.i)) (l (e g.j))) (max (l (e g.i)) (l (e g.j))) := by
      have eq₁ : e g.i g.i = 1 := by simp [e]
      have eq₂ : e g.j g.j = 1 := by simp [e]
      have eq₃ : e g.i g.j = 0 := by simp [e,g.ne.symm]
      have eq₄ : e g.j g.i = 0 := by simp [e,g.ne]
      have h₁ := min_le_left (l (e g.i)) (l (e g.j))
      have h₂ := min_le_right (l (e g.i)) (l (e g.j))
      have h₃ := le_max_left (l (e g.i)) (l (e g.j))
      have h₄ := le_max_right (l (e g.i)) (l (e g.j))
      rw [back_eq,map_add,map_smul,smul_eq_mul,dir,map_sub]
      rcases h with rfl|rfl <;> cases t <;>
        simp only [shift,LinearMap.smul_apply,LinearMap.proj_apply,LinearMap.sub_apply,
          smul_eq_mul,eq₁,eq₂,eq₃,eq₄,mem_Icc] <;> constructor <;> linarith
    exact ⟨(min_le_iff.mp hu.1).elim (fun h => ⟨_,hg,h⟩) (fun h => ⟨_, hk.symm.trans hg,h⟩),
      (le_max_iff.mp hu.2).elim (fun h => ⟨_,hg,h⟩) (fun h => ⟨_, hk.symm.trans hg,h⟩)⟩
  · rw [g.back_fix t (not_or.mp h).1 (not_or.mp h).2]
    exact ⟨⟨_,rfl,le_rfl⟩,⟨_,rfl,le_rfl⟩⟩

end Gate
end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
variable {a b δ : ℝ} {l : Form} {i j : Ix} {U : MapE} {L : List Gate}

def Stays (c : Tag) (i u : Ix) := u.1 = i.1 ∧ (i.1 ≠ c → u = i)

lemma Gate.pull_ends {g : Gate} {t : Turn} {c : Tag}
    (hg : g.i.1 = c ∧ g.j.1 = c) (he : Ends (l.comp (g.back t)) a b δ i j) :
    ∃ u v, Stays c i u ∧ Stays c j v ∧ Ends l a b δ u v := by
  have h (p : Ix) : (∃ u, Stays c p u ∧ l (e u) ≤ l (g.back t (e p))) ∧
      (∃ u, Stays c p u ∧ l (g.back t (e p)) ≤ l (e u)) := by
    by_cases hp : p.1 = c
    · obtain ⟨⟨u,hu,h₁⟩,⟨v,hv,h₂⟩⟩ := g.vertex_source t p (hg.1.trans hg.2.symm) l
      exact ⟨⟨u,⟨hu,fun hh => (hh hp).elim⟩,h₁⟩, ⟨v,⟨hv,fun hh => (hh hp).elim⟩,h₂⟩⟩
    · rw [g.back_fix t (show p ≠ g.i by rintro rfl; exact hp hg.1)
        (show p ≠ g.j by rintro rfl; exact hp hg.2)]
      exact ⟨⟨p,⟨rfl,fun _ => rfl⟩,le_rfl⟩,⟨p,⟨rfl,fun _ => rfl⟩,le_rfl⟩⟩
  obtain ⟨u,hu,h₁⟩ := (h i).1
  obtain ⟨v,hv,h₂⟩ := (h j).2
  exact ⟨u,v,hu,hv,h₁.trans he.1,he.2.trans h₂⟩

lemma Back.pull_ends {c : Tag} (h : Back L U)
    (hg : ∀ g ∈ L, g.i.1 = c ∧ g.j.1 = c)
    (he : Ends (l.comp U) a b δ i j) :
    ∃ u v, Stays c i u ∧ Stays c j v ∧ Ends l a b δ u v := by
  induction h generalizing l with
  | nil => exact ⟨i,j,⟨rfl,fun _ => rfl⟩,⟨rfl,fun _ => rfl⟩,he⟩
  | cons g t h ih =>
    obtain ⟨u,v,hu,hv,huv⟩ := ih (l := l.comp (g.back t))
      (fun r hr => hg r (List.mem_cons_of_mem _ hr)) he
    obtain ⟨u',v',hu',hv',huv'⟩ := Gate.pull_ends (hg g List.mem_cons_self) huv
    exact ⟨u',v',⟨hu'.1.trans hu.1,fun hi => (hu'.2 (hu.1.symm ▸ hi)).trans (hu.2 hi)⟩,
      ⟨hv'.1.trans hv.1,fun hj => (hv'.2 (hv.1.symm ▸ hj)).trans (hv.2 hj)⟩,huv'⟩

lemma Move.pull {m : Move} {k : ℕ} (h : Back (m.block k) U)
    (hr : RangeOn l a b) (he : Ends (l.comp U) a b δ i j) :
    ∃ u v, Stays m.group i u ∧ Stays m.group j v ∧ Ends l a b (3*δ) u v ∧
      ((m.small.i = u ∧ m.small.j = v) → b-a ≤ 3*δ) := by
  unfold Move.block at h
  cases h with
  | cons _ t h =>
    have ha (g : Gate) (hg : g ∈ m.many k) : g.i.1 = m.group ∧ g.j.1 = m.group := by
      obtain ⟨w,rfl⟩ := m.all_many hg
      exact ⟨rfl,rfl⟩
    obtain ⟨u,v,hu,hv,he'⟩ := h.pull_ends (l := l.comp (m.small.back t)) ha he
    refine ⟨u,v,hu,hv,m.small.near_back t hr he',?_⟩
    rintro ⟨rfl,rfl⟩
    exact m.small.shorten t hr he'

/-- A finite schedule with arbitrary choices of the three fine resolutions
at its successive scales. -/
inductive Plays : List Move → List Gate → Prop
  | nil : Plays [] []
  | cons {R : List Move} {L : List Gate} (m : Move) (k : ℕ) :
      Plays R L → Plays (m::R) (m.block k ++ L)

namespace Plays
variable {R P : List Move} {M : List Gate}

lemma split (h : Plays (R++P) L) :
    ∃ L₁ L₂, Plays R L₁ ∧ Plays P L₂ ∧ L = L₁ ++ L₂ := by
  induction R generalizing L with
  | nil => exact ⟨[],L,nil,h,rfl⟩
  | cons m R ih =>
    rw [List.cons_append] at h
    cases h with
    | cons _ k h =>
      obtain ⟨L₁,L₂,h₁,h₂,rfl⟩ := ih h
      exact ⟨_,_,cons m k h₁,h₂,(List.append_assoc ..).symm⟩

lemma pull (h : Plays R L) (hu : Back L U) (hr : RangeOn l a b)
    (he : Ends (l.comp U) a b δ i j) :
    ∃ u v : Ix, u.1 = i.1 ∧ v.1 = j.1 ∧ Ends l a b (3^R.length * δ) u v := by
  induction h generalizing U l with
  | nil => cases hu; exact ⟨i,j,rfl,rfl,by simpa using he⟩
  | cons m k h ih =>
    obtain ⟨A,B,hA,hB,rfl⟩ := hu.split
    obtain ⟨u,v,hu,hv,h₁⟩ := ih hB (hr.back hA) he
    obtain ⟨u',v',hu',hv',h₂,_⟩ := Move.pull hA hr h₁
    rw [List.length_cons,pow_succ',mul_assoc]
    exact ⟨u',v',hu'.1.trans hu,hv'.1.trans hv,h₂⟩

lemma phase (h : Plays R L) (hu : Back L U) (hr : RangeOn l a b)
    (he : Ends (l.comp U) a b δ i j) (hd : 0 ≤ δ)
    (ho : ∀ m ∈ R, i.1 ≠ m.group ∧ j.1 ≠ m.group) :
    Ends l a b (3^R.length * δ) i j ∧
      ((∃ m ∈ R, m.small.i = i ∧ m.small.j = j) → b-a ≤ 3^R.length * δ) := by
  induction h generalizing U l with
  | nil =>
    cases hu
    exact ⟨by simpa using he,by simp⟩
  | cons m k h ih =>
    obtain ⟨A,B,hA,hB,rfl⟩ := hu.split
    obtain ⟨h₁,h₂⟩ := ih hB (hr.back hA) he (fun m' hm => ho _ (List.mem_cons_of_mem _ hm))
    obtain ⟨u,v,hu,hv,h₃,h₄⟩ := Move.pull hA hr h₁
    obtain ⟨hi,hj⟩ := ho m List.mem_cons_self
    have := hu.2 hi
    subst u
    have := hv.2 hj
    subst v
    rw [List.length_cons,pow_succ',mul_assoc]
    refine ⟨h₃,?_⟩
    rintro ⟨m',hm',h'⟩
    rcases List.mem_cons.mp hm' with rfl|hm
    · exact h₄ h'
    · exact (h₂ ⟨m',hm,h'⟩).trans (by
        apply le_mul_of_one_le_left (by positivity) (by norm_num))

end Plays

end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
instance : Finite Move := by
  refine Finite.of_injective (fun m : Move => (m.group,m.small.i,m.small.j)) ?_
  rintro ⟨a,⟨i,j,h⟩,_,_⟩ ⟨b,⟨i',j',h'⟩,_,_⟩ he
  simp only [Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl,rfl⟩
  rfl

def phaseAt (c : Tag) : List Move := by
  classical
  letI := Fintype.ofFinite Move
  exact (Finset.univ.filter fun m : Move => m.group = c).toList

lemma in_phase {c : Tag} {m : Move} : m ∈ phaseAt c ↔ m.group = c := by
  simp [phaseAt]

def cycle := phaseAt 0 ++ phaseAt 1 ++ phaseAt 2

lemma split_cycle (c : Tag) : ∃ R P, cycle = R ++ (phaseAt c ++ P) := by
  rcases (show ∀ i : Tag, i = 0 ∨ i = 1 ∨ i = 2 by decide) c with rfl|rfl|rfl
  · exact ⟨[],phaseAt 1 ++ phaseAt 2,by simp [cycle]⟩
  · exact ⟨phaseAt 0,phaseAt 2,by simp [cycle]⟩
  · exact ⟨phaseAt 0 ++ phaseAt 1,[],by simp [cycle]⟩

lemma pair_member (c : Tag) (i j : Ix) (hi : i.1 ≠ c) (hj : j.1 ≠ c) (hne : i ≠ j) :
    ∃ m ∈ phaseAt c, m.small.i = i ∧ m.small.j = j :=
  ⟨⟨c,⟨i,j,hne⟩,hi,hj⟩,in_phase.mpr rfl,rfl,rfl⟩

lemma cycle_pos : 0 < cycle.length := by
  obtain ⟨m,h,_⟩ := pair_member 0 (1,0,false) (1,0,true) (by decide) (by decide) (by decide)
  exact List.length_pos_of_mem (show m ∈ cycle by simp [cycle,h])

variable {U : MapE} {L : List Gate} {a b δ : ℝ} {l : Form}

lemma cycle_gap (h : Plays cycle L) (hu : Back L U) (hr : RangeOn l a b)
    {i j : Ix} (he : Ends (l.comp U) a b δ i j) (hd : 0 ≤ δ) :
    b-a ≤ 2 * (3:ℝ)^cycle.length * δ := by
  obtain ⟨c,hi,hj⟩ := (show ∀ x y : Tag, ∃ c : Tag, x ≠ c ∧ y ≠ c by decide) i.1 j.1
  obtain ⟨R,P,hcy⟩ := split_cycle c
  rw [hcy] at h
  obtain ⟨A,M,hA,hM,rfl⟩ := h.split
  obtain ⟨B,C,hB,hC,rfl⟩ := hM.split
  obtain ⟨V,W,hV,hW,rfl⟩ := hu.split
  obtain ⟨X,Y,hX,hY,rfl⟩ := hW.split
  obtain ⟨u,v,hui,hvj,h₁⟩ := hC.pull hY ((hr.back hV).back hX) he
  have hop : ∀ m ∈ phaseAt c, u.1 ≠ m.group ∧ v.1 ≠ m.group := by
    intro m hm
    rw [in_phase.mp hm,hui,hvj]; exact ⟨hi,hj⟩
  have ht : 0 ≤ 3^P.length * δ := by positivity
  have hp : b-a ≤ 2 * 3^(phaseAt c).length * (3^P.length * δ) := by
    by_cases huv : u = v
    · subst v
      have hh : b-a ≤ 2*(3^P.length * δ) := by linarith [h₁.1,h₁.2]
      exact hh.trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left ht (one_le_pow₀ (show (1:ℝ) ≤ 3 by norm_num))) (by norm_num))
    · have q := (hB.phase hX (hr.back hV) h₁ ht hop).2
        (pair_member c u v (by rwa [hui]) (by rwa [hvj]) huv)
      rw [mul_assoc]
      exact q.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  rw [← mul_assoc, mul_assoc (2:ℝ), ← pow_add] at hp
  rw [hcy,List.length_append,List.length_append]
  exact hp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (Nat.le_add_left _ _)) (by norm_num)) hd)

def ratio : ℝ := 1 - (4 * 3^cycle.length : ℝ)⁻¹

lemma ratio_mem : ratio ∈ Ioo (0:ℝ) 1 := by
  have he : (1:ℝ) < 4 * 3^cycle.length := by
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 3 by norm_num) (n := cycle.length)]
  constructor
  · exact sub_pos.mpr (inv_lt_one_of_one_lt₀ he)
  · exact sub_lt_self _ (by positivity)

lemma contract (h : Plays cycle L) (hu : Back L U) (hr : RangeOn l a b) (hab : a ≤ b) :
    ∃ a' b', RangeOn (l.comp U) a' b' ∧ a' ≤ b' ∧ b'-a' = ratio * (b-a) := by
  rcases hab.eq_or_lt with rfl|hlt
  · exact ⟨_,_,hr.back hu, le_rfl,by ring⟩
  let d := (4 * 3^cycle.length : ℝ)⁻¹ * (b-a)
  have hd : 0 ≤ d := mul_nonneg (by positivity) (sub_nonneg.mpr hlt.le)
  have small : b - (a+d) = ratio * (b-a) := by unfold d ratio; ring
  have hpos := mul_nonneg ratio_mem.1.le (sub_nonneg.mpr hlt.le)
  by_cases hi : ∃ i, l (U (e i)) ≤ a+d
  · obtain ⟨i,hi⟩ := hi
    refine ⟨a,b-d,fun j => ⟨(hr.back hu j).1,?_⟩, by linarith, by linarith⟩
    by_contra! hj
    have hgap := cycle_gap h hu hr (i := i) (j := j) ⟨hi,hj.le⟩ hd
    have eq : 2 * 3^cycle.length * d = (b-a)/2 := by
      unfold d
      have hp : (3:ℝ)^cycle.length ≠ 0 := by positivity
      field_simp
      ring
    linarith
  · push Not at hi
    exact ⟨a+d,b,fun j => ⟨(hi j).le,(hr.back hu j).2⟩,by linarith,small⟩

def loops : ℕ → List Move
  | 0 => []
  | n+1 => cycle ++ loops n

lemma loops_trap {n : ℕ} (h : Plays (loops n) L) (hu : Back L U)
    (hr : RangeOn l a b) (hab : a ≤ b) :
    ∃ a' b', RangeOn (l.comp U) a' b' ∧ b'-a' = ratio^n * (b-a) := by
  induction n generalizing l a b L U with
  | zero =>
    rw [loops] at h
    cases h; cases hu
    exact ⟨a,b,hr,by ring⟩
  | succ n ih =>
    rw [loops] at h
    obtain ⟨A,B,hA,hB,rfl⟩ := h.split
    obtain ⟨V,W,hV,hW,rfl⟩ := hu.split
    obtain ⟨c,d,hcd,hc,he⟩ := contract hA hV hr hab
    obtain ⟨p,q,hp,hq⟩ := ih hB hW hcd hc
    exact ⟨p,q,hp,by rw [hq,he,pow_succ]; ring⟩
end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
/-! ## A periodic schedule with freely chosen resolutions -/

def moveAt (n : ℕ) := cycle[n % cycle.length]'(Nat.mod_lt _ cycle_pos)

lemma period_word (n : ℕ) :
    (List.range (cycle.length*n)).map moveAt = loops n := by
  induction n with
  | zero => simp [loops]
  | succ n ih =>
    have tail (i : ℕ) : moveAt (cycle.length + i) = moveAt i := by
      unfold moveAt; simp
    have hh : (List.range cycle.length).map moveAt = cycle := by
      refine List.ext_getElem (by simp) ?_
      intro i hi hi'
      simp only [List.getElem_map,List.getElem_range,moveAt,Nat.mod_eq_of_lt hi']
    rw [Nat.mul_succ,Nat.add_comm,List.range_add,List.map_append,List.map_map,hh,loops]
    simp only [Function.comp_def,tail,ih]

lemma Plays.append {R P : List Move} {L M : List Gate} (h : Plays R L) (k : Plays P M) :
    Plays (R++P) (L++M) := by
  induction h with
  | nil => exact k
  | cons m n _ ih =>
    rw [List.cons_append,List.append_assoc]; exact Plays.cons m n ih

structure Plan where
  choose : ℕ → List Gate → ℕ

namespace Plan
variable (p : Plan)

def past : ℕ → List Gate
  | 0 => []
  | n+1 => past n ++ (moveAt n).block (p.choose n (past n))

def depth (n : ℕ) := p.choose n (p.past n)
def block (n : ℕ) := (moveAt n).block (p.depth n)
def st (n : ℕ) := init.run (p.past n)

@[simp] lemma past_zero : p.past 0 = [] := rfl
lemma past_succ (n : ℕ) : p.past (n+1) = p.past n ++ p.block n := by rw [past]; rfl
@[simp] lemma st_zero : p.st 0 = init := rfl
lemma st_succ (n : ℕ) : p.st (n+1) = (p.st n).run (p.block n) := by
  rw [st,past_succ,State.run_append]; rfl

lemma played (n : ℕ) : Plays ((List.range n).map moveAt) (p.past n) := by
  induction n with
  | zero => exact Plays.nil
  | succ n ih =>
    rw [List.range_succ,List.map_append,past_succ]
    apply Plays.append ih
    simpa [block] using (Plays.cons (moveAt n) (p.depth n) Plays.nil)

lemma played_cycles (n : ℕ) : Plays (loops n) (p.past (cycle.length*n)) := by
  rw [← period_word]
  exact p.played _

lemma saved_nonneg (n : ℕ) (x z : E) : 0 ≤ (p.st n).saved x z :=
  (init_saved _ _).trans (init.saved_run (p.past n) x z)

lemma saved_mono (x z : E) : Monotone (fun n => (p.st n).saved x z) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [st_succ]; exact State.saved_run ..

lemma cost_mono (x : E) : Monotone (fun n => (p.st n).cost x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [st_succ]; exact State.cost_run ..

lemma top_anti (x : E) : Antitone (fun n => (p.st n).top x) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [st_succ]; exact State.top_run ..

lemma decay (n : ℕ) : (p.st (n+1)).w ≤ (p.st n).w / 2 := by
  rw [st_succ,block,Move.block, State.run_cons]
  apply (State.w_run ..).trans
  linarith [(p.st n).w_shrink (moveAt n).small, ((p.st n).step (moveAt n).small).pos]

lemma vanish : Tendsto (fun n => (p.st n).w) atTop (nhds 0) := by
  have bd (n : ℕ) : (p.st n).w ≤ (1/2:ℝ)^n := by
    induction n with
    | zero => rw [pow_zero]; exact (p.st 0).le
    | succ n ih => rw [pow_succ]; linarith [p.decay n]
  exact squeeze_zero (fun i => (p.st i).pos.le) bd
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

lemma proportional {x z : E} (hz : ∀ n, (p.st n).saved x z ≤ 0) :
    mag z • |x| = mag x • |z| := by
  ext i
  let l : Form := LinearMap.proj i
  have hr : RangeOn l 0 1 := fun j => S_bounds (e_mem j) i
  have h (n : ℕ) : abs (mag z * |x i| - mag x * |z i|) ≤ ratio^n * (mag x * mag z) := by
    let t := p.st (cycle.length*n)
    obtain ⟨U,hU,hu,hv⟩ := Back.exists_common init (p.past (cycle.length*n)) x z
      ((hz _).trans (init_saved _ _))
    obtain ⟨a,b,h₁,h₂⟩ := loops_trap (p.played_cycles n) hU hr zero_le_one
    have f (u : E) (he : U (t.y u) = |u|) :
        mag u * a ≤ |u i| ∧ |u i| ≤ mag u * b := by
      have hh := h₁.scaled (t.nn u)
      rw [LinearMap.comp_apply,he,t.total] at hh
      exact hh
    have xa := mul_le_mul_of_nonneg_left (f x hu).1 (mag_nn z)
    have xb := mul_le_mul_of_nonneg_left (f x hu).2 (mag_nn z)
    have za := mul_le_mul_of_nonneg_left (f z hv).1 (mag_nn x)
    have zb := mul_le_mul_of_nonneg_left (f z hv).2 (mag_nn x)
    rw [sub_zero,mul_one] at h₂
    rw [← h₂, abs_le]; constructor <;> linarith
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    ratio_mem.1.le ratio_mem.2).mul_const (mag x * mag z)
  rw [zero_mul] at ht
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds ht h))

end Plan
end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
/-! ## The limiting gauge -/

lemma mag_bound (x : E) : mag x ≤ (Fintype.card Ix : ℝ) * ‖x‖ := by
  have h (i : Ix) : |x| i ≤ ‖x‖ := by
    change |x i| ≤ ‖x‖
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
  rw [mag,mass_eq]
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

lemma norm_le_mag (x : E) : ‖x‖ ≤ mag x := by
  refine (pi_norm_le_iff_of_nonneg (mag_nn x)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact le_mass (abs_nonneg x) i

lemma zero_mag {x : E} (h : mag x ≤ 0) : x = 0 :=
  norm_le_zero_iff.mp ((norm_le_mag x).trans h)

lemma State.abs_run (L : List Gate) (x : E) : (init.run L).cost |x| = (init.run L).cost x := by
  have aux (s : State) (h : s.y |x| = s.y x) (he : s.cost |x| = s.cost x) :
      (s.run L).cost |x| = (s.run L).cost x := by
    induction L generalizing s with
    | nil => exact he
    | cons g L ih =>
      apply ih (s.step g)
      · rw [y_step,y_step,h]
      · rw [cost_step,cost_step,h,he]
  exact aux init (abs_abs x) (congrArg mass (abs_abs x))

namespace Plan
variable (p : Plan) (x z : E)

def F := ⨆ n, (p.st n).cost x

lemma above (n : ℕ) : (p.st n).cost x ≤ init.top x :=
  ((p.st n).cost_le_top x).trans (init.top_run _ x)

lemma tends : Tendsto (fun n => (p.st n).cost x) atTop (nhds (p.F x)) :=
  tendsto_atTop_ciSup (p.cost_mono x) ⟨init.top x,forall_mem_range.mpr (p.above x)⟩

lemma cost_le (n : ℕ) : (p.st n).cost x ≤ p.F x :=
  ge_of_tendsto (p.tends x) ((eventually_ge_atTop n).mono fun _ h => p.cost_mono x h)

lemma le_top (n : ℕ) : p.F x ≤ (p.st n).top x :=
  le_of_tendsto (p.tends x) ((eventually_ge_atTop n).mono fun k h =>
    ((p.st k).cost_le_top x).trans (p.top_anti x h))

lemma lower : mag x ≤ p.F x := p.cost_le x 0
lemma upper : p.F x ≤ 2 * mag x := by
  have h := p.le_top x 0
  change p.F x ≤ mag x + 1^2/100 * mag x at h
  linarith [mag_nn x]

lemma nn : 0 ≤ p.F x := (mag_nn x).trans (p.lower x)

lemma hom {c : ℝ} (hc : 0 ≤ c) : p.F (c • x) = c * p.F x := by
  apply tendsto_nhds_unique (p.tends _)
  exact ((p.tends x).const_mul c).congr' (Eventually.of_forall fun n => ((p.st n).hom hc x).symm)

@[simp] lemma at_zero : p.F 0 = 0 := by simpa using p.hom 0 (le_refl (0:ℝ))

lemma abs_F : p.F |x| = p.F x := by
  unfold F st
  simp only [State.abs_run]

lemma saved_bound (n : ℕ) : (p.st n).saved x z ≤ p.F x + p.F z - p.F (x+z) := by
  apply ge_of_tendsto (((p.tends x).add (p.tends z)).sub (p.tends (x+z)))
  exact (eventually_ge_atTop n).mono fun k h =>
    (p.saved_mono x z h).trans ((p.st k).saved_le x z)

lemma subadd : p.F (x+z) ≤ p.F x + p.F z :=
  sub_nonneg.mp ((p.saved_nonneg 0 x z).trans (p.saved_bound x z 0))

lemma cont : Continuous p.F := by
  let C : NNReal := 2 * Fintype.card Ix
  suffices LipschitzWith C p.F from this.continuous
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro u v
  have bound (y w : E) : p.F y - p.F w ≤ (C : ℝ) * ‖y-w‖ := by
    have h := p.subadd (y-w) w
    rw [sub_add_cancel] at h
    simp only [C,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast]
    linarith [p.upper (y-w), mag_bound (y-w)]
  rw [Real.norm_eq_abs, abs_le]
  have h := bound v u
  rw [norm_sub_rev] at h
  exact ⟨by linarith,bound _ _⟩

lemma exact_coords {x z : E} (he : p.F (x+z) = p.F x + p.F z) (i : Ix) :
    |x i| + |z i| = |x i+z i| := by
  have hs := p.saved_bound x z 0
  rw [he,st_zero] at hs
  have h := init_control x z
  have hn : 0 ≤ |x| + |z| - |x+z| := sub_nonneg.mpr (abs_add_le ..)
  have hb := le_mass hn i
  rw [map_sub,map_add] at hb
  change |x i| + |z i| - |x i+z i| ≤ mag x + mag z - mag (x+z) at hb
  linarith [abs_add_le (x i) (z i)]

lemma equality {x z : E} (he : p.F (x+z) = p.F x + p.F z) :
    p.F z • x = p.F x • z := by
  have hp := p.proportional (x := x) (z := z) (fun n => by
    have h := p.saved_bound x z n; rw [he] at h; linarith)
  have hmag : mag z • x = mag x • z := by
    ext i
    have h : mag z * |x i| = mag x * |z i| := congrFun hp i
    change mag z * x i = mag x * z i
    have k := p.exact_coords he i
    rcases le_total 0 (x i+z i) with ha|ha
    · rw [abs_of_nonneg ha] at k
      have hx : |x i| = x i := by linarith [le_abs_self (x i), le_abs_self (z i)]
      have hz : |z i| = z i := by linarith [le_abs_self (x i), le_abs_self (z i)]
      rwa [hx,hz] at h
    · rw [abs_of_nonpos ha] at k
      have hx : |x i| = -x i := by linarith [neg_le_abs (x i), neg_le_abs (z i)]
      have hz : |z i| = -z i := by linarith [neg_le_abs (x i), neg_le_abs (z i)]
      rw [hx,hz] at h; linarith
  rcases (mag_nn x).eq_or_lt with hx|hx
  · rw [zero_mag hx.ge,at_zero,zero_smul,smul_zero]
  have h := congrArg p.F hmag
  rw [p.hom x (mag_nn z), p.hom z (mag_nn x)] at h
  apply (smul_right_injective E hx.ne')
  dsimp only
  rw [← mul_smul, ← h, mul_comm, mul_smul, hmag]
  exact smul_comm _ _ _

end Plan
end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
open MeasureTheory Module
open scoped ENNReal

abbrev Surface := (Measure.hausdorffMeasure 17 : Measure E)
def area (A : Set E) : ℝ := Surface.real A
abbrev ker := LinearMap.ker mass
def ctr : E := fun _ => 1/18

lemma mass_ctr : mass ctr = 1 := by
  norm_num [mass_eq,ctr,Ix]

lemma dim_ker : finrank ℝ ker = 17 := by
  have hr : LinearMap.range mass = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    exact ⟨r • ctr, by rw [map_smul, mass_ctr, smul_eq_mul, mul_one]⟩
  have h := mass.finrank_range_add_finrank_ker
  rw [hr] at h
  norm_num [E,Ix] at h
  unfold ker
  omega

def place (x : ker) : E := (x : E) + ctr

lemma iso_place : Isometry place := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [place,place,dist_add_right]
  rfl

lemma h17 : (17 : ℝ) = (finrank ℝ ker : ℝ) := by rw [dim_ker]; norm_num
open Metric

def box : Set E := place '' closedBall (0:ker) 6

lemma box_fin : Surface box ≠ ⊤ := by
  unfold Surface box
  rw [iso_place.hausdorffMeasure_image (Or.inl (by norm_num)), h17]
  exact (isCompact_closedBall _ _).measure_lt_top.ne

lemma box_mem {x : E} (hm : mass x = 1) (hb : ‖x‖ ≤ 4) : x ∈ box := by
  have h : mass (x - ctr) = 0 := by rw [map_sub,hm,mass_ctr,sub_self]
  refine ⟨⟨x-ctr,h⟩,?_,sub_add_cancel x ctr⟩
  rw [mem_closedBall,dist_zero_right]
  change ‖x-ctr‖ ≤ 6
  have hc : ctr ∈ S := ⟨by intro i; change (0:ℝ) ≤ 1/18; norm_num,mass_ctr⟩
  linarith [norm_sub_le x ctr, S_norm hc]

lemma S_closed : IsClosed S :=
  (isClosed_Ici (a := (0:E))).inter
    (isClosed_eq mass.continuous_of_finiteDimensional continuous_const)

lemma S_compact : IsCompact S := by
  apply (isCompact_closedBall (0:E) 1).of_isClosed_subset S_closed
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact S_norm hx

lemma S_box : S ⊆ box := fun x hx => box_mem hx.2 ((S_norm hx).trans (by norm_num))

lemma area_fin {A : Set E} (h : A ⊆ S) : Surface A ≠ ⊤ :=
  (measure_mono (h.trans S_box)).trans_lt box_fin.lt_top |>.ne

lemma area_mono {A B : Set E} (h : A ⊆ B) (hB : B ⊆ S) : area A ≤ area B :=
  measureReal_mono h (area_fin hB)

lemma area_pos : 0 < area S := by
  apply ENNReal.toReal_pos _ (area_fin Subset.rfl)
  have hs : place '' ball (0:ker) (1/18) ⊆ S := by
    rintro _ ⟨u,hu,rfl⟩
    rw [mem_ball,dist_zero_right] at hu
    constructor
    · intro i
      change (0:ℝ) ≤ (u : E) i + 1/18
      have h : |(u : E) i| ≤ ‖u‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm (u : E) i
      linarith [(abs_le.mp h).1]
    · rw [place,map_add,mass_ctr, show mass (u:E)=0 from u.property,zero_add]
  apply ne_of_gt
  apply lt_of_lt_of_le _ (measure_mono hs)
  unfold Surface
  rw [iso_place.hausdorffMeasure_image (Or.inl (by norm_num)),h17]
  exact isOpen_ball.measure_pos _ ⟨0,mem_ball_self (by norm_num)⟩

lemma area_trans (A : Set E) (u : E) : area ((fun x => x + u) '' A) = area A := by
  have h : Isometry (fun x => x + u) := Isometry.of_dist_eq (fun x y => dist_add_right ..)
  unfold area Measure.real Surface
  rw [h.hausdorffMeasure_image (Or.inl (by norm_num))]

lemma area_halve (A : Set E) (u : E) :
    area ((fun x => (1/2:ℝ) • (x+u)) '' A) = (1/2:ℝ)^17 * area A := by
  rw [show (fun x => (1/2:ℝ) • (x+u)) '' A =
      (fun x => (1/2:ℝ) • x) '' ((fun x => x+u) '' A) from
        (Set.image_image ..).symm, ← area_trans A u]
  unfold area Measure.real Surface
  rw [Set.image_smul, Measure.hausdorffMeasure_smul₀
    (by norm_num) (show (1/2:ℝ) ≠ 0 by norm_num)]
  norm_num [ENNReal.smul_def,NNReal.smul_def,ENNReal.toReal_mul,NNReal.rpow_natCast,
    Real.norm_eq_abs]
end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
open MeasureTheory
open scoped ENNReal

/-! ## The surface charge of a set with narrow fibers -/

lemma pow_k (k : ℕ) : 3 * (k : ℝ) ≤ (3:ℝ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    rcases k with _|k
    · norm_num
    · rw [Nat.cast_succ] at ih ⊢
      linarith [Nat.cast_nonneg (α := ℝ) k]

lemma narrow_area {A : Set E} {k : ℕ} {v : E}
    (hs : A ⊆ S) (ha : IsCompact A) (hv : ‖v‖ ≤ 2) (hm : mass v = 0)
    (h : ∀ x ∈ A, ∀ z ∈ A, ∀ t : ℝ, x-z = t • v → (3:ℝ)^k * |t| ≤ 2) :
    (k : ℝ) * area A ≤ area box := by
  let r (i : Fin k) : ℝ := (i.val : ℝ) / k
  let T (i : Fin k) := (fun x => x + r i • v) '' A
  have hk (i : Fin k) : 0 < (k : ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have hb (i : Fin k) : T i ⊆ box := by
    rintro _ ⟨x,hx,rfl⟩
    apply box_mem
    · rw [map_add,map_smul,hm,smul_zero,add_zero,(hs hx).2]
    · have hr : r i ∈ Icc (0:ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) (hk i).le,
          (div_le_one (hk i)).mpr (by exact_mod_cast i.isLt.le)⟩
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1]
      linarith [S_norm (hs hx),mul_le_mul hr.2 hv (norm_nonneg v) zero_le_one]
  have hd (i j : Fin k) (ho : i < j) : Disjoint (T i) (T j) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨z,hz,hzx⟩
    have he : x-z = (r j - r i) • v := by rw [sub_smul]; exact sub_eq_sub_iff_add_eq_add.mpr (hzx.symm.trans (add_comm _ _))
    have hstep : 1 ≤ k * (r j - r i) := by
      have hp := (hk i).ne'
      unfold r
      rw [mul_sub, mul_div_cancel₀ _ hp, mul_div_cancel₀ _ hp]
      exact le_sub_iff_add_le'.mpr (by exact_mod_cast (show i.val+1 ≤ j.val from ho))
    have hh := h x hx z hz _ he
    linarith [mul_le_mul_of_nonneg_right (pow_k k) (abs_nonneg (r j - r i)),
      mul_le_mul_of_nonneg_left (le_abs_self (r j-r i)) (hk i).le]
  have hpair : Pairwise (fun i j => Disjoint (T i) (T j)) :=
    fun i j hij => (lt_or_gt_of_ne hij).elim (hd _ _) fun h => (hd _ _ h).symm
  have hg (i : Fin k) : MeasurableSet (T i) :=
    (ha.image (continuous_id.add continuous_const)).measurableSet
  have harea : area (⋃ i, T i) = ∑ i, area (T i) :=
    measureReal_iUnion_fintype (μ := Surface) (f := T) hpair hg
      (fun i => ((measure_mono (hb i)).trans_lt box_fin.lt_top).ne)
  have hsame (i : Fin k) : area (T i) = area A := area_trans _ _
  simp only [hsame,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at harea
  rw [← harea]
  exact measureReal_mono (iUnion_subset hb) box_fin

lemma back_norm {U : MapE} {L : List Gate} (h : Back L U) (g : Gate) :
    ‖U g.dir‖ ≤ 2 ∧ mass (U g.dir) = 0 := by
  have ha := h.mem (e_mem g.i)
  have hb := h.mem (e_mem g.j)
  rw [Gate.dir,map_sub,map_sub,ha.2,hb.2,sub_self]
  exact ⟨(norm_sub_le _ _).trans (by linarith [S_norm ha,S_norm hb]),rfl⟩

end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
open MeasureTheory

lemma Back.nonneg {L : List Gate} {U : MapE} (h : Back L U) {x : E} (hp : 0 ≤ x) :
    0 ≤ U x := by
  induction h with
  | nil => exact hp
  | cons g b _ ih => exact g.back_nn b ih

lemma mass_zero_iff {x : E} (hx : 0 ≤ x) (h : mass x = 0) : x = 0 :=
  zero_mag (by rw [mag, abs_of_nonneg hx, h])

lemma lin_cont (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (U : E →ₗ[ℝ] V) :
    Continuous U := U.continuous_of_finiteDimensional

lemma mask_cont (A : Set Ix) : Continuous (mask A) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ A
  · simp only [mask, Set.indicator_of_mem hi]
    exact continuous_apply i
  · simp [mask,hi,continuous_const]

namespace Plan
variable (p : Plan)

def tau (n : ℕ) := (p.st (n+1)).w ^ 2 / 8

lemma tau_pos (n : ℕ) : 0 < p.tau n :=
  div_pos (pow_pos (p.st (n+1)).pos _) (by norm_num)

lemma tau_limit : Tendsto p.tau atTop (nhds 0) := by
  have h := ((p.vanish.comp (tendsto_add_atTop_nat 1)).pow 2).div_const (8:ℝ)
  rw [zero_pow (by decide : 2 ≠ 0),zero_div] at h
  exact h

def patch (l : Form) := {x ∈ S | p.F x < l x}
def shallow (n : ℕ) (l : Form) := ∀ x ∈ S, l x - p.F x ≤ p.tau n
def deep (n : ℕ) (l : Form) :=
  {x ∈ S | p.shallow n l ∧ p.tau (n+1)/2 ≤ l x - p.F x}

lemma deep_sub (n : ℕ) (l : Form) : p.deep n l ⊆ p.patch l := by
  rintro x ⟨hx,_,h⟩
  exact ⟨hx,by linarith [p.tau_pos (n+1)]⟩

lemma deep_compact (n : ℕ) (l : Form) : IsCompact (p.deep n l) := by
  by_cases h : p.shallow n l
  · have he : p.deep n l = S ∩ {x | p.tau (n+1)/2 ≤ l x - p.F x} := by
      ext; simp [deep,h]
    rw [he]
    exact S_compact.inter_right (isClosed_le continuous_const ((lin_cont _ l).sub p.cont))
  · simp [deep,h]

lemma width {l : Form} {n : ℕ} (hs : p.shallow n l)
    {x z : E} (hx : x ∈ p.patch l) (hz : z ∈ p.patch l) :
    (p.st (n+1)).saved x z ≤ (p.st (n+1)).w^2/4 := by
  have hm : (1/2 : ℝ) • (x+z) ∈ S := by
    refine ⟨smul_nonneg (by norm_num) (add_nonneg hx.1.1 hz.1.1),?_⟩
    rw [map_smul,smul_eq_mul,map_add,hx.1.2,hz.1.2]; norm_num
  have h := hs _ hm
  rw [map_smul,smul_eq_mul,map_add,p.hom _ (by norm_num),tau] at h
  apply (p.saved_bound x z (n+1)).trans
  linarith [hx.2,hz.2]

variable {ι : Type} (l : ι → Form)

def Clear := Pairwise fun i j => Disjoint (p.patch (l i)) (p.patch (l j))

lemma unique (hc : p.Clear l) (x : E) (hx : 0 ≤ x)
    {i j : ι} (hi : p.F x < l i x) (hj : p.F x < l j x) : i = j := by
  by_contra hne
  have hm : 0 < mass x := by
    refine (mass_nn hx).lt_of_ne ?_
    intro he
    rw [mass_zero_iff hx he.symm, p.at_zero,map_zero] at hi
    exact lt_irrefl _ hi
  have hs : (mass x)⁻¹ • x ∈ S := by
    refine ⟨smul_nonneg (inv_pos.mpr hm).le hx,?_⟩
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hm.ne']
  have hp (k : ι) (hk : p.F x < l k x) : (mass x)⁻¹ • x ∈ p.patch (l k) := by
    refine ⟨hs,?_⟩
    rw [p.hom _ (inv_pos.mpr hm).le,map_smul,smul_eq_mul]
    exact mul_lt_mul_of_pos_left hk (inv_pos.mpr hm)
  exact Set.disjoint_left.mp (hc hne) (hp _ hi) (hp _ hj)

def layer (n : ℕ) := ⋃ i, p.deep n (l i)

lemma layer_sub (n : ℕ) : p.layer l n ⊆ S :=
  iUnion_subset fun _ _ h => h.1

lemma layer_compact [Fintype ι] (n : ℕ) : IsCompact (p.layer l n) :=
  isCompact_iUnion (fun _ => p.deep_compact _ _)

end Plan
end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
/-! ## Charging a cut to a face -/

namespace Plan
variable (p : Plan) (n : ℕ) {U : MapE} {A : Set Ix}

def Coupled (A : Set Ix) := ∀ g ∈ p.block n ++ p.block (n+1), g.Respects A

lemma charge_split (hU : Back (p.past n) U) (ha : p.Coupled n A)
    (l : Form) {y : E} (hy : y ∈ S) (hd : U y ∈ p.deep n l) :
    p.tau (n+1)/8 ≤ l (U (mask A y)) - p.F (U (mask A y)) ∨
    p.tau (n+1)/8 ≤ l (U (mask Aᶜ y)) - p.F (U (mask Aᶜ y)) := by
  let u := U (mask A y)
  let v := U (mask Aᶜ y)
  have eq : u+v = U y := by unfold u v; rw [← map_add,mask_add]
  have hcost : (p.st (n+2)).cost (U y) = (p.st (n+2)).cost u + (p.st (n+2)).cost v := by
    rw [p.st_succ (n+1),p.st_succ n,← State.run_append]
    exact cost_partition hU.chart A _ ha y hy.1
  have hmass : mag u + mag v = 1 := by
    have hu : 0 ≤ u := hU.nonneg (mask_nn A hy.1)
    have hv : 0 ≤ v := hU.nonneg (mask_nn Aᶜ hy.1)
    rw [mag, mag, abs_of_nonneg hu, abs_of_nonneg hv, ← map_add,eq,(hU.mem hy).2]
  have hb : p.F u + p.F v ≤ p.F (U y) + (p.st (n+2)).w^2/100 := by
    have h := add_le_add (p.le_top u (n+2)) (p.le_top v (n+2))
    unfold State.top at h
    have he := p.cost_le (U y) (n+2)
    rw [hcost] at he
    linarith [congrArg (fun t => (p.st (n+2)).w^2/100 * t) hmass]
  have hall : l u + l v = l (U y) := by rw [← map_add,eq]
  change p.tau (n+1)/8 ≤ l u - p.F u ∨ p.tau (n+1)/8 ≤ l v - p.F v
  have hc := hd.2.2
  unfold tau at hc ⊢
  by_contra! h
  linarith [sq_nonneg (p.st (n+2)).w]

variable {ι : Type} (l : ι → Form)

def tag (A : Set Ix) (U : MapE) :=
  ⋃ i, U '' {y ∈ S | U y ∈ p.deep n (l i) ∧
    p.tau (n+1)/8 ≤ l i (U (mask A y)) - p.F (U (mask A y))}

lemma tag_sub (A : Set Ix) (U : MapE) : p.tag n l A U ⊆ S := by
  apply iUnion_subset
  rintro i _ ⟨y,⟨_,h,_⟩,rfl⟩
  exact h.1

lemma tag_compact [Fintype ι] (A : Set Ix) (U : MapE) : IsCompact (p.tag n l A U) := by
  refine isCompact_iUnion fun i => IsCompact.image ?_ (lin_cont _ U)
  have hc := (lin_cont _ U).comp (mask_cont A)
  exact S_compact.inter_right (((p.deep_compact _ _).isClosed.preimage (lin_cont _ U)).inter
    (isClosed_le continuous_const (((lin_cont _ (l i)).comp hc).sub (p.cont.comp hc))))

lemma tag_area [Fintype ι] (hU : Back (p.past n) U) (hc : p.Clear l)
    {g : Gate} (hg : g.Hits (p.block n) (p.depth n)) (ha : g.Outside A) :
    (p.depth n : ℝ) * area (p.tag n l A U) ≤ area box := by
  have hv := back_norm hU g
  apply narrow_area (p.tag_sub n l A U) (p.tag_compact n l A U) hv.1 hv.2
  intro x hx z hz t ht
  obtain ⟨i,y,⟨hy,hi,hiy⟩,rfl⟩ := mem_iUnion.mp hx
  obtain ⟨j,w,⟨hw,hj,hjw⟩,rfl⟩ := mem_iUnion.mp hz
  have he : y-w = t • g.dir := hU.inj (by rw [map_sub,map_smul,ht])
  rw [ha.same he] at hiy
  have hpos := div_pos (p.tau_pos (n+1)) (show (0:ℝ)<8 by norm_num)
  have hij := p.unique l hc _ (hU.nonneg (mask_nn A hw.1))
    (i := i) (j := j) (sub_pos.mp (hpos.trans_le hiy)) (sub_pos.mp (hpos.trans_le hjw))
  subst j
  have he' : (p.st n).y (U y) - (p.st n).y (U w) = t • g.dir := by
    rw [st, hU.chart.1 y hy.1,hU.chart.1 w hw.1,he]
  apply hg.narrow (p.st n) hi.1 hj.1 he' (p.saved_nonneg _ _ _)
  rw [← p.st_succ]
  exact p.width hi.2.1 (p.deep_sub _ _ hi) (p.deep_sub _ _ hj)

lemma layer_cover (ha : p.Coupled n A) :
    p.layer l n ⊆ ⋃ U : {U // Back (p.past n) U}, p.tag n l A U ∪ p.tag n l Aᶜ U := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨U,hU,he⟩ := Back.exists_cover init (p.past n) x
  let y := (p.st n).y x
  have hy : y ∈ S := (p.st n).mem hi.1
  have he' : U y = x := he.trans (abs_of_nonneg hi.1.1)
  have hh : U y ∈ p.deep n (l i) := he'.symm ▸ hi
  refine Set.mem_iUnion.mpr ⟨⟨U,hU⟩,?_⟩
  rcases p.charge_split n hU ha (l i) hy hh with h|h
  · exact Or.inl (Set.mem_iUnion.mpr ⟨i,y,⟨hy,hh,h⟩,he'⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨i,y,⟨hy,hh,h⟩,he'⟩)

end Plan
end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
open MeasureTheory

abbrev Sheets (L : List Gate) := {U // Back L U}

instance (L : List Gate) : Fintype (Sheets L) := (Back.finite L).fintype

def allowance : ℝ := ((1/2 : ℝ)^17 * area S) / 2

lemma allowance_pos : 0 < allowance := by
  unfold allowance
  have := area_pos
  positivity

def budget (n : ℕ) : ℝ := allowance * (1/2)^(n+1)

lemma budget_pos (n : ℕ) : 0 < budget n := by
  unfold budget
  have := allowance_pos
  positivity

/-- At each new scale the number of old charts is finite. Choose a
resolution only after seeing that number. -/
def policy : Plan where
  choose n L := Classical.choose (exists_nat_gt
    ((Fintype.card (Sheets L) * (2 * area box) : ℝ) / budget n))

lemma room (n : ℕ) :
    (Fintype.card (Sheets (policy.past n)) : ℝ) * (2 * area box) <
    policy.depth n * budget n := by
  apply (div_lt_iff₀ (budget_pos n)).mp
  exact Classical.choose_spec (exists_nat_gt _)

namespace Plan
variable {ι : Type} [Fintype ι] (p : Plan) (l : ι → Form) (n : ℕ)

lemma layer_bound (hc : p.Clear l) :
    (p.depth n : ℝ) * area (p.layer l n) ≤
      Fintype.card (Sheets (p.past n)) * (2 * area box) := by
  obtain ⟨A,b,c,h,hb,hc'⟩ := (moveAt n).split (moveAt (n+1)) (p.depth n) (p.depth (n+1))
  let T (U : Sheets (p.past n)) := p.tag n l A U ∪ p.tag n l Aᶜ U
  have hT : (⋃ U, T U) ⊆ S := iUnion_subset fun _ =>
    union_subset (p.tag_sub ..) (p.tag_sub ..)
  have hall : area (p.layer l n) ≤ ∑ U, area (T U) :=
    (area_mono (p.layer_cover n l (A := A) h) hT).trans
      (measureReal_iUnion_fintype_le (μ := Surface) T)
  have each (U : Sheets (p.past n)) :
      (p.depth n : ℝ) * area (T U) ≤ 2 * area box := by
    have h₁ := p.tag_area n l U.property hc ((moveAt n).hits b (p.depth n)) hb
    have h₂ := p.tag_area n l U.property hc ((moveAt n).hits c (p.depth n)) hc'
    have hb' : area (T U) ≤ area (p.tag n l A U) + area (p.tag n l Aᶜ U) :=
      measureReal_union_le _ _
    linarith [mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α := ℝ) (p.depth n))]
  apply (mul_le_mul_of_nonneg_left hall (Nat.cast_nonneg (p.depth n))).trans
  rw [Finset.mul_sum]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun U _ => each U)

lemma layer_budget (hc : policy.Clear l) :
    area (policy.layer l n) ≤ budget n := by
  have h := (policy.layer_bound l n hc).trans_lt (room n)
  by_contra! ht
  exact h.not_ge (mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg _))

def initial (p : Plan) (l : ι → Form) (n : ℕ) :=
  ⋃ j ∈ Finset.range n, p.layer l j

omit [Fintype ι] in
lemma initial_sub : p.initial l n ⊆ S :=
  iUnion₂_subset fun _ _ => p.layer_sub _ _

lemma initial_budget (hc : policy.Clear l) :
    area (policy.initial l n) ≤ allowance := by
  have h : ∀ m : ℕ, (∑ j ∈ Finset.range m, budget j) =
      allowance - allowance * (1/2)^m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, budget, pow_succ]
      ring
  apply (measureReal_biUnion_finset_le (μ := Surface) (Finset.range n) (policy.layer l)).trans
  apply (Finset.sum_le_sum (s := Finset.range n) fun j _ => layer_budget l j hc).trans
  rw [h]
  exact sub_le_self _ (mul_nonneg allowance_pos.le (by positivity))

end Plan
end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
open MeasureTheory

namespace Plan
variable (p : Plan) (l : Form)

lemma locate (h : p.shallow 0 l) (hne : (p.patch l).Nonempty) :
    ∃ n, p.shallow n l ∧ ∃ y ∈ S, p.tau (n+1) < l y - p.F y := by
  obtain ⟨x,hx,hg⟩ := hne
  obtain ⟨m,hm⟩ := (p.tau_limit.eventually (gt_mem_nhds (sub_pos.mpr hg))).exists
  have aux : ¬ p.shallow m l := fun hh => (hh _ hx).not_gt hm
  clear hm
  induction m with
  | zero => exact (aux h).elim
  | succ m ih =>
    by_cases hs : p.shallow m l
    · refine ⟨m,hs,?_⟩
      unfold shallow at aux
      push Not at aux
      exact aux
    · exact ih hs

lemma half (h : p.shallow 0 l) :
    ∃ n, (1/2:ℝ)^17 * area (p.patch l) ≤ area (p.deep n l) := by
  rcases (p.patch l).eq_empty_or_nonempty with he|hne
  · refine ⟨0,?_⟩
    rw [he]
    simp [area,measureReal_nonneg]
  obtain ⟨n,hs,y,hy,hg⟩ := p.locate l h hne
  refine ⟨n,?_⟩
  rw [← area_halve _ y]
  refine area_mono ?_ ((p.deep_sub n l).trans (fun _ h => h.1))
  rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
  refine ⟨⟨smul_nonneg (by norm_num) (add_nonneg hx.1 hy.1),?_⟩,hs,?_⟩
  · rw [map_smul,smul_eq_mul,map_add,hx.2,hy.2]; norm_num
  · rw [map_smul,smul_eq_mul,map_add,p.hom _ (by norm_num)]
    linarith [p.subadd x y]

end Plan

/-- Every allowed finite packing misses at least half the simplex. -/
lemma miss_half {ι : Type} [Fintype ι] (l : ι → Form) (hc : policy.Clear l)
    (hs : ∀ i, policy.shallow 0 (l i)) :
    area S / 2 ≤ area (S \ ⋃ i, policy.patch (l i)) := by
  choose n hn using fun i => policy.half (l i) (hs i)
  let N := Finset.univ.sup n + 1
  let C (i : ι) := policy.deep (n i) (l i)
  have sub (i : ι) : C i ⊆ S := fun _ ht => ht.1
  have dis : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i j hij
    exact (hc hij).mono (policy.deep_sub ..) (policy.deep_sub ..)
  have sumC : area (⋃ i, C i) = ∑ i, area (C i) :=
    measureReal_iUnion_fintype (μ := Surface) (f := C) dis
      (fun i => (policy.deep_compact _ _).measurableSet) (fun i => area_fin (sub i))
  have allC : (⋃ i, C i) ⊆ policy.initial l N := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨n i,Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_sup (f := n) (Finset.mem_univ i))), mem_iUnion.mpr ⟨i,hi⟩⟩
  have maxC := (area_mono allC (policy.initial_sub l N)).trans (Plan.initial_budget l N hc)
  rw [sumC] at maxC
  let P := ⋃ i, policy.patch (l i)
  have hP : (1/2:ℝ)^17 * area P ≤ allowance := by
    have ub : area P ≤ ∑ i, area (policy.patch (l i)) :=
      measureReal_iUnion_fintype_le _
    apply (mul_le_mul_of_nonneg_left ub (by positivity : 0 ≤ (1/2:ℝ)^17)).trans
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ => hn i).trans maxC
  have hsP : S = (S \ P) ∪ P := by
    have hps : P ⊆ S := iUnion_subset fun i _ h => h.1
    exact (Set.sdiff_union_of_subset hps).symm
  have hsum : area S ≤ area (S \ P) + area P := by
    conv => lhs; rw [hsP]
    exact measureReal_union_le _ _
  unfold allowance at hP
  change area S/2 ≤ area (S \ P)
  linarith
end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
/-! ## A strictly convex domain -/
open OMA.S_mo_327324 Metric

abbrev X := Space 18

def home : X ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofFinrankEq (by norm_num [X,Space,E,Ix])

def f (x : X) := policy.F (home x)
def D : Set X := {x | f x < 1}

lemma f_cont : Continuous f := policy.cont.comp home.continuous

lemma f_zero : f 0 = 0 := by simp [f]

lemma f_hom (x : X) {a : ℝ} (ha : 0 ≤ a) : f (a • x) = a * f x := by
  rw [f,map_smul,policy.hom _ ha]; rfl

lemma f_seg (x y : X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    f (a • x + b • y) ≤ a * f x + b * f y := by
  rw [← f_hom x ha, ← f_hom y hb]
  unfold f
  rw [map_add]
  exact policy.subadd _ _

lemma D_ne : D.Nonempty := ⟨0,show f 0 < 1 by rw [f_zero]; norm_num⟩
lemma D_open : IsOpen D := isOpen_lt f_cont continuous_const

lemma D_bdd : Bornology.IsBounded D := by
  apply ((isCompact_closedBall (0:E) 1).image home.symm.continuous).isBounded.subset
  intro x hx
  refine ⟨home x,?_,home.symm_apply_apply x⟩
  rw [mem_closedBall,dist_zero_right]
  exact ((norm_le_mag _).trans (policy.lower _)).trans (le_of_lt hx)

lemma D_cvx : Convex ℝ D := by
  intro x hx y hy a b ha hb hab
  change f x < 1 at hx
  change f y < 1 at hy
  apply (f_seg x y ha hb).trans_lt
  rcases ha.eq_or_lt with h|h
  · subst a; simp only [zero_add] at hab; simpa [hab]
  · nlinarith [mul_pos h (sub_pos.mpr hx),mul_nonneg hb (sub_pos.mpr hy).le]

lemma D_cl {x : X} : x ∈ closure D ↔ f x ≤ 1 := by
  refine ⟨fun h => closure_minimal (s := D) (t := {u | f u ≤ 1}) (fun y hu => le_of_lt (show f y < 1 from hu))
    (isClosed_le f_cont continuous_const) h,fun h => ?_⟩
  have H : (fun t : ℝ => t • x) '' Ico 0 1 ⊆ D := by
    rintro _ ⟨a,ha,rfl⟩
    change f (a • x) < 1
    rw [f_hom x ha.1]
    exact (mul_le_of_le_one_right ha.1 h).trans_lt ha.2
  apply closure_mono H
  apply image_closure_subset_closure_image (continuous_id.smul continuous_const)
  exact ⟨1,by rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one,le_rfl⟩,one_smul ℝ x⟩

lemma D_strict : StrictConvex ℝ (closure D) := by
  intro x hx y hy hne a b ha hb hab
  have sub : D ⊆ interior (closure D) := by
    exact D_open.interior_eq.symm.subset.trans (interior_mono subset_closure)
  apply sub
  change f (a • x + b • y) < 1
  replace hx := D_cl.mp hx
  replace hy := D_cl.mp hy
  have h := f_seg x y ha.le hb.le
  by_contra! hc
  have h₁ : f x = 1 := by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hy)]
  have h₂ : f y = 1 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hx)]
  have h₃ : f (a • x + b • y) = f (a • x) + f (b • y) := by
    rw [f_hom x ha.le,f_hom y hb.le]; rw [h₁,h₂] at h ⊢; linarith
  unfold f at h₃
  rw [map_add] at h₃
  have hh := policy.equality h₃
  change f (b • y) • home (a • x) = f (a • x) • home (b • y) at hh
  rw [f_hom x ha.le,f_hom y hb.le,h₁,h₂,mul_one,mul_one,map_smul,map_smul,
    ← mul_smul,← mul_smul,mul_comm b a] at hh
  exact hne (home.injective (smul_right_injective E (mul_pos ha hb).ne' hh))

def scale := 1 + policy.tau 0 / 2
lemma scale_gt : 1 < scale := by unfold scale; linarith [policy.tau_pos 0]
lemma scale_pos : 0 < scale := zero_lt_one.trans scale_gt

def K : Set X := {x | f x ≤ scale⁻¹}
lemma K_sub : K ⊆ D := fun _ h => lt_of_le_of_lt h (inv_lt_one_of_one_lt₀ scale_gt)
lemma K_zero : (0:X) ∈ K := f_zero.trans_le (inv_pos.mpr scale_pos).le
lemma K_compact : IsCompact K := by
  apply D_bdd.isCompact_closure.of_isClosed_subset (isClosed_le f_cont continuous_const)
  exact K_sub.trans subset_closure

def bdy (p : E) := home.symm ((policy.F p)⁻¹ • p)
lemma one_F {p : E} (hp : p ∈ S) : 1 ≤ policy.F p := (mag_mem hp).symm.trans_le (policy.lower _)
lemma F_pos {p : E} (hp : p ∈ S) : 0 < policy.F p := zero_lt_one.trans_le (one_F hp)
lemma F_two {p : E} (hp : p ∈ S) : policy.F p ≤ 2 := by
  simpa only [mag_mem hp,mul_one] using policy.upper p

lemma bdy_eq {p : E} (hp : p ∈ S) : f (bdy p) = 1 := by
  rw [f,bdy,home.apply_symm_apply,policy.hom _ (inv_pos.mpr (F_pos hp)).le,
    inv_mul_cancel₀ (F_pos hp).ne']

lemma bdy_mem {p : E} (hp : p ∈ S) : bdy p ∈ frontier D := by
  rw [D_open.frontier_eq]
  exact ⟨D_cl.mpr (bdy_eq hp).le,not_lt.mpr (bdy_eq hp).ge⟩

lemma inner_mem {p : E} (hp : p ∈ S) : scale⁻¹ • bdy p ∈ K := by
  change f _ ≤ scale⁻¹
  rw [f_hom _ (inv_pos.mpr scale_pos).le, bdy_eq hp, mul_one]

end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
/-! ## Oriented cuts and their patches on the simplex -/
open OMA.S_mo_327324

lemma side (l : X →L[ℝ] ℝ) (t : ℝ) (x : X) (hx : x ∈ closure D) (ht : t < l x) :
    connectedComponentIn (closure D ∩ {y | l y ≠ t}) x = closure D ∩ {y | t < l y} := by
  let A := closure D ∩ {y | l y ≠ t}
  let B := closure D ∩ {y | t < l y}
  have hx' : x ∈ A := ⟨hx,ht.ne'⟩
  have cv : Convex ℝ B := D_cvx.closure.inter (convex_halfSpace_gt l.isLinear t)
  refine Set.Subset.antisymm ?_ (cv.isPreconnected.subset_connectedComponentIn (F := A) (x := x) ⟨hx,ht⟩
    (fun _ hy => ⟨hy.1,ne_of_gt hy.2⟩))
  intro y hy
  refine ⟨(connectedComponentIn_subset A x hy).1,?_⟩
  change t < l y
  by_contra! h
  obtain ⟨z,hz,he⟩ := isPreconnected_connectedComponentIn.intermediate_value
    hy (mem_connectedComponentIn hx') l.continuous.continuousOn ⟨h,ht.le⟩
  exact (connectedComponentIn_subset A x hz).2 he

lemma oriented {C : Set X} (h : IsCup D C) :
    ∃ (l : X →L[ℝ] ℝ) (t : ℝ), C = closure D ∩ {y | t < l y} := by
  obtain ⟨l,t,x,_,hx,ht,rfl⟩ := h
  rcases lt_or_gt_of_ne ht with h|h
  · refine ⟨-l,-t,?_⟩
    have he : {y | l y ≠ t} = {y | (-l) y ≠ -t} := by ext; simp
    rw [he]
    exact side _ _ x hx (neg_lt_neg h)
  exact ⟨l,t,side _ _ x hx h⟩

lemma normalized {C : Set X} (h : IsCup D C) (hd : Disjoint C K) :
    ∃ l : X →L[ℝ] ℝ, C = closure D ∩ {y | 1 < l y} := by
  obtain ⟨l,t,rfl⟩ := oriented h
  have ht : 0 ≤ t := by
    by_contra! hh
    exact Set.disjoint_left.mp hd
      ⟨subset_closure (K_sub K_zero),show t < l 0 by rwa [map_zero]⟩ K_zero
  have ht' : 0 < t := by
    rcases ht.eq_or_lt with he|h'
    · subst t
      obtain ⟨l',t',x,_,hx,hh,hC⟩ := h
      have hxC := hC.symm.subset (mem_connectedComponentIn
        (show x ∈ closure D ∩ {y | l' y ≠ t'} from ⟨hx,hh⟩))
      have hu : scale⁻¹ • x ∈ K := by
        change f _ ≤ _
        rw [f_hom _ (inv_pos.mpr scale_pos).le]
        exact mul_le_of_le_one_right (inv_pos.mpr scale_pos).le (D_cl.mp hx)
      exact (Set.disjoint_left.mp hd ⟨subset_closure (K_sub hu),show 0 < l (scale⁻¹ • x) by
        rw [map_smul,smul_eq_mul]
        exact mul_pos (inv_pos.mpr scale_pos) hxC.2⟩ hu).elim
    exact h'
  refine ⟨t⁻¹ • l,?_⟩
  congr 1
  ext y
  change t < l y ↔ 1 < t⁻¹ * l y
  rw [lt_inv_mul_iff₀ ht',mul_one]

lemma represent {C : Set X} (h : IsCup D C) (hd : Disjoint C K) :
    ∃ L : Form, policy.shallow 0 L ∧ ∀ p ∈ S, (bdy p ∈ C ↔ p ∈ policy.patch L) := by
  obtain ⟨l,rfl⟩ := normalized h hd
  let L : Form := l.toLinearMap.comp home.symm.toLinearEquiv.toLinearMap
  have hl (p : E) : l (bdy p) = (policy.F p)⁻¹ * L p := by
    rw [bdy,map_smul,map_smul,smul_eq_mul]; rfl
  refine ⟨L,?_,?_⟩
  · intro p hp
    have hb : l (scale⁻¹ • bdy p) ≤ 1 :=
      le_of_not_gt (fun hu => Set.disjoint_left.mp hd
        ⟨subset_closure (K_sub (inner_mem hp)),hu⟩ (inner_mem hp))
    rw [map_smul,smul_eq_mul,hl,inv_mul_le_iff₀ scale_pos,mul_one,
      inv_mul_le_iff₀ (F_pos hp),scale] at hb
    nlinarith [mul_nonneg (sub_nonneg.mpr (F_two hp)) (policy.tau_pos 0).le]
  · intro p hp
    change (bdy p ∈ closure D ∧ 1 < l (bdy p)) ↔ (p ∈ S ∧ policy.F p < L p)
    rw [and_iff_right (D_cl.mpr (bdy_eq hp).le),and_iff_right hp,hl,
      lt_inv_mul_iff₀ (F_pos hp),mul_one]

lemma projected {ι : Type} (C : ι → Set X) (h : ∀ i, IsCup D (C i) ∧ Disjoint (C i) K)
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) :
    ∃ L : ι → Form, policy.Clear L ∧ (∀ i, policy.shallow 0 (L i)) ∧
      ∀ p ∈ S, (bdy p ∈ ⋃ i, C i ↔ p ∈ ⋃ i, policy.patch (L i)) := by
  choose L hs hl using fun i => represent (h i).1 (h i).2
  refine ⟨L,?_,hs,?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro p hi hj
    exact Set.disjoint_left.mp (hd hij) ((hl i p hi.1).mpr hi) ((hl j p hj.1).mpr hj)
  · intro p hp
    simp only [mem_iUnion,hl _ p hp]

end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
/-! ## Inverse radial projection is Lipschitz on this patch of the boundary -/
open MeasureTheory
open scoped ENNReal

def proj (x : X) := (mass (home x))⁻¹ • home x

lemma mass_bdy {p : E} (hp : p ∈ S) : mass (home (bdy p)) = (policy.F p)⁻¹ := by
  rw [bdy,home.apply_symm_apply,map_smul,hp.2,smul_eq_mul,mul_one]

lemma radial {p : E} (hp : p ∈ S) : policy.F p • home (bdy p) = p := by
  rw [bdy,home.apply_symm_apply,smul_inv_smul₀ (F_pos hp).ne']

lemma retract {p : E} (hp : p ∈ S) : proj (bdy p) = p := by
  rw [proj,mass_bdy hp,inv_inv,radial hp]

def mg := mass.toContinuousLinearMap
def ch : X →L[ℝ] E := home.toContinuousLinearMap
def price : NNReal := ⟨2 * (1 + ‖mg‖) * ‖ch‖, by positivity⟩

lemma inv_id {p q : E} (hp : p ∈ S) (hq : q ∈ S) :
    let u := home (bdy p - bdy q)
    p - q = policy.F p • (u - mass u • q) := by
  dsimp only
  rw [map_sub,map_sub,mass_bdy hp,mass_bdy hq,sub_smul]
  conv => rhs; arg 2; lhs; rhs; rw [bdy,home.apply_symm_apply]
  rw [sub_sub_sub_cancel_right,smul_sub,radial hp,smul_inv_smul₀ (F_pos hp).ne']

lemma inv_bound {q : E} (hq : q ∈ S) (u : E) :
    ‖u - mass u • q‖ ≤ (1 + ‖mg‖) * ‖u‖ := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul,add_mul,one_mul]
  apply add_le_add le_rfl
  exact (mul_le_of_le_one_right (norm_nonneg _) (S_norm hq)).trans (mg.le_opNorm u)

lemma projection_lip : LipschitzOnWith price proj (bdy '' S) := by
  apply lipschitzOnWith_iff_norm_sub_le.mpr
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  rw [retract hp,retract hq, inv_id hp hq,norm_smul,Real.norm_eq_abs,
    abs_of_pos (F_pos hp)]
  let u := bdy p - bdy q
  calc
    _ ≤ 2 * ((1 + ‖mg‖) * ‖home u‖) :=
      mul_le_mul (F_two hp) (inv_bound hq _) (norm_nonneg _) (by norm_num)
    _ ≤ 2 * ((1 + ‖mg‖) * (‖ch‖ * ‖u‖)) := by
      gcongr
      exact ch.le_opNorm u
    _ = (price : ℝ) * ‖u‖ := by
      change _ = (2 * (1 + ‖mg‖) * ‖ch‖) * ‖u‖
      ring

abbrev skin := (Measure.hausdorffMeasure 17 : Measure X)

def allowanceX := (area S / 2) / ((price : ℝ)^17 + 1)

lemma allowanceX_pos : 0 < allowanceX := by
  have h := area_pos
  unfold allowanceX
  positivity

lemma image_bound {A : Set E} {B : Set X} (hA : A ⊆ S) (h : bdy '' A ⊆ B)
    (hb : skin B < ENNReal.ofReal allowanceX) : area A < area S / 2 := by
  have ht : A ⊆ proj '' (bdy '' A) := by
    intro p hp
    exact ⟨bdy p,mem_image_of_mem _ hp,retract (hA hp)⟩
  have h₂ := (projection_lip.mono (image_mono hA)).hausdorffMeasure_image_le
    (d := 17) (by norm_num)
  have h₃ : Surface A ≤ ENNReal.ofReal ((price : ℝ)^17 * allowanceX) := by
    have he : (price : ENNReal) ^ (17:ℝ) = (price : ENNReal) ^ (17:ℕ) := by
      simp
    rw [he] at h₂
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_coe_nnreal]
    exact ((measure_mono ht).trans h₂).trans (mul_le_mul_right ((measure_mono h).trans hb.le) _)
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top h₃
  have ha := allowanceX_pos
  rw [ENNReal.toReal_ofReal (by positivity)] at H
  apply lt_of_le_of_lt H
  have he : allowanceX * ((price : ℝ)^17 + 1) = area S / 2 :=
    div_mul_cancel₀ _ (by positivity)
  linarith

end
end Peel

open Set Filter
open scoped BigOperators
namespace Peel
noncomputable section
open OMA.S_mo_327324

theorem no_peel : ¬ CanPeel D := by
  intro h
  obtain ⟨m,C,hC,hd,hm⟩ := h K K_compact K_sub _ allowanceX_pos
  obtain ⟨L,hL,hs,he⟩ := projected C hC hd
  have hsub : bdy '' (S \ ⋃ i, policy.patch (L i)) ⊆ frontier D \ ⋃ i, C i := by
    rintro _ ⟨p,⟨hp,hn⟩,rfl⟩
    exact ⟨bdy_mem hp,mt (he p hp).mp hn⟩
  rw [show ((18 : ℕ) : ℝ) - 1 = 17 by norm_num] at hm
  exact (miss_half L hL hs).not_gt (image_bound sdiff_subset hsub hm)

end
end Peel

/-- Strict convexity alone does not suffice, even for a bounded open set. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327324.main) := by
  intro h
  exact Peel.no_peel (h.1 18 (by decide) Peel.D Peel.D_ne Peel.D_open
    Peel.D_bdd Peel.D_cvx Peel.D_strict)
