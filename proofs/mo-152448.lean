import OMAStatements.S_mo_152448

/-!
# Two-copy counting and boundary comparison on the square lattice

Source: https://mathoverflow.net/questions/152448
Credit: @Cameron-Lyons

* In two independent copies separate the first spin from the color
  recording agreement. Expand each bond as absent, present, or
  present and marked. Within each occupied component the color is
  constant and the marked degrees have even sum.
* After summing signs the positive terms have a simple comparison.
  An even component pays a cosh bound. If there is an odd degree
  there are at least two, so the opposite field shifts cost only
  quadratically. This gives a finite exponential moment bound.
* Account for fixed boundary spins by the number of missing bonds.
  The resulting bound on total magnetization yields one good site
  in a square. The four functions inequality lets us transport that
  site to any prescribed point and then enlarge its region.
* The indicator of a cylinder, added to or subtracted from the sum
  of spins on its support, yields increasing functions. This controls
  every local probability and proves both limits exist and agree.
-/

namespace IsingCounting
open OMA.S_mo_152448 Filter Topology
noncomputable section

section
open Real
variable {k : ℕ} {h t : ℝ}

/-- Summing the sign variable at a vertex of degree k. -/
def leaf (k : ℕ) (t : ℝ) : ℝ :=
  exp (2*t) + (-1)^k * exp (-(2*t))

lemma leaf_even (hk : Even k) (t : ℝ) : leaf k t = 2 * cosh (2*t) := by
  rw [leaf, hk.neg_one_pow, cosh_eq]
  ring

lemma leaf_odd (hk : Odd k) (t : ℝ) : leaf k t = 2 * sinh (2*t) := by
  rw [leaf, hk.neg_one_pow, sinh_eq]
  ring

lemma leaf_nn (k : ℕ) (ht : 0 ≤ t) : 0 ≤ leaf k t := by
  rcases Nat.even_or_odd k with hk|hk
  · rw [leaf_even hk]
    exact mul_nonneg (by norm_num) (cosh_pos _).le
  · rw [leaf_odd hk]
    exact mul_nonneg (by norm_num) (sinh_nonneg_iff.mpr (by positivity))

lemma leaf_mono (k : ℕ) (ht : 0 ≤ t) (th : t ≤ h) : leaf k t ≤ leaf k h := by
  rcases Nat.even_or_odd k with hk|hk
  · rw [leaf_even hk, leaf_even hk]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [cosh_le_cosh, abs_of_nonneg (by linarith : 0 ≤ 2*t),
      abs_of_nonneg (by linarith : 0 ≤ 2*h)]
    linarith
  · rw [leaf_odd hk, leaf_odd hk]
    exact mul_le_mul_of_nonneg_left (sinh_le_sinh.mpr (by linarith)) (by norm_num)

def ratio (h : ℝ) : ℝ := 4 * exp (2*h) / (2 * sinh (2*h))

def cost (h : ℝ) : ℝ := 2 + ratio h ^ 2

lemma cost_ge (h : ℝ) : 2 ≤ cost h := by
  unfold cost
  linarith [sq_nonneg (ratio h)]

lemma ratio_nn (hh : 0 < h) : 0 ≤ ratio h :=
  div_nonneg (by positivity) (mul_nonneg (by norm_num) (sinh_nonneg_iff.mpr (by positivity)))

lemma odd_estimate (hh : 0 < h) (ht : 0 ≤ t) (th : t ≤ h) (hk : Odd k) :
    leaf k t ≤ ratio h * t * leaf k h := by
  have hp : 0 < 2 * sinh (2*h) := mul_pos (by norm_num) (sinh_pos_iff.mpr (by positivity))
  rw [leaf_odd hk h, ratio, div_mul_eq_mul_div, div_mul_cancel₀ _ hp.ne']
  have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (-4*t)) (exp_pos (2*t)).le
  rw [← exp_add, show 2*t + -4*t = -(2*t) by ring] at h1
  have h2 := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith : 2*t ≤ 2*h)) ht
  rw [leaf_odd hk, sinh_eq]
  nlinarith

end

section
open Real
variable {V : Type} {h t : ℝ}

def layer (U : Finset V) (d : V → ℕ) (t : ℝ) := ∏ i ∈ U, leaf (d i) t

lemma layer_nn (U : Finset V) (d : V → ℕ) (ht : 0 ≤ t) : 0 ≤ layer U d t :=
  Finset.prod_nonneg (fun i _ => leaf_nn (d i) ht)

lemma even_cost (d : V → ℕ) (U : Finset V) (he : ∀ i ∈ U, Even (d i)) (h t : ℝ) :
    layer U d t ≤ exp (cost h * t^2 * U.card) * layer U d 0 := by
  have hf (i) (hi : i ∈ U) :
      leaf (d i) t ≤ exp (cost h * t^2) * leaf (d i) 0 := by
    rw [leaf_even (he i hi), leaf_even (he i hi)]
    have hle := (cosh_le_exp_half_sq (2*t)).trans (exp_le_exp.mpr
      (show (2*t)^2/2 ≤ cost h * t^2 by
        nlinarith [mul_le_mul_of_nonneg_right (cost_ge h) (sq_nonneg t)]))
    simp only [mul_zero, cosh_zero]
    linarith
  have hle := Finset.prod_le_prod (s := U)
    (fun i hi => show 0 ≤ leaf (d i) t by
      rw [leaf_even (he i hi)]; exact mul_nonneg (by norm_num) (cosh_pos _).le) hf
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← exp_nat_mul, mul_comm (U.card : ℝ)] at hle
  exact hle

lemma odd_pair (d : V → ℕ) (U : Finset V) (hp : Even (∑ i ∈ U, d i))
    (hne : ¬ ∀ i ∈ U, Even (d i)) :
    ∃ i ∈ U, ∃ j ∈ U, j ≠ i ∧ Odd (d i) ∧ Odd (d j) := by
  classical
  push Not at hne
  obtain ⟨i,hi,hdi⟩ := hne
  refine ⟨i,hi,?_⟩
  by_contra! hx
  have he : Even (∑ j ∈ U.erase i, d j) := by
    apply Finset.even_sum
    intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    exact Nat.not_odd_iff_even.mp (hx j hj hne (Nat.not_even_iff_odd.mp hdi))
  rw [← Finset.add_sum_erase _ _ hi, Nat.even_add] at hp
  exact hdi (hp.mpr he)

lemma odd_cost (hh : 0 < h) (ht : 0 ≤ t) (th : t ≤ h) (d : V → ℕ) (U : Finset V)
    (hp : Even (∑ i ∈ U, d i)) (hne : ¬ ∀ i ∈ U, Even (d i)) :
    layer U d t ≤ (ratio h * t)^2 * layer U d h := by
  classical
  obtain ⟨i,hi,j,hj,hji,oi,oj⟩ := odd_pair d U hp hne
  have hj' := Finset.mem_erase.mpr ⟨hji,hj⟩
  have hc := mul_le_mul (odd_estimate hh ht th oi) (odd_estimate hh ht th oj)
    (leaf_nn _ ht) (mul_nonneg (mul_nonneg (ratio_nn hh) ht) (leaf_nn _ hh.le))
  have hr : layer ((U.erase i).erase j) d t ≤ layer ((U.erase i).erase j) d h :=
    Finset.prod_le_prod (fun _ _ => leaf_nn _ ht) (fun _ _ => leaf_mono _ ht th)
  have hx := mul_le_mul hc hr (layer_nn _ _ ht) (by
    have := ratio_nn hh
    have := leaf_nn (d i) hh.le
    have := leaf_nn (d j) hh.le
    positivity)
  unfold layer at *
  rw [← Finset.mul_prod_erase U _ hi, ← Finset.mul_prod_erase _ _ hj',
    ← Finset.mul_prod_erase U _ hi, ← Finset.mul_prod_erase _ _ hj']
  simpa only [sq, mul_assoc, mul_left_comm, mul_comm] using hx

end

section
open Real
variable {V Q : Type} {h t : ℝ}

lemma piece_cost (hh : 0 < h) (ht : 0 ≤ t) (th : t ≤ h) (d : V → ℕ) (U : Finset V)
    (hp : Even (∑ i ∈ U, d i)) :
    layer U d h + layer U d t ≤
      exp (cost h * t^2 * U.card) * (layer U d h + layer U d 0) := by
  have hA := layer_nn U d hh.le
  have hB := layer_nn U d (le_refl (0 : ℝ))
  have hcost : 0 ≤ cost h := by linarith [cost_ge h]
  have hp' := one_le_exp_iff.mpr (show 0 ≤ cost h * t^2 * U.card by positivity)
  by_cases he : ∀ i ∈ U, Even (d i)
  · rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left hA hp') (even_cost d U he h t)
  · have hu : U.Nonempty := by
      by_contra hn
      exact he (by simp [Finset.not_nonempty_iff_eq_empty.mp hn])
    have hcard : (1 : ℝ) ≤ U.card := by exact_mod_cast hu.card_pos
    have hexp : 1 + (ratio h * t)^2 ≤ exp (cost h * t^2 * U.card) := by
      have hle := le_mul_of_one_le_right (show 0 ≤ cost h * t^2 by positivity) hcard
      apply le_trans _ (add_one_le_exp _)
      calc
        _ ≤ cost h * t^2 + 1 := by unfold cost; nlinarith [sq_nonneg t]
        _ ≤ _ := by linarith
    calc
      _ ≤ layer U d h + (ratio h * t)^2 * layer U d h :=
          add_le_add_right (odd_cost hh ht th d U hp he) _
      _ = (1 + (ratio h * t)^2) * layer U d h := by ring
      _ ≤ _ := mul_le_mul hexp (le_add_of_nonneg_right hB) hA (exp_pos _).le

variable [Fintype V] [Fintype Q] [DecidableEq Q]

def fiber (p : V → Q) (q : Q) : Finset V := Finset.univ.filter (fun i => p i = q)

def colors (p : V → Q) (d : V → ℕ) (h t : ℝ) : ℝ :=
  ∑ c : Q → Bool, ∏ i : V, leaf (d i) (if c (p i) then h else t)

lemma colors_eq (p : V → Q) (d : V → ℕ) (h t : ℝ) :
    colors p d h t = ∏ q, (layer (fiber p q) d h + layer (fiber p q) d t) := by
  let f := fun q (v : Bool) => layer (fiber p q) d (if v then h else t)
  have he (q) : (∑ v, f q v) = layer (fiber p q) d h + layer (fiber p q) d t := by
    rw [Fintype.sum_bool]; rfl
  simp_rw [← he]
  rw [Fintype.prod_sum f]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.prod_fiberwise Finset.univ p (fun i => leaf (d i) (if c (p i) then h else t))]
  refine Finset.prod_congr rfl (fun q _ => Finset.prod_congr rfl (fun i hi => ?_))
  rw [(Finset.mem_filter.mp hi).2]

lemma colors_estimate (p : V → Q) (d : V → ℕ) (hh : 0 < h) (ht : 0 ≤ t) (th : t ≤ h)
    (he : ∀ q, Even (∑ i ∈ fiber p q, d i)) :
    colors p d h t ≤ exp (cost h * t^2 * Fintype.card V) * colors p d h 0 := by
  rw [colors_eq, colors_eq]
  have hle := Finset.prod_le_prod (s := Finset.univ)
    (fun q _ => add_nonneg (layer_nn (fiber p q) d hh.le) (layer_nn (fiber p q) d ht))
    (fun q _ => piece_cost hh ht th d _ (he q))
  have hc : ∑ q, ((fiber p q).card : ℝ) = Fintype.card V := by
    simpa [fiber] using Finset.sum_fiberwise Finset.univ p (fun _ => (1 : ℝ))
  rw [Finset.prod_mul_distrib, ← exp_sum, ← Finset.mul_sum, hc] at hle
  exact hle

end

section
open Real
open scoped Classical
variable {V : Type}

abbrev Paint (V : Type) := V → Bool
abbrev Bonds (V : Type) := Finset (V × V)

def monoOn (A : Bonds V) (c : Paint V) : Prop := ∀ e ∈ A, c e.1 = c e.2

/-- The occupied components, described by all compatible binary colorings. -/
def parts (A : Bonds V) : Setoid V where
  r i j := ∀ c : Paint V, monoOn A c → c i = c j
  iseqv := ⟨fun _ _ _ => rfl, fun h c hc => (h c hc).symm,
    fun h g c hc => (h c hc).trans (g c hc)⟩

def part (A : Bonds V) : V → Quotient (parts A) := Quotient.mk (parts A)

lemma mono_part (A : Bonds V) (c : Paint (Quotient (parts A))) :
    monoOn A (fun i => c (part A i)) := by
  intro e he
  exact congrArg c (Quotient.sound (s := parts A) (fun v hv => hv e he))

/-- Each union of occupied components has even total marked degree. -/
def balanced (A : Bonds V) (d : V → ℕ) : Prop :=
  ∀ U : Finset V, (∀ e ∈ A, e.1 ∈ U ↔ e.2 ∈ U) → Even (∑ i ∈ U, d i)

variable [Fintype V]

def term (A : Bonds V) (d : V → ℕ) (c z : Paint V) : ℝ :=
  if monoOn A c then ∏ i, (spin (z i))^(d i) else 0

def weigh (h t : ℝ) (P : Paint V → Paint V → ℝ) : ℝ :=
  ∑ c : Paint V, ∑ z : Paint V,
    P c z * ∏ i : V, exp (2 * (if c i then h else t) * spin (z i))

lemma term_sum (A : Bonds V) (d : V → ℕ) (h t : ℝ) :
    weigh h t (term A d) = colors (part A) d h t := by
  let m := fun c : Paint (Quotient (parts A)) => fun i => c (part A i)
  have hm : Function.Injective m := by
    intro c b he
    funext q
    induction q using Quotient.inductionOn with
    | _ i => exact congrFun he i
  unfold weigh colors
  symm
  refine Fintype.sum_of_injective m hm _ _ ?_ ?_
  · intro c hc
    have hn : ¬monoOn A c := by
      intro h
      exact hc ⟨Quotient.lift c (fun _ _ hr => hr c h), rfl⟩
    simp [term, hn]
  · intro c
    have hk := mono_part A c
    let f := fun i (v : Bool) => (spin v)^(d i) *
      exp (2 * (if c (part A i) then h else t) * spin v)
    have he (i) : leaf (d i) (if c (part A i) then h else t) = ∑ v, f i v := by
      rw [Fintype.sum_bool]
      simp [f, spin, leaf]
    simp_rw [he]
    rw [Fintype.prod_sum f]
    apply Finset.sum_congr rfl
    intro z _
    simp only [term, show monoOn A (m c) from hk, ↓reduceIte]
    exact Finset.prod_mul_distrib

lemma term_bound (A : Bonds V) (d : V → ℕ) (h t : ℝ) (hh : 0 < h)
    (ht : 0 ≤ t) (th : t ≤ h) (hd : balanced A d) :
    weigh h t (term A d) ≤ exp (cost h * t^2 * Fintype.card V) * weigh h 0 (term A d) := by
  rw [term_sum, term_sum]
  apply colors_estimate _ _ hh ht th
  intro q
  apply hd
  intro e he
  have hq : part A e.1 = part A e.2 :=
    Quotient.sound (s := parts A) (fun v hv => hv e he)
  simp [fiber, hq]

end

section
open Real
open scoped Classical
variable {V : Type} [DecidableEq V]

def bump (d : V → ℕ) (e : V × V) (i : V) :=
  d i + ((if i = e.1 then 1 else 0) + (if i = e.2 then 1 else 0))

lemma balanced_add (A : Bonds V) (d : V → ℕ) (e : V × V) (hd : balanced A d) :
    balanced (insert e A) d ∧ balanced (insert e A) (bump d e) := by
  have hd' : balanced (insert e A) d :=
    fun U hU => hd U (fun a ha => hU a (Finset.mem_insert_of_mem ha))
  refine ⟨hd', fun U hU => ?_⟩
  have he := hU e (Finset.mem_insert_self _ _)
  simp only [bump, Finset.sum_add_distrib]
  apply (hd' U hU).add
  by_cases h : e.1 ∈ U
  · simp [h, he.mp h]
  · simp [h, mt he.mpr h]

variable [Fintype V]

lemma prod_bump (d : V → ℕ) (e : V × V) (z : Paint V) :
    (∏ i, (spin (z i))^(bump d e i)) =
     (∏ i, (spin (z i))^(d i)) * (spin (z e.1) * spin (z e.2)) := by
  simp only [bump, pow_add, Finset.prod_mul_distrib]
  simp

def factor (e : V × V) (J : ℝ) (c z : Paint V) : ℝ :=
  if c e.1 = c e.2 then exp (2 * J * spin (z e.1) * spin (z e.2)) else 1

lemma edge_exp (J : ℝ) (s t : Bool) :
    exp (2 * J * spin s * spin t) = cosh (2*J) + sinh (2*J) * (spin s * spin t) := by
  cases s <;> cases t <;> simp [spin, cosh_eq, sinh_eq] <;> ring

lemma update (A : Bonds V) (d : V → ℕ) (e : V × V) (J : ℝ) (c z : Paint V) :
    term A d c z * factor e J c z =
    term A d c z + (cosh (2*J)-1) * term (insert e A) d c z +
      sinh (2*J) * term (insert e A) (bump d e) c z := by
  have he : monoOn (insert e A) c ↔ c e.1 = c e.2 ∧ monoOn A c := by
    simp [monoOn]
  by_cases hv : c e.1 = c e.2
  · by_cases hw : monoOn A c
    · simp only [term, he, hv, hw, and_self, ↓reduceIte, factor, edge_exp, prod_bump]
      ring
    · simp [term, he, hw]
  · simp [term, he, hv, factor]

end

section
open Real
open scoped Classical
variable {V : Type} [Fintype V] {h t : ℝ}

def PositiveTilt (h t : ℝ) (P : Paint V → Paint V → ℝ) : Prop :=
  weigh h t P ≤ exp (cost h * t^2 * Fintype.card V) * weigh h 0 P

lemma tilt_add (P Q : Paint V → Paint V → ℝ) (a : ℝ)
    (hP : PositiveTilt h t P) (hQ : PositiveTilt h t Q) (ha : 0 ≤ a) :
    PositiveTilt h t (fun c z => P c z + a * Q c z) := by
  have hw (u : ℝ) : weigh h u (fun c z => P c z + a * Q c z) =
      weigh h u P + a * weigh h u Q := by
    simp only [weigh, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  unfold PositiveTilt at *
  rw [hw, hw, mul_add, mul_left_comm _ a]
  exact add_le_add hP (mul_le_mul_of_nonneg_left hQ ha)

/-- Mark or leave unmarked each occupied bond. Terms are positive
linear combinations after summing the sign variables. -/
lemma tilt_expand (J : V × V → ℝ) (hj : ∀ e, 0 ≤ J e) (hh : 0 < h) (ht : 0 ≤ t)
    (th : t ≤ h) (B A : Bonds V) (d : V → ℕ) (hd : balanced A d) :
    PositiveTilt h t (fun c z => term A d c z * ∏ e ∈ B, factor e (J e) c z) := by
  induction B using Finset.induction_on generalizing A d with
  | empty =>
    simpa only [PositiveTilt, Finset.prod_empty, mul_one] using term_bound A d h t hh ht th hd
  | @insert e B he ih =>
    have h₁ := ih A d hd
    obtain ⟨hx, hy⟩ := balanced_add A d e hd
    have h₂ := ih _ _ hx
    have h₃ := ih _ _ hy
    have hc := sub_nonneg.mpr (one_le_cosh (2*J e))
    have hs := sinh_nonneg_iff.mpr (show 0 ≤ 2*J e by linarith [hj e])
    have hp := tilt_add _ _ _ (tilt_add _ _ _ h₁ h₂ hc) h₃ hs
    simp only [Finset.prod_insert he, ← mul_assoc, update, add_mul]
    simpa only [mul_assoc] using hp

lemma all_bonds (J : V × V → ℝ) (hj : ∀ e, 0 ≤ J e) (hh : 0 < h) (ht : 0 ≤ t)
    (th : t ≤ h) :
    PositiveTilt h t (fun c z => ∏ e, factor e (J e) c z) := by
  have h0 : balanced (∅ : Bonds V) (fun _ => 0) := by intro U _; simp
  simpa [term, monoOn] using tilt_expand J hj hh ht th Finset.univ _ _ h0

end

section
open Real
open scoped Classical
variable {V : Type} [Fintype V] {h t : ℝ}

def twist (c z : Paint V) : Paint V :=
  fun i => if c i then z i else !(z i)

/-- Change two copies of the spins to their agreement color and first sign. -/
def pair : (Paint V × Paint V) ≃ (Paint V × Paint V) where
  toFun p := (p.2, twist p.1 p.2)
  invFun p := (twist p.2 p.1, p.1)
  left_inv p := by
    refine Prod.ext ?_ rfl
    funext i
    change twist (twist p.1 p.2) p.2 i = p.1 i
    unfold twist
    cases p.1 i <;> cases p.2 i <;> rfl
  right_inv p := by
    refine Prod.ext rfl ?_
    funext i
    change twist (twist p.2 p.1) p.1 i = p.2 i
    unfold twist
    cases p.1 i <;> cases p.2 i <;> rfl

def interaction (J : V × V → ℝ) (z : Paint V) :=
  ∑ e : V × V, J e * spin (z e.1) * spin (z e.2)

def total (z : Paint V) := ∑ i, spin (z i)

def free (J : V × V → ℝ) (h : ℝ) (z : Paint V) :=
  exp (interaction J z + h * total z)

def Z (J : V × V → ℝ) (h : ℝ) := ∑ z, free J h z

lemma factors_eq (J : V × V → ℝ) (c z : Paint V) :
    (∏ e, factor e (J e) c z) = exp (interaction J z + interaction J (twist c z)) := by
  rw [interaction, interaction, ← Finset.sum_add_distrib, exp_sum]
  refine Finset.prod_congr rfl fun e _ => ?_
  have hs (i : V) : spin (twist c z i) = spin (c i) * spin (z i) := by
    unfold twist
    cases c i <;> cases z i <;> norm_num [spin]
  unfold factor
  rw [hs, hs]
  cases c e.1 <;> cases c e.2 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, show spin false = -1 by rfl,
      show spin true = 1 by rfl] <;>
    first | (apply congrArg exp; ring) | (refine exp_zero.symm.trans (congrArg exp ?_); ring)

lemma fields_eq (c z : Paint V) (h t : ℝ) :
    (∏ i, exp (2 * (if c i then h else t) * spin (z i))) =
      exp ((h + t) * total z + (h - t) * total (twist c z)) := by
  rw [total, total, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  unfold twist
  cases c i <;> cases z i <;> simp [spin] <;> ring

lemma pair_eq (J : V × V → ℝ) (h t : ℝ) :
    weigh h t (fun c z => ∏ e, factor e (J e) c z) = Z J (h + t) * Z J (h - t) := by
  let f := fun p : Paint V × Paint V => (∏ e, factor e (J e) p.1 p.2) *
    ∏ i, exp (2 * (if p.1 i then h else t) * spin (p.2 i))
  let g := fun p : Paint V × Paint V => free J (h+t) p.1 * free J (h-t) p.2
  have hfg : ∀ p, f p = g (pair p) := by
    rintro ⟨c,z⟩
    change (∏ e, factor e (J e) c z) * _ = free J (h+t) z * free J (h-t) (twist c z)
    rw [factors_eq, fields_eq, free, free, ← exp_add, ← exp_add]
    congr 1
    ring
  have hx := Fintype.sum_equiv pair f g hfg
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hx
  unfold Z
  rw [Finset.sum_mul_sum]
  exact hx

lemma free_tilt (J : V × V → ℝ) (hj : ∀ e, 0 ≤ J e) (hh : 0 < h) (ht : 0 ≤ t)
    (th : t ≤ h) :
    Z J (h + t) * Z J (h - t) ≤ exp (cost h * t^2 * Fintype.card V) * (Z J h * Z J h) := by
  have hx := all_bonds J hj hh ht th
  unfold PositiveTilt at hx
  simpa only [pair_eq, add_zero, sub_zero] using hx

end

section
open Real
open scoped Classical
variable {V : Type} [Fintype V] {h t B : ℝ}

/-- A finite exponential moment bound, from the tangent line at the mean. -/
lemma mean_exp {α : Type} [Fintype α] [Nonempty α] (w f : α → ℝ)
    (hw : ∀ i, 0 < w i) (t : ℝ) :
    exp (t * mean w f) * (∑ i, w i) ≤ ∑ i, w i * exp (t * f i) := by
  let a := t * mean w f
  have h0 : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hm : a * (∑ i, w i) = t * ∑ i, w i * f i := by
    rw [show a = t * mean w f by rfl, mean, mul_assoc, div_mul_cancel₀ _ h0.ne']
  have hu (i) : exp a * (t * (w i * f i) - a * w i + w i) ≤ w i * exp (t * f i) := by
    calc
      _ = w i * (exp a * ((t * f i - a) + 1)) := by ring
      _ ≤ w i * (exp a * exp (t * f i - a)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_one_le_exp _)
          (exp_pos _).le) (hw i).le
      _ = _ := by rw [← exp_add, add_sub_cancel]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hm, sub_self, zero_add] at hsum
  exact hsum

/-- Changing the energy by at most B costs at most twice B in a
logarithmic moment estimate, including its normalizer. -/
lemma boundary_tilt (J : V × V → ℝ) (w : Paint V → ℝ) (h t B : ℝ)
    (hw : ∀ z, 0 < w z)
    (hw₁ : ∀ z, free J h z ≤ exp B * w z) (hw₂ : ∀ z, w z ≤ exp B * free J h z) :
    exp (t * mean w total) * Z J h ≤ exp (2*B) * Z J (h+t) := by
  have hlow : Z J h ≤ exp B * ∑ z, w z := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun z _ => hw₁ z)
  have hu : (∑ z, w z * exp (t * total z)) ≤ exp B * Z J (h+t) := by
    unfold Z
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    apply le_trans (mul_le_mul_of_nonneg_right (hw₂ z) (exp_pos _).le)
    rw [mul_assoc, free, free, ← exp_add]
    apply le_of_eq
    congr 2
    ring
  calc
    _ ≤ exp (t * mean w total) * (exp B * ∑ z, w z) :=
      mul_le_mul_of_nonneg_left hlow (exp_pos _).le
    _ = exp B * (exp (t * mean w total) * ∑ z, w z) := by ring
    _ ≤ exp B * (exp B * Z J (h+t)) :=
      mul_le_mul_of_nonneg_left ((mean_exp w total hw t).trans hu) (exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← exp_add, two_mul]

end

section
open Real
open scoped Classical
variable {V : Type} [Fintype V] {h t B : ℝ}

lemma Z_pos (J : V × V → ℝ) (h : ℝ) : 0 < Z J h :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

lemma gap_bound (J : V × V → ℝ) (hj : ∀ e, 0 ≤ J e) (hh : 0 < h)
    (ht : 0 ≤ t) (th : t ≤ h) (w : Bool → Paint V → ℝ)
    (hw : ∀ b z, 0 < w b z)
    (hw₁ : ∀ b z, free J h z ≤ exp B * w b z)
    (hw₂ : ∀ b z, w b z ≤ exp B * free J h z) :
    t * (mean (w true) total - mean (w false) total) ≤
      4*B + cost h * t^2 * Fintype.card V := by
  have hp := boundary_tilt J (w true) h t B (hw true) (hw₁ true) (hw₂ true)
  have hm := boundary_tilt J (w false) h (-t) B (hw false) (hw₁ false) (hw₂ false)
  have hx := mul_le_mul hp hm
    (mul_nonneg (exp_pos _).le (Z_pos _ _).le) (mul_nonneg (exp_pos _).le (Z_pos _ _).le)
  rw [mul_mul_mul_comm, ← exp_add, mul_mul_mul_comm (exp (2*B)), ← exp_add, ← sub_eq_add_neg] at hx
  have hy := hx.trans (mul_le_mul_of_nonneg_left (free_tilt J hj hh ht th) (exp_pos _).le)
  rw [← mul_assoc (exp (2*B+2*B)), ← exp_add] at hy
  have hz := exp_le_exp.mp ((mul_le_mul_iff_left₀ (mul_pos (Z_pos J h) (Z_pos J h))).mp hy)
  linarith

end

section
open Real
variable {J h t : ℝ} {U V : Finset Site}

lemma bond_nn (i j : Site) : 0 ≤ bond i j := by unfold bond; split <;> norm_num

lemma bond_comm (i j : Site) : bond i j = bond j i := by
  have he : j ∈ nbr i ↔ i ∈ nbr j := by
    simp only [nbr, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    omega
  simp [bond, he]

lemma nbr_card (i : Site) : (nbr i).card = 4 := by
  unfold nbr
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] <;> omega

def missing (V : Finset Site) (i : Site) := 4 - ∑ j : V, bond i j

lemma missing_eq (V : Finset Site) (i : Site) :
    missing V i = 4 - ((V ∩ nbr i).card : ℝ) := by
  rw [missing, Finset.sum_coe_sort V (bond i)]
  simp only [bond, Finset.sum_boole, Finset.filter_mem_eq_inter]

lemma missing_nn (V : Finset Site) (i : Site) : 0 ≤ missing V i := by
  have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := V) (s₂ := nbr i))
  rw [nbr_card] at hle
  rw [missing_eq, sub_nonneg]
  exact_mod_cast hle

def skin (J : ℝ) (V : Finset Site) := ∑ i : V, J * missing V i

def lattice (J : ℝ) (V : Finset Site) (e : V × V) : ℝ := J / 2 * bond e.1 e.2

def weight (J h : ℝ) (V : Finset Site) (b : Bool) (z : Paint V) :=
  exp (energy J h V b z)

lemma energy_split (J h : ℝ) (V : Finset Site) (b : Bool) (z : Paint V) :
    energy J h V b z = interaction (lattice J V) z + h * total z +
    ∑ i : V, spin b * (J * missing V i) * spin (z i) := by
  simp only [energy, interaction, Fintype.sum_prod_type, lattice, missing, total,
    Finset.mul_sum, add_mul, Finset.sum_add_distrib, add_assoc]

lemma perturb (hj : 0 ≤ J) (h : ℝ) (V : Finset Site) (b : Bool) (z : Paint V) :
    free (lattice J V) h z ≤ exp (skin J V) * weight J h V b z ∧
      weight J h V b z ≤ exp (skin J V) * free (lattice J V) h z := by
  have hx : |∑ i : V, spin b * (J * missing V i) * spin (z i)| ≤ skin J V := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro i _
    have hspin (s : Bool) : |spin s| = 1 := by cases s <;> simp [spin]
    rw [abs_mul, abs_mul, hspin, hspin, one_mul, mul_one,
      abs_of_nonneg (mul_nonneg hj (missing_nn V i))]
  rw [free, weight, energy_split, ← exp_add, ← exp_add, exp_le_exp, exp_le_exp]
  constructor <;> linarith [abs_le.mp hx]

def mag (i : Site) (σ : Config) := spin (σ i)

def diff (J h : ℝ) (V : Finset Site) (i : Site) :=
  expect J h V true (mag i) - expect J h V false (mag i)

lemma mean_total (J h : ℝ) (V : Finset Site) (b : Bool) :
    mean (weight J h V b) total = ∑ i : V, expect J h V b (mag i) := by
  unfold expect mean total
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [weight, mag, fill, div_eq_mul_inv, Finset.sum_mul]

lemma lattice_gap (hj : 0 ≤ J) (hh : 0 < h) (ht : 0 ≤ t) (th : t ≤ h) (V : Finset Site) :
    t * (∑ i : V, diff J h V i) ≤ 4 * skin J V + cost h * t^2 * V.card := by
  have hx := gap_bound (lattice J V)
    (fun e => mul_nonneg (by positivity) (bond_nn _ _)) hh ht th (weight J h V)
    (fun _ _ => exp_pos _) (fun b z => (perturb hj h V b z).1)
    (fun b z => (perturb hj h V b z).2)
  unfold diff
  rw [Finset.sum_sub_distrib, ← mean_total, ← mean_total, ← Fintype.card_coe]
  have hdec : (fun a b : ↥V => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ↥V) := Subsingleton.elim _ _
  rw [hdec] at hx
  exact hx

end

section
open Real
variable {J h t : ℝ} {U V : Finset Site}

lemma mean_sub_const {α : Type} [Fintype α] (w f : α → ℝ) (c : ℝ)
    (hw : 0 < ∑ z, w z) :
    mean w (fun z => f z - c) = mean w f - c := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [sub_div, mul_div_cancel_left₀ _ hw.ne']

lemma mean_order {α : Type} [Fintype α] [DistribLattice α] [OrderBot α]
    (w v f g : α → ℝ) (hw : ∀ z, 0 ≤ w z) (hv : ∀ z, 0 ≤ v z)
    (h₁ : 0 < ∑ z, w z) (h₂ : 0 < ∑ z, v z)
    (hl : ∀ x y, w x * v y ≤ w (x ⊓ y) * v (x ⊔ y))
    (hf : Monotone f) (hfg : ∀ z, f z ≤ g z) : mean w f ≤ mean v g := by
  let c := f ⊥
  have h0 (x) : 0 ≤ f x - c := sub_nonneg.mpr (hf bot_le)
  have h0' (x) : 0 ≤ g x - c := sub_nonneg.mpr ((hf bot_le).trans (hfg x))
  have hc := four_functions_theorem_univ
    (fun z => w z * (f z - c)) v w (fun z => v z * (g z - c))
    (fun z => mul_nonneg (hw z) (h0 z)) hv hw (fun z => mul_nonneg (hv z) (h0' z))
    (fun x y => by
      rw [mul_right_comm, ← mul_assoc]
      exact mul_le_mul (hl x y) (sub_le_sub ((hf le_sup_left).trans (hfg _)) le_rfl)
        (h0 x) (mul_nonneg (hw _) (hv _)))
  have hx : mean w (fun z => f z - c) ≤ mean v (fun z => g z - c) := by
    rw [mean, mean, div_le_div_iff₀ h₁ h₂, mul_comm _ (∑ z, w z)]
    exact hc
  rw [mean_sub_const _ _ _ h₁, mean_sub_const _ _ _ h₂] at hx
  linarith

lemma spin_mono : Monotone spin := by
  intro b d h
  cases b <;> cases d <;> norm_num [spin, Bool.le_iff_imp] at *

lemma fill_mono {b d : Bool} (hb : b ≤ d) {σ τ : V → Bool} (hx : σ ≤ τ) :
    fill V b σ ≤ fill V d τ := by
  intro i
  unfold fill
  split
  · apply hx
  · exact hb

lemma pair_order (x y u v : Bool) :
    spin x * spin y + spin u * spin v ≤
      spin (x ⊓ u) * spin (y ⊓ v) + spin (x ⊔ u) * spin (y ⊔ v) := by
  cases x <;> cases y <;> cases u <;> cases v <;> norm_num [spin]

lemma site_order {a b : ℝ} (hab : a ≤ b) (x y : Bool) :
    a * spin x + b * spin y ≤ a * spin (x ⊓ y) + b * spin (x ⊔ y) := by
  cases x <;> cases y <;> norm_num [spin]
  linarith

end

section
open Real
variable {J h t : ℝ} {U V : Finset Site}

open scoped Classical
lemma weight_order (hj : 0 ≤ J) (h : ℝ) (V : Finset Site) {b d : Bool} (hb : b ≤ d)
    (σ τ : V → Bool) :
    weight J h V b σ * weight J h V d τ ≤
      weight J h V b (σ ⊓ τ) * weight J h V d (σ ⊔ τ) := by
  simp only [weight, ← exp_add, exp_le_exp, energy]
  rw [add_add_add_comm, add_add_add_comm (∑ i : V, ∑ j : V,
    J / 2 * bond i j * spin ((σ ⊓ τ) i) * spin ((σ ⊓ τ) j))]
  apply add_le_add
  · simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hp : 0 ≤ J / 2 * bond i j := mul_nonneg (by positivity) (bond_nn _ _)
    simpa only [mul_add, ← mul_assoc, Pi.inf_apply, Pi.sup_apply] using
      mul_le_mul_of_nonneg_left (pair_order (σ i) (σ j) (τ i) (τ j)) hp
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => site_order
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (spin_mono hb)
        (mul_nonneg hj (missing_nn V i)))) (σ i) (τ i)

def trimmed (J h : ℝ) (V : Finset Site) (b : Bool) (P : (V → Bool) → Prop)
    (σ : V → Bool) : ℝ := if P σ then weight J h V b σ else 0

def under (J h : ℝ) (V : Finset Site) (b : Bool) (P : (V → Bool) → Prop)
    (f : Config → ℝ) :=
  mean (trimmed J h V b P) (fun σ => f (fill V b σ))

lemma trim_nn (J h : ℝ) (V : Finset Site) (b : Bool) (P : (V → Bool) → Prop) (σ) :
    0 ≤ trimmed J h V b P σ := by
  unfold trimmed weight
  split <;> positivity

lemma trim_pos (J h : ℝ) (V : Finset Site) (b : Bool) (P : (V → Bool) → Prop)
    (hp : P (fun _ => b)) : 0 < ∑ σ, trimmed J h V b P σ := by
  apply Finset.sum_pos' (fun σ _ => trim_nn _ _ _ _ _ _)
  exact ⟨fun _ => b, Finset.mem_univ _, by rw [trimmed, if_pos hp]; exact exp_pos _⟩

lemma under_order (hj : 0 ≤ J) (h : ℝ) (V : Finset Site) {b d : Bool} (hb : b ≤ d)
    {P Q : (V → Bool) → Prop} (hp : P (fun _ => b)) (hq : Q (fun _ => d))
    (hpq : ∀ σ τ, P σ → Q τ → P (σ ⊓ τ) ∧ Q (σ ⊔ τ))
    {f : Config → ℝ} (hf : Monotone f) :
    under J h V b P f ≤ under J h V d Q f := by
  refine mean_order _ _ _ _ (trim_nn _ _ _ _ _) (trim_nn _ _ _ _ _)
    (trim_pos _ _ _ _ _ hp) (trim_pos _ _ _ _ _ hq) ?_
    (fun _ _ hστ => hf (fill_mono le_rfl hστ)) (fun σ => hf (fill_mono hb le_rfl))
  intro σ τ
  by_cases hs : P σ
  · by_cases ht : Q τ
    · obtain ⟨hu,hv⟩ := hpq σ τ hs ht
      simpa only [trimmed, if_pos hs, if_pos ht, if_pos hu, if_pos hv] using
        weight_order hj h V hb σ τ
    · rw [show trimmed J h V d Q τ = 0 by simp [trimmed, ht], mul_zero]
      exact mul_nonneg (trim_nn _ _ _ _ _ _) (trim_nn _ _ _ _ _ _)
  · rw [show trimmed J h V b P σ = 0 by simp [trimmed, hs], zero_mul]
    exact mul_nonneg (trim_nn _ _ _ _ _ _) (trim_nn _ _ _ _ _ _)

lemma under_full (J h : ℝ) (V : Finset Site) (b : Bool) (f : Config → ℝ) :
    under J h V b (fun _ => True) f = expect J h V b f := by
  simp [under, mean, trimmed, expect, weight]

lemma order_expect (hj : 0 ≤ J) (h : ℝ) (V : Finset Site)
    {f : Config → ℝ} (hf : Monotone f) :
    expect J h V false f ≤ expect J h V true f := by
  rw [← under_full, ← under_full]
  exact under_order hj h V (by decide) trivial trivial (fun _ _ _ _ => ⟨trivial,trivial⟩) hf

end

section
open Real
variable {J h t : ℝ} {U V : Finset Site}

def delta (b : Bool) (s : Bool) : ℝ := spin s - spin b

def centered (J h : ℝ) (V : Finset Site) (b : Bool) (z : Paint V) : ℝ :=
  (∑ i : V, ∑ j : V, (J / 2 * bond i j) * delta b (z i) * delta b (z j)) +
  ∑ i : V, (h + 4*J*spin b) * delta b (z i)

lemma skew_sum (J : ℝ) (V : Finset Site) (b : Bool) (z : Paint V) :
    (∑ i : V, ∑ j : V, J / 2 * bond i j * spin b * (spin (z j) - spin (z i))) = 0 := by
  let k := fun i j : V => J / 2 * bond i j * spin b * (spin (z j) - spin (z i))
  have h : (∑ i, ∑ j, k i j) = -(∑ i, ∑ j, k i j) := by
    conv => lhs; rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold k
    rw [bond_comm i.val j.val]
    ring
  change (∑ i, ∑ j, k i j) = 0
  linarith

lemma center_eq (J h : ℝ) (V : Finset Site) (b : Bool) (z : Paint V) :
    energy J h V b z - energy J h V b (fun _ => b) = centered J h V b z := by
  have hf (i : V) : (h + spin b * (J * (4 - ∑ j : V, bond i j))) * spin (z i) -
      (h + spin b * (J * (4 - ∑ j : V, bond i j))) * spin b =
      (h + 4*J*spin b) * delta b (z i) -
        ∑ j : V, J * bond i j * spin b * delta b (z i) := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    unfold delta
    ring
  have hp (i j : V) : (J / 2 * bond i j) * spin (z i) * spin (z j) -
      (J / 2 * bond i j) * spin b * spin b - J * bond i j * spin b * delta b (z i) =
        J / 2 * bond i j * delta b (z i) * delta b (z j) +
        J / 2 * bond i j * spin b * (spin (z j) - spin (z i)) := by
    unfold delta
    ring
  unfold energy centered
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp_rw [hf]
  rw [Finset.sum_sub_distrib (f := fun i : V => (h + 4 * J * spin b) * delta b (z i)),
    ← add_sub_assoc, add_sub_right_comm, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, hp, Finset.sum_add_distrib]
  rw [skew_sum, add_zero]

end

section
open Real
variable {J h t : ℝ} {U V : Finset Site}

open scoped Classical

/-- Pin all sites outside the embedded region to the boundary spin. -/
def pinned (e : ↥U ↪ ↥V) (b : Bool) (z : Paint V) : Prop :=
  ∀ j, j ∉ Set.range e → z j = b

def extend (e : ↥U ↪ ↥V) (b : Bool) (z : Paint U) : Paint V :=
  fun j => if hj : j ∈ Set.range e then z hj.choose else b

lemma ext_at (e : ↥U ↪ ↥V) (b : Bool) (z : Paint U) (i : U) :
    extend e b z (e i) = z i := by
  unfold extend
  rw [dif_pos (Set.mem_range_self i)]
  exact congrArg z (e.injective (Set.mem_range_self (f := e) i).choose_spec)

lemma ext_out (e : ↥U ↪ ↥V) (b : Bool) (z : Paint U) : pinned e b (extend e b z) :=
  fun _ hj => dif_neg hj

lemma ext_inj (e : ↥U ↪ ↥V) (b : Bool) : Function.Injective (extend e b) := by
  intro z w h
  funext i
  rw [← ext_at e b z i, ← ext_at e b w i, h]

lemma ext_image (e : ↥U ↪ ↥V) (b : Bool) (z : Paint V) (hz : pinned e b z) :
    z ∈ Set.range (extend e b) := by
  refine ⟨fun i => z (e i), ?_⟩
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    rw [ext_at]
  · exact (ext_out e b _ _ hj).trans (hz j hj).symm

def Preserves (e : ↥U ↪ ↥V) : Prop := ∀ i j, bond (e i) (e j) = bond i j

lemma center_extend (J h : ℝ) (b : Bool) (e : ↥U ↪ ↥V) (he : Preserves e)
    (z : Paint U) : centered J h U b z = centered J h V b (extend e b z) := by
  have h0 (j) (hj : j ∉ Set.range e) : delta b (extend e b z j) = 0 := by
    rw [ext_out _ _ _ _ hj, delta, sub_self]
  unfold centered
  congr 1
  · refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
    · intro i hi
      simp [h0 i hi]
    · intro i
      refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
      · intro j hj
        rw [h0 j hj, mul_zero]
      · intro j
        rw [he, ext_at, ext_at]
  · refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
    · intro i hi
      rw [h0 i hi, mul_zero]
    · intro i
      rw [ext_at]

lemma weight_extend (J h : ℝ) (b : Bool) (e : ↥U ↪ ↥V) (he : Preserves e)
    (z : Paint U) :
    trimmed J h V b (pinned e b) (extend e b z) =
      exp (energy J h V b (fun _ => b) - energy J h U b (fun _ => b)) * weight J h U b z := by
  have hc := center_extend J h b e he z
  rw [← center_eq, ← center_eq] at hc
  unfold trimmed
  rw [if_pos (ext_out e b z), weight, weight, ← exp_add]
  congr 1
  linarith

end

section
open Real
variable {J h t : ℝ} {U V : Finset Site}

open scoped Classical

lemma under_embed (J h : ℝ) (b : Bool) (e : ↥U ↪ ↥V) (he : Preserves e)
    (f g : Config → ℝ)
    (hf : ∀ z : Paint U, f (fill V b (extend e b z)) = g (fill U b z)) :
    under J h V b (pinned e b) f = expect J h U b g := by
  let c := exp (energy J h V b (fun _ => b) - energy J h U b (fun _ => b))
  have hc : c ≠ 0 := (exp_pos _).ne'
  let w := trimmed J h V b (pinned e b)
  have h0 (z) (hz : z ∉ Set.range (extend e b)) : w z = 0 :=
    if_neg (fun hpin => hz (ext_image e b z hpin))
  have den : c * (∑ z, weight J h U b z) = ∑ z, w z := by
    rw [Finset.mul_sum]
    exact Fintype.sum_of_injective _ (ext_inj e b) _ _ h0
      (fun z => (weight_extend J h b e he z).symm)
  have num : c * (∑ z, weight J h U b z * g (fill U b z)) =
      ∑ z, w z * f (fill V b z) := by
    rw [Finset.mul_sum]
    apply Fintype.sum_of_injective _ (ext_inj e b)
    · intro z hz
      rw [h0 z hz, zero_mul]
    · intro z
      rw [hf, ← mul_assoc]
      exact congrArg (· * g (fill U b z)) (weight_extend J h b e he z).symm
  change (∑ z, w z * f (fill V b z)) / (∑ z, w z) =
    (∑ z, weight J h U b z * g (fill U b z)) / ∑ z, weight J h U b z
  rw [← num, ← den, mul_div_mul_left _ _ hc]

lemma squeeze_embed (hj : 0 ≤ J) (h : ℝ) (e : ↥U ↪ ↥V) (he : Preserves e)
    (f g : Config → ℝ) (hm : Monotone f)
    (hf : ∀ b (z : Paint U), f (fill V b (extend e b z)) = g (fill U b z)) :
    expect J h V true f ≤ expect J h U true g ∧
    expect J h U false g ≤ expect J h V false f := by
  constructor
  · rw [← under_embed J h true e he f g (hf true), ← under_full]
    refine under_order hj h V le_rfl trivial (fun _ _ => rfl) ?_ hm
    intro σ τ _ ht
    refine ⟨trivial,fun j hj => ?_⟩
    rw [Pi.sup_apply, ht j hj]
    cases σ j <;> rfl
  · rw [← under_embed J h false e he f g (hf false), ← under_full]
    refine under_order hj h V le_rfl (fun _ _ => rfl) trivial ?_ hm
    intro σ τ hs _
    refine ⟨fun j hj => ?_,trivial⟩
    rw [Pi.inf_apply, hs j hj]
    cases τ j <;> rfl

def inclusion (hu : U ⊆ V) : ↥U ↪ ↥V where
  toFun i := ⟨i.val,hu i.property⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun x : ↥V => x.val) h)

lemma fill_embed (hu : U ⊆ V) (b : Bool) (z : Paint U) :
    fill V b (extend (inclusion hu) b z) = fill U b z := by
  funext i
  by_cases hi : i ∈ U
  · rw [fill, dif_pos (hu hi), fill, dif_pos hi]
    exact ext_at (inclusion hu) b z ⟨i,hi⟩
  · rw [fill, fill, dif_neg hi]
    split
    · apply ext_out
      rintro ⟨j,hj⟩
      have hji : j.val = i := congrArg Subtype.val hj
      exact hi (hji ▸ j.property)
    · rfl

lemma nested (hj : 0 ≤ J) (h : ℝ) (hu : U ⊆ V) {f : Config → ℝ} (hm : Monotone f) :
    expect J h V true f ≤ expect J h U true f ∧
    expect J h U false f ≤ expect J h V false f :=
  squeeze_embed hj h (inclusion hu) (fun _ _ => rfl) f f hm
    (fun b z => congrArg f (fill_embed hu b z))

end

section
open Real
variable {J h t : ℝ} {U V : Finset Site}

def box (n : ℕ) : Finset Site :=
  Finset.Icc (0 : ℤ) (n+1) ×ˢ Finset.Icc (0 : ℤ) (n+1)

def coreBox (n : ℕ) : Finset Site :=
  Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n

lemma box_card (n : ℕ) : (box n).card = (n+2)^2 := by
  have hi : (Finset.Icc (0 : ℤ) (n+1)).card = n+2 := by rw [Int.card_Icc]; omega
  rw [box, Finset.card_product, hi, sq]

lemma core_card (n : ℕ) : (coreBox n).card = n^2 := by
  have hi : (Finset.Icc (1 : ℤ) n).card = n := by rw [Int.card_Icc]; omega
  rw [coreBox, Finset.card_product, hi, sq]

lemma surrounding (n : ℕ) (i : Site) (hi : i ∈ coreBox n) :
    i ∈ box n ∧ nbr i ⊆ box n := by
  simp only [coreBox, Finset.mem_product, Finset.mem_Icc] at hi
  simp only [box, Finset.mem_product, Finset.mem_Icc, nbr, Finset.insert_subset_iff,
    Finset.singleton_subset_iff]
  omega

lemma skin_box (hj : 0 ≤ J) (n : ℕ) : 4 * skin J (box n) ≤ 64 * J * ((n:ℝ)+2) := by
  have hu : coreBox n ⊆ box n := fun i hi => (surrounding n i hi).1
  have h0 : ∑ i ∈ coreBox n, J * missing (box n) i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [missing_eq, Finset.inter_eq_right.mpr (surrounding n i hi).2, nbr_card]
    norm_num
  have hc : ((box n \ coreBox n).card : ℝ) = 4 * (n:ℝ) + 4 := by
    rw [Finset.card_sdiff_of_subset hu, Nat.cast_sub (Finset.card_le_card hu), box_card, core_card]
    push_cast
    ring
  have hupp := Finset.sum_le_card_nsmul (box n \ coreBox n)
    (fun i => J * missing (box n) i) (J * 4) (fun i _ => by
      rw [missing_eq]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) hj)
  rw [Finset.sum_sdiff_eq_sub hu, h0, sub_zero, nsmul_eq_mul, hc] at hupp
  rw [skin, Finset.sum_coe_sort (box n) (fun i => J * missing (box n) i)]
  linarith

lemma small_site (hj : 0 ≤ J) (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Finset Site, ∃ i : V, diff J h V i < ε := by
  have hc : 0 < cost h := by linarith [cost_ge h]
  let t := min h (ε / (2 * cost h))
  have ht : 0 < t := lt_min hh (by positivity)
  have th : t ≤ h := min_le_left _ _
  have hte : t * (2 * cost h) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hd : 0 < t * ε - cost h * t^2 := by
    have hl : 0 < ε - cost h * t := by linarith
    nlinarith [mul_pos ht hl]
  obtain ⟨n,hn⟩ := exists_nat_gt (64*J / (t * ε - cost h * t^2))
  have hh' : 64*J < ((n:ℝ)+2) * (t * ε - cost h * t^2) :=
    (div_lt_iff₀ hd).mp (by linarith)
  have hb := mul_lt_mul_of_pos_left hh' (show (0:ℝ) < (n:ℝ)+2 by positivity)
  have ha := lattice_gap hj hh ht.le th (box n)
  have hx : t * (∑ i : box n, diff J h (box n) i) < t * ∑ _ : box n, ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, box_card]
    rw [box_card] at ha
    push_cast at ha ⊢
    linarith [skin_box hj n]
  obtain ⟨i,_,hi⟩ := Finset.exists_lt_of_sum_lt ((mul_lt_mul_iff_right₀ ht).mp hx)
  exact ⟨box n, i, hi⟩

end

section
open Real
variable {J h t : ℝ} {U V : Finset Site}

lemma mono_mag (i : Site) : Monotone (mag i) := fun _ _ h => spin_mono (h i)

lemma diff_nn (hj : 0 ≤ J) (h : ℝ) (V : Finset Site) (i : Site) :
    0 ≤ diff J h V i := sub_nonneg.mpr (order_expect hj h V (mono_mag i))

lemma diff_nested (hj : 0 ≤ J) (h : ℝ) (hu : U ⊆ V) (i : Site) :
    diff J h V i ≤ diff J h U i :=
  let hc := nested hj h hu (mono_mag i)
  sub_le_sub hc.1 hc.2

def translate (U : Finset Site) (a : Site) : ↥U ↪ ↥(U.image (· + a)) where
  toFun i := ⟨i.val + a, Finset.mem_image_of_mem _ i.property⟩
  inj' i j he := Subtype.ext (add_right_cancel (show i.val + a = j.val + a from
    congrArg (fun w : ↥(U.image (· + a)) => w.val) he))

lemma translated (U : Finset Site) (a : Site) : Preserves (translate U a) := by
  intro i j
  change bond (i.val + a) (j.val + a) = bond i.val j.val
  have h : j.val + a ∈ nbr (i.val + a) ↔ j.val ∈ nbr i.val := by
    simp only [nbr, Prod.fst_add, Prod.snd_add, Finset.mem_insert,
      Finset.mem_singleton, Prod.ext_iff]
    omega
  simp only [bond, h]

lemma shift_diff (hj : 0 ≤ J) (h : ℝ) (U : Finset Site) (i : U) (a : Site) :
    diff J h (U.image (· + a)) (i.val + a) ≤ diff J h U i := by
  let e := translate U a
  have ht (b : Bool) (z : Paint U) :
      mag (i.val+a) (fill (U.image (· + a)) b (extend e b z)) = mag i (fill U b z) := by
    rw [mag, mag, fill, dif_pos (Finset.mem_image_of_mem (· + a) i.property),
      fill, dif_pos i.property]
    exact congrArg spin (ext_at e b z i)
  have he := squeeze_embed hj h e (translated U a) _ _ (mono_mag _) ht
  exact sub_le_sub he.1 he.2

lemma site_tends (hj : 0 ≤ J) (hh : 0 < h ∨ J = 0) (i : Site) :
    Tendsto (fun V => diff J h V i) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha =>
    Eventually.of_forall fun V => ha.trans_le (diff_nn hj h V i), ?_⟩
  intro ε hε
  have he : ∃ U : Finset Site, ∃ j : U, diff J h U j < ε := by
    rcases hh with hp|rfl
    · exact small_site hj hp hε
    · refine ⟨{i},⟨i,by simp⟩,?_⟩
      simpa [diff, expect, mean, energy, mag, fill] using hε
  obtain ⟨U,j,hj'⟩ := he
  have hd := shift_diff hj h U j (i - j.val)
  rw [add_sub_cancel] at hd
  filter_upwards [eventually_ge_atTop (U.image (· + (i - j.val)))] with V hV
  exact (diff_nested hj h hV i).trans_lt (hd.trans_lt hj')

end

section
open Real
variable {J h t : ℝ} {U V : Finset Site}

lemma expect_add (J h : ℝ) (V : Finset Site) (b : Bool) (f g : Config → ℝ) :
    expect J h V b (fun z => f z + g z) = expect J h V b f + expect J h V b g := by
  simp only [expect, mean, mul_add, Finset.sum_add_distrib, add_div]

lemma expect_sub (J h : ℝ) (V : Finset Site) (b : Bool) (f g : Config → ℝ) :
    expect J h V b (fun z => f z - g z) = expect J h V b f - expect J h V b g := by
  simp only [expect, mean, mul_sub, Finset.sum_sub_distrib, sub_div]

def localSum (D : Finset Site) (z : Config) := ∑ i ∈ D, mag i z

lemma local_mono (D : Finset Site) : Monotone (localSum D) :=
  fun _ _ ha => Finset.sum_le_sum fun i _ => mono_mag i ha

lemma local_expect (J h : ℝ) (V D : Finset Site) (b : Bool) :
    expect J h V b (localSum D) = ∑ i ∈ D, expect J h V b (mag i) := by
  induction D using Finset.induction_on with
  | empty => simp [localSum, expect, mean]
  | @insert i D hi ih =>
    have he : localSum (insert i D) = fun z => mag i z + localSum D z := by
      funext z
      exact Finset.sum_insert hi
    rw [he, expect_add, ih, Finset.sum_insert hi]

lemma local_tends (hj : 0 ≤ J) (hh : 0 < h ∨ J = 0) (D : Finset Site) :
    Tendsto (fun V => expect J h V true (localSum D) - expect J h V false (localSum D))
      atTop (𝓝 0) := by
  have hs := tendsto_finsetSum (f := fun i V => diff J h V i) (a := fun _ => 0) D
    (fun i _ => site_tends hj hh i)
  simp only [diff, Finset.sum_sub_distrib, Finset.sum_const_zero] at hs
  simpa only [local_expect] using hs

/-- Along an ordered pair on which the indicator changes, the local
spin sum increases by at least two. -/
lemma monotone_pair {A : Set Config} {D : Finset Site}
    (ha : ∀ σ τ : Config, (∀ i ∈ D, σ i = τ i) → (σ ∈ A ↔ τ ∈ A)) :
    Monotone (fun σ => localSum D σ + A.indicator (fun _ => (1:ℝ)) σ) ∧
    Monotone (fun σ => localSum D σ - A.indicator (fun _ => (1:ℝ)) σ) := by
  classical
  have H (σ τ : Config) (hστ : σ ≤ τ) :
      localSum D σ + A.indicator (fun _ => (1:ℝ)) σ ≤
        localSum D τ + A.indicator (fun _ => (1:ℝ)) τ ∧
      localSum D σ - A.indicator (fun _ => (1:ℝ)) σ ≤
        localSum D τ - A.indicator (fun _ => (1:ℝ)) τ := by
    by_cases he : ∀ i ∈ D, σ i = τ i
    · have hm := local_mono D hστ
      simp [Set.indicator, ha σ τ he, hm]
    push Not at he
    obtain ⟨i,hi,hne⟩ := he
    have hd : mag i σ + 2 = mag i τ := by
      have hx := hστ i
      unfold mag
      revert hx hne
      cases σ i <;> cases τ i <;> norm_num [spin, Bool.le_iff_imp]
    have hm := local_mono (D.erase i) hστ
    have hu (z : Config) : localSum D z = mag i z + localSum (D.erase i) z :=
      (Finset.add_sum_erase _ _ hi).symm
    rw [hu σ, hu τ]
    simp only [Set.indicator]
    split_ifs <;> constructor <;> linarith
  exact ⟨fun _ _ h => (H _ _ h).1, fun _ _ h => (H _ _ h).2⟩

end

section
open Real
variable {J h t : ℝ} {U V : Finset Site}

lemma plus_limit (hj : 0 ≤ J) (h : ℝ) {f : Config → ℝ} (hf : Monotone f) :
    ∃ p : ℝ, Tendsto (fun V => expect J h V true f) atTop (𝓝 p) := by
  have ha : Antitone (fun V => expect J h V true f) :=
    fun _ _ hu => (nested hj h hu hf).1
  refine ⟨_, tendsto_atTop_ciInf ha ⟨expect J h ∅ false f, ?_⟩⟩
  rintro _ ⟨V,rfl⟩
  exact (nested hj h (Finset.empty_subset V) hf).2.trans (order_expect hj h V hf)

/-- The plus and minus limits agree on every cylinder. -/
theorem common (hj : 0 ≤ J) (hh : 0 < h ∨ J = 0) (A : Set Config) (ha : Cylinder A) :
    ∃ p : ℝ, Tendsto (prob J h true A) atTop (𝓝 p) ∧
      Tendsto (prob J h false A) atTop (𝓝 p) := by
  obtain ⟨D,hd⟩ := ha
  obtain ⟨hup,hdn⟩ := monotone_pair hd
  obtain ⟨p,hp⟩ := plus_limit hj h hup
  obtain ⟨q,hq⟩ := plus_limit hj h (local_mono D)
  have hu : Tendsto (prob J h true A) atTop (𝓝 (p-q)) := by
    apply (hp.sub hq).congr'
    filter_upwards with V
    rw [expect_add, add_sub_cancel_left]
    rfl
  have hg : Tendsto (fun V => prob J h true A V - prob J h false A V) atTop (𝓝 0) := by
    have hs := local_tends hj hh D
    have hn := hs.neg
    rw [neg_zero] at hn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hn hs ?_ ?_
    · intro V
      have hx := order_expect hj h V hup
      rw [expect_add, expect_add] at hx
      change -(expect J h V true (localSum D) - expect J h V false (localSum D)) ≤
        prob J h true A V - prob J h false A V
      unfold prob
      linarith
    · intro V
      have hx := order_expect hj h V hdn
      rw [expect_sub, expect_sub] at hx
      unfold prob
      linarith
  refine ⟨p-q, hu, ?_⟩
  have hlim := hu.sub hg
  rw [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards with V
  exact sub_sub_cancel _ _

end

end
end IsingCounting

theorem OMA.solution : type_of% @OMA.S_mo_152448.main := by
  intro β K H hβ hK hH A hA
  apply IsingCounting.common (mul_nonneg hβ hK) _ A hA
  rcases hβ.eq_or_lt with h0|hp
  · exact Or.inr (by rw [← h0, zero_mul])
  · exact Or.inl (mul_pos hp hH)
