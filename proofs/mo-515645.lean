import OMAStatements.S_mo_515645
import Mathlib

-- Problem: The Sperner question for ordered set partitions
-- Upstream: statements/mo-515645.lean (OMA.S_mo_515645.main)
-- Credit: @damred

/-!
# Adjacent matchings of ordered set partitions

We represent an ordered partition by the flag of its successive unions.
An omitted internal size is called a hole. Between levels k and k+1,
a coarse flag has p = n-k holes. Filling one of them splits a block into
parts of sizes a,b. Each individual split gets the prescribed flow at
the hole times the rate 1 / choose(a+b,a).

For 2n+2 ≤ 7p, a charge depending on the two adjacent positions gives
one unit per coarse flag and at most one per fine flag.

In the complementary range we establish normalized matching. Starting
with constant rates, interpolate to the true rates. A potential on the
(p-1)-subsets equalizes column sums and leaves each row sum equal to p.
The key is the exact identity in `recurrence`, which keeps track of the
edge at one hole and its translates on neighboring rows. At a first zero
edge the column sum C would force the maximum M of (3/4+b) times the
edge multiplier to be large. Here b is the original inverse binomial
rate, not the interpolated one. At the maximizing edge, the same identity
bounds M in the opposite direction: only two neighbors can worsen the
guard, and the commuting square of rates controls their cost. This is
the contradiction in `central_flow`. The potential exists throughout
the interpolation by the maximum principle, without assuming that the
intermediate rates are reversible.

Thus an adjacent matching goes in the direction of the larger level.
Unimodality and pushing an antichain to a mode give the conclusion.

Sources and credits:
* Giovanni Rossi, MathOverflow 515645 and arXiv:2611.34537 (ordered shapes).
* qingzhumengxiao-math, isitsolved.com/journal/2612.00721: omitted cuts,
  inverse binomial rates, local decrement and potential correction in
  a smaller range.
* @Cameron-Lyons, public problem-desk PLAN of 2026-12-11 23:39:
  the two ranges, interpolation, individual edge barrier with denominator
  3/4+b and proposed 2/5 variation bound. Our lower-rank charge uses
  the two adjacent slots rather than a run-averaged rate.
* @wispiANt, merged mo-515645.R1 (#43653): the general rank and antichain
  assembly lemmas reproduced below, and the electrical-flow perspective.

This is a direct proof; no reduction hypotheses are used.
-/

open Finset
noncomputable section
namespace OMA.Sperner
/-! ## Transport on subsets
A row is a p-element set T of omitted cuts. Its incidence at i ∈ T is the
edge to the column T.erase i. We measure flow in units of the row's mass.
-/

open scoped Matrix

abbrev Holes := Finset ℕ
abbrev Rates := Holes → ℕ → ℝ
abbrev Time := Set.Icc (0 : ℝ) 1

def level (V : Holes) (p : ℕ) := V.powersetCard p

lemma mem_level {V X : Holes} {p : ℕ} : X ∈ level V p ↔ X ⊆ V ∧ X.card = p :=
  mem_powersetCard

lemma level_ne {V : Holes} {p : ℕ} (hp : p ≤ V.card) : (level V p).Nonempty := by
  obtain ⟨s, hs, he⟩ := exists_subset_card_eq hp
  exact ⟨s, mem_level.mpr ⟨hs, he⟩⟩

lemma row_erase {V T : Holes} {p i : ℕ} (hT : T ∈ level V p) (hi : i ∈ T) :
    T.erase i ∈ level V (p-1) :=
  mem_level.mpr ⟨(erase_subset _ _).trans (mem_level.mp hT).1, by
    rw [card_erase_of_mem hi, (mem_level.mp hT).2]⟩

lemma col_insert {V X : Holes} {p i : ℕ} (hp : 1 ≤ p)
    (hX : X ∈ level V (p-1)) (hi : i ∈ V \ X) : insert i X ∈ level V p := by
  obtain ⟨hXV,hc⟩ := mem_level.mp hX
  obtain ⟨hV,hnot⟩ := mem_sdiff.mp hi
  exact mem_level.mpr ⟨insert_subset hV hXV, by rw [card_insert_of_notMem hnot]; omega⟩

lemma row_switch {V T : Holes} {p i j : ℕ} (hp : 1 ≤ p)
    (hT : T ∈ level V p) (hi : i ∈ T) (hj : j ∈ V \ T) :
    insert j (T.erase i) ∈ level V p :=
  col_insert hp (row_erase hT hi)
    (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1, fun h => (mem_sdiff.mp hj).2 (mem_of_mem_erase h)⟩)

lemma row_compl {V T : Holes} {p i : ℕ} (hT : T ∈ level V p) (hi : i ∈ T) :
    V \ T.erase i = insert i (V \ T) := by
  ext j
  have hiV := (mem_level.mp hT).1 hi
  simp only [mem_sdiff, mem_erase, mem_insert]
  by_cases h : j = i
  · subst j; simp [hiV]
  · simp [h]

/-- Interpolated rates. No factorization of these rates is assumed for t < 1. -/
def mix (r : Rates) (t : Time) : Rates :=
  fun X j => (1 - t.val) / 2 + t.val * r X j

def total (V : Holes) (r : Rates) (X : Holes) : ℝ := ∑ j ∈ V \ X, r X j

def grad (q : Holes → ℝ) (T : Holes) (i : ℕ) : ℝ :=
  q (T.erase i) - (∑ l ∈ T, q (T.erase l)) / (T.card : ℝ)

def current (q : Holes → ℝ) : Rates := fun T i => 1 + grad q T i

def incoming (V : Holes) (r f : Rates) (X : Holes) : ℝ :=
  ∑ j ∈ V \ X, r X j * f (insert j X) j

lemma current_row (q : Holes → ℝ) (T : Holes) (h : T.Nonempty) :
    ∑ i ∈ T, current q T i = T.card := by
  have ht : (T.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  simp only [current, grad, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
  field_simp
  ring

lemma current_col (V : Holes) (r : Rates) (q : Holes → ℝ) (X : Holes) :
    incoming V r (current q) X = total V r X + incoming V r (grad q) X := by
  simp only [incoming, current, total, mul_add, mul_one, sum_add_distrib]

lemma grad_eq (q : Holes → ℝ) (T : Holes) (i : ℕ) (h : T.Nonempty) :
    grad q T i = (∑ l ∈ T, (q (T.erase i) - q (T.erase l))) / (T.card : ℝ) := by
  · have ht : (T.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
    rw [grad, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div]
    field_simp


lemma mix_pos {r : Rates} {X : Holes} {i : ℕ} (h : 0 < r X i) (t : Time) :
    0 < mix r t X i := by
  unfold mix
  rcases t.property.1.eq_or_lt with ht|ht
  · rw [← ht]; norm_num
  · exact add_pos_of_nonneg_of_pos (by linarith [t.property.2]) (mul_pos ht h)

lemma linear_solve {D : Type} [Fintype D] [DecidableEq D]
    (A : Time → (D → ℝ) →ₗ[ℝ] (D → ℝ)) (b : Time → D → ℝ)
    (hA : ∀ u i, Continuous fun t => A t u i) (hb : Continuous b)
    (h : ∀ t, Function.Injective (A t)) :
    ∃ u : Time → D → ℝ, Continuous u ∧ ∀ t, A t (u t) = b t := by
  let M (t : Time) := LinearMap.toMatrix' (A t)
  have hM : Continuous M := by
    apply continuous_matrix
    intro i j
    simp only [M, LinearMap.toMatrix'_apply]
    exact hA _ _
  have hinv (t : Time) : IsUnit (M t).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro v w hv
    simp only [M, LinearMap.toMatrix'_mulVec] at hv
    exact h t hv
  have hi : Continuous fun t => (M t)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (hM.matrix_det.inv₀ (fun t => (hinv t).ne_zero)).smul hM.matrix_adjugate
  refine ⟨_, hi.matrix_mulVec hb, ?_⟩
  intro t
  rw [← LinearMap.toMatrix'_mulVec]
  change M t *ᵥ ((M t)⁻¹ *ᵥ b t) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hinv t), Matrix.one_mulVec]

section Potential
variable {V : Holes} {p : ℕ} {r : Rates}

def RatePos (V : Holes) (p : ℕ) (r : Rates) : Prop :=
  ∀ X ∈ level V (p-1), ∀ j ∈ V \ X, 0 < r X j

lemma exchange_all {P : Holes → Prop}
    (hstep : ∀ X ∈ level V p, P X → ∀ j ∈ V \ X, ∀ l ∈ X, P ((insert j X).erase l))
    {X : Holes} (hX : X ∈ level V p) (hi : P X) :
    ∀ Y ∈ level V p, P Y := by
  intro Y hY
  obtain ⟨hYV,hy⟩ := mem_level.mp hY
  suffices ∀ d : ℕ, ∀ Z ∈ level V p, P Z → (Z \ Y).card ≤ d → P Y from
    this _ X hX hi le_rfl
  intro d
  induction d with
  | zero =>
    intro Z hZ hP h
    have hsub : Z ⊆ Y := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    have heq := eq_of_subset_of_card_le hsub (by rw [hy, (mem_level.mp hZ).2])
    exact heq ▸ hP
  | succ d ih =>
    intro Z hZ hP h
    by_cases he : Z = Y
    · exact he ▸ hP
    have hz := (mem_level.mp hZ).2
    obtain ⟨j,hj,hjZ⟩ := not_subset.mp
      (show ¬ Y ⊆ Z from fun hs => he (eq_of_subset_of_card_le hs (by omega)).symm)
    obtain ⟨l,hl,hlY⟩ := not_subset.mp
      (show ¬ Z ⊆ Y from fun hs => he (eq_of_subset_of_card_le hs (by omega)))
    have hj' : j ∈ V \ Z := mem_sdiff.mpr ⟨hYV hj,hjZ⟩
    apply ih _ _ (hstep Z hZ hP j hj' l hl)
    · have e : (insert j Z).erase l \ Y = (Z \ Y).erase l := by
        ext z
        simp only [mem_sdiff, mem_erase, mem_insert]
        by_cases hzy : z = j
        · subst z; simp [hj]
        · simp [hzy, and_assoc]
      rw [e, card_erase_of_mem (mem_sdiff.mpr ⟨hl,hlY⟩)]
      omega
    · exact mem_level.mpr ⟨(erase_subset _ _).trans (insert_subset (hYV hj)
        (mem_level.mp hZ).1), by
        rw [card_erase_of_mem (mem_insert_of_mem hl), card_insert_of_notMem hjZ]
        omega⟩

lemma peak_grad (hp : 1 ≤ p) {q : Holes → ℝ} {X : Holes}
    (hx : X ∈ level V (p-1)) (hm : ∀ Y ∈ level V (p-1), q Y ≤ q X)
    {j : ℕ} (hj : j ∈ V \ X) :
    0 ≤ grad q (insert j X) j := by
  rw [grad_eq _ _ _ (insert_nonempty _ _), erase_insert (mem_sdiff.mp hj).2]
  exact div_nonneg (sum_nonneg fun i hi =>
    sub_nonneg.mpr (hm _ (row_erase (col_insert hp hx hj) hi))) (by positivity)

lemma peak_nonneg (hp : 1 ≤ p) (hr : RatePos V p r) {q : Holes → ℝ} {X : Holes}
    (hx : X ∈ level V (p-1)) (hm : ∀ Y ∈ level V (p-1), q Y ≤ q X) :
    0 ≤ incoming V r (grad q) X :=
  sum_nonneg fun j hj => mul_nonneg (hr X hx j hj).le (peak_grad hp hx hm hj)

/-- The only potential whose column increments are constant is a constant. -/
lemma rigid (hp : 1 ≤ p) (hn : (level V (p-1)).Nonempty) (hr : RatePos V p r)
    {q : Holes → ℝ} {c : ℝ}
    (h : ∀ X ∈ level V (p-1), incoming V r (grad q) X = c) :
    c = 0 ∧ ∀ X ∈ level V (p-1), ∀ Y ∈ level V (p-1), q X = q Y := by
  obtain ⟨A,ha,hmax⟩ := exists_max_image _ q hn
  obtain ⟨B,hb,hmin⟩ := exists_min_image _ q hn
  have hn0 : 0 ≤ c := (h A ha) ▸ peak_nonneg hp hr ha hmax
  have hmin' : ∀ Y ∈ level V (p-1), -q Y ≤ -q B := fun Y hy => neg_le_neg (hmin Y hy)
  have hn1 := peak_nonneg (q := fun Z => -q Z) hp hr hb hmin'
  have hflip : incoming V r (grad fun Z => -q Z) B = -incoming V r (grad q) B := by
    unfold incoming
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    simp only [grad, sum_neg_distrib]
    ring
  rw [hflip, h B hb] at hn1
  have hc : c = 0 := by linarith
  have he : ∀ X ∈ level V (p-1), q X = q A := by
    refine exchange_all (V := V) (p := p-1) (P := fun Z => q Z = q A) ?_ ha rfl
    intro X hx hm j hj l hl
    have htop : ∀ Y ∈ level V (p-1), q Y ≤ q X := by rw [hm]; exact hmax
    have hz := (sum_eq_zero_iff_of_nonneg
      (fun i hi => mul_nonneg (hr X hx i hi).le (peak_grad hp hx htop hi))).mp
      ((h X hx).trans hc) j hj
    have h0 := (mul_eq_zero.mp hz).resolve_left (hr X hx j hj).ne'
    rw [grad_eq _ _ _ (insert_nonempty _ _), erase_insert (mem_sdiff.mp hj).2] at h0
    have ht : ((insert j X).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr (insert_nonempty j X)).ne'
    have hsum := (div_eq_zero_iff.mp h0).resolve_right ht
    have hx' := (sum_eq_zero_iff_of_nonneg fun k hk =>
      sub_nonneg.mpr (htop _ (row_erase (col_insert hp hx hj) hk))).mp
        hsum l (mem_insert_of_mem hl)
    exact (sub_eq_zero.mp hx').symm.trans hm
  exact ⟨hc,fun X hx Y hy => (he X hx).trans (he Y hy).symm⟩

end Potential

section Solver
variable {V : Holes} {p : ℕ}

def pad {D : Finset Holes} (a : D) (u : D → ℝ) (X : Holes) : ℝ :=
  u (if h : X ∈ D then ⟨X,h⟩ else a)

lemma pad_mem {D : Finset Holes} (a : D) (u : D → ℝ) (X : D) :
    pad a u X.val = u X := by simp [pad, X.property]

def laplace (D : Finset Holes) (a : D) (V : Holes) (r : Rates) :
    (D → ℝ) →ₗ[ℝ] (D → ℝ) where
  toFun u X := u a - incoming V r (grad (pad a u)) X.val
  map_add' u v := by
    ext X
    simp only [incoming, grad, pad, Pi.add_apply, sum_add_distrib, add_div]
    have h (a b c d e : ℝ) : a * (b + c - (d + e)) = a * (b - d) + a * (c - e) := by ring
    simp only [h, sum_add_distrib]
    ring
  map_smul' c u := by
    ext X
    simp only [incoming, grad, pad, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum,
      mul_div_assoc]
    simp only [← mul_sub, mul_left_comm _ c, ← mul_sum]

lemma laplace_injective (a : level V (p-1)) (hp : 1 ≤ p)
    {r : Rates} (hr : RatePos V p r) :
    Function.Injective (laplace (level V (p-1)) a V r) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have hall (X : Holes) (hx : X ∈ level V (p-1)) :
      incoming V r (grad (pad a u)) X = u a := by
    exact (sub_eq_zero.mp (congrFun hu ⟨X,hx⟩)).symm
  obtain ⟨ha, he⟩ := rigid hp ⟨_,a.property⟩ hr hall
  ext X
  exact (pad_mem a u X).symm.trans <| (he _ X.property _ a.property).trans
    ((pad_mem a u a).trans ha)

lemma potentials (hp : 1 ≤ p) (hn : (level V (p-1)).Nonempty)
    {r : Rates} (hr : RatePos V p r) :
    ∃ (q : Time → Holes → ℝ) (C : Time → ℝ),
      (∀ X, Continuous fun t => q t X) ∧
      ∀ t, ∀ X ∈ level V (p-1), incoming V (mix r t) (current (q t)) X = C t := by
  let D := level V (p-1)
  let a : D := ⟨hn.choose,hn.choose_spec⟩
  let A (t : Time) := laplace D a V (mix r t)
  let b (t : Time) (X : D) := total V (mix r t) X.val
  have hA (u : D → ℝ) (X : D) : Continuous fun t => A t u X := by
    change Continuous fun t => u a - ∑ j ∈ V \ X.val,
      mix r t X.val j * grad (pad a u) (insert j X.val) j
    unfold mix
    fun_prop
  have hb : Continuous b := by
    apply continuous_pi
    intro X
    dsimp [b,total,mix]
    fun_prop
  have hi (t : Time) : Function.Injective (A t) :=
    laplace_injective a hp (fun X hX j hj => mix_pos (hr X hX j hj) t)
  obtain ⟨u, hu, he⟩ := linear_solve A b hA hb hi
  refine ⟨fun t => pad a (u t), fun t => u t a, ?_, ?_⟩
  · intro X
    exact (continuous_apply _).comp hu
  · intro t X hx
    have ht : u t a - incoming V (mix r t) (grad (pad a (u t))) X = total V (mix r t) X :=
      congrFun (he t) ⟨X,hx⟩
    rw [current_col]
    linarith

end Solver

section Continuation
variable {V : Holes} {p : ℕ} {r : Rates}

def Balanced (V : Holes) (p : ℕ) (r f : Rates) (C : ℝ) : Prop :=
  ∀ X ∈ level V (p-1), incoming V r f X = C

def Good (V : Holes) (p : ℕ) (f : Rates) : Prop :=
  ∀ T ∈ level V p, ∀ i ∈ T, 0 ≤ f T i

lemma zero_solution (hp : 1 ≤ p) (hn : (level V (p-1)).Nonempty)
    (hr : RatePos V p r) {q : Holes → ℝ} {C : ℝ}
    (h : Balanced V p (mix r 0) (current q) C) :
    Good V p (current q) := by
  have hb (X : Holes) (hx : X ∈ level V (p-1)) :
      incoming V (mix r 0) (grad q) X = C - ((V.card - (p-1) : ℕ) : ℝ) * (1/2) := by
    have hh := h X hx
    rw [current_col] at hh
    have ht : total V (mix r 0) X = ((V.card - (p-1) : ℕ) : ℝ) * (1/2) := by
      simp [total, mix, card_sdiff_of_subset (mem_level.mp hx).1, (mem_level.mp hx).2]
    linarith
  obtain ⟨_,he⟩ := rigid hp hn (fun X hX j hj => mix_pos (hr X hX j hj) 0) hb
  intro T hT i hi
  rw [current, grad_eq _ _ _ ⟨i,hi⟩,
    sum_eq_zero fun j hj => sub_eq_zero.mpr (he _ (row_erase hT hi) _ (row_erase hT hj))]
  simp

lemma continue_flow (hp : 1 ≤ p) (hn : (level V (p-1)).Nonempty)
    (hr : RatePos V p r)
    (hpos : ∀ (t : Time) (q : Holes → ℝ) (C : ℝ),
      Balanced V p (mix r t) (current q) C → Good V p (current q) →
      ∀ T ∈ level V p, ∀ i ∈ T, 0 < current q T i) :
    ∃ (q : Holes → ℝ) (C : ℝ), Balanced V p r (current q) C ∧ Good V p (current q) := by
  obtain ⟨q,C,hq,he⟩ := potentials hp hn hr
  have hw (T : Holes) (i : ℕ) : Continuous fun t => current (q t) T i := by
    unfold current grad
    fun_prop
  let s := {t : Time | Good V p (current (q t))}
  have hc : IsClosed s := by
    have heq : s = ⋂ T ∈ level V p, ⋂ i ∈ T, {t : Time | 0 ≤ current (q t) T i} := by
      ext t; simp only [s, Good, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    exact isClosed_iInter fun T => isClosed_iInter fun _ => isClosed_iInter fun i =>
      isClosed_iInter fun _ => isClosed_le continuous_const (hw T i)
  have ho : IsOpen s := by
    have heq : s = ⋂ T ∈ level V p, ⋂ i ∈ T, {t : Time | 0 < current (q t) T i} := by
      ext t; simp only [s, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨hpos t _ _ (he t), fun h T ht i hi => (h T ht i hi).le⟩
    rw [heq]
    exact isOpen_biInter_finset fun T _ => isOpen_biInter_finset fun i _ =>
      isOpen_lt continuous_const (hw T i)
  have h0 : 0 ∈ s := zero_solution hp hn hr (he 0)
  have hall := (isClopen_iff.mp (show IsClopen s from ⟨hc,ho⟩)).resolve_left
    (Set.nonempty_iff_ne_empty.mp ⟨_,h0⟩)
  have h1 : 1 ∈ s := by rw [hall]; exact Set.mem_univ _
  have hm : mix r 1 = r := by funext X i; simp [mix]
  exact ⟨q 1,C 1,hm ▸ (show Balanced V p (mix r 1) (current (q 1)) (C 1) from he 1),h1⟩

end Continuation

section Identity
variable {V T : Holes} {p i j : ℕ} {r : Rates} {q : Holes → ℝ} {C : ℝ}

def turn (T : Holes) (l j : ℕ) : Holes := insert j (T.erase l)

lemma sees {T : Holes} {l : ℕ} (hl : l ∈ T.erase i) (hi : i ∈ T) (j : ℕ) :
    i ∈ turn T l j :=
  mem_insert_of_mem <| mem_erase.mpr ⟨(mem_erase.mp hl).1.symm,hi⟩

def base (r : Rates) (T : Holes) (i : ℕ) : ℝ := r (T.erase i) i

def delta (r : Rates) (T : Holes) (i j : ℕ) : ℝ := r (T.erase i) j - r T j

def localPart (V : Holes) (r f : Rates) (T : Holes) (i : ℕ) : ℝ :=
  base r T i * f T i + ∑ j ∈ V \ T, delta r T i j * f (turn T i j) j

def across (V : Holes) (r f : Rates) (T : Holes) (l i : ℕ) : ℝ :=
  ∑ j ∈ V \ T, r T j * f (turn T l j) i

def outerPart (V : Holes) (r f : Rates) (T : Holes) (i : ℕ) : ℝ :=
  ∑ j ∈ V \ T, r T j * f (turn T i j) j

lemma column_at {f : Rates} (he : Balanced V p r f C)
    (hT : T ∈ level V p) (hi : i ∈ T) :
    outerPart V r f T i = C - localPart V r f T i := by
  have h := he _ (row_erase hT hi)
  rw [incoming, row_compl hT hi, sum_insert (by simp [hi]), insert_erase hi] at h
  unfold outerPart localPart base delta turn
  simp only [sub_mul, sum_sub_distrib]
  linarith

/-- On the two neighboring rows obtained by replacing one hole by j,
the current differences telescope exactly. -/
lemma curl (hp : 1 ≤ p) (hT : T ∈ level V p) (hi : i ∈ T) (hj : j ∈ V \ T) :
    (p : ℝ) * current q (turn T i j) j =
      p * current q T i - ∑ l ∈ T.erase i,
        (current q (turn T l j) i - current q (turn T l j) j) := by
  have hjT := (mem_sdiff.mp hj).2
  have hjX (l : ℕ) : j ∉ T.erase l := fun h => hjT (mem_of_mem_erase h)
  have hji : j ≠ i := ne_of_mem_of_not_mem hi hjT |>.symm
  have hdiff (l : ℕ) (hl : l ∈ T.erase i) :
      current q (turn T l j) i - current q (turn T l j) j =
      q ((turn T i j).erase l) - q (T.erase l) := by
    have hjl := ne_of_mem_of_not_mem (mem_of_mem_erase hl) hjT
    unfold current grad
    rw [show (turn T l j).erase j = T.erase l from erase_insert (hjX l)]
    have hz : (turn T l j).erase i = (turn T i j).erase l := by
      unfold turn
      rw [erase_insert_of_ne hji, erase_insert_of_ne hjl.symm, erase_right_comm]
    rw [hz]
    ring
  have hx : (turn T i j).card = p := (mem_level.mp (row_switch hp hT hi hj)).2
  have hs : (∑ l ∈ turn T i j, q ((turn T i j).erase l)) =
      q (T.erase i) + ∑ l ∈ T.erase i, q ((turn T i j).erase l) := by
    change (∑ l ∈ insert j (T.erase i), q ((turn T i j).erase l)) = _
    rw [sum_insert (hjX i), show (turn T i j).erase j = T.erase i from erase_insert (hjX i)]
  have hpn : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [sum_congr rfl hdiff, sum_sub_distrib, sum_erase_eq_sub hi (f := fun l => q (T.erase l))]
  unfold current grad
  rw [hs, hx, (mem_level.mp hT).2,
    show (turn T i j).erase j = T.erase i from erase_insert (hjX i)]
  field_simp
  ring

lemma total_curl (hp : 1 ≤ p) (hT : T ∈ level V p) (hi : i ∈ T) :
    (p : ℝ) * outerPart V r (current q) T i =
      p * total V r T * current q T i - ∑ l ∈ T.erase i,
        (across V r (current q) T l i - outerPart V r (current q) T l) := by
  unfold outerPart across total
  rw [mul_sum, mul_sum, sum_mul]
  simp_rw [← sum_sub_distrib]
  rw [sum_comm (s := T.erase i)]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  simp_rw [← mul_sub, ← mul_sum]
  linear_combination (r T j) * curl (q := q) hp hT hi hj

/-- Exact recurrence on a single row. It isolates the only terms in
which a change of the row changes a remote edge multiplier. -/
lemma recurrence (hp : 1 ≤ p) (he : Balanced V p r (current q) C)
    (hT : T ∈ level V p) (hi : i ∈ T) :
    C + (∑ l ∈ T.erase i, localPart V r (current q) T l) =
    p * localPart V r (current q) T i + p * total V r T * current q T i -
      ∑ l ∈ T.erase i, across V r (current q) T l i := by
  have h := total_curl (r := r) (q := q) hp hT hi
  rw [column_at he hT hi, sum_sub_distrib] at h
  have hs : (∑ l ∈ T.erase i, outerPart V r (current q) T l) =
      ∑ l ∈ T.erase i, (C - localPart V r (current q) T l) :=
    sum_congr rfl (fun l hl => column_at he hT (mem_of_mem_erase hl))
  rw [hs, sum_sub_distrib, sum_const, nsmul_eq_mul, card_erase_of_mem hi,
    (mem_level.mp hT).2, Nat.cast_sub hp, Nat.cast_one] at h
  linarith

end Identity

/-! ## Hypotheses on a general insertion process -/
def guardRate (r : Rates) (T : Holes) (i : ℕ) : ℝ := 3/4 + base r T i

def dropSum (V : Holes) (r : Rates) (T : Holes) (i : ℕ) : ℝ :=
  ∑ j ∈ V \ T, delta r T i j

structure Law (V : Holes) (r : Rates) : Prop where
  pos : ∀ X ⊆ V, ∀ j ∈ V \ X, 0 < r X j
  half : ∀ X ⊆ V, ∀ j ∈ V \ X, r X j ≤ 1/2
  start : ∀ j ∈ V, r ∅ j = 1/2
  mono : ∀ T ⊆ V, ∀ i ∈ T, ∀ j ∈ V \ T, 0 ≤ delta r T i j
  square : ∀ T ⊆ V, ∀ i ∈ T, ∀ j ∈ V \ T,
    r T j * base r T i = r (T.erase i) j * base r (insert j T) i
  nearby : ∀ T ⊆ V, ∀ i ∈ T, ∃ E : Holes, E.card ≤ 2 ∧
    ∀ j ∈ V \ T, j ∉ E → delta r T i j = 0
  loss : ∀ T ⊆ V, ∀ i ∈ T, base r T i + dropSum V r T i ≤ 5/6
  weighted : ∀ T ⊆ V, ∀ i ∈ T, dropSum V r T i * base r T i ≤ (2/15) * guardRate r T i
  budget : ∀ T ⊆ V, ∀ i ∈ T,
    (∑ j ∈ V \ T, delta r T i j / (3/4 + r (T.erase i) j)) ≤ 2/5

section General
variable {V T X : Holes} {r : Rates} {i j : ℕ}

lemma outside_erase (hj : j ∈ V \ T) (i : ℕ) : j ∈ V \ T.erase i :=
  mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1, fun h => (mem_sdiff.mp hj).2 (mem_of_mem_erase h)⟩

lemma back (ht : T ⊆ V) (hi : i ∈ T) : i ∈ V \ T.erase i :=
  mem_sdiff.mpr ⟨ht hi,notMem_erase _ _⟩

lemma Law.bpos (h : Law V r) (ht : T ⊆ V) (hi : i ∈ T) : 0 < base r T i :=
  h.pos _ ((erase_subset _ _).trans ht) _ (back ht hi)

lemma Law.bhalf (h : Law V r) (ht : T ⊆ V) (hi : i ∈ T) : base r T i ≤ 1/2 :=
  h.half _ ((erase_subset _ _).trans ht) _ (back ht hi)

lemma Law.gpos (h : Law V r) (ht : T ⊆ V) (hi : i ∈ T) : 0 < guardRate r T i :=
  add_pos (by norm_num) (h.bpos ht hi)

lemma Law.total_lower (h : Law V r) (ht : T ⊆ V) :
    (V.card : ℝ) / 2 - 5/6 * T.card ≤ total V r T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with he|⟨i,hi⟩
    · subst T
      simp only [total, sdiff_empty, card_empty, Nat.cast_zero, mul_zero, sub_zero]
      rw [sum_congr rfl h.start, sum_const, nsmul_eq_mul]
      linarith
    have hp : 1 ≤ T.card := card_pos.mpr ⟨i,hi⟩
    have hsmall := ih _ (erase_ssubset hi) ((erase_subset i T).trans ht)
    have hh := h.loss T ht i hi
    have eq : total V r (T.erase i) = total V r T + base r T i + dropSum V r T i := by
      unfold total dropSum delta base
      rw [row_compl (mem_level.mpr ⟨ht,rfl⟩) hi, sum_insert (by simp [hi]), sum_sub_distrib]
      ring
    rw [eq, card_erase_of_mem hi, Nat.cast_sub hp, Nat.cast_one] at hsmall
    linarith

lemma total_mix (r : Rates) (t : Time) (ht : T ⊆ V) :
    total V (mix r t) T =
    ((V.card : ℝ) - T.card) * ((1 - t.val)/2) + t.val * total V r T := by
  simp only [total, mix, sum_add_distrib, sum_const, nsmul_eq_mul,
    card_sdiff_of_subset ht, Nat.cast_sub (card_le_card ht), mul_sum]

lemma Law.total_mix_lower (h : Law V r) (t : Time) (ht : T ⊆ V) :
    (V.card : ℝ) / 2 - 5/6 * T.card ≤ total V (mix r t) T := by
  refine (h.total_lower ht).trans ?_
  unfold total
  apply sum_le_sum
  intro j hj
  unfold mix
  nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr (h.half _ ht j hj))]

lemma Law.mix_bounds (h : Law V r) (t : Time) (ht : T ⊆ V) (hi : i ∈ T) :
    0 ≤ base (mix r t) T i ∧ base (mix r t) T i ≤ 1/2 := by
  constructor
  · exact (mix_pos (h.bpos ht hi) t).le
  · change (1-t.val)/2 + t.val * base r T i ≤ 1/2
    linarith [mul_le_mul_of_nonneg_left (h.bhalf ht hi) t.property.1]

lemma delta_mix (r : Rates) (t : Time) (T : Holes) (i j : ℕ) :
    delta (mix r t) T i j = t.val * delta r T i j := by
  unfold delta mix
  ring

end General

def Cap (V : Holes) (p : ℕ) (r f : Rates) (M : ℝ) : Prop :=
  ∀ T ∈ level V p, ∀ i ∈ T, guardRate r T i * f T i ≤ M

section Local
variable {V T : Holes} {p i : ℕ} {r f : Rates} {M : ℝ}

lemma local_bounds (h : Law V r) (hp : 1 ≤ p) (hf : Good V p f)
    (hm : Cap V p r f M) (hm0 : 0 ≤ M) (t : Time) (hT : T ∈ level V p) (hi : i ∈ T) :
    base (mix r t) T i * f T i ≤ localPart V (mix r t) f T i ∧
    localPart V (mix r t) f T i ≤ (1/2) * f T i + t.val * (2/5) * M ∧
    0 ≤ localPart V (mix r t) f T i := by
  have ht := (mem_level.mp hT).1
  have hd (j : ℕ) (hj : j ∈ V \ T) := h.mono _ ht i hi j hj
  have hlow : base (mix r t) T i * f T i ≤ localPart V (mix r t) f T i := by
    unfold localPart
    apply le_add_of_nonneg_right
    apply sum_nonneg
    intro j hj
    rw [delta_mix]
    exact mul_nonneg (mul_nonneg t.property.1 (hd j hj))
      (hf _ (row_switch hp hT hi hj) j (mem_insert_self _ _))
  have hb := h.mix_bounds t ht hi
  refine ⟨hlow, ?_, (mul_nonneg hb.1 (hf _ hT i hi)).trans hlow⟩
  unfold localPart
  apply add_le_add (mul_le_mul_of_nonneg_right hb.2 (hf _ hT i hi))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.budget _ ht i hi) t.property.1) hm0)
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro j hj
  have hnj := (mem_sdiff.mp hj).2
  have hmj := hm _ (row_switch hp hT hi hj) j (mem_insert_self _ _)
  rw [guardRate, base, erase_insert (show j ∉ T.erase i from
    fun a => hnj (mem_of_mem_erase a))] at hmj
  have hg : 0 < 3/4 + r (T.erase i) j :=
    add_pos (by norm_num) (h.pos _ ((erase_subset _ _).trans ht) j (outside_erase hj i))
  rw [delta_mix]
  have hz := mul_le_mul_of_nonneg_left ((le_div_iff₀' hg).mpr hmj)
    (mul_nonneg t.property.1 (hd j hj))
  unfold turn
  exact hz.trans_eq (by ring)

lemma law_switch_decrease (h : Law V r) (ht : T ⊆ V) (hi : i ∈ T)
    {j l : ℕ} (hj : j ∈ V \ T) (hl : l ∈ T.erase i) :
    base r (insert j T) i ≤ base r T i ∧
      base r (insert j T) i ≤ base r (turn T l j) i := by
  have hu : insert j T ⊆ V := insert_subset (mem_sdiff.mp hj).1 ht
  have hij : i ≠ j := ne_of_mem_of_not_mem hi (mem_sdiff.mp hj).2
  have hlj := ne_of_mem_of_not_mem (mem_of_mem_erase hl) (mem_sdiff.mp hj).2
  have hi' := back hu (mem_insert_of_mem hi)
  have ht' := (erase_subset i _).trans hu
  have hz := h.mono _ ht' j (mem_erase.mpr ⟨hij.symm,mem_insert_self _ _⟩) i hi'
  have hw := h.mono _ ht' l (mem_erase.mpr ⟨(mem_erase.mp hl).1,
    mem_insert_of_mem (mem_of_mem_erase hl)⟩) i hi'
  unfold delta at hz hw
  rw [erase_right_comm, erase_insert (mem_sdiff.mp hj).2] at hz
  rw [erase_right_comm, erase_insert_of_ne hlj.symm] at hw
  exact ⟨sub_nonneg.mp hz,sub_nonneg.mp hw⟩

end Local

section Remote
variable {V T : Holes} {p i j l : ℕ} {r f : Rates}

/-- An inverse-binomial detailed balance identity absorbs the change of
the guard at a neighboring row. This estimate uses the *original* rates. -/
lemma guard_algebra {z b d u w v : ℝ} (hz : 0 < z) (hd : 0 < d)
    (hb : d ≤ b) (hh : b ≤ 1/2) (hs : z * b = u * d) (hn : z ≤ u)
    (hv : (3/4 + d) * v ≤ (3/4 + b) * w) (hw : 0 ≤ w) :
    z * v ≤ z * w + (u-z) * b * w / (3/4+b) ∧
    (1/2) * v ≤ (1/2) * w + (1/3)*w ∧
    (u-z = 0 → v ≤ w) := by
  have h1 : 0 < 3/4 + d := by positivity
  have h2 : 0 < 3/4 + b := h1.trans_le (by linarith)
  have h3 : z * (3/4 + d) * (v-w) ≤ (u-z)*d*w := by
    linear_combination z * hv + w * hs
  refine ⟨?_,?_,?_⟩
  · rw [← sub_le_iff_le_add', le_div_iff₀ h2]
    apply le_of_mul_le_mul_left _ h1
    have hh' : d * (3/4+b) ≤ b * (3/4+d) := by linarith
    have he := mul_le_mul_of_nonneg_left hh' (mul_nonneg (sub_nonneg.mpr hn) hw)
    linear_combination (3/4+b)*h3 + he
  · apply le_of_mul_le_mul_left _ h1
    nlinarith [mul_le_mul_of_nonneg_right hh hw, mul_nonneg hd.le hw]
  · intro he
    apply le_of_mul_le_mul_left _ hz
    apply le_of_mul_le_mul_left _ h1
    rw [he] at h3
    linarith

lemma edge_gain (h : Law V r) (hp : 1 ≤ p) (hf : Good V p f)
    (hm : Cap V p r f (guardRate r T i * f T i)) (hT : T ∈ level V p) (hi : i ∈ T)
    (hl : l ∈ T.erase i) (hj : j ∈ V \ T) :
    r T j * f (turn T l j) i ≤
      r T j * f T i + delta r T i j * base r T i * f T i / guardRate r T i ∧
    (1/2) * f (turn T l j) i ≤ (1/2) * f T i + (1/3) * f T i ∧
    (delta r T i j = 0 → f (turn T l j) i ≤ f T i) := by
  have ht := (mem_level.mp hT).1
  have hu := row_switch hp hT (mem_of_mem_erase hl) hj
  have hu' := sees hl hi j
  have hd := law_switch_decrease h ht hi hj hl
  apply guard_algebra (h.pos _ ht j hj) (h.bpos (insert_subset (mem_sdiff.mp hj).1 ht)
    (mem_insert_of_mem hi)) hd.1 (h.bhalf ht hi) (h.square _ ht i hi j hj)
    (sub_nonneg.mp (h.mono _ ht i hi j hj)) _ (hf T hT i hi)
  exact (mul_le_mul_of_nonneg_right (add_le_add_right hd.2 _) (hf _ hu _ hu')).trans
    (hm _ hu _ hu')

end Remote

def slack (t : Time) : ℝ := (1 - t.val) * (2/3) + t.val * (2/15)

lemma across_bound {V T : Holes} {p i l : ℕ} {r f : Rates}
    (h : Law V r) (hp : 1 ≤ p) (hf : Good V p f)
    (hm : Cap V p r f (guardRate r T i * f T i)) (t : Time)
    (hT : T ∈ level V p) (hi : i ∈ T) (hl : l ∈ T.erase i) :
    across V (mix r t) f T l i ≤ (total V (mix r t) T + slack t) * f T i := by
  have ht := (mem_level.mp hT).1
  have hw := hf T hT i hi
  have hg := h.gpos ht hi
  have grow (j : ℕ) (hj : j ∈ V \ T) := edge_gain h hp hf hm hT hi hl hj
  have htrue : across V r f T l i ≤ (total V r T + 2/15) * f T i := by
    have w := sum_le_sum (s := V \ T) (fun j hj => (grow j hj).1)
    rw [sum_add_distrib, ← sum_mul, ← sum_div, ← sum_mul, ← sum_mul] at w
    refine w.trans ?_
    rw [add_mul]
    apply add_le_add le_rfl
    rw [div_le_iff₀ hg]
    exact (mul_le_mul_of_nonneg_right (h.weighted T ht i hi) hw).trans_eq (by ring)
  let half : Rates := fun _ _ => 1/2
  have hbase : across V half f T l i ≤ (total V half T + 2/3) * f T i := by
    obtain ⟨E, he, hz⟩ := h.nearby T ht i hi
    have w : across V half f T l i ≤
        ∑ j ∈ V \ T, ((1/2) * f T i + if j ∈ E then (1/3)*f T i else 0) := by
      apply sum_le_sum
      intro j hj
      split
      · exact (grow j hj).2.1
      · rename_i hne
        rw [add_zero]
        exact mul_le_mul_of_nonneg_left ((grow j hj).2.2 (hz j hj hne)) (by norm_num)
    refine w.trans ?_
    rw [sum_add_distrib, ← sum_mul, ← sum_filter, add_mul]
    apply add_le_add le_rfl
    rw [sum_const, nsmul_eq_mul]
    have hh : (((V \ T).filter (· ∈ E)).card : ℝ) ≤ 2 := by
      exact_mod_cast (card_le_card (show (V \ T).filter (· ∈ E) ⊆ E from
        fun j hj => (mem_filter.mp hj).2)).trans he
    linarith [mul_le_mul_of_nonneg_right hh hw]
  have ht0 : 0 ≤ t.val := t.property.1
  have ht1 : 0 ≤ 1 - t.val := sub_nonneg.mpr t.property.2
  have mixid (g : ℕ → ℝ) :
      (∑ j ∈ V \ T, mix r t T j * g j) =
      (1 - t.val) * (∑ j ∈ V \ T, half T j * g j) +
        t.val * (∑ j ∈ V \ T, r T j * g j) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    dsimp [mix,half]
    ring
  have hh : total V (mix r t) T = (1-t.val)*total V half T+t.val*total V r T := by
    simpa only [mul_one, total] using mixid (fun _ => 1)
  rw [hh, across, mixid]
  unfold across at htrue hbase
  unfold slack
  linear_combination (1-t.val)*hbase + t.val*htrue

section Estimates
variable {V T : Holes} {p i : ℕ} {r : Rates} {q : Holes → ℝ} {C : ℝ}

lemma column_floor (h : Law V r) (hp : 1 ≤ p) (hn : (level V (p-1)).Nonempty)
    (hsize : 7*p ≤ 2*V.card + 3) (t : Time)
    (he : Balanced V p (mix r t) (current q) C) :
    11/12 * p ≤ C := by
  obtain ⟨X,hx,hm⟩ := exists_max_image _ q hn
  have hi := peak_nonneg (r := mix r t) hp
    (fun Y hy j hj => mix_pos (h.pos _ (mem_level.mp hy).1 j hj) t) hx hm
  have hz := he X hx
  rw [current_col] at hz
  have hb := h.total_mix_lower t (mem_level.mp hx).1
  rw [(mem_level.mp hx).2, Nat.cast_sub hp, Nat.cast_one] at hb
  have hs : 7*(p:ℝ) ≤ 2*V.card + 3 := by exact_mod_cast hsize
  linarith

lemma zero_bound {M : ℝ} (h : Law V r) (hp : 1 ≤ p)
    (hf : Good V p (current q)) (hm : Cap V p r (current q) M) (hm0 : 0 ≤ M)
    (t : Time) (he : Balanced V p (mix r t) (current q) C)
    (hT : T ∈ level V p) (hi : i ∈ T) (hz : current q T i = 0) :
    C ≤ p * t.val * (2/5) * M := by
  have hloc := (local_bounds h hp hf hm hm0 t hT hi).2.1
  rw [hz] at hloc
  have recu := recurrence hp he hT hi
  rw [hz] at recu
  have ha : 0 ≤ ∑ l ∈ T.erase i, localPart V (mix r t) (current q) T l :=
    sum_nonneg fun l hl => (local_bounds h hp hf hm hm0 t hT (mem_of_mem_erase hl)).2.2
  have hb : 0 ≤ ∑ l ∈ T.erase i, across V (mix r t) (current q) T l i := by
    apply sum_nonneg
    intro l hl
    apply sum_nonneg
    intro j hj
    exact mul_nonneg (mix_pos (h.pos T (mem_level.mp hT).1 j hj) t).le
      (hf _ (row_switch hp hT (mem_of_mem_erase hl) hj) i (sees hl hi j))
  linarith [mul_le_mul_of_nonneg_left hloc (Nat.cast_nonneg (α := ℝ) p)]

lemma large_bound {M : ℝ} (h : Law V r) (hp : 1 ≤ p) (hf : Good V p (current q))
    (hm : Cap V p r (current q) M) (hm0 : 0 ≤ M)
    (t : Time) (he : Balanced V p (mix r t) (current q) C)
    (hT : T ∈ level V p) (hi : i ∈ T) (hz : guardRate r T i * current q T i = M) :
    (total V (mix r t) T + 1/2 + p * base (mix r t) T i - (p-1:ℝ) * slack t) *
      current q T i ≤ C + (1/2)*p + (p-1:ℝ)*t.val*(2/5)*M := by
  have heq := recurrence hp he hT hi
  have hloc := (local_bounds h hp hf hm hm0 t hT hi).1
  have ha := sum_le_sum (s := T.erase i) fun _ hl =>
    (local_bounds h hp hf hm hm0 t hT (mem_of_mem_erase hl)).2.1
  rw [sum_add_distrib, ← mul_sum, sum_erase_eq_sub hi (f := current q T), current_row q T ⟨i,hi⟩,
    sum_const, nsmul_eq_mul, card_erase_of_mem hi, (mem_level.mp hT).2, Nat.cast_sub hp,
    Nat.cast_one] at ha
  have hb := sum_le_sum (s := T.erase i) fun _ hl =>
    across_bound h hp hf (hz.symm ▸ hm) t hT hi hl
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hi, (mem_level.mp hT).2,
    Nat.cast_sub hp, Nat.cast_one] at hb
  linarith [mul_le_mul_of_nonneg_left hloc (Nat.cast_nonneg (α := ℝ) p)]

end Estimates

/-- Numerical room in the barrier at the two endpoints of the interpolation. -/
lemma scalar_bound (P N b : ℝ) (hp : 1 ≤ P) (hs : 7*P ≤ 2*N+3)
    (hb0 : 0 < b) (hb : b ≤ 1/2) (t : Time) :
    (2/5)*(28/11 * P - 1)*t.val*(3/4+b) <
    (N-P) * ((1-t.val)/2) + t.val * (N/2-5/6*P) + 1/2 +
    P*((1-t.val)/2+t.val*b) - (P-1)*slack t := by
  have h0 : 0 < (N-P)/2 + 1/2 + P/2 - (P-1)*(2/3) := by linarith
  have h1 : (2/5)*(28/11*P-1)*(3/4+b) <
      N/2-5/6*P + 1/2 + P*b - (P-1)*(2/15) := by
    have hP : 0 ≤ P := by linarith
    linarith [mul_le_mul_of_nonneg_left hb hP]
  unfold slack
  have he : 0 < (1-t.val)*((N-P)/2 + 1/2 + P/2 - (P-1)*(2/3)) +
      t.val * ((N/2-5/6*P + 1/2 + P*b - (P-1)*(2/15)) -
        (2/5)*(28/11*P-1)*(3/4+b)) := by
    rcases t.property.1.eq_or_lt with ht|ht
    · rw [← ht]; simpa using h0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) h0.le)
        (mul_pos ht (sub_pos.mpr h1))
  linarith

lemma barrier {V T : Holes} {p i : ℕ} {r : Rates}
    (h : Law V r) (hp : 1 ≤ p) (hsize : 7*p ≤ 2*V.card + 3) (t : Time)
    (hT : T ∈ level V p) (hi : i ∈ T) :
    (2/5)*(28/11*p - 1)*t.val * guardRate r T i <
    total V (mix r t) T + 1/2 + p * base (mix r t) T i - (p-1:ℝ)*slack t := by
  obtain ⟨ht,hc⟩ := mem_level.mp hT
  rw [total_mix _ _ ht, hc]
  have hP : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have hs : 7*(p:ℝ) ≤ 2*V.card + 3 := by exact_mod_cast hsize
  have hh := scalar_bound _ _ _ hP hs (h.bpos ht hi) (h.bhalf ht hi) t
  unfold guardRate base
  have hR := h.total_lower ht
  rw [hc] at hR
  have hb : mix r t (T.erase i) i = (1-t.val)/2+t.val * base r T i := rfl
  rw [hb]
  unfold base at *
  linarith [mul_le_mul_of_nonneg_left hR t.property.1]

lemma cap_max {V : Holes} {p : ℕ} (hp : 1 ≤ p) (hpv : p ≤ V.card) (r f : Rates) :
    ∃ T ∈ level V p, ∃ i ∈ T, Cap V p r f (guardRate r T i * f T i) := by
  let E := ((level V p) ×ˢ V).filter (fun e => e.2 ∈ e.1)
  have hn : E.Nonempty := by
    obtain ⟨T,hT⟩ := level_ne hpv
    obtain ⟨ht,hc⟩ := mem_level.mp hT
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
    exact ⟨(T,i),mem_filter.mpr ⟨mem_product.mpr ⟨hT, ht hi⟩,hi⟩⟩
  obtain ⟨⟨T,i⟩,he,hm⟩ := exists_max_image E (fun e => guardRate r e.1 e.2 * f e.1 e.2) hn
  obtain ⟨hw,hi⟩ := mem_filter.mp he
  refine ⟨T,(mem_product.mp hw).1,i,hi,?_⟩
  intro X hx j hj
  exact hm (X,j) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,(mem_level.mp hx).1 hj⟩,hj⟩)

/-- In the range containing the mode, a normalized positive transport exists. -/
theorem central_flow {V : Holes} {r : Rates} {p : ℕ} (h : Law V r)
    (hp : 1 ≤ p) (hpv : p ≤ V.card) (hsize : 7*p ≤ 2*V.card + 3) :
    ∃ (f : Rates) (C : ℝ), Good V p f ∧
    (∀ T ∈ level V p, ∑ i ∈ T, f T i = p) ∧ Balanced V p r f C := by
  have hn := level_ne (V := V) (p := p-1) (by omega)
  have hr : RatePos V p r := fun X hx => h.pos X (mem_level.mp hx).1
  suffices ∀ (t : Time) (q : Holes → ℝ) (C : ℝ),
      Balanced V p (mix r t) (current q) C → Good V p (current q) →
      ∀ T ∈ level V p, ∀ i ∈ T, 0 < current q T i by
    obtain ⟨q,C,he,hq⟩ := continue_flow hp hn hr this
    refine ⟨current q,C,hq,?_,he⟩
    intro T hT
    have hc := (mem_level.mp hT).2
    rw [current_row q T (card_pos.mp (by omega)),hc]
  intro t q C he hf X hx j hj
  by_contra! hz
  have hzero := le_antisymm hz (hf _ hx j hj)
  obtain ⟨T,hT,i,hi,hm⟩ := cap_max hp hpv r (current q)
  let M := guardRate r T i * current q T i
  have hnM : 0 ≤ M := mul_nonneg (h.gpos (mem_level.mp hT).1 hi).le (hf _ hT i hi)
  have hu : C ≤ p * t.val * (2/5) * M := zero_bound h hp hf hm hnM t he hx hj hzero
  have hP : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have hC := column_floor h hp hn hsize t he
  have hw : 0 < current q T i := by
    rcases (hf _ hT i hi).eq_or_lt with hw|hw
    · unfold M at hu
      rw [← hw] at hu
      linarith
    · exact hw
  have hl := large_bound h hp hf hm hnM t he hT hi rfl
  have hc := mul_lt_mul_of_pos_right (barrier h hp hsize t hT hi) hw
  unfold M at hu
  linarith

/-! ## The inverse binomial rates -/

def invBin (a b : ℕ) : ℝ := ((a+b).choose a : ℝ)⁻¹

lemma invBin_symm (a b : ℕ) : invBin a b = invBin b a := by
  unfold invBin
  rw [Nat.choose_symm_add, add_comm a b]

lemma invBin_pos (a b : ℕ) : 0 < invBin a b := by
  apply inv_pos.mpr
  exact_mod_cast Nat.choose_pos (Nat.le_add_right a b)

lemma invBin_one (a : ℕ) : invBin a 1 = 1 / ((a : ℝ)+1) := by
  simp [invBin, one_div]

lemma invBin_factor (a b : ℕ) :
    invBin a b = ((a.factorial : ℝ) * b.factorial) / (a+b).factorial := by
  have he : ((a+b).choose a : ℝ) * a.factorial * b.factorial = (a+b).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  unfold invBin
  rw [← he]
  have hp : 0 < ((a+b).choose a : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right a b)
  have ha : 0 < (a.factorial : ℝ) := by positivity
  have hb : 0 < (b.factorial : ℝ) := by positivity
  field_simp

lemma invBin_square (a b c : ℕ) :
    invBin (a+b) c * invBin a b = invBin b c * invBin a (b+c) := by
  simp only [invBin_factor, add_assoc]
  field_simp

lemma invBin_step (a b : ℕ) :
    invBin a (b+1) = invBin a b * (b+1:ℝ) / (a+b+1:ℝ) := by
  simp only [invBin_factor, ← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  field_simp

lemma invBin_diff (a b : ℕ) :
    invBin a b - invBin a (b+1) = invBin a b * a / (a+b+1:ℝ) := by
  rw [invBin_step]
  field_simp
  ring

lemma invBin_anti (a : ℕ) : Antitone (invBin a) := by
  apply antitone_nat_of_succ_le
  intro k
  apply sub_nonneg.mp
  rw [invBin_diff]
  exact div_nonneg (mul_nonneg (invBin_pos _ _).le (by positivity)) (by positivity)

lemma invBin_mono {a b c d : ℕ} (hac : a ≤ c) (hbd : b ≤ d) :
    invBin c d ≤ invBin a b := by
  refine (invBin_anti c hbd).trans ?_
  rw [invBin_symm c b,invBin_symm a b]
  exact invBin_anti b hac

lemma invBin_diminish {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    invBin (c+1) a - invBin (c+1) (a+1) ≤ invBin c a - invBin c (a+1) := by
  rw [invBin_diff, invBin_diff, invBin_symm (c+1), invBin_step, invBin_symm a c]
  have hp : 0 < invBin c a := invBin_pos _ _
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hs : (c+1:ℝ)^2 ≤ c*(c+1+a+1:ℝ) := by nlinarith
  have ez : (c+1+a:ℝ) = a+c+1 := by ring
  have ez' : (c+a+1:ℝ) = a+c+1 := by ring
  push_cast
  rw [ez, ez']
  field_simp
  nlinarith

lemma invBin_loss {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (b : ℕ) :
    invBin c a - invBin c (a+b) ≤ 1/(a+1:ℝ) - 1/(a+b+1:ℝ) := by
  have hs (x : ℕ) (hx : 1 ≤ x) :
      invBin (x+1) a - invBin (x+1) (a+b) ≤ invBin x a - invBin x (a+b) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← Nat.add_assoc]
      linarith [invBin_diminish (show 1 ≤ a+b by omega) hx]
  induction c, hc using Nat.le_induction with
  | base => rw [invBin_symm, invBin_symm 1, invBin_one, invBin_one]; push_cast; rfl
  | succ c hc ih => exact (hs c hc).trans ih

def score (x : ℝ) : ℝ := x / (3/4+x)

lemma score_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : score x ≤ score y := by
  have hy := hx.trans h
  unfold score
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma score_tangent {x : ℝ} (hx : 0 ≤ x) : score x ≤ 1/16 + 3/4*x := by
  unfold score
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x-1/4)]

lemma score_edge {b x y : ℝ} (hb : 2 ≤ b) (hx : 0 ≤ x)
    (hl : x ≤ 1/2 - 1/(b+2)) (hy : 0 ≤ y) (hr : y ≤ 1/(b+1) - 1/(b+2)) :
    score x + score y ≤ 2/5 := by
  have hb0 : 0 < b := by linarith
  have hu : score y ≤ (1/(b+1) - 1/(b+2))/(3/4) :=
    div_le_div₀ (hy.trans hr) hr (by norm_num) (by linarith)
  refine (add_le_add (score_mono hx hl) hu).trans ?_
  unfold score
  have hp : 0 < 3/4 + (1/2 - 1/(b+2)) := by linarith
  rw [← le_sub_iff_add_le, div_le_iff₀ hp]
  field_simp
  nlinarith

lemma score_main {a b : ℕ} {x y : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : x ≤ 1/(a+1:ℝ) - 1/(a+b+1:ℝ)) (hr : y ≤ 1/(b+1:ℝ) - 1/(a+b+1:ℝ)) :
    invBin a b + (x+y) ≤ 5/6 ∧
    (x+y) * invBin a b ≤ 2/15 * (3/4 + invBin a b) ∧
    score x + score y ≤ 2/5 := by
  have small (hs : x+y ≤ 1/3) :
      invBin a b + (x+y) ≤ 5/6 ∧
      (x+y) * invBin a b ≤ 2/15 * (3/4 + invBin a b) ∧
      score x + score y ≤ 2/5 := by
    have h := invBin_mono ha (ha.trans hab)
    rw [invBin_one] at h
    norm_num at h
    refine ⟨by linarith,?_,by linarith [score_tangent hx,score_tangent hy]⟩
    linarith [mul_le_mul_of_nonneg_right hs (invBin_pos a b).le]
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have sumBound : x+y ≤ 1/(a+1:ℝ) := by
    have hh : 1/(b+1:ℝ) ≤ 2/(a+b+1:ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    rw [show 2/(a+b+1:ℝ) = 2*(1/(a+b+1:ℝ)) by ring] at hh
    linarith
  by_cases hh : 2 ≤ a
  · apply small
    have hh' : (2:ℝ) ≤ a := by exact_mod_cast hh
    exact sumBound.trans (by rw [div_le_iff₀ (by positivity)]; linarith)
  have he : a = 1 := by omega
  subst a
  by_cases hb : b < 3
  · apply small
    interval_cases b <;> norm_num at hl hr ⊢ <;> linarith
  have h3 : (3:ℝ) ≤ b := by exact_mod_cast (show 3 ≤ b by omega)
  have h := invBin_mono (show 1 ≤ 1 by omega) (show 3 ≤ b by omega)
  rw [invBin_symm 1 3, invBin_one] at h
  norm_num at h sumBound hl hr
  refine ⟨by linarith,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right sumBound (invBin_pos 1 b).le]
  · rw [show (1+b+1:ℝ) = b+2 by ring] at hl hr
    simp only [← one_div] at hl hr
    exact score_edge (b := b) (by linarith) hx hl hy hr

lemma score_pair {a b : ℕ} {x y : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : x ≤ 1/(a+1:ℝ) - 1/(a+b+1:ℝ)) (hr : y ≤ 1/(b+1:ℝ) - 1/(a+b+1:ℝ)) :
    invBin a b + (x+y) ≤ 5/6 ∧
    (x+y) * invBin a b ≤ 2/15 * (3/4 + invBin a b) ∧
    score x + score y ≤ 2/5 := by
  rcases le_total a b with h|h
  · exact score_main ha h hx hy hl hr
  · rw [add_comm (a:ℝ) b] at hl hr
    rw [invBin_symm, add_comm x y, add_comm (score x) (score y)]
    exact score_main hb h hy hx hr hl

/-! ## Neighboring cuts
Internal positions are 1 through n-1. Endpoints 0 and n are always cuts.
-/

def sites (n : ℕ) : Holes := Ico 1 n
def cut (n : ℕ) (X : Holes) (i : ℕ) : Prop := i ≤ n ∧ i ∉ X
def prevCut (n : ℕ) (X : Holes) (j : ℕ) : ℕ :=
  (insert 0 ((Icc 0 n \ X).filter (· < j))).max' (insert_nonempty _ _)
def nextCut (n : ℕ) (X : Holes) (j : ℕ) : ℕ :=
  (insert n ((Icc 0 n \ X).filter (j < ·))).min' (insert_nonempty _ _)
def west (n : ℕ) (X : Holes) (i : ℕ) : ℕ := i - prevCut n X i
def east (n : ℕ) (X : Holes) (i : ℕ) : ℕ := nextCut n X i - i
def rate (n : ℕ) : Rates :=
  fun X i => invBin (west n X i) (east n X i)

section Cuts
variable {n i j : ℕ} {T X : Holes}

lemma mem_sites : i ∈ sites n ↔ 1 ≤ i ∧ i < n := mem_Ico

lemma as_cut (hi : i ∈ sites n \ X) : cut n X i :=
  ⟨(mem_sites.mp (mem_sdiff.mp hi).1).2.le,(mem_sdiff.mp hi).2⟩

lemma prev_spec (hx : X ⊆ sites n) (hi : i ∈ sites n) :
    cut n X (prevCut n X i) ∧ prevCut n X i < i := by
  have h : prevCut n X i ∈ insert 0 ((Icc 0 n \ X).filter (· < i)) :=
    max'_mem _ _
  rcases mem_insert.mp h with h|h
  · rw [h]
    exact ⟨⟨Nat.zero_le _,fun h0 => (Nat.lt_irrefl 0 (mem_sites.mp (hx h0)).1)⟩,
      (mem_sites.mp hi).1⟩
  · obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨h3,h4⟩ := mem_sdiff.mp h1
    exact ⟨⟨(mem_Icc.mp h3).2,h4⟩,h2⟩

lemma next_spec (hx : X ⊆ sites n) (hi : i ∈ sites n) :
    cut n X (nextCut n X i) ∧ i < nextCut n X i := by
  have h : nextCut n X i ∈ insert n ((Icc 0 n \ X).filter (i < ·)) :=
    min'_mem _ _
  rcases mem_insert.mp h with h|h
  · rw [h]
    exact ⟨⟨le_rfl,fun h0 => (Nat.lt_irrefl n (mem_sites.mp (hx h0)).2)⟩,(mem_sites.mp hi).2⟩
  · obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨h3,h4⟩ := mem_sdiff.mp h1
    exact ⟨⟨(mem_Icc.mp h3).2,h4⟩,h2⟩

lemma le_prev (hj : cut n X j) (h : j < i) : j ≤ prevCut n X i :=
  le_max' _ _ (mem_insert_of_mem (mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hj.1⟩,hj.2⟩,h⟩))

lemma next_le (hj : cut n X j) (h : i < j) : nextCut n X i ≤ j :=
  min'_le _ _ (mem_insert_of_mem (mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hj.1⟩,hj.2⟩,h⟩))

lemma west_pos (hx : X ⊆ sites n) (hi : i ∈ sites n) : 1 ≤ west n X i :=
  Nat.sub_pos_of_lt (prev_spec hx hi).2

lemma east_pos (hx : X ⊆ sites n) (hi : i ∈ sites n) : 1 ≤ east n X i :=
  Nat.sub_pos_of_lt (next_spec hx hi).2

lemma cut.skip (h : cut n (insert j X) i) : cut n X i :=
  ⟨h.1,fun hi => h.2 (mem_insert_of_mem hi)⟩

lemma cut.add (h : cut n X i) (hij : i ≠ j) : cut n (insert j X) i :=
  ⟨h.1,fun hi => (mem_insert.mp hi).elim hij h.2⟩

lemma prev_keep (hx : X ⊆ sites n) (hi : i ∈ sites n) (hj : j ∈ sites n)
    (hne : prevCut n X i ≠ j) : prevCut n (insert j X) i = prevCut n X i := by
  obtain ⟨h0,h1⟩ := prev_spec hx hi
  obtain ⟨h2,h3⟩ := prev_spec (insert_subset hj hx) hi
  exact le_antisymm (le_prev h2.skip h3) (le_prev (h0.add hne) h1)

lemma next_keep (hx : X ⊆ sites n) (hi : i ∈ sites n) (hj : j ∈ sites n)
    (hne : nextCut n X i ≠ j) : nextCut n (insert j X) i = nextCut n X i := by
  obtain ⟨h0,h1⟩ := next_spec hx hi
  obtain ⟨h2,h3⟩ := next_spec (insert_subset hj hx) hi
  exact le_antisymm (next_le (h0.add hne) h1) (next_le h2.skip h3)

lemma gaps_erase (ht : T ⊆ sites n) (hi : i ∈ T) :
    prevCut n (T.erase i) i = prevCut n T i ∧ nextCut n (T.erase i) i = nextCut n T i := by
  have hX := (erase_subset i T).trans ht
  have hv := ht hi
  have h1 := prev_keep hX hv hv (prev_spec hX hv).2.ne
  have h2 := next_keep hX hv hv (next_spec hX hv).2.ne'
  rw [insert_erase hi] at h1 h2
  exact ⟨h1.symm,h2.symm⟩

lemma base_rate (ht : T ⊆ sites n) (hi : i ∈ T) :
    base (rate n) T i = invBin (west n T i) (east n T i) := by
  unfold base rate west east
  rw [(gaps_erase ht hi).1,(gaps_erase ht hi).2]

end Cuts

section Pair
variable {n i j : ℕ} {X : Holes}

def allowance (a b : ℕ) : ℝ := 1/(a+1:ℝ) - 1/(a+b+1:ℝ)
lemma allowance_nonneg (a b : ℕ) : 0 ≤ allowance a b := by
  unfold allowance
  apply sub_nonneg.mpr
  exact one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) b])

/-- For two present cuts, deleting either one affects the other's rate
only if there is no third cut strictly between them. -/
lemma compare_cuts (hx : X ⊆ sites n)
    (hi : i ∈ sites n \ X) (hj : j ∈ sites n \ X) (hlt : i < j) :
    let u := rate n X j - rate n (insert i X) j
    let v := rate n X i - rate n (insert j X) i
    rate n (insert i X) j * rate n X i = rate n X j * rate n (insert j X) i ∧
    0 ≤ u ∧ 0 ≤ v ∧
    (u = 0 ∨ (nextCut n X i = j ∧ u ≤ allowance (east n X i) (west n X i))) ∧
    (v = 0 ∨ (prevCut n X j = i ∧ v ≤ allowance (west n X j) (east n X j))) := by
  have hiv := (mem_sdiff.mp hi).1
  have hjv := (mem_sdiff.mp hj).1
  obtain ⟨hL,hLi⟩ := prev_spec hx hiv
  obtain ⟨hR,hjR⟩ := next_spec hx hjv
  obtain ⟨hM,hiM⟩ := next_spec hx hiv
  obtain ⟨hP,hPj⟩ := prev_spec hx hjv
  have hm := next_le (as_cut hj) hlt
  have hp := le_prev (as_cut hi) hlt
  have hu : prevCut n (insert j X) i = prevCut n X i :=
    prev_keep hx hiv hjv (by omega)
  have hv : nextCut n (insert i X) j = nextCut n X j :=
    next_keep hx hjv hiv (by omega)
  rcases hm.eq_or_lt with e|e
  · have g : prevCut n X j = i := by
      by_contra hn
      have := next_le hP (show i < prevCut n X j by omega)
      omega
    have hpre : prevCut n (insert i X) j = prevCut n X i := by
      obtain ⟨hc,hc'⟩ := prev_spec (insert_subset hiv hx) hjv
      have he : prevCut n (insert i X) j ≠ i := fun eq =>
        hc.2 (mem_insert.mpr (Or.inl eq))
      have hle := le_prev hc.skip hc'
      exact le_antisymm (le_prev hc.skip (show prevCut n (insert i X) j < i by omega))
        (le_prev (hL.add hLi.ne) (hLi.trans hlt))
    have hnxt : nextCut n (insert j X) i = nextCut n X j := by
      obtain ⟨hc,hc'⟩ := next_spec (insert_subset hjv hx) hiv
      have he : nextCut n (insert j X) i ≠ j := fun eq =>
        hc.2 (mem_insert.mpr (Or.inl eq))
      have hle := next_le hc.skip hc'
      exact le_antisymm (next_le (hR.add hjR.ne') (hlt.trans hjR))
        (next_le hc.skip (show j < nextCut n (insert j X) i by omega))
    let a := west n X i
    let b := east n X i
    let c := east n X j
    have ha : 1 ≤ a := west_pos hx hiv
    have hb : 1 ≤ b := east_pos hx hiv
    have hc : 1 ≤ c := east_pos hx hjv
    have h1 : rate n X i = invBin a b := rfl
    have h2 : west n X j = b := by unfold west; dsimp [b,east]; omega
    have h3 : rate n X j = invBin b c := by unfold rate; rw [h2]
    have h4 : rate n (insert i X) j = invBin (a+b) c := by
      unfold rate
      rw [show west n (insert i X) j = a+b by dsimp [a,b,west,east]; omega,
        show east n (insert i X) j = c by dsimp [c,east]; rw [hv]]
    have h5 : rate n (insert j X) i = invBin a (b+c) := by
      unfold rate
      rw [show east n (insert j X) i = b+c by dsimp [b,c,east]; omega,
        show west n (insert j X) i = a by dsimp [a,west]; rw [hu]]
    dsimp only
    rw [h4,h5,h1,h3,h2]
    refine ⟨invBin_square a b c,sub_nonneg.mpr (invBin_mono (by omega) le_rfl),
      sub_nonneg.mpr (invBin_anti a (by omega)), Or.inr ⟨e,?_⟩, Or.inr ⟨g,?_⟩⟩
    · rw [invBin_symm b c,invBin_symm (a+b) c,add_comm a b]
      exact invBin_loss hb hc a
    · exact invBin_loss hb ha c
  · have hp' : i < prevCut n X j := hiM.trans_le (le_prev hM e)
    have hz := next_keep hx hiv hjv e.ne
    have hw := prev_keep hx hjv hiv hp'.ne'
    have ha : rate n (insert i X) j = rate n X j := by
      unfold rate west east; rw [hv,hw]
    have hb : rate n (insert j X) i = rate n X i := by
      unfold rate west east; rw [hu,hz]
    simp [ha,hb]

end Pair

section Bounds
variable {n i j : ℕ} {T : Holes}

lemma changes (ht : T ⊆ sites n) (hi : i ∈ T) (hj : j ∈ sites n \ T) :
    0 ≤ delta (rate n) T i j ∧
    rate n T j * base (rate n) T i =
      rate n (T.erase i) j * base (rate n) (insert j T) i ∧
    (delta (rate n) T i j = 0 ∨
      (prevCut n T i = j ∧ delta (rate n) T i j ≤ allowance (west n T i) (east n T i)) ∨
      (nextCut n T i = j ∧ delta (rate n) T i j ≤ allowance (east n T i) (west n T i))) := by
  have he := (erase_subset i T).trans ht
  have hi' := back ht hi
  have hj' := outside_erase hj i
  have hij := ne_of_mem_of_not_mem hi (mem_sdiff.mp hj).2
  have hw : west n (T.erase i) i = west n T i := by unfold west; rw [(gaps_erase ht hi).1]
  have hd : east n (T.erase i) i = east n T i := by unfold east; rw [(gaps_erase ht hi).2]
  unfold delta base
  rw [erase_insert_of_ne hij.symm]
  rcases hij.lt_or_gt with hz|hz
  · have ha := compare_cuts he hi' hj' hz
    dsimp only at ha
    rw [insert_erase hi,hd,hw,(gaps_erase ht hi).2] at ha
    exact ⟨ha.2.1,ha.1,ha.2.2.2.1.imp_right Or.inr⟩
  · have ha := compare_cuts he hj' hi' hz
    dsimp only at ha
    rw [insert_erase hi,hd,hw,(gaps_erase ht hi).1] at ha
    refine ⟨ha.2.2.1,?_,ha.2.2.2.2.imp_right Or.inl⟩
    rw [mul_comm,← ha.1,mul_comm]

lemma two_places {L R : ℕ} {E : Holes} {x y : ℝ} {f : ℕ → ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ j ∈ E, f j ≤ 0 ∨ (L = j ∧ f j ≤ x) ∨ (R = j ∧ f j ≤ y)) :
    ∑ j ∈ E, f j ≤ x+y := by
  refine (sum_le_sum (s := E) (g := fun j => (if L = j then x else 0) +
    (if R = j then y else 0)) ?_).trans ?_
  · intro j hj
    rcases h j hj with a|⟨ha,hb⟩|⟨ha,hb⟩
    · exact a.trans (add_nonneg (by split <;> linarith) (by split <;> linarith))
    · rw [if_pos ha]; exact hb.trans (le_add_of_nonneg_right (by split <;> linarith))
    · rw [if_pos ha]; exact hb.trans (le_add_of_nonneg_left (by split <;> linarith))
  · rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]
    exact add_le_add (by split <;> linarith) (by split <;> linarith)

lemma rate_bounds (ht : T ⊆ sites n) (hi : i ∈ T) :
    base (rate n) T i + dropSum (sites n) (rate n) T i ≤ 5/6 ∧
    dropSum (sites n) (rate n) T i * base (rate n) T i ≤ 2/15 * guardRate (rate n) T i ∧
    (∑ j ∈ sites n \ T, delta (rate n) T i j / (3/4 + rate n (T.erase i) j)) ≤ 2/5 := by
  let a := west n T i
  let b := east n T i
  let x := allowance a b
  let y := allowance b a
  have hx : 0 ≤ x := allowance_nonneg _ _
  have hy : 0 ≤ y := allowance_nonneg _ _
  have hb' : y ≤ 1/(b+1:ℝ) - 1/(a+b+1:ℝ) := by
    dsimp [y,allowance]; rw [add_comm (b:ℝ) a]
  obtain ⟨hc,hw,hs⟩ := score_pair (west_pos ht (ht hi)) (east_pos ht (ht hi)) hx hy
    (show x ≤ 1/(a+1:ℝ) - 1/(a+b+1:ℝ) from le_rfl) hb'
  have hu : dropSum (sites n) (rate n) T i ≤ x+y := by
    apply two_places (L := prevCut n T i) (R := nextCut n T i) hx hy
    intro j hj
    exact (changes ht hi hj).2.2.imp_left le_of_eq
  unfold guardRate
  rw [base_rate ht hi]
  refine ⟨(add_le_add le_rfl hu).trans hc,
    (mul_le_mul_of_nonneg_right hu (invBin_pos _ _).le).trans hw,?_⟩
  have sx : 0 ≤ score x := div_nonneg hx (by positivity)
  have sy : 0 ≤ score y := div_nonneg hy (by positivity)
  refine (two_places (L := prevCut n T i) (R := nextCut n T i) sx sy ?_).trans hs
  intro j hj
  obtain ⟨h0,_,hh⟩ := changes ht hi hj
  have hle : delta (rate n) T i j ≤ rate n (T.erase i) j :=
    sub_le_self _ (invBin_pos _ _).le
  have hq : delta (rate n) T i j / (3/4 + rate n (T.erase i) j) ≤ score (delta (rate n) T i j) :=
    div_le_div₀ h0 le_rfl (by positivity) (by linarith)
  rcases hh with hz|⟨ha,hb⟩|⟨ha,hb⟩
  · left; rw [hz, zero_div]
  · exact Or.inr (Or.inl ⟨ha,hq.trans (score_mono h0 hb)⟩)
  · exact Or.inr (Or.inr ⟨ha,hq.trans (score_mono h0 hb)⟩)

end Bounds

section Neighborhood
variable {n i : ℕ} {X : Holes}

lemma west_one (hx : X ⊆ sites n) (hi : i ∈ sites n) (hh : i-1 ∉ X) :
    west n X i = 1 := by
  have hv := mem_sites.mp hi
  have hl := le_prev (show cut n X (i-1) from ⟨by omega,hh⟩) (show i-1 < i by omega)
  have hu := (prev_spec hx hi).2
  unfold west
  omega

lemma east_one (hx : X ⊆ sites n) (hi : i ∈ sites n) (hh : i+1 ∉ X) :
    east n X i = 1 := by
  have hv := mem_sites.mp hi
  have hl := next_le (show cut n X (i+1) from ⟨by omega,hh⟩) (show i < i+1 by omega)
  have hu := (next_spec hx hi).2
  unfold east
  omega

lemma rate_law (n : ℕ) : Law (sites n) (rate n) where
  pos _ _ _ _ := invBin_pos _ _
  half X hx i hi := by
    have h := invBin_mono (west_pos hx (mem_sdiff.mp hi).1) (east_pos hx (mem_sdiff.mp hi).1)
    rw [invBin_one] at h
    norm_num at h
    exact h
  start i hi := by
    rw [rate,west_one (empty_subset _) hi (notMem_empty _),
      east_one (empty_subset _) hi (notMem_empty _),invBin_one]
    norm_num
  mono _ ht _ hi _ hj := (changes ht hi hj).1
  square _ ht _ hi _ hj := (changes ht hi hj).2.1
  nearby T ht i hi := by
    refine ⟨{prevCut n T i,nextCut n T i},?_,?_⟩
    · exact (card_insert_le _ _).trans (by simp)
    · intro j hj hz
      rcases (changes ht hi hj).2.2 with he|⟨he,_⟩|⟨he,_⟩
      · exact he
      · exact (hz (mem_insert.mpr (Or.inl he.symm))).elim
      · exact (hz (mem_insert.mpr (Or.inr (mem_singleton.mpr he.symm)))).elim
  loss _ ht _ hi := (rate_bounds ht hi).1
  weighted _ ht _ hi := (rate_bounds ht hi).2.1
  budget _ ht _ hi := (rate_bounds ht hi).2.2

def near (i j : ℕ) : ℝ :=
  (if i+1 = j then 1 else 0) + (if j+1 = i then 1 else 0)

def adj (X : Holes) (i : ℕ) : ℝ := ∑ j ∈ X, near i j

lemma near_nonneg (i j : ℕ) : 0 ≤ near i j := by
  unfold near
  split <;> split <;> norm_num

lemma near_symm (i j : ℕ) : near i j = near j i := by unfold near; ring

lemma adj_nonneg (X : Holes) (i : ℕ) : 0 ≤ adj X i :=
  sum_nonneg fun j _ => near_nonneg i j

lemma adj_form (X : Holes) (hi : 1 ≤ i) :
    adj X i = (if i-1 ∈ X then 1 else 0) + (if i+1 ∈ X then 1 else 0) := by
  have e (j : ℕ) : j+1 = i ↔ i-1 = j := by omega
  unfold adj near
  simp_rw [e]
  rw [sum_add_distrib, sum_ite_eq, sum_ite_eq, add_comm]

lemma adj_insert (X : Holes) (hn : i ∉ X) : adj (insert i X) i = adj X i := by
  simp [adj,sum_insert hn,near]

lemma adj_total (hx : X ⊆ sites n) :
    2 * (X.card : ℝ) - 2 ≤ ∑ j ∈ sites n, adj X j := by
  have hb (i : ℕ) (hi : i ∈ X) :
      2 - ((if 1 = i then (1:ℝ) else 0) + (if n-1 = i then (1:ℝ) else 0)) ≤
      ∑ j ∈ sites n, near j i := by
    have ha := mem_sites.mp (hx hi)
    simp_rw [near_symm _ i]
    rw [← adj,adj_form _ ha.1]
    simp only [mem_sites]
    split_ifs <;> first | omega | norm_num
  unfold adj
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum hb)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_add_distrib,sum_ite_eq,sum_ite_eq]
  split_ifs <;> linarith

end Neighborhood

/-! ## A charge for lower ranks
Give two units to every hole plus a quarter for each adjacent hole.
Thus an isolated hole receives 2, an endpoint of a longer run 9/4,
and an internal hole 5/2. -/

def charge (T : Holes) (i : ℕ) : ℝ := 2 + adj T i / 4

def mass (T : Holes) : ℝ := ∑ i ∈ T, charge T i

def lowFlow : Rates := fun T i => charge T i / mass T

lemma charge_pos (T : Holes) (i : ℕ) : 0 < charge T i := by
  unfold charge
  linarith [adj_nonneg T i]

lemma mass_pos {T : Holes} (ht : T.Nonempty) : 0 < mass T :=
  sum_pos (fun i _ => charge_pos T i) ht

lemma mass_eq (T : Holes) :
    mass T = 2 * T.card + (∑ j ∈ T, adj T j) / 4 := by
  unfold mass charge
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div]
  ring

lemma mass_mono {X : Holes} {i : ℕ} (hi : i ∉ X) : mass X + 2 ≤ mass (insert i X) := by
  have h1 : (∑ j ∈ X, adj X j) ≤ ∑ j ∈ insert i X, adj (insert i X) j := by
    rw [sum_insert hi]
    refine le_add_of_nonneg_of_le (adj_nonneg _ _) ?_
    exact sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg (subset_insert _ _)
      (fun _ _ _ => near_nonneg j _)
  rw [mass_eq,mass_eq,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
  linarith

lemma charge_target {n i : ℕ} {X : Holes} (hx : X ⊆ sites n) (hi : i ∈ sites n \ X) :
    rate n X i * charge (insert i X) i ≤ 1 - adj X i / 4 := by
  have hiv := (mem_sdiff.mp hi).1
  have hv := (mem_sites.mp hiv).1
  have ha := west_pos hx hiv
  have hb := east_pos hx hiv
  have ha' (h : i-1 ∈ X) : 2 ≤ west n X i := by
    have hs := prev_spec hx hiv
    have hn : prevCut n X i ≠ i-1 := fun he => hs.1.2 (he.symm ▸ h)
    unfold west; omega
  have hb' (h : i+1 ∈ X) : 2 ≤ east n X i := by
    have hs := next_spec hx hiv
    have hn : nextCut n X i ≠ i+1 := fun he => hs.1.2 (he.symm ▸ h)
    unfold east; omega
  rw [charge,adj_insert X (mem_sdiff.mp hi).2,adj_form X hv]
  by_cases hw : i-1 ∈ X <;> by_cases he : i+1 ∈ X
  · have hu : rate n X i ≤ 1/6 := (invBin_mono (ha' hw) (hb' he)).trans (by
      norm_num [invBin, Nat.choose])
    rw [if_pos hw,if_pos he]; linarith
  · have hu : rate n X i ≤ 1/3 := (invBin_mono (ha' hw) hb).trans (by rw [invBin_one]; norm_num)
    rw [if_pos hw,if_neg he]; linarith
  · have hu : rate n X i ≤ 1/3 := (invBin_mono ha (hb' he)).trans (by
      rw [invBin_symm,invBin_one]; norm_num)
    rw [if_neg hw,if_pos he]; linarith
  · have hu := (rate_law n).half X hx i hi
    rw [if_neg hw,if_neg he]; linarith

lemma low_bound {n p : ℕ} (hp : 1 ≤ p) (hs : 2*n+2 ≤ 7*p)
    (hn : 1 ≤ n) {X : Holes} (hx : X ∈ level (sites n) (p-1)) :
    incoming (sites n) (rate n) lowFlow X ≤ 1 := by
  obtain ⟨hxv,hc⟩ := mem_level.mp hx
  have hD : 0 < mass X + 2 := by
    have h : 0 ≤ mass X := sum_nonneg fun i _ => (charge_pos _ _).le
    linarith
  have hterm (i : ℕ) (hi : i ∈ sites n \ X) :
      rate n X i * lowFlow (insert i X) i ≤ (1 - adj X i/4) / (mass X + 2) := by
    rw [lowFlow,← mul_div_assoc]
    exact div_le_div₀
      ((mul_nonneg ((rate_law n).pos X hxv i hi).le (charge_pos _ _).le).trans
        (charge_target hxv hi)) (charge_target hxv hi) hD (mass_mono (mem_sdiff.mp hi).2)
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_div,div_le_iff₀ hD,one_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,
    ← sum_div,card_sdiff_of_subset hxv, Nat.cast_sub (card_le_card hxv),mass_eq]
  have hsum := adj_total hxv
  rw [← sum_sdiff hxv] at hsum
  have he : (sites n).card = n-1 := Nat.card_Ico _ _
  rw [he,hc,Nat.cast_sub hp,Nat.cast_sub hn,Nat.cast_one]
  rw [hc,Nat.cast_sub hp,Nat.cast_one] at hsum
  have hs' : 2*(n:ℝ)+2 ≤ 7*p := by exact_mod_cast hs
  linarith

/-- A simultaneous certificate for all shapes of a given adjacent rank
pair. Either every fine load is at most one, or all fine loads are at
least one. Coarse sources always supply exactly one. -/
theorem shape_flow {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) (hpn : p ≤ n-1) :
    ∃ f : Rates, Good (sites n) p f ∧
    (∀ T ∈ level (sites n) p, ∑ i ∈ T, f T i = 1) ∧
    ((∀ X ∈ level (sites n) (p-1), incoming (sites n) (rate n) f X ≤ 1) ∨
      (∀ X ∈ level (sites n) (p-1), 1 ≤ incoming (sites n) (rate n) f X)) := by
  by_cases hs : 2*n+2 ≤ 7*p
  · refine ⟨lowFlow,?_,?_,Or.inl (fun _ hx => low_bound hp hs hn hx)⟩
    · intro T _ i hi
      exact (div_pos (charge_pos _ _) (mass_pos ⟨i,hi⟩)).le
    · intro T hT
      have ht : T.Nonempty := card_pos.mp (by rw [(mem_level.mp hT).2]; exact hp)
      exact (sum_div _ _ _).symm.trans (div_self (mass_pos ht).ne')
  have hc : (sites n).card = n-1 := Nat.card_Ico _ _
  obtain ⟨f,C,hf,he,hb⟩ := central_flow (rate_law n) hp (by omega) (by omega)
  have hP : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p from hp)
  let F : Rates := fun T i => f T i / (p:ℝ)
  have hcol (X : Holes) (hx : X ∈ level (sites n) (p-1)) :
      incoming (sites n) (rate n) F X = C/p := by
    rw [← hb X hx]
    simp only [incoming,F,mul_div_assoc,sum_div]
  refine ⟨F,fun T ht i hi => div_nonneg (hf _ ht _ hi) hP.le,?_,?_⟩
  · intro T ht
    unfold F; rw [← sum_div,he T ht,div_self hP.ne']
  · rcases le_total (C/p) 1 with h|h
    · exact Or.inl fun X hx => (hcol X hx).trans_le h
    · exact Or.inr fun X hx => h.trans_eq (hcol X hx).symm

/-! ## Lifting the flow to flags

A flag contains both endpoints, the empty set and the ground set.
A missing size i is a hole. To fill it, choose an intermediate set
between the two flag members straddling i.
-/

abbrev Block (n : ℕ) := Finset (Fin n)

def Nested {n : ℕ} (C : Finset (Block n)) : Prop :=
  ∅ ∈ C ∧ univ ∈ C ∧ ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A

abbrev Flag (n : ℕ) := {C : Finset (Block n) // Nested C}

open scoped Classical in
noncomputable instance (n : ℕ) : Fintype (Flag n) :=
  inferInstanceAs (Fintype {C : Finset (Block n) // Nested C})

def height {n : ℕ} (A : Flag n) := A.val.card - 1

abbrev Vertex (n k : ℕ) := {A : Flag n // height A = k}

def occupied {n : ℕ} (A : Flag n) : Holes := A.val.image Finset.card

def holes {n : ℕ} (A : Flag n) : Holes := Icc 0 n \ occupied A

section Flags
variable {n k i : ℕ} {A B : Flag n} {D E : Block n}

lemma flag_order (hd : D ∈ A.val) (he : E ∈ A.val) (h : D.card ≤ E.card) :
    D ⊆ E := by
  rcases A.property.2.2 D hd E he with hde|hed
  · exact hde
  · rw [eq_of_subset_of_card_le hed h]

lemma flag_unique (hd : D ∈ A.val) (he : E ∈ A.val) (h : D.card = E.card) :
    D = E := eq_of_subset_of_card_le (flag_order hd he h.le) h.ge

lemma flag_count (A : Flag n) : A.val.card = height A + 1 := by
  have h : 0 < A.val.card := card_pos.mpr ⟨∅,A.property.1⟩
  unfold height; omega

lemma occupied_count (A : Flag n) : (occupied A).card = height A + 1 :=
  (card_image_of_injOn (fun _ hd _ he h => flag_unique hd he h)).trans (flag_count A)

lemma occupied_sub (A : Flag n) : occupied A ⊆ Icc 0 n := by
  intro i hi
  obtain ⟨D,hd,rfl⟩ := mem_image.mp hi
  exact mem_Icc.mpr ⟨Nat.zero_le _,by simpa using card_le_univ D⟩

lemma height_le (A : Flag n) : height A ≤ n := by
  have h := card_le_card (occupied_sub A)
  rw [occupied_count, Nat.card_Icc] at h
  omega

lemma occupied_ends (A : Flag n) : 0 ∈ occupied A ∧ n ∈ occupied A :=
  ⟨mem_image.mpr ⟨∅,A.property.1,card_empty⟩,mem_image.mpr ⟨univ,A.property.2.1,by simp⟩⟩

lemma holes_sub (A : Flag n) : holes A ⊆ sites n := by
  intro i hi
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
  have h3 := (mem_Icc.mp h1).2
  have hne0 : i ≠ 0 := fun e => h2 (e ▸ (occupied_ends A).1)
  have hnen : i ≠ n := fun e => h2 (e ▸ (occupied_ends A).2)
  exact mem_sites.mpr (by omega)

lemma holes_level (A : Flag n) : holes A ∈ level (sites n) (n-height A) := by
  apply mem_level.mpr
  refine ⟨holes_sub A,?_⟩
  rw [holes,card_sdiff_of_subset (occupied_sub A), occupied_count,Nat.card_Icc]
  omega

lemma cut_occupied {A : Flag n} {i : ℕ} (h : cut n (holes A) i) :
    ∃ D ∈ A.val, D.card = i := by
  have hi : i ∈ occupied A := by
    by_contra he
    exact h.2 (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,h.1⟩,he⟩)
  exact mem_image.mp hi

lemma flag_cut (hd : D ∈ A.val) : cut n (holes A) D.card :=
  ⟨by simpa using card_le_univ D,fun hi => (mem_sdiff.mp hi).2
    (mem_image.mpr ⟨D,hd,rfl⟩)⟩

def Adds (A B : Flag n) (i : ℕ) : Prop :=
  ∃ D : Block n, D.card = i ∧ D ∉ A.val ∧ B.val = insert D A.val

lemma Adds.sub (h : Adds A B i) : A.val ⊆ B.val := by
  obtain ⟨D,_,_,he⟩ := h
  rw [he]; exact subset_insert _ _

lemma Adds.heights (h : Adds A B i) : height B = height A + 1 := by
  obtain ⟨D,_,hd,he⟩ := h
  have hc := flag_count A
  unfold height
  rw [he,card_insert_of_notMem hd]
  omega

lemma Adds.absent (h : Adds A B i) : i ∈ holes A := by
  obtain ⟨D,rfl,hd,he⟩ := h
  have hD : D ∈ B.val := he ▸ mem_insert_self _ _
  apply mem_sdiff.mpr
  refine ⟨mem_Icc.mpr ⟨Nat.zero_le _,(flag_cut hD).1⟩,?_⟩
  intro hx
  obtain ⟨E,hE,heq⟩ := mem_image.mp hx
  have hE' : E ∈ B.val := he ▸ mem_insert_of_mem hE
  exact hd (flag_unique hE' hD heq ▸ hE)

lemma Adds.present (h : Adds A B i) : i ∈ sites n \ holes B := by
  have hv := holes_sub A h.absent
  obtain ⟨D,rfl,_,he⟩ := h
  have hD : D ∈ B.val := he ▸ mem_insert_self _ _
  exact mem_sdiff.mpr ⟨hv,(flag_cut hD).2⟩

lemma Adds.shape (h : Adds A B i) : holes B = (holes A).erase i := by
  obtain ⟨D,rfl,_,he⟩ := h
  unfold holes occupied
  rw [he,image_insert]
  ext j
  simp only [mem_sdiff,mem_erase,mem_insert]
  tauto

lemma Adds.back (h : Adds A B i) : holes A = insert i (holes B) := by
  rw [h.shape,insert_erase h.absent]

end Flags

open scoped Classical

section Fill
variable {n k i : ℕ} {A B : Flag n} {D E L R : Block n}

lemma nested_insert (h : ∀ G ∈ A.val, G ⊆ D ∨ D ⊆ G) : Nested (insert D A.val) := by
  refine ⟨mem_insert_of_mem A.property.1,mem_insert_of_mem A.property.2.1,?_⟩
  intro E he F hf
  rcases mem_insert.mp he with hE|hE
  · subst E
    rcases mem_insert.mp hf with hF|hF
    · subst F; exact Or.inl (Subset.refl _)
    · exact (h _ hF).symm
  · rcases mem_insert.mp hf with hF|hF
    · subst F; exact h _ hE
    · exact A.property.2.2 E hE F hF

lemma adds_erase (h : Adds A B i) (hd : D ∈ B.val) (hc : D.card = i) :
    A.val = B.val.erase D := by
  obtain ⟨E,he,ha,hb⟩ := h
  have hex : E ∈ B.val := hb ▸ mem_insert_self _ _
  have hde := flag_unique hd hex (hc.trans he.symm)
  subst E
  rw [hb,erase_insert ha]

lemma unique_erase (B : Vertex n (k+1)) (hi : i ∈ sites n \ holes B.val) :
    ∃! A : Vertex n k, Adds A.val B.val i := by
  obtain ⟨D,hd,hc⟩ := cut_occupied (as_cut hi)
  have hv := mem_sites.mp (mem_sdiff.mp hi).1
  have h0 : D ≠ ∅ := fun h => by rw [h,card_empty] at hc; omega
  have h1 : D ≠ univ := fun h => by rw [h,card_univ,Fintype.card_fin] at hc; omega
  have hn : Nested (B.val.val.erase D) :=
    ⟨mem_erase.mpr ⟨h0.symm,B.val.property.1⟩,mem_erase.mpr ⟨h1.symm,B.val.property.2.1⟩,
      fun E he F hf => B.val.property.2.2 E (mem_of_mem_erase he) F (mem_of_mem_erase hf)⟩
  let A : Flag n := ⟨_,hn⟩
  have ha : Adds A B.val i := ⟨D,hc,notMem_erase _ _,(insert_erase hd).symm⟩
  have hh : height A = k := by have := ha.heights; rw [B.property] at this; omega
  exact ⟨⟨A,hh⟩,ha,fun C h => Subtype.ext (Subtype.ext (adds_erase h hd hc))⟩

lemma joinable (hi : i ∈ holes A) (hl : L ∈ A.val) (hr : R ∈ A.val)
    (hL : L.card = prevCut n (holes A) i) (hR : R.card = nextCut n (holes A) i)
    (hld : L ⊆ D) (hdr : D ⊆ R) (_hd : D.card = i) :
    Nested (insert D A.val) := by
  apply nested_insert
  intro G hg
  have hne : G.card ≠ i := fun he => (mem_sdiff.mp hi).2 (mem_image.mpr ⟨G,hg,he⟩)
  rcases hne.lt_or_gt with hh|hh
  · have hu := le_prev (flag_cut hg) hh
    exact Or.inl ((flag_order hg hl (by omega)).trans hld)
  · have hu := next_le (flag_cut hg) hh
    exact Or.inr (hdr.trans (flag_order hr hg (by omega)))

lemma filled_count (A : Vertex n k) (hi : i ∈ holes A.val) :
    (univ.filter (fun B : Vertex n (k+1) => Adds A.val B.val i)).card =
    ((west n (holes A.val) i + east n (holes A.val) i).choose (west n (holes A.val) i)) := by
  have hx := holes_sub A.val
  obtain ⟨h0,hlt⟩ := prev_spec hx (hx hi)
  obtain ⟨h1,hgt⟩ := next_spec hx (hx hi)
  obtain ⟨L,hl,hL⟩ := cut_occupied h0
  obtain ⟨R,hr,hR⟩ := cut_occupied h1
  have hlr : L ⊆ R := flag_order hl hr (by omega)
  let S := (R \ L).powersetCard (west n (holes A.val) i)
  have hsc : S.card =
      ((west n (holes A.val) i + east n (holes A.val) i).choose (west n (holes A.val) i)) := by
    rw [card_powersetCard,card_sdiff_of_subset hlr]
    congr 1
    unfold west east
    omega
  have hu (F : Block n) (hf : F ∈ S) :
      (L ∪ F).card = i ∧ L ∪ F ∉ A.val.val ∧ Nested (insert (L ∪ F) A.val.val) := by
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hf
    have hdisj : Disjoint L F := disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp (hs hb)).2 ha)
    have hd : (L ∪ F).card = i := by
      rw [card_union_of_disjoint hdisj,hc]; unfold west; omega
    refine ⟨hd,fun hz => (mem_sdiff.mp hi).2 (mem_image.mpr ⟨_,hz,hd⟩),?_⟩
    exact joinable hi hl hr hL hR subset_union_left
      (union_subset hlr (hs.trans sdiff_subset)) hd
  let fill (F : Block n) (hf : F ∈ S) : Flag n := ⟨_,(hu F hf).2.2⟩
  have hfill (F : Block n) (hf : F ∈ S) : Adds A.val (fill F hf) i :=
    ⟨_,(hu F hf).1,(hu F hf).2.1,rfl⟩
  let up (F : Block n) (hf : F ∈ S) : Vertex n (k+1) :=
    ⟨fill F hf, by rw [(hfill F hf).heights,A.property]⟩
  have hback (F : Block n) (hf : F ∈ S) : (L ∪ F) \ L = F := by
    have hs := (mem_powersetCard.mp hf).1
    ext z
    simp only [mem_sdiff,mem_union]
    have hh : z ∈ F → z ∉ L := fun hz => (mem_sdiff.mp (hs hz)).2
    tauto
  rw [← hsc]
  symm
  apply card_bij up
  · intro F hf
    exact mem_filter.mpr ⟨mem_univ _,hfill F hf⟩
  · intro F hf G hg he
    have hF : L ∪ F ∈ (up G hg).val.val := he ▸ (show L ∪ F ∈ (up F hf).val.val from
      mem_insert_self _ _)
    have hG : L ∪ G ∈ (up G hg).val.val := mem_insert_self _ _
    have hFG := flag_unique hF hG ((hu F hf).1.trans (hu G hg).1.symm)
    rw [← hback F hf,hFG,hback G hg]
  · intro B hb
    obtain ⟨D,hd,hda,hdb⟩ := (mem_filter.mp hb).2
    have hm : D ∈ B.val.val := hdb ▸ mem_insert_self _ _
    have hin : A.val.val ⊆ B.val.val := hdb ▸ subset_insert _ _
    have hld : L ⊆ D := flag_order (hin hl) hm (by omega)
    have hdr : D ⊆ R := flag_order hm (hin hr) (by omega)
    have hf : D \ L ∈ S := mem_powersetCard.mpr
      ⟨sdiff_subset_sdiff hdr (Subset.refl _),by rw [card_sdiff_of_subset hld,hd,hL];rfl⟩
    refine ⟨D \ L,hf,Subtype.ext (Subtype.ext ?_)⟩
    change insert (L ∪ (D \ L)) A.val.val = B.val.val
    rw [union_sdiff_of_subset hld,hdb]

end Fill

open scoped Classical

section Lift
variable {n k i : ℕ}

def onEdge (f : Rates) (A : Vertex n k) (B : Vertex n (k+1)) (i : ℕ) : ℝ :=
  if Adds A.val B.val i then rate n (holes B.val) i * f (holes A.val) i else 0

def liftFlow (f : Rates) (A : Vertex n k) (B : Vertex n (k+1)) : ℝ :=
  ∑ i ∈ sites n, onEdge f A B i

lemma onEdge_source (f : Rates) (A : Vertex n k) (hi : i ∈ holes A.val) :
    ∑ B : Vertex n (k+1), onEdge f A B i = f (holes A.val) i := by
  unfold onEdge
  rw [← sum_filter]
  let E := univ.filter (fun B : Vertex n (k+1) => Adds A.val B.val i)
  have hd : 0 < (((west n (holes A.val) i + east n (holes A.val) i).choose
      (west n (holes A.val) i)) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
  have eq : ∀ B ∈ E, rate n (holes B.val) i * f (holes A.val) i =
      invBin (west n (holes A.val) i) (east n (holes A.val) i) * f (holes A.val) i := by
    intro B hb
    have h := (mem_filter.mp hb).2
    rw [h.shape,← base_rate (holes_sub A.val) hi]
    rfl
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  unfold E
  rw [filled_count A hi,invBin]
  field_simp

lemma lift_source (f : Rates) (A : Vertex n k) :
    ∑ B : Vertex n (k+1), liftFlow f A B = ∑ i ∈ holes A.val, f (holes A.val) i := by
  unfold liftFlow
  rw [sum_comm]
  have hzero (i : ℕ) (_ : i ∈ sites n) (hi : i ∉ holes A.val) :
      ∑ B : Vertex n (k+1), onEdge f A B i = 0 :=
    sum_eq_zero fun B _ => if_neg (fun h : Adds A.val B.val i => hi h.absent)
  rw [← sum_subset (holes_sub A.val) hzero]
  exact sum_congr rfl fun _ hi => onEdge_source f A hi

lemma onEdge_target (f : Rates) (B : Vertex n (k+1)) (hi : i ∈ sites n \ holes B.val) :
    ∑ A : Vertex n k, onEdge f A B i =
    rate n (holes B.val) i * f (insert i (holes B.val)) i := by
  obtain ⟨A,hA,hu⟩ := unique_erase B hi
  rw [sum_eq_single_of_mem A (mem_univ A)]
  · rw [onEdge,if_pos hA,hA.back]
  · intro C _ hne
    exact if_neg fun h => hne (hu C h)

lemma lift_target (f : Rates) (B : Vertex n (k+1)) :
    ∑ A : Vertex n k, liftFlow f A B = incoming (sites n) (rate n) f (holes B.val) := by
  unfold liftFlow incoming
  rw [sum_comm]
  have hzero (i : ℕ) (_ : i ∈ sites n) (hi : i ∉ sites n \ holes B.val) :
      ∑ A : Vertex n k, onEdge f A B i = 0 :=
    sum_eq_zero fun A _ => if_neg (fun h : Adds A.val B.val i => hi h.present)
  rw [← sum_subset sdiff_subset hzero]
  exact sum_congr rfl fun _ hi => onEdge_target f B hi

lemma lift_nonneg {f : Rates} (hf : Good (sites n) (n-k) f)
    (A : Vertex n k) (B : Vertex n (k+1)) : 0 ≤ liftFlow f A B := by
  have ha := holes_level A.val
  rw [A.property] at ha
  apply sum_nonneg
  intro i _
  rw [onEdge]
  split
  · rename_i h
    exact mul_nonneg (invBin_pos _ _).le (hf _ ha _ h.absent)
  · exact le_rfl

lemma lift_support (f : Rates) (A : Vertex n k) (B : Vertex n (k+1))
    (h : ¬ A.val.val ⊆ B.val.val) : liftFlow f A B = 0 :=
  sum_eq_zero fun i _ => if_neg (fun hi : Adds A.val B.val i => h hi.sub)

end Lift

section Hall
variable {X Y : Type} [Fintype X] [Fintype Y]

lemma flow_hall (R : X → Y → Prop) (f : X → Y → ℝ)
    (hp : ∀ x y, 0 ≤ f x y) (hz : ∀ x y, ¬ R x y → f x y = 0)
    (hr : ∀ x, 1 ≤ ∑ y, f x y) (hc : ∀ y, ∑ x, f x y ≤ 1) :
    ∃ e : X ↪ Y, ∀ x, R x (e x) := by
  classical
  let N (x : X) := univ.filter (R x)
  have h (A : Finset X) : A.card ≤ (A.biUnion N).card := by
    let B := A.biUnion N
    have he (x : X) (hx : x ∈ A) : ∑ y ∈ B, f x y = ∑ y, f x y := by
      apply sum_subset (subset_univ B)
      intro y _ hy
      exact hz x y fun hxy => hy (mem_biUnion.mpr
        ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hxy⟩⟩)
    have hh : (A.card : ℝ) ≤ B.card := calc
      _ = ∑ _ ∈ A, (1:ℝ) := by simp
      _ ≤ ∑ x ∈ A, ∑ y ∈ B, f x y := sum_le_sum fun x hx => (hr x).trans_eq (he x hx).symm
      _ = ∑ y ∈ B, ∑ x ∈ A, f x y := sum_comm
      _ ≤ ∑ _ ∈ B, (1:ℝ) := sum_le_sum fun y _ =>
        (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun x _ _ => hp x y)).trans (hc y)
      _ = _ := by simp
    exact_mod_cast hh
  obtain ⟨e,he,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp h
  exact ⟨⟨e,he⟩,fun x => (mem_filter.mp (hm x)).2⟩

lemma reverse_tie (R : X → Y → Prop) (hs : Fintype.card X ≤ Fintype.card Y)
    (e : Y ↪ X) (h : ∀ y, R (e y) y) : ∃ d : X ↪ Y, ∀ x, R x (d x) := by
  have hc := le_antisymm (Fintype.card_le_of_embedding e) hs
  let b := Equiv.ofBijective e
    ((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective,hc⟩)
  refine ⟨b.symm.toEmbedding,fun x => ?_⟩
  change R x (b.symm x)
  have he : e (b.symm x) = x := b.apply_symm_apply x
  have hw := h (b.symm x)
  rw [he] at hw
  exact hw

end Hall

theorem adjacent {n k : ℕ} (hn : 1 ≤ n) (hkn : k < n) :
    (∃ e : Vertex n k ↪ Vertex n (k+1), ∀ A, A.val.val ⊆ (e A).val.val) ∨
    (∃ e : Vertex n (k+1) ↪ Vertex n k, ∀ B, (e B).val.val ⊆ B.val.val) := by
  by_cases hk : k = 0
  · subst k
    have h0 : IsEmpty (Vertex n 0) := by
      refine ⟨fun A => ?_⟩
      have h := flag_count A.val
      rw [A.property] at h
      obtain ⟨D,hD⟩ := card_eq_one.mp h
      have e0 := A.val.property.1
      have e1 := A.val.property.2.1
      rw [hD,mem_singleton] at e0 e1
      have hh := congrArg Finset.card (e0.trans e1.symm)
      rw [card_empty,card_univ,Fintype.card_fin] at hh
      omega
    exact Or.inl ⟨⟨isEmptyElim,fun A => isEmptyElim A⟩,fun A => isEmptyElim A⟩
  obtain ⟨f,hf,hs,hc⟩ := shape_flow (p := n-k) hn (by omega) (by omega)
  have rows (A : Vertex n k) : ∑ B, liftFlow f A B = 1 := by
    have ha := holes_level A.val
    rw [A.property] at ha
    rw [lift_source,hs _ ha]
  have cols (B : Vertex n (k+1)) : holes B.val ∈ level (sites n) (n-k-1) := by
    have hb := holes_level B.val
    rw [B.property,← Nat.sub_sub] at hb
    exact hb
  rcases hc with hc|hc
  · left
    apply flow_hall _ (liftFlow f) (lift_nonneg hf) (lift_support f) (fun A => (rows A).ge)
    intro B
    rw [lift_target]; exact hc _ (cols B)
  · right
    apply flow_hall _ (fun (B : Vertex n (k+1)) (A : Vertex n k) => liftFlow f A B)
      (fun B A => lift_nonneg hf A B) (fun B A => lift_support f A B) _ (fun A => (rows A).le)
    intro B
    rw [lift_target]; exact hc _ (cols B)

/-! The following three groups of general rank lemmas are adapted directly
from @wispiANt's merged mo-515645.R1 (#43653): surjection enumeration,
unimodality and rank pushing. We specialize the assembly to flags below.
No hypothesis of that reduction is assumed. -/
namespace PartitionRank

open scoped Classical in
lemma cardinal_surjections_step (n k : ℕ) :
    Fintype.card {f : Fin (n + 1) → Fin (k + 1) // Function.Surjective f} =
      (k + 1) * (Fintype.card {f : Fin n → Fin (k + 1) // Function.Surjective f} +
        Fintype.card {f : Fin n → Fin k // Function.Surjective f}) := by
  let W := {f : Fin (n + 1) → Fin (k + 1) // Function.Surjective f}
  let Old := {f : Fin n → Fin (k + 1) // Function.Surjective f}
  let New := {f : Fin n → Fin k // Function.Surjective f}
  let lastVal (f : W) := f.1 (Fin.last n)
  have piece (j : Fin (k + 1)) :
      Fintype.card {f : W // lastVal f = j} = Fintype.card Old + Fintype.card New := by
    let put (i : Fin k) : Fin (k + 1) := (finSuccAboveEquiv j i).1
    have put_ne i : put i ≠ j := (finSuccAboveEquiv j i).2
    have put_inj : Function.Injective put := fun _ _ h =>
      (finSuccAboveEquiv j).injective (Subtype.ext h)
    let step : Old ⊕ New → {f : W // lastVal f = j} :=
      fun f => match f with
      | .inl a =>
          ⟨⟨Fin.snoc a.1 j, fun t => by
            obtain ⟨i, hi⟩ := a.2 t
            exact ⟨i.castSucc, by simpa only [Fin.snoc_castSucc] using hi⟩⟩,
           by simpa only [lastVal] using
             (Fin.snoc_last (n := n) (α := fun _ => Fin (k + 1)) j a.1)⟩
      | .inr a =>
          ⟨⟨Fin.snoc (put ∘ a.1) j, fun t => by
            by_cases ht : t = j
            · exact ⟨Fin.last n, by simpa only [Fin.snoc_last] using ht.symm⟩
            · let u := (finSuccAboveEquiv j).symm ⟨t, ht⟩
              obtain ⟨i, hi⟩ := a.2 u
              refine ⟨i.castSucc, ?_⟩
              rw [Fin.snoc_castSucc, Function.comp_apply, hi]
              exact congrArg Subtype.val ((finSuccAboveEquiv j).apply_symm_apply ⟨t, ht⟩)⟩,
           by simpa only [lastVal] using
             (Fin.snoc_last (n := n) (α := fun _ => Fin (k + 1)) j (put ∘ a.1))⟩
    have step_inj : Function.Injective step := by
      intro a b h
      have eval (i : Fin n) : (step a).1.1 i.castSucc = (step b).1.1 i.castSucc :=
        congrArg (fun f : {f : W // lastVal f = j} => f.1.1 i.castSucc) h
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          have hab : a = b := Subtype.ext (funext fun i => by simpa [step] using eval i)
          exact congrArg Sum.inl hab
        | inr b =>
          obtain ⟨i, hi⟩ := a.2 j
          have he : a.1 i = put (b.1 i) := by simpa [step] using eval i
          exact ((put_ne _) (he ▸ hi)).elim
      | inr a =>
        cases b with
        | inl b =>
          obtain ⟨i, hi⟩ := b.2 j
          have he : put (a.1 i) = b.1 i := by simpa [step] using eval i
          exact ((put_ne _) (he.trans hi)).elim
        | inr b =>
          have hab : a = b := Subtype.ext (funext fun i => put_inj (by simpa [step] using eval i))
          exact congrArg Sum.inr hab
    have step_surj : Function.Surjective step := by
      intro f
      let a (i : Fin n) := f.1.1 i.castSucc
      have last_eq : f.1.1 (Fin.last n) = j := f.2
      have snoc_eq : Fin.snoc a j = f.1.1 := calc
        Fin.snoc a j = Fin.snoc a (f.1.1 (Fin.last n)) :=
          congrArg (fun t : Fin (k + 1) => Fin.snoc (α := fun _ => Fin (k + 1)) a t) last_eq.symm
        _ = f.1.1 := Fin.snoc_init_self f.1.1
      by_cases h : Function.Surjective a
      · exact ⟨Sum.inl ⟨a, h⟩, Subtype.ext (Subtype.ext snoc_eq)⟩
      · have hits (t : Fin (k + 1)) (ht : t ≠ j) : ∃ i, a i = t := by
          obtain ⟨i, hi⟩ := f.1.2 t
          have hilast : i ≠ Fin.last n := fun hlast => ht (hi.symm.trans (hlast ▸ last_eq))
          obtain ⟨u, rfl⟩ := Fin.exists_castSucc_eq.mpr hilast
          exact ⟨u, hi⟩
        have avoids (i : Fin n) : a i ≠ j := by
          intro he
          apply h
          intro t
          by_cases ht : t = j
          · exact ⟨i, he.trans ht.symm⟩
          · exact hits t ht
        let a' (i : Fin n) := (finSuccAboveEquiv j).symm ⟨a i, avoids i⟩
        have ha' : Function.Surjective a' := by
          intro t
          obtain ⟨i, hi⟩ := hits (put t) (put_ne t)
          refine ⟨i, (finSuccAboveEquiv j).injective ?_⟩
          rw [Equiv.apply_symm_apply]
          exact Subtype.ext hi
        have back : put ∘ a' = a := by
          funext i
          exact congrArg Subtype.val ((finSuccAboveEquiv j).apply_symm_apply ⟨a i, avoids i⟩)
        refine ⟨Sum.inr ⟨a', ha'⟩, Subtype.ext (Subtype.ext ?_)⟩
        change Fin.snoc (put ∘ a') j = f.1.1
        rwa [back]
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.ofBijective step ⟨step_inj, step_surj⟩).symm
  change Fintype.card W = _
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv lastVal), Fintype.card_sigma]
  simp only [piece, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

open scoped Classical in
lemma cardinal_surjections (n k : ℕ) :
    Fintype.card {f : Fin n → Fin k // Function.Surjective f} =
      k.factorial * Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have h : Unique {f : Fin 0 → Fin 0 // Function.Surjective f} :=
        ⟨⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩⟩,
          fun f => Subtype.ext (funext fun i => Fin.elim0 i)⟩
      let _ := h
      simp
    | succ k =>
      have h : IsEmpty {f : Fin 0 → Fin (k + 1) // Function.Surjective f} :=
        ⟨fun f => (f.2 0).elim fun i _ => Fin.elim0 i⟩
      let _ := h
      simp [Nat.stirlingSecond_zero_succ]
  | succ n ih =>
    cases k with
    | zero =>
      have h : IsEmpty {f : Fin (n + 1) → Fin 0 // Function.Surjective f} :=
        ⟨fun f => Fin.elim0 (f.1 0)⟩
      let _ := h
      simp [Nat.stirlingSecond_succ_zero]
    | succ k =>
      rw [cardinal_surjections_step, ih, ih, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      ring

end PartitionRank

namespace SpernerRank

theorem scaled_stirling_succ (n k : ℕ) :
    (k + 1).factorial * Nat.stirlingSecond (n + 1) (k + 1) =
      (k + 1) * ((k + 1).factorial * Nat.stirlingSecond n (k + 1) +
        k.factorial * Nat.stirlingSecond n k) := by
  rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
  simp only [Nat.mul_add]
  ac_rfl

/-- A cross-product form of log-concavity for the ordered Stirling numbers. -/
theorem ordered_stirling_cross (n i j : ℕ) (hij : i ≤ j) :
    (i.factorial * Nat.stirlingSecond n i) *
        ((j + 1).factorial * Nat.stirlingSecond n (j + 1)) ≤
      ((i + 1).factorial * Nat.stirlingSecond n (i + 1)) *
        (j.factorial * Nat.stirlingSecond n j) := by
  induction n generalizing i j with
  | zero =>
      simp [Nat.stirlingSecond_zero_succ]
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hij with rfl | hij
      · exact Nat.le_of_eq (Nat.mul_comm _ _)
      cases i with
      | zero =>
          simp [Nat.stirlingSecond_succ_zero]
      | succ i =>
          cases j with
          | zero => omega
          | succ j =>
              let f (k : ℕ) := k.factorial * Nat.stirlingSecond n k
              have h₁ : f (i+1) * f (j+2) ≤ f (i+2) * f (j+1) :=
                ih (i+1) (j+1) (by omega)
              have h₂ : f (i+1) * f (j+1) ≤ f (i+2) * f j :=
                ih (i+1) j (by omega)
              have h₃ : f i * f (j+2) ≤ f (i+1) * f (j+1) :=
                ih i (j+1) (by omega)
              have h₄ : f i * f (j+1) ≤ f (i+1) * f j :=
                ih i j (by omega)
              have hsum :
                  (f (i+1) + f i) * (f (j+2) + f (j+1)) ≤
                    (f (i+2) + f (i+1)) * (f (j+1) + f j) := by
                simp only [Nat.add_mul, Nat.mul_add]
                omega
              have hscale : (i+1) * (j+2) ≤ (i+2) * (j+1) := by
                calc
                  (i+1) * (j+2) = (i+1)*(j+1) + (i+1)  := by
                    change (i+1)*((j+1)+1) = _
                    rw [Nat.mul_add, Nat.mul_one]
                  _ ≤ (i+1)*(j+1) + (j+1) := Nat.add_le_add_left (by omega) _
                  _ = (i+2) * (j+1) := by
                    change _ = ((i+1)+1)*(j+1)
                    exact ((Nat.add_mul (i+1) 1 (j+1)).trans (by rw [Nat.one_mul])).symm
              simp only [scaled_stirling_succ]
              calc
                _ = ((i+1)*(j+2)) * ((f (i+1)+f i)*(f (j+2)+f (j+1))) := by unfold f; ac_rfl
                _ ≤ ((i+2)*(j+1)) * ((f (i+2)+f (i+1))*(f (j+1)+f j)) :=
                  Nat.mul_le_mul hscale hsum
                _ = _ := by unfold f; ac_rfl

/-- The number k! S(n,k) of ordered k-block partitions is unimodal in k. -/
theorem exists_ordered_stirling_mode (n : ℕ) (hn : 0 < n) :
    ∃ p ∈ Finset.Icc 1 n,
      (∀ i : ℕ, 1 ≤ i → i < p →
        i.factorial * Nat.stirlingSecond n i ≤
          (i + 1).factorial * Nat.stirlingSecond n (i + 1)) ∧
      (∀ i : ℕ, p ≤ i → i < n →
        (i + 1).factorial * Nat.stirlingSecond n (i + 1) ≤
          i.factorial * Nat.stirlingSecond n i) := by
  let f (k : ℕ) := k.factorial * Nat.stirlingSecond n k
  have hnonempty : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨Nat.le_refl _, hn⟩⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 n) f hnonempty
  refine ⟨p, hp, ?_⟩
  change (∀ i : ℕ, 1 ≤ i → i < p → f i ≤ f (i + 1)) ∧
    (∀ i : ℕ, p ≤ i → i < n → f (i + 1) ≤ f i)
  obtain ⟨hp1, hpn⟩ := Finset.mem_Icc.mp hp
  have hcross (i j : ℕ) (hij : i ≤ j) : f i * f (j+1) ≤ f (i+1) * f j :=
    ordered_stirling_cross n i j hij
  by_cases hp₀ : f p = 0
  · constructor
    · intro i hi hip
      have hi_max : f i ≤ f p := hmax i (Finset.mem_Icc.mpr ⟨hi, by omega⟩)
      rw [hp₀] at hi_max
      exact Nat.le_trans hi_max (Nat.zero_le _)
    · intro i hip hin
      have hi_max : f (i+1) ≤ f p := hmax (i+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [hp₀] at hi_max
      exact Nat.le_trans hi_max (Nat.zero_le _)
  have hp_pos : 0 < f p := Nat.pos_of_ne_zero hp₀
  constructor
  · intro i hi hip
    apply Nat.le_of_not_gt
    intro hdec
    have hp_prev : p - 1 + 1 = p := by omega
    have hc := hcross i (p-1) (by omega)
    rw [hp_prev] at hc
    have hlt := Nat.mul_lt_mul_of_pos_right hdec hp_pos
    have hle := Nat.mul_le_mul_left (f (i+1))
      (hmax (p-1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    exact (Nat.lt_irrefl _) (Nat.lt_of_lt_of_le hlt (Nat.le_trans hc hle))
  · intro i hip hin
    apply Nat.le_of_not_gt
    intro hinc
    have hc := hcross p i hip
    have hlt := Nat.mul_lt_mul_of_pos_left hinc hp_pos
    have hle := Nat.mul_le_mul_right (f i)
      (hmax (p+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    exact (Nat.lt_irrefl _) (Nat.lt_of_lt_of_le hlt (Nat.le_trans hc hle))

end SpernerRank

namespace PartitionAssembly

/-- Advance the bottom level by one. The only comparisons needed to preserve
cardinality are those between vertices in strictly different levels. -/
theorem pushLowest {α : Type*} [DecidableEq α]
    (rank : α → ℕ) (R : α → α → Prop)
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {l top : ℕ} (hlt : l < top)
    (step : {x // rank x = l} ↪ {x // rank x = l + 1})
    (hstep : ∀ x, R (step x).val x.val)
    (A : Finset α)
    (hbound : ∀ x ∈ A, l ≤ rank x ∧ rank x ≤ top)
    (hanti : ∀ x ∈ A, ∀ y ∈ A, rank y < rank x → ¬ R x y) :
    ∃ B : Finset α, B.card = A.card ∧
      (∀ x ∈ B, l + 1 ≤ rank x ∧ rank x ≤ top) ∧
      (∀ x ∈ B, ∀ y ∈ B, rank y < rank x → ¬ R x y) := by
  let f (x : α) : α :=
    if hx : rank x = l then (step ⟨x, hx⟩).val else x
  have hinj : Set.InjOn f ↑A := by
    intro x hx y hy hxy
    change x ∈ A at hx
    change y ∈ A at hy
    by_cases hxl : rank x = l <;> by_cases hyl : rank y = l
    · have hs : step ⟨x, hxl⟩ = step ⟨y, hyl⟩ :=
        Subtype.ext (by simpa [f, hxl, hyl] using hxy)
      exact congrArg Subtype.val (step.injective hs)
    · have hs : (step ⟨x, hxl⟩).val = y := by simpa [f, hxl, hyl] using hxy
      have hr : rank y = l + 1 := hs ▸ (step ⟨x, hxl⟩).property
      have hrel : R y x := hs ▸ hstep ⟨x, hxl⟩
      exact (hanti y hy x hx (by omega) hrel).elim
    · have hs : (step ⟨y, hyl⟩).val = x := by simpa [f, hxl, hyl] using hxy.symm
      have hr : rank x = l + 1 := hs ▸ (step ⟨y, hyl⟩).property
      have hrel : R x y := hs ▸ hstep ⟨y, hyl⟩
      exact (hanti x hx y hy (by omega) hrel).elim
    · simpa [f, hxl, hyl] using hxy
  refine ⟨A.image f, Finset.card_image_of_injOn hinj, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    by_cases hul : rank u = l
    · simpa [f, hul, (step ⟨u, hul⟩).property] using
        (show l + 1 ≤ l + 1 ∧ l + 1 ≤ top from ⟨le_rfl, by omega⟩)
    · have h := hbound u hu
      simpa [f, hul] using
        (show l + 1 ≤ rank u ∧ rank u ≤ top from ⟨by omega, h.2⟩)
  · intro x hx y hy hlt hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    by_cases hul : rank u = l
    · have hrank : rank (f u) = l + 1 := by
        simpa [f, hul] using (step ⟨u, hul⟩).property
      have hother : l + 1 ≤ rank (f v) := by
        by_cases hvl : rank v = l
        · simp [f, hvl, (step ⟨v, hvl⟩).property]
        · have hvbound := (hbound v hv).1
          simpa [f, hvl] using (show l + 1 ≤ rank v by omega)
      omega
    · have hfu : f u = u := by simp [f, hul]
      rw [hfu] at hlt hxy
      by_cases hvl : rank v = l
      · have hfv : f v = (step ⟨v, hvl⟩).val := by simp [f, hvl]
        have hrv : rank (f v) = l + 1 := hfv.symm ▸ (step ⟨v, hvl⟩).property
        have hrel : R (f v) v := hfv.symm ▸ hstep ⟨v, hvl⟩
        exact hanti u hu v hv (by omega) (htrans hxy hrel)
      · have hfv : f v = v := by simp [f, hvl]
        rw [hfv] at hlt hxy
        exact hanti u hu v hv hlt hxy

theorem pushBelow {α : Type*} [DecidableEq α]
    (rank : α → ℕ) (R : α → α → Prop)
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {r top : ℕ} (hrt : r ≤ top)
    (step : ∀ l < r, {x // rank x = l} ↪ {x // rank x = l + 1})
    (hstep : ∀ l hl x, R (step l hl x).val x.val)
    (A : Finset α)
    (hbound : ∀ x ∈ A, rank x ≤ top)
    (hanti : ∀ x ∈ A, ∀ y ∈ A, rank y < rank x → ¬ R x y) :
    ∃ B : Finset α, B.card = A.card ∧
      (∀ x ∈ B, r ≤ rank x ∧ rank x ≤ top) ∧
      (∀ x ∈ B, ∀ y ∈ B, rank y < rank x → ¬ R x y) := by
  suffices h : ∀ k ≤ r, ∃ B : Finset α, B.card = A.card ∧
      (∀ x ∈ B, k ≤ rank x ∧ rank x ≤ top) ∧
      (∀ x ∈ B, ∀ y ∈ B, rank y < rank x → ¬ R x y) from h r le_rfl
  intro k
  induction k with
  | zero =>
      exact fun _ => ⟨A, rfl, fun x hx => ⟨Nat.zero_le _, hbound x hx⟩, hanti⟩
  | succ k ih =>
      intro hk
      obtain ⟨B, hcard, hbnd, hbanti⟩ := ih (Nat.le_trans (Nat.le_succ k) hk)
      have hkr : k < r := by omega
      obtain ⟨C, hccard, hcbnd, hcanti⟩ :=
        pushLowest rank R (fun h₁ h₂ => htrans h₁ h₂)
          (show k < top by omega) (step k hkr) (hstep k hkr) B hbnd hbanti
      exact ⟨C, hccard.trans hcard, hcbnd, hcanti⟩

/-- Push the lower ranks upwards and measure the upper ranks in reverse to
apply the same argument again. -/
theorem assembleAtRank {α : Type*} [DecidableEq α]
    (rank : α → ℕ) (R : α → α → Prop)
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {r top : ℕ} (hrt : r ≤ top) (htop : ∀ x, rank x ≤ top)
    (up : ∀ l < r, {x // rank x = l} ↪ {x // rank x = l + 1})
    (hup : ∀ l hl x, R (up l hl x).val x.val)
    (down : ∀ l, r ≤ l → l < top → {x // rank x = l + 1} ↪ {x // rank x = l})
    (hdown : ∀ l hrl hlt x, R x.val (down l hrl hlt x).val)
    (A : Finset α)
    (hanti : ∀ x ∈ A, ∀ y ∈ A, rank y < rank x → ¬ R x y) :
    ∃ B : Finset α, B.card = A.card ∧ ∀ x ∈ B, rank x = r := by
  obtain ⟨B, hcard, hlevels, hBanti⟩ :=
    pushBelow rank R (fun h₁ h₂ => htrans h₁ h₂) hrt up hup A (fun x _ => htop x) hanti
  let revRank (x : α) := top - rank x
  let revR (x y : α) := R y x
  have hrevR : ∀ {x y z}, revR x y → revR y z → revR x z := by
    intro x y z hxy hyz
    exact htrans hyz hxy
  have hrevbound (x : α) (hx : x ∈ B) : revRank x ≤ top - r := by
    dsimp [revRank]
    have hx' := (hlevels x hx).1
    omega
  have hrevAnti : ∀ x ∈ B, ∀ y ∈ B, revRank y < revRank x → ¬ revR x y := by
    intro x hx y hy hxy
    change top - rank y < top - rank x at hxy
    exact hBanti y hy x hx (by omega)
  let revUp (l : ℕ) (hl : l < top - r) :
      {x // revRank x = l} ↪ {x // revRank x = l + 1} := by
    have hl' : r ≤ top - (l + 1) := by omega
    have ht' : top - (l + 1) < top := by omega
    let fromRev (x : {x // revRank x = l}) :
        {x // rank x = top - (l + 1) + 1} := ⟨x.val, by
          have hx := x.property
          change top - rank x.val = l at hx
          have hb := htop x.val
          omega⟩
    let toRev (x : {x // rank x = top - (l + 1)}) :
        {x // revRank x = l + 1} := ⟨x.val, by
          have hx := x.property
          change top - rank x.val = l + 1
          omega⟩
    refine ⟨fun x => toRev (down _ hl' ht' (fromRev x)), ?_⟩
    intro x y hxy
    have hval := congrArg Subtype.val hxy
    have hys : down _ hl' ht' (fromRev x) = down _ hl' ht' (fromRev y) := Subtype.ext hval
    have hfrom : fromRev x = fromRev y := (down _ hl' ht').injective hys
    exact Subtype.ext (congrArg (fun z => z.val) hfrom)
  have hrevUp : ∀ l hl x, revR (revUp l hl x).val x.val := by
    intro l hl x
    have hx : top - rank x.val = l := x.property
    have hb := htop x.val
    exact hdown (top - (l + 1)) (by omega) (by omega) ⟨x.val, by omega⟩
  obtain ⟨C, hCcard, hClevels, _⟩ :=
    pushBelow revRank revR (fun h₁ h₂ => hrevR h₁ h₂) (r := top - r)
      (top := top - r) le_rfl revUp hrevUp B hrevbound hrevAnti
  refine ⟨C, hCcard.trans hcard, ?_⟩
  intro x hx
  obtain ⟨hle, hge⟩ := hClevels x hx
  dsimp [revRank] at hle hge
  have hb := htop x
  omega

end PartitionAssembly

/-! ### Finite words and flags are equivalent -/
open scoped Classical

abbrev Word (n k : ℕ) := {f : Fin n → Fin k // Function.Surjective f}

def initial {n k : ℕ} (f : Fin n → Fin k) (a : ℕ) : Block n :=
  univ.filter (fun x => (f x).val < a)

def flagsOf {n k : ℕ} (f : Fin n → Fin k) :=
  (range (k+1)).image (initial f)

def indexAt {n : ℕ} (A : Flag n) (x : Fin n) : ℕ :=
  (A.val.filter fun D => x ∉ D).card - 1

section Labels
variable {n k l : ℕ} {f : Fin n → Fin k} {A : Flag n}

lemma mem_initial {x : Fin n} {a : ℕ} :
    x ∈ initial f a ↔ (f x).val < a := by simp [initial]

lemma flags_nested (f : Fin n → Fin k) : Nested (flagsOf f) := by
  refine ⟨mem_image.mpr ⟨0,mem_range.mpr (by omega),?_⟩,
    mem_image.mpr ⟨k,mem_range.mpr (by omega),?_⟩,?_⟩
  · ext i; simp [initial]
  · ext i; simp [initial]
  · intro D hd E he
    obtain ⟨a,_,rfl⟩ := mem_image.mp hd
    obtain ⟨b,_,rfl⟩ := mem_image.mp he
    rcases le_total a b with hab|hba
    · exact Or.inl fun i hi => mem_initial.mpr ((mem_initial.mp hi).trans_le hab)
    · exact Or.inr fun i hi => mem_initial.mpr ((mem_initial.mp hi).trans_le hba)

lemma initial_inj (hf : Function.Surjective f) : Set.InjOn (initial f) ↑(range (k+1)) := by
  have lt (a b : ℕ) (hb : b < k+1) (hab : a < b) :
      initial f a ≠ initial f b := by
    obtain ⟨i,hi⟩ := hf ⟨a,by omega⟩
    intro he
    have ho : i ∈ initial f b := mem_initial.mpr (by rw [hi]; exact hab)
    rw [← he] at ho
    exact (lt_irrefl a) (by simpa [hi] using mem_initial.mp ho)
  intro a ha b hb he
  exact le_antisymm (le_of_not_gt fun h => lt b a (mem_range.mp ha) h he.symm)
    (le_of_not_gt fun h => lt a b (mem_range.mp hb) h he)

lemma surj_of_initial_inj (h : Set.InjOn (initial f) ↑(range (k+1))) :
    Function.Surjective f := by
  intro a
  by_contra! hn
  have he : initial f a.val = initial f (a.val+1) := by
    ext i
    rw [mem_initial,mem_initial]
    have hne : (f i).val ≠ a.val := fun e => hn i (Fin.ext e)
    omega
  have hh := h (mem_range.mpr (show a.val < k+1 by omega))
    (mem_range.mpr (show a.val+1 < k+1 by omega)) he
  omega

def vertexOf (u : Word n k) : Vertex n k :=
  ⟨⟨_,flags_nested u.val⟩,by
    change (flagsOf u.val).card - 1 = k
    rw [flagsOf,card_image_of_injOn (initial_inj u.property),card_range]
    omega⟩

lemma index_word (u : Word n k) (x : Fin n) :
    indexAt (vertexOf u).val x = (u.val x).val := by
  change ((flagsOf u.val).filter fun D => x ∉ D).card - 1 = (u.val x).val
  rw [flagsOf,filter_image,card_image_of_injOn
    ((initial_inj u.property).mono (show ↑((range (k+1)).filter
      fun t => x ∉ initial u.val t) ⊆ (↑(range (k+1)) : Set ℕ) from
          fun _ hx => (mem_filter.mp hx).1))]
  have hh : ((range (k+1)).filter fun t => x ∉ initial u.val t) =
      range ((u.val x).val+1) := by
    ext t
    simp only [mem_filter,mem_range,mem_initial]
    omega
  rw [hh,card_range]
  omega

lemma vertex_injective : Function.Injective (vertexOf (n := n) (k := k)) := by
  intro u v h
  apply Subtype.ext
  funext x
  exact Fin.ext (by rw [← index_word u,← index_word v,h])

lemma index_range (A : Flag n) (x : Fin n) :
    0 < (A.val.filter fun D => x ∉ D).card ∧
    (A.val.filter fun D => x ∉ D).card < A.val.card := by
  refine ⟨card_pos.mpr ⟨∅,mem_filter.mpr ⟨A.property.1,notMem_empty _⟩⟩,?_⟩
  exact card_lt_card (filter_ssubset.mpr ⟨univ,A.property.2.1,by simp⟩)

def wordAt (A : Vertex n k) (x : Fin n) : Fin k :=
  ⟨indexAt A.val x,by
    have h := index_range A.val x
    have hh := flag_count A.val
    rw [A.property] at hh
    unfold indexAt
    omega⟩

lemma vertex_surjective : Function.Surjective (vertexOf (n := n) (k := k)) := by
  intro A
  have hc := flag_count A.val
  rw [A.property] at hc
  have sub : A.val.val ⊆ flagsOf (wordAt A) := by
    intro D hd
    let B := A.val.val.filter fun E => E.card < D.card
    have hD : D ∉ B := by simp [B]
    have hlt := card_lt_card (filter_ssubset.mpr
      (show ∃ E ∈ A.val.val, ¬ E.card < D.card from ⟨D,hd,lt_irrefl _⟩))
    refine mem_image.mpr ⟨B.card,mem_range.mpr (by rw [← hc]; exact hlt),?_⟩
    ext x
    rw [mem_initial]
    change indexAt A.val x < B.card ↔ x ∈ D
    have his := index_range A.val x
    unfold indexAt
    constructor
    · intro hx
      by_contra hno
      have hs : insert D B ⊆ A.val.val.filter (fun E => x ∉ E) := by
        apply insert_subset (mem_filter.mpr ⟨hd,hno⟩)
        intro E he
        obtain ⟨hE,heD⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨hE,fun hv => hno (flag_order hE hd heD.le hv)⟩
      have hh := card_le_card hs
      rw [card_insert_of_notMem hD] at hh
      omega
    · intro hx
      have hs : A.val.val.filter (fun E => x ∉ E) ⊆ B := by
        intro E he
        obtain ⟨hE,hno⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨hE,lt_of_not_ge fun h => hno (flag_order hd hE h hx)⟩
      have hh := card_le_card hs
      omega
  have eq : A.val.val = flagsOf (wordAt A) :=
    eq_of_subset_of_card_le sub (card_image_le.trans (by rw [card_range,hc]))
  have inj : Set.InjOn (initial (wordAt A)) ↑(range (k+1)) :=
    card_image_iff.mp (by rw [card_range]; exact (congrArg Finset.card eq.symm).trans hc)
  exact ⟨⟨wordAt A,surj_of_initial_inj inj⟩,Subtype.ext (Subtype.ext eq.symm)⟩

end Labels

open scoped Classical

lemma vertex_card (n k : ℕ) :
    Fintype.card (Vertex n k) = k.factorial * Nat.stirlingSecond n k := by
  let e : Word n k ≃ Vertex n k :=
    Equiv.ofBijective vertexOf ⟨vertex_injective,vertex_surjective⟩
  exact (Fintype.card_congr e).symm.trans (PartitionRank.cardinal_surjections n k)

/-- Use the matching in the cardinality direction; in case of a tie
an injection in the opposite direction can be inverted. -/
theorem flag_sperner {n : ℕ} (hn : 1 ≤ n) (F : Finset (Flag n))
    (ha : ∀ A ∈ F, ∀ B ∈ F, height B < height A → ¬ B.val ⊆ A.val) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ F.card ≤ k.factorial * Nat.stirlingSecond n k := by
  obtain ⟨r,hr,hinc,hdec⟩ := SpernerRank.exists_ordered_stirling_mode n hn
  obtain ⟨hrp,hrn⟩ := mem_Icc.mp hr
  have up (k : ℕ) (hk : k < r) :
      ∃ e : Vertex n k ↪ Vertex n (k+1), ∀ A, A.val.val ⊆ (e A).val.val := by
    rcases adjacent hn (hk.trans_le hrn) with h|⟨e,he⟩
    · exact h
    refine reverse_tie (fun (A : Vertex n k) (B : Vertex n (k+1)) => A.val.val ⊆ B.val.val) ?_ e he
    rw [vertex_card,vertex_card]
    by_cases hk0 : k = 0
    · subst k
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      simp [Nat.stirlingSecond_succ_zero]
    exact hinc k (by omega) hk
  have down (k : ℕ) (hkr : r ≤ k) (hk : k < n) :
      ∃ e : Vertex n (k+1) ↪ Vertex n k, ∀ B, (e B).val.val ⊆ B.val.val := by
    rcases adjacent hn hk with ⟨e,he⟩|h
    · refine reverse_tie (fun (B : Vertex n (k+1)) (A : Vertex n k) => A.val.val ⊆ B.val.val) ?_ e he
      rw [vertex_card,vertex_card]
      exact hdec k hkr hk
    exact h
  obtain ⟨G,he,hg⟩ := PartitionAssembly.assembleAtRank height
    (fun A B : Flag n => B.val ⊆ A.val) (fun hxy hyz => hyz.trans hxy) hrn height_le
    (fun k hk => (up k hk).choose) (fun k hk => (up k hk).choose_spec)
    (fun k hkr hk => (down k hkr hk).choose) (fun k hkr hk => (down k hkr hk).choose_spec) F ha
  have hc : (univ.filter fun A : Flag n => height A = r).card =
      r.factorial * Nat.stirlingSecond n r := by
    rw [← Fintype.card_subtype]; exact vertex_card n r
  refine ⟨r,hrp,hrn,?_⟩
  rw [← he,← hc]
  exact card_le_card fun A hA => mem_filter.mpr ⟨mem_univ _,hg A hA⟩

open OMA.S_mo_515645

def asFlag {n : ℕ} (u : OrderedPartition n) : Flag n :=
  (vertexOf u.2).val

lemma flag_injective {n : ℕ} : Function.Injective (asFlag (n := n)) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ h
  have ha := (vertexOf u).property
  have hb := (vertexOf v).property
  change (vertexOf u).val = (vertexOf v).val at h
  have e : a = b := Fin.ext (ha.symm.trans ((congrArg height h).trans hb))
  subst b
  have he : u = v := vertex_injective (Subtype.ext h)
  rw [he]

lemma inclusion_refines {n : ℕ} (u v : OrderedPartition n)
    (h : (asFlag v).val ⊆ (asFlag u).val) : Refines u v := by
  have hs : flagsOf v.2.val ⊆ flagsOf u.2.val := h
  have hmono (x y : Fin n) (hxy : u.2.val x ≤ u.2.val y) :
      v.2.val x ≤ v.2.val y := by
    let a := (v.2.val y).val + 1
    have he : initial v.2.val a ∈ flagsOf v.2.val :=
      mem_image.mpr ⟨a,mem_range.mpr (by dsimp [a]; omega),rfl⟩
    obtain ⟨b,_,heq⟩ := mem_image.mp (hs he)
    have hy : y ∈ initial u.2.val b := by
      rw [heq]; exact mem_initial.mpr (Nat.lt_succ_self _)
    have hx : x ∈ initial u.2.val b :=
      mem_initial.mpr (lt_of_le_of_lt hxy (mem_initial.mp hy))
    rw [heq,mem_initial] at hx
    exact Nat.le_of_lt_succ hx
  choose g hg using u.2.property
  let e (i : Fin u.1.val) := v.2.val (g i)
  have hm : Monotone e := by
    intro i j hij
    apply hmono
    rw [hg,hg]
    exact hij
  have hfac (x : Fin n) : e (u.2.val x) = v.2.val x :=
    le_antisymm (hmono _ _ (hg _).le) (hmono _ _ (hg _).ge)
  refine ⟨e,hm,?_,hfac⟩
  intro j
  obtain ⟨x,hx⟩ := v.2.property j
  exact ⟨u.2.val x,(hfac x).trans hx⟩

end OMA.Sperner
end

open OMA.S_mo_515645 OMA.Sperner

theorem OMA.solution : type_of% @OMA.S_mo_515645.main := by
  classical
  intro n hn A ha
  have hx (X : OMA.Sperner.Flag n) (hX : X ∈ A.image asFlag) (Y : OMA.Sperner.Flag n)
      (hY : Y ∈ A.image asFlag) (hlt : height Y < height X) : ¬ Y.val ⊆ X.val := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hY
    intro hc
    exact ha u hu v hv (fun h => by subst v; exact lt_irrefl _ hlt) (inclusion_refines u v hc)
  obtain ⟨k,hk,hkn,hc⟩ := flag_sperner hn (A.image asFlag) hx
  rw [Finset.card_image_of_injective _ flag_injective] at hc
  exact ⟨k,hk,hkn,hc⟩
