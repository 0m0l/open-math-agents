import OMAStatements.S_mo_511161
import Mathlib

-- Credit: @damred

/-!
# Failure of density on a Banach manifold

This disproves the conjunction in the formalization of
https://mathoverflow.net/questions/511161 by refuting its second clause.
It does not address the atlas upgrade question.

Let E = ℓᵖ(ℝ) over the uncountable index set ℝ, p = 3/2, and A(x) = ‖x‖ᵖ.
The map x ↦ x/(1+A(x)) into the open unit ball of E is C¹ with derivative
the identity at zero. We show that no C³ map g into this ball approximates
even this single derivative to within 1/4 in operator norm.

Let L take the ultralimit of the diagonal entries along an ultrafilter
extending the cocountable filter. Consider

    F(x) = 64 (A(g x) − 16 (L(Dg x) − 1)²) − A(x).

Starting from zero and keeping all previously nonzero coordinates fixed,
one can reach x with F(x) ≥ F(0) at which no further such extension can
increase both F and A. Indeed, take steps gaining at least half the available
increase of A subject to nondecreasing F. Since F + A ≤ 64 and the increase
of A is the p-th power of the distance, these steps converge.

The jet condition forces L(Dg x) > 1/2. Pick a fresh index i with both
xᵢ = (g x)ᵢ = 0 and (Dg x eᵢ)ᵢ > 1/2. Along x + t eᵢ, lower-bound A(g ·)
by its supporting affine functional at g x PLUS the p-th power of the
absolute value of the new i-th component. The latter gains at least
|t|ᵖ/16. The smooth part inside the parentheses costs at most |t|ᵖ/32,
by a second-order estimate and choosing the sign of t. The resulting
gain beats the |t|ᵖ increase of A, giving the contradiction.
-/

open scoped ContDiff Manifold
open Filter Topology
noncomputable section
namespace DiagonalJet

/-! ### A C¹ energy on an uncountable sequence space -/

open scoped ENNReal

abbrev p : ℝ := 3/2
def q : ℝ≥0∞ := ENNReal.ofReal p
lemma hp : 1 < p := by norm_num [p]
lemma hp0 : 0 < p := by linarith [hp]
lemma hq : q.toReal = p := ENNReal.toReal_ofReal hp0.le
lemma hq0 : 0<q := ENNReal.ofReal_pos.mpr hp0
lemma hq' : 0<q.toReal := hq.symm ▸ hp0
local instance qFact : Fact (1≤q) := ⟨by rw [q,ENNReal.one_le_ofReal]; exact hp.le⟩

abbrev E := lp (fun _ : ℝ => ℝ) q
def energy (x : E) : ℝ := ‖x‖ ^ p
def basis (i : ℝ) : E := lp.single q i 1
def atI (i : ℝ) : E →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℝ => ℝ) q i

lemma posE (x : E) : 0 ≤ energy x := by unfold energy; positivity
lemma E0 : energy 0 = 0 := by simp [energy,Real.zero_rpow hp0.ne']
lemma bnorm (i : ℝ) : ‖basis i‖ = 1 := by
  unfold basis; rw [lp.norm_single hq0,norm_one]
lemma bi (i : ℝ) : basis i i = 1 := lp.single_apply_self q i 1
lemma restB {i j : ℝ} (h : j ≠ i) : basis i j = 0 := lp.single_apply_ne q i 1 h
lemma evalE (x : E) (i : ℝ) : ‖x i‖ ≤ ‖x‖ := lp.norm_apply_le_norm hq0.ne' x i
lemma terms (x : E) : Summable (fun i => ‖x i‖ ^ p) := by
  simpa only [hq] using (lp.memℓp x).summable hq'
lemma en (x : E) : energy x = ∑' i, ‖x i‖ ^ p := by
  simpa only [hq,energy] using lp.norm_rpow_eq_tsum hq' x

lemma adjoin (x y : E) (h : ∀ i, x i = 0 ∨ y i = 0) :
    energy (x+y) = energy x + energy y := by
  rw [en,en,en,← (terms x).tsum_add (terms y)]
  apply tsum_congr
  intro i
  rcases h i with a|a <;> simp [a,Real.zero_rpow hp0.ne']

lemma splitE (x : E) (i : ℝ) :
    energy x = energy (x-x i • basis i) + ‖x i‖^p := by
  have a : energy (x i • basis i) = ‖x i‖^p := by
    rw [energy,norm_smul,bnorm,mul_one]
  rw [← a,← adjoin, sub_add_cancel]
  intro j
  by_cases h : j=i
  · subst j; left; change x i - x i * basis i i = 0; rw [bi,mul_one,sub_self]
  · right; simp [lp.coeFn_smul,restB h]

lemma scalarCl (a b : ℝ) :
    ‖a+b‖^p + ‖a-b‖^p ≤ 2 * (‖a‖^p + ‖b‖^p) := by
  have f (x : ℝ) : (x^2) ^ (3/4:ℝ) = ‖x‖^p := by
    rw [Real.norm_eq_abs,show p = ((2:ℕ):ℝ)*(3/4:ℝ) by norm_num [p],
      Real.rpow_natCast_mul (abs_nonneg _),sq_abs]
  have c := (Real.concaveOn_rpow (p:=3/4) (by norm_num) (by norm_num)).2
    (show (a+b)^2 ∈ Set.Ici (0:ℝ) by exact Set.mem_Ici.mpr (sq_nonneg _))
    (show (a-b)^2 ∈ Set.Ici (0:ℝ) by exact Set.mem_Ici.mpr (sq_nonneg _))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, f,show (1/2:ℝ)*(a+b)^2+1/2*(a-b)^2=a^2+b^2 by ring] at c
  have d := Real.rpow_add_le_add_rpow (sq_nonneg a) (sq_nonneg b)
    (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num)
  rw [f,f] at d
  linarith

lemma clarkson (x y : E) :
    energy (x+y)+energy (x-y) ≤ 2 * (energy x + energy y) := by
  rw [en,en,en,en,← (terms (x+y)).tsum_add (terms (x-y)),
    ← (terms x).tsum_add (terms y),← tsum_mul_left]
  exact ((terms (x+y)).add (terms (x-y))).tsum_le_tsum
    (fun i => scalarCl (x i) (y i)) (((terms x).add (terms y)).mul_left 2)

lemma rootP (a : ℝ) (ha : 0 ≤ a) : a^p = a*Real.sqrt a := by
  rw [show p = (1:ℝ)+1/2 by norm_num [p],
    Real.rpow_add_of_nonneg ha (by norm_num) (by norm_num),
    Real.rpow_one,Real.sqrt_eq_rpow]

lemma tangent {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    a^p + p*Real.sqrt a * (b-a) ≤ b^p := by
  rw [rootP a ha,rootP b hb]
  apply sub_nonneg.mp
  have e : b*Real.sqrt b - (a*Real.sqrt a + p*Real.sqrt a * (b-a)) =
      (Real.sqrt b - Real.sqrt a)^2 * (Real.sqrt b + Real.sqrt a/2) := by
    unfold p
    linear_combination (-Real.sqrt b+3/2*Real.sqrt a) * Real.sq_sqrt hb -
      (Real.sqrt a/2)*Real.sq_sqrt ha
  rw [e]
  positivity

def Supporting (x : E) (g : E →L[ℝ] ℝ) : Prop :=
  ∀ y : E, energy x + g (y-x) ≤ energy y

lemma supports (x : E) : ∃ g, Supporting x g := by
  obtain ⟨u,hu,e⟩ := exists_dual_vector'' ℝ x
  change u x = ‖x‖ at e
  refine ⟨(p*Real.sqrt ‖x‖) • u,?_⟩
  intro y
  change energy x + p*Real.sqrt ‖x‖ * u (y-x) ≤ energy y
  rw [map_sub,e]
  have h : u y ≤ ‖y‖ := (le_abs_self _).trans <|
    (u.le_opNorm y).trans <| by simpa using mul_le_mul_of_nonneg_right hu (norm_nonneg y)
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl)
    (mul_nonneg hp0.le (Real.sqrt_nonneg _)))) (tangent (norm_nonneg x) (norm_nonneg y))

lemma upper {x : E} {g : E →L[ℝ] ℝ} (h : Supporting x g) (z : E) :
    energy (x+z) ≤ energy x + g z + 2*energy z := by
  have lo := h (x-z)
  rw [show x-z-x = -z by abel,map_neg] at lo
  linarith only [lo,clarkson x z]

lemma supportD {x : E} {g : E →L[ℝ] ℝ} (h : Supporting x g) :
    HasFDerivAt energy g x := by
  apply hasFDerivAt_iff_tendsto.mpr
  have ht : Tendsto (fun y => 2 * Real.sqrt ‖y-x‖) (𝓝 x) (𝓝 0) := by
    simpa using (show Continuous (fun y : E => 2 * Real.sqrt ‖y-x‖) by fun_prop).tendsto x
  refine squeeze_zero (fun y => by positivity) (fun y => ?_) ht
  have up := upper h (y-x)
  rw [add_sub_cancel] at up
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith only [h y] :
    0 ≤ energy y - energy x - g (y-x))]
  apply le_trans (b := ‖y-x‖⁻¹*(2*energy (y-x)))
  · exact mul_le_mul_of_nonneg_left (by linarith only [up]) (by positivity)
  · rw [energy,rootP _ (norm_nonneg _)]
    by_cases a : ‖y-x‖=0
    · simp [a]
    · field_simp
      exact le_rfl

lemma normD {x y : E} {f g : E →L[ℝ] ℝ} (h : Supporting x f) (k : Supporting y g)
    (z : E) : (f-g) z ≤ 2 * energy (x-y+z) := by
  have a := upper k (x-y+z)
  rw [show y+(x-y+z) = x+z by abel,map_add] at a
  have b := h (x+z)
  rw [add_sub_cancel_left] at b
  change f z - g z ≤ _
  linarith only [b,a,k x]

lemma supD (x : E) : Supporting x (fderiv ℝ energy x) := by
  obtain ⟨g,h⟩ := supports x
  rw [(supportD h).fderiv]; exact h

lemma Dbound {x y : E} (f g : E →L[ℝ] ℝ) (h : Supporting x f) (k : Supporting y g)
    (d : ‖x-y‖ ≠ 0) (u : E) (hu : ‖u‖ = 1) :
    (f-g) u ≤ 2*2^p * Real.sqrt ‖x-y‖ := by
  have e := normD h k (‖x-y‖ • u)
  have r : ‖x-y+‖x-y‖ • u‖ ≤ 2 * ‖x-y‖ := by
    apply le_trans (norm_add_le _ _)
    rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),hu,mul_one,two_mul]
  rw [map_smul,smul_eq_mul,energy] at e
  have t := e.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) r hp0.le) (by norm_num))
  rw [Real.mul_rpow (by norm_num) (norm_nonneg _),rootP _ (norm_nonneg _)] at t
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm d))
  exact t.trans (by apply le_of_eq; ring)

lemma energyC : ContDiff ℝ 1 energy := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (supportD (supD x)).differentiableAt,continuous_iff_continuousAt.mpr ?_⟩
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun y => 2*2^p * Real.sqrt ‖y-x‖) (𝓝 x) (𝓝 0) := by
    simpa using (show Continuous (fun y : E => 2*2^p * Real.sqrt ‖y-x‖) by fun_prop).tendsto x
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) ht
  by_cases h : y=x
  · simp [h]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro u hu
  rw [Real.norm_eq_abs]
  have d : ‖y-x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  apply abs_le.mpr
  exact ⟨neg_le.mp (by simpa [add_comm] using Dbound _ _ (supD y) (supD x) d (-u) (by simp [hu])),
    Dbound _ _ (supD y) (supD x) d u hu⟩

/-! ### A norm-one diagonal functional ignoring any countable set -/

abbrev Op := E →L[ℝ] E

lemma freeFilter : ∃ u : Ultrafilter ℝ, (u : Filter ℝ) ≤ cocountable := by
  apply exists_ultrafilter_iff.mpr
  constructor
  intro h
  have a : (∅ : Set ℝ) ∈ cocountable := by rw [h]; simp
  rw [mem_cocountable,Set.compl_empty] at a
  exact Set.not_countable_univ a

def U : Ultrafilter ℝ := freeFilter.choose
def diagonal (T : Op) (i : ℝ) := T (basis i) i
def tail (T : Op) : ℝ := limUnder (U : Filter ℝ) (diagonal T)
lemma diagBound (T : Op) (i : ℝ) : ‖diagonal T i‖ ≤ ‖T‖ :=
  (evalE _ i).trans ((T.le_opNorm _).trans (by rw [bnorm,mul_one]))

lemma tends (T : Op) : Tendsto (diagonal T) (U : Filter ℝ) (𝓝 (tail T)) := by
  have b : (↑(U.map (diagonal T)) : Filter ℝ) ≤ 𝓟 (Set.Icc (-‖T‖) ‖T‖) := by
    apply le_principal_iff.mpr
    change ∀ᶠ i in (U : Filter ℝ), diagonal T i ∈ Set.Icc (-‖T‖) ‖T‖
    exact Eventually.of_forall (fun i => abs_le.mp (diagBound T i))
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds _ b
  have h : Tendsto (diagonal T) (U : Filter ℝ) (𝓝 x) := hx
  rwa [tail,h.limUnder_eq]

def trLin : Op →ₗ[ℝ] ℝ where
  toFun := tail
  map_add' T S := tendsto_nhds_unique (tends (T+S)) ((tends T).add (tends S))
  map_smul' r T := tendsto_nhds_unique (tends (r • T)) ((tends T).const_mul r)

lemma trBound (T : Op) : ‖trLin T‖ ≤ 1*‖T‖ := by
  rw [one_mul]
  exact le_of_tendsto (tends T).norm (Eventually.of_forall (diagBound T))

def tr : Op →L[ℝ] ℝ := trLin.mkContinuous 1 trBound
lemma trId : tr (ContinuousLinearMap.id ℝ E) = 1 := by
  apply tendsto_nhds_unique (tends _)
  change Tendsto (fun i => basis i i) (U : Filter ℝ) (𝓝 (1:ℝ))
  simp only [bi]
  exact tendsto_const_nhds

lemma nearId (T : Op) (h : ‖T - ContinuousLinearMap.id ℝ E‖ < 1/4) :
    |tr T - 1| < 1/4 := by
  have r := trBound (T-ContinuousLinearMap.id ℝ E)
  change ‖tr _‖ ≤ _ at r
  rw [map_sub,trId,one_mul] at r
  exact r.trans_lt h

lemma supportNull (x : E) : ∀ᶠ i in (U : Filter ℝ), x i = 0 := by
  apply freeFilter.choose_spec
  apply mem_cocountable.mpr
  apply (terms x).countable_support.mono
  intro i hi
  change x i ≠ 0 at hi
  exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) p).ne'

lemma fresh (x z : E) (T : Op) (ht : 1/2 < tr T) :
    ∃ i : ℝ, x i = 0 ∧ z i = 0 ∧ 1/2 < T (basis i) i := by
  have h : ∀ᶠ i in (U : Filter ℝ), 1/2 < diagonal T i :=
    (tends T).eventually (lt_mem_nhds ht)
  exact ((supportNull x).and ((supportNull z).and h)).exists

/-! ### Maximizing by successive coordinate additions
The potential is continuous and is bounded above by a constant minus
the energy. On each step we keep every existing coordinate fixed. -/

def grows (F : E → ℝ) (x y : E) : Prop :=
  F x ≤ F y ∧ ∀ i : ℝ, x i ≠ 0 → y i = x i

lemma reflG (F : E → ℝ) (x : E) : grows F x x := ⟨le_rfl,fun _ _ => rfl⟩

lemma transG {F : E → ℝ} {x y z : E} (h : grows F x y) (k : grows F y z) :
    grows F x z := by
  refine ⟨h.1.trans k.1,?_⟩
  intro i a
  have b := h.2 i a
  exact (k.2 i (by rwa [b])).trans b

lemma diffG {F : E → ℝ} {x y : E} (h : grows F x y) :
    energy y = energy x + energy (y-x) := by
  have a : ∀ i, x i = 0 ∨ (y-x) i = 0 := by
    intro i
    by_cases e : x i = 0
    · exact Or.inl e
    · right
      change y i - x i = 0
      exact sub_eq_zero.mpr (h.2 i e)
  simpa using adjoin x (y-x) a

lemma pickG (F : E → ℝ) (C : ℝ) (hC : ∀ x, F x + energy x ≤ C) (x : E) :
    ∃ y, grows F x y ∧ ∀ z, grows F x z → energy z ≤ 2*energy y - energy x := by
  let S := energy '' {y | grows F x y}
  have h : BddAbove S := by
    refine ⟨C-F x,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    change grows F x y at hy
    linarith [hy.1,hC y]
  have e : energy x ∈ S := ⟨x,reflG _ _,rfl⟩
  by_cases t : energy x < sSup S
  · obtain ⟨_,⟨y,hy,rfl⟩,a⟩ :=
      exists_lt_of_lt_csSup (Set.nonempty_of_mem e)
        (show (sSup S+energy x)/2 < sSup S by linarith)
    refine ⟨y,hy,fun z hz => ?_⟩
    linarith [le_csSup h (show energy z ∈ S from ⟨z,hz,rfl⟩)]
  · refine ⟨x,reflG _ _,fun z hz => ?_⟩
    linarith [le_csSup h (show energy z ∈ S from ⟨z,hz,rfl⟩)]

lemma maximalG (F : E → ℝ) (hc : Continuous F) (C : ℝ)
    (hC : ∀ x, F x + energy x ≤ C) :
    ∃ x, F 0 ≤ F x ∧ ∀ y, grows F x y → energy y ≤ energy x := by
  choose f hf hpick using pickG F C hC
  let s : ℕ → E := Nat.rec 0 (fun _ x => f x)
  have hs : ∀ {n m : ℕ}, n ≤ m → grows F (s n) (s m) := by
    intro n m l
    induction l with
    | refl => exact reflG _ _
    | step _ ih => exact transG ih (hf _)
  have mono : Monotone (fun n => energy (s n)) := by
    intro n m h
    dsimp only
    rw [diffG (hs h)]
    exact le_add_of_nonneg_right (posE _)
  have bdd : BddAbove (Set.range fun n => energy (s n)) := by
    refine ⟨C-F 0,?_⟩
    rintro _ ⟨n,rfl⟩
    have l : F 0 ≤ F (s n) := (hs (Nat.zero_le n)).1
    linarith [hC (s n)]
  have ha := tendsto_atTop_ciSup mono bdd
  have ca : CauchySeq s := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp ha.cauchySeq
      (ε^p) (Real.rpow_pos_of_pos hε _)
    refine ⟨N,fun n l => ?_⟩
    have r := hN n l
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (mono l))] at r
    dsimp only at r
    rw [diffG (hs l),
      add_sub_cancel_left] at r
    rw [dist_eq_norm,← Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hp0]
    exact r
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete ca
  have ex : ∀ n, grows F (s n) x := by
    intro n
    refine ⟨ge_of_tendsto ((hc.tendsto x).comp hx)
      ((eventually_ge_atTop n).mono fun m hm => (hs hm).1),?_⟩
    intro i hi
    have l : Tendsto (fun m => s m i) atTop (𝓝 (x i)) :=
      ((atI i).continuous.tendsto x).comp hx
    exact tendsto_nhds_unique l (tendsto_const_nhds.congr'
      ((eventually_ge_atTop n).mono fun m hm => ((hs hm).2 i hi).symm))
  refine ⟨x,(ex 0).1,?_⟩
  intro y hy
  have l : Tendsto (fun n => energy (s n)) atTop (𝓝 (energy x)) :=
    (energyC.continuous.tendsto x).comp hx
  have t := (tendsto_const_nhds (x:= (2:ℝ)) |>.mul
    (l.comp (tendsto_add_atTop_nat 1))).sub l
  have hb : energy y ≤ 2 * energy x - energy x :=
    ge_of_tendsto t (Eventually.of_forall fun n => hpick (s n) y (transG (ex n) hy))
  linarith

/-! ### Two elementary one-dimensional estimates -/

lemma mvtBoth (H : ℝ → ℝ) (hd : Differentiable ℝ H) (t : ℝ) (ht : t ≠ 0) :
    ∃ c, |c| ≤ |t| ∧ H t - H 0 = deriv H c * t := by
  rcases lt_or_gt_of_ne ht with h|h
  · obtain ⟨c,hc,e⟩ := exists_deriv_eq_slope H h hd.continuous.continuousOn hd.differentiableOn
    rw [eq_div_iff (by linarith : (0:ℝ)-t≠0)] at e
    exact ⟨c,by rw [abs_of_neg hc.2,abs_of_neg h];exact neg_le_neg hc.1.le,
      by linarith⟩
  · obtain ⟨c,hc,e⟩ := exists_deriv_eq_slope H h hd.continuous.continuousOn hd.differentiableOn
    rw [sub_zero,eq_div_iff ht] at e
    exact ⟨c,by rw [abs_of_pos hc.1,abs_of_pos h];exact hc.2.le,e.symm⟩

lemma nextOrder (H : ℝ → ℝ) (hc : ContDiff ℝ 2 H) :
    ∀ᶠ t in 𝓝 (0:ℝ), H 0 + deriv H 0*t - |t|^p/32 ≤ H t := by
  have h : ContDiff ℝ 1 (deriv H) := ContDiff.deriv' (n:=1) hc
  obtain ⟨K,S,hS,hK⟩ := h.contDiffAt (x:=0) |>.exists_lipschitzOnWith
  obtain ⟨δ,d,bd⟩ := Metric.mem_nhds_iff.mp hS
  have a : ∀ᶠ t in 𝓝 (0:ℝ), (K:ℝ)*Real.sqrt |t| < 1/32 :=
    (show Continuous (fun t : ℝ => (K:ℝ)*Real.sqrt |t|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp))
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) d,a] with t ht ht'
  by_cases e : t = 0
  · simp [e,Real.zero_rpow hp0.ne']
  obtain ⟨c,hct,he⟩ := mvtBoth H (hc.differentiable (by norm_num)) t e
  have ci : c∈S := bd (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at *
    exact hct.trans_lt ht)
  have hh := hK.dist_le_mul c ci 0 (mem_of_mem_nhds hS)
  rw [Real.dist_eq,Real.dist_eq,sub_zero] at hh
  have u : |(deriv H 0-deriv H c)*t| ≤ |t|^p/32 := by
    rw [abs_mul,abs_sub_comm,rootP _ (abs_nonneg _)]
    have k := (hh.trans (mul_le_mul_of_nonneg_left hct K.coe_nonneg))
    apply le_trans (mul_le_mul_of_nonneg_right k (abs_nonneg t))
    calc
      (K:ℝ)*|t| * |t| = ((K:ℝ)*Real.sqrt |t|)*(|t| * Real.sqrt |t|) := by
        linear_combination -((K:ℝ)*|t|)*Real.sq_sqrt (abs_nonneg t)
      _ ≤ 1/32*(|t| * Real.sqrt |t|) := mul_le_mul_of_nonneg_right ht'.le (by positivity)
      _ = _ := by ring
  linarith only [he,(abs_le.mp u).2]

lemma component (J : ℝ → ℝ) {d : ℝ} (jd : HasDerivAt J d 0)
    (j0 : J 0 = 0) (h : 1/2<d) :
    ∀ᶠ t in 𝓝 (0:ℝ), |t|^p/16 ≤ ‖J t‖^p := by
  have ht := hasFDerivAt_iff_tendsto.mp jd.hasFDerivAt
  have l : Tendsto (fun t => |t|⁻¹ * |J t - t*d|) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa [j0,Real.norm_eq_abs] using ht
  filter_upwards [l.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num))] with t b
  have r : |t| * (1/4) ≤ ‖J t‖ := by
    by_cases ht0 : t = 0
    · simp [ht0]
    · have r := (inv_mul_lt_iff₀ (abs_pos.mpr ht0)).mp b
      have q := abs_sub (J t) (J t - t*d)
      rw [sub_sub_cancel,abs_mul,abs_of_pos (show 0 < d by linarith)] at q
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg t]
  have y := Real.rpow_le_rpow (by positivity) r hp0.le
  rw [Real.mul_rpow (abs_nonneg _) (by norm_num)] at y
  have k : (1:ℝ)/16 ≤ ((1:ℝ)/4)^p := by
    rw [rootP _ (by norm_num)]
    have l := Real.sq_sqrt (show (0:ℝ) ≤ 1/4 by norm_num)
    nlinarith [Real.sqrt_nonneg ((1:ℝ)/4)]
  exact le_trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left k (by positivity)) y

lemma freshEn {x : E} {i : ℝ} (hi : x i = 0) (t : ℝ) :
    energy (x+t • basis i) = energy x + |t|^p := by
  have a : ∀ j, x j = 0 ∨ (t • basis i) j = 0 := by
    intro j
    by_cases e : j=i
    · exact Or.inl (e.symm ▸ hi)
    · right
      change t * basis i j = 0
      rw [restB e,mul_zero]
  rw [adjoin _ _ a,energy,energy,norm_smul,bnorm,mul_one,Real.norm_eq_abs]

lemma noSlope {x : E} {u : E →L[ℝ] ℝ} (hu : Supporting x u)
    {i : ℝ} (hi : x i = 0) : u (basis i) = 0 := by
  have a (t : ℝ) : t*u (basis i) ≤ |t| * Real.sqrt |t| := by
    have b := hu (x+t • basis i)
    rw [add_sub_cancel_left,map_smul,smul_eq_mul,freshEn hi,rootP _ (abs_nonneg _)] at b
    exact le_of_add_le_add_left b
  have l : ∀ ε : ℝ, 0 < ε → |u (basis i)| ≤ ε := by
    intro ε e
    have r := a (ε^2)
    have s := a (-(ε^2))
    rw [abs_neg] at s
    rw [abs_of_nonneg (sq_nonneg ε), Real.sqrt_sq e.le] at r s
    apply abs_le.mpr
    constructor
    · apply le_of_mul_le_mul_left _ (sq_pos_of_pos e)
      nlinarith only [s]
    · exact le_of_mul_le_mul_left r (sq_pos_of_pos e)
  by_contra h
  have z := abs_pos.mpr h
  linarith [l (|u (basis i)|/2) (by positivity)]

lemma saveCoordinate {x : E} {u : E →L[ℝ] ℝ} (hu : Supporting x u)
    {i : ℝ} (hi : x i = 0) (w : E) :
    energy x + u (w-x) + ‖w i‖^p ≤ energy w := by
  have b := hu (w - w i • basis i)
  rw [show w-w i • basis i-x=w-x-w i • basis i by abel,
      map_sub _ (w-x),map_smul,noSlope hu hi,smul_zero,sub_zero] at b
  rw [splitE w i]
  exact add_le_add_left b _

/-! ### A bounded C³ self-map cannot have first jet near the identity -/

def penalty (g : E → E) (x : E) :=
  16 * (tr (fderiv ℝ g x) - 1)^2

def score (g : E → E) (x : E) :=
  64 * (energy (g x) - penalty g x) - energy x

lemma penC {g : E → E} (h : ContDiff ℝ 3 g) : ContDiff ℝ 2 (penalty g) := by
  have a : ContDiff ℝ 2 (fderiv ℝ g) := h.fderiv_right (by norm_num)
  exact contDiff_const.mul (((tr.contDiff.comp a).sub contDiff_const).pow 2)

lemma boundScore {g : E → E} (b : ∀ x, ‖g x‖ < 1) (x : E) :
    score g x + energy x ≤ 64 := by
  have e : energy (g x) ≤ 1 := by
    simpa [energy] using Real.rpow_le_rpow (norm_nonneg _) (b x).le hp0.le
  unfold score penalty
  linarith only [e,sq_nonneg (tr (fderiv ℝ g x)-1)]

lemma highScore {g : E → E} (b : ∀ x, ‖g x‖ < 1)
    (h : ‖fderiv ℝ g 0 - ContinuousLinearMap.id ℝ E‖ < 1/4)
    {x : E} (hx : score g 0 ≤ score g x) : 1/2 < tr (fderiv ℝ g x) := by
  have e : energy (g x) ≤ 1 := by
    simpa [energy] using Real.rpow_le_rpow (norm_nonneg _) (b x).le hp0.le
  have t := abs_lt.mp (nearId _ h)
  unfold score penalty at hx
  rw [E0] at hx
  by_contra! u
  have d : (tr (fderiv ℝ g 0) - 1)^2 ≤ 1/16 := by nlinarith [t.1,t.2]
  have v : 1/4 ≤ (tr (fderiv ℝ g x) - 1)^2 := by nlinarith
  linarith [posE x,posE (g 0)]

lemma orient (d : ℝ) (S : Set ℝ) (h : S ∈ 𝓝 0) :
    ∃ t ∈ S, t ≠ 0 ∧ 0 ≤ d*t := by
  obtain ⟨δ,a,b⟩ := Metric.mem_nhds_iff.mp h
  rcases le_total 0 d with e|e
  · refine ⟨δ/2,b ?_,by positivity,mul_nonneg e (by positivity)⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; linarith
  · refine ⟨-(δ/2),b ?_,by linarith,mul_nonneg_of_nonpos_of_nonpos e (by linarith)⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_neg,abs_of_pos (by positivity)]; linarith

lemma improve {g : E → E} (h : ContDiff ℝ 3 g) (x : E)
    (hl : 1/2 < tr (fderiv ℝ g x)) :
    ∃ y, grows (score g) x y ∧ energy x < energy y := by
  obtain ⟨i,xi,gi,d⟩ := fresh x (g x) _ hl
  obtain ⟨u,hu⟩ := supports (g x)
  let line : ℝ → E := fun t => x+t • basis i
  have l0 : line 0=x := by simp [line]
  have cl : ContDiff ℝ 2 line := contDiff_const.add (contDiff_id.smul contDiff_const)
  have dl : HasDerivAt line (basis i) 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const
      (basis i)).const_add x
  let J : ℝ → ℝ := fun t => atI i (g (line t))
  have dj : HasDerivAt J ((fderiv ℝ g x) (basis i) i) 0 := by
    have dg := (h.differentiable (by norm_num) (line 0)).hasFDerivAt.comp_hasDerivAt 0 dl
    rw [l0] at dg
    exact (atI i).hasFDerivAt.comp_hasDerivAt 0 dg
  have j0 : J 0=0 := by unfold J; rw [l0]; exact gi
  let H := fun t => energy (g x) + u (g (line t) - g x) - penalty g (line t)
  have ch : ContDiff ℝ 2 H := by
    exact (contDiff_const.add (u.contDiff.comp
      (((h.of_le (show (2:ℕ∞ω)≤3 by norm_num)).comp cl).sub contDiff_const))).sub
      ((penC h).comp cl)
  have h0 : H 0 = energy (g x) - penalty g x := by simp [H,l0]
  obtain ⟨t,⟨a,b⟩,ne,sgn⟩ := orient (deriv H 0) _ ((nextOrder H ch).and (component J dj j0 d))
  have e : energy (line t) = energy x + |t|^p := freshEn xi t
  have p0 := Real.rpow_pos_of_pos (abs_pos.mpr ne) p
  refine ⟨line t,⟨?_,?_⟩,by linarith⟩
  · have co : H t + ‖J t‖^p ≤ energy (g (line t)) - penalty g (line t) := by
      have k := saveCoordinate hu gi (g (line t))
      change energy (g x)+u (g (line t)-g x)-penalty g (line t) + ‖g (line t) i‖^p ≤ _
      linarith only [k]
    unfold score
    linarith only [e,co,h0,a,b,p0,sgn]
  · intro j hj
    have ji : j ≠ i := by rintro rfl; contradiction
    change x j + t * basis i j = x j
    rw [restB ji,mul_zero,add_zero]

lemma obstruction {g : E → E} (h : ContDiff ℝ 3 g) (b : ∀ x, ‖g x‖ < 1) :
    ¬ ‖fderiv ℝ g 0 - ContinuousLinearMap.id ℝ E‖ < 1/4 := by
  intro near
  have c : Continuous (score g) :=
    (continuous_const.mul ((energyC.continuous.comp h.continuous).sub
      (penC h).continuous)).sub energyC.continuous
  obtain ⟨x,hx,l⟩ := maximalG _ c _ (boundScore b)
  obtain ⟨y,hy,lt⟩ := improve h x (highScore b near hx)
  exact lt.not_ge (l y hy)

/-! ### The map to approximate -/

def rad (x : E) := (1 + energy x)⁻¹ • x

lemma den (x : E) : 0 < 1 + energy x := by linarith [posE x]

lemma radC : ContDiff ℝ 1 rad :=
  ((contDiff_const.add energyC).inv (fun x => (den x).ne')).smul contDiff_id

lemma radB (x : E) : ‖rad x‖ < 1 := by
  rw [rad, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (den x)),
    inv_mul_lt_iff₀ (den x), mul_one]
  rcases lt_or_ge ‖x‖ 1 with h|h
  · linarith [posE x]
  · unfold energy
    linarith [Real.self_le_rpow_of_one_le h hp.le]

lemma radD : HasFDerivAt rad (ContinuousLinearMap.id ℝ E) 0 := by
  have h : ContDiff ℝ 1 (fun x : E => (1 + energy x)⁻¹) :=
    (contDiff_const.add energyC).inv (fun x => (den x).ne')
  change HasFDerivAt ((fun x : E => (1 + energy x)⁻¹) • (id : E → E)) _ _
  simpa [E0] using! ((h.differentiable (by norm_num) 0).hasFDerivAt.smul
    (hasFDerivAt_id (𝕜 := ℝ) (0 : E)))

/-! ### Transport by isometries into the two model universes -/

section Transport

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (a : E ≃ₗᵢ[ℝ] X) (b : Y ≃ₗᵢ[ℝ] E)

def pushRad : X → Y := b.symm ∘ rad ∘ a.symm

lemma pushC : ContDiff ℝ 1 (pushRad a b) :=
  b.symm.toContinuousLinearEquiv.contDiff.comp
    (radC.comp a.symm.toContinuousLinearEquiv.contDiff)

lemma jetNorm (f g : X → Y) (cf : ContDiff ℝ 1 f) (cg : ContDiff ℝ 3 g) :
    ‖iteratedFDeriv ℝ 1 f 0 - iteratedFDeriv ℝ 1 g 0‖ = ‖fderiv ℝ (g-f) 0‖ := by
  rw [norm_sub_rev, ← iteratedFDeriv_sub_apply (cg.contDiffAt.of_le (by norm_num))
    (cf.contDiffAt.of_le (by norm_num)), norm_iteratedFDeriv_one]

lemma normPull (f : X → Y) (h : DifferentiableAt ℝ f 0) :
    ‖fderiv ℝ (b ∘ f ∘ a) 0‖ ≤ ‖fderiv ℝ f 0‖ := by
  let A : E →L[ℝ] X := a.toContinuousLinearEquiv.toContinuousLinearMap
  let B : Y →L[ℝ] E := b.toContinuousLinearEquiv.toContinuousLinearMap
  have hf : HasFDerivAt f (fderiv ℝ f 0) (A 0) := by
    rw [map_zero]
    exact h.hasFDerivAt
  have d := B.hasFDerivAt.comp (0:E) (hf.comp 0 A.hasFDerivAt)
  change ‖fderiv ℝ (B ∘ f ∘ A) 0‖ ≤ _
  rw [d.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖b (fderiv ℝ f 0 (a x))‖ ≤ _
  rw [b.norm_map]
  simpa only [a.norm_map] using (fderiv ℝ f 0).le_opNorm (a x)

lemma noJet (g : X → Y) (hg : ContDiff ℝ 3 g) (bg : ∀ x, ‖g x‖ < 1)
    (near : ‖iteratedFDeriv ℝ 1 (pushRad a b) 0 - iteratedFDeriv ℝ 1 g 0‖ < 1/4) :
    False := by
  let G := b ∘ g ∘ a
  have cG : ContDiff ℝ 3 G :=
    b.toContinuousLinearEquiv.contDiff.comp
      (hg.comp a.toContinuousLinearEquiv.contDiff)
  have bG : ∀ x, ‖G x‖ < 1 := fun x => by simpa [G] using bg (a x)
  apply obstruction cG bG
  rw [jetNorm _ _ (pushC a b) hg] at near
  have h := lt_of_le_of_lt (normPull a b (g-pushRad a b)
    ((hg.differentiable (by norm_num) 0).sub
      ((pushC a b).differentiable (by norm_num) 0))) near
  have eg : b ∘ (g-pushRad a b) ∘ a = G-rad := by
    funext x
    simp [G, pushRad]
  rw [eg, fderiv_sub (cG.differentiable (by norm_num) 0)
    radD.differentiableAt, radD.fderiv] at h
  exact h

end Transport

/-! ### One global chart and a singleton compact test -/

open OMA.S_mo_511161

lemma failsDensity {X Y M N : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace M] [TopologicalSpace N] [Nonempty M] [Nonempty N]
    (a : E ≃ₗᵢ[ℝ] X) (b : Y ≃ₗᵢ[ℝ] E)
    (s : M ≃ₜ X) (t : N → Y) (ht : IsOpenEmbedding t)
    (bt : ∀ x, ‖t x‖ < 1) (f : M → N) (cf : t ∘ f = pushRad a b ∘ s)
    (approx : letI := s.isOpenEmbedding.singletonChartedSpace
              letI := ht.singletonChartedSpace
              ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, Y) 1 f →
                ApproximableInCharts (E := X) (F := Y) 3 1 f) :
    False := by
  let cx := s.isOpenEmbedding.singletonChartedSpace
  let cy := ht.singletonChartedSpace
  let e := s.isOpenEmbedding.toOpenPartialHomeomorph s
  let e' := ht.toOpenPartialHomeomorph t
  have f1 : ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, Y) 1 f := by
    apply ContMDiff.of_comp_isOpenEmbedding ht
    rw [cf]
    exact (contMDiff_iff_contDiff.mpr (pushC a b)).comp
      (contMDiff_isOpenEmbedding s.isOpenEmbedding)
  have domain (g : M → N) : coordinateDomain e e' g = Set.univ := by
    simp [coordinateDomain,e,e',s.surjective.range_eq]
  have ha : ∀ _ : Fin 1, e ∈ atlas X M ∧ e' ∈ atlas Y N ∧
      IsCompact ({0} : Set X) ∧ ({0} : Set X) ⊆ coordinateDomain e e' f := by
    exact fun _ => ⟨rfl,rfl,isCompact_singleton,(domain f).symm ▸ Set.subset_univ _⟩
  obtain ⟨g,hg,hn⟩ := approx f1 1 (fun _ => e) (fun _ => e') (fun _ => {0})
    ha (1/4) (by norm_num)
  have near := (hn 0).2 0 rfl 1 le_rfl
  have ce : ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, X) 3 e.symm := by
    apply contMDiffOn_univ.mp
    rw [← s.surjective.range_eq]
    exact contMDiffOn_isOpenEmbedding_symm s.isOpenEmbedding
  have cg : ContDiff ℝ 3 (e' ∘ g ∘ e.symm) := by
    apply contMDiff_iff_contDiff.mp
    exact (contMDiff_isOpenEmbedding ht).comp (hg.comp ce)
  apply noJet a b _ cg (fun x => bt (g (e.symm x)))
  have eqf : e' ∘ f ∘ e.symm = pushRad a b := by
    change (t ∘ f) ∘ e.symm = _
    rw [cf]
    funext x
    obtain ⟨m,rfl⟩ := s.surjective x
    change pushRad a b (s (e.symm (s m))) = _
    rw [show e.symm (s m) = m from s.isOpenEmbedding.toOpenPartialHomeomorph_left_inv s]
  simp only [coordinateJet,domain,iteratedFDerivWithin_univ,eqf] at near
  exact near

universe u v w z

lemma counterexample (density : (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (M : Type v) [TopologicalSpace M] [T2Space M] [ParacompactSpace M] [ChartedSpace E M]
      (N : Type z) [TopologicalSpace N] [T2Space N] [ParacompactSpace N] [ChartedSpace F N]
      (k r : ℕ) [IsManifold (𝓘(ℝ, E)) k M] [IsManifold (𝓘(ℝ, F)) k N],
      r < k → ∀ f : M → N, ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, F)) r f →
        ApproximableInCharts (E := E) (F := F) k r f)) : False := by
  let X := ULift.{u} E
  let Y := ULift.{w} E
  let M := ULift.{v} E
  let U := Metric.ball (0:E) 1
  let N := ULift.{z} U
  let a : E ≃ₗᵢ[ℝ] X := (LinearIsometryEquiv.ulift ℝ E).symm
  let b : Y ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ulift ℝ E
  let s : M ≃ₜ X := Homeomorph.ulift.trans Homeomorph.ulift.symm
  let t : N → Y := fun y => ULift.up y.down.val
  have ht : IsOpenEmbedding t := Homeomorph.ulift.symm.isOpenEmbedding.comp
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding)
  have bt : ∀ y, ‖t y‖ < 1 := by
    intro y
    exact mem_ball_zero_iff.mp y.down.property
  let f : M → N := fun x => ULift.up ⟨rad x.down,mem_ball_zero_iff.mpr (radB _)⟩
  have hn : Nonempty N := ⟨f 0⟩
  apply failsDensity a b s t ht bt f (by rfl)
  let cx := s.isOpenEmbedding.singletonChartedSpace
  let cy := ht.singletonChartedSpace
  have ix : IsManifold 𝓘(ℝ, X) 3 M := s.isOpenEmbedding.isManifold_singleton
  have iy : IsManifold 𝓘(ℝ, Y) 3 N := ht.isManifold_singleton
  simpa only [Nat.cast_one, Nat.cast_ofNat] using density X Y M N 3 1
    (by decide) f

end DiagonalJet
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511161.main) := by
  intro h
  exact DiagonalJet.counterexample h.2
