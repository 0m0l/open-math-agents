import OMAStatements.S_mo_391112

-- Problem: Property (V₁) for Banach spaces
-- Credit: @yxchen-leo
-- Source: https://mathoverflow.net/questions/391112
-- Source: https://lefttosolve.com/p/mo-391112

/-!
# A Banach space with property (V₁) and without property (V)

We answer Onur Oktay's question over the reals, in the formulation contributed
by @jeremyfo. The construction was motivated by the extensions with C(K)
kernel of Cabello Sánchez, Castillo, Kalton and Yost (2003, Section 2) and
by Castillo and Simões (2012, Section 3). A written argument for a more
general construction is at
https://github.com/yxchen-leo/open-math-agents/tree/f167b93c7558399d4eae2aa5b87daafc2e54ccf9/research/mo-391112

Here we need only coordinate differences in the cube indexed by the unit
ball of ℓ∞. This gives a shorter list of relations defining the space.
`Rabi.model` is the closed subspace of the continuous functions on this cube.
Half the differences at opposite poles give a quotient `Rabi.project`.

* `Rabi.out_compact` proves (V₁). We first work with sequences of scalar
  forms on function spaces. A quadratic estimate and a selection argument
  test whether bounded families have pointwise limits in c₀. To handle
  the quotient we extend the restrictions of the forms on the kernel by
  finite sampling and take the remainder on ℓ∞.
* `Rabi.project_uc` applies Baire category and compactness of the cube to
  the finite tail sums of a weakly unconditionally Cauchy series.
* `Rabi.project_not_weak` rules out a weak cluster point of the vectors
  with finitely many initial ones and all subsequent entries zero.
-/

/-!
## Pointwise control of rows

A family of unit functions exhibiting a common positive lower bound on
each finite set of selected rows is called a tilt below. We use an
ultralimit of positive weights to extract test functions whose pointwise
absolute sums are bounded by one.
-/

noncomputable section
namespace Rabi
open Classical Filter Topology
variable {I : Type}

def ul (U : Ultrafilter I) (f : I → ℝ) : ℝ := (U : Filter I).limUnder f

theorem ul_spec (U : Ultrafilter I) {f : I → ℝ} {c : ℝ}
    (h : ∀ i, |f i| ≤ c) : Tendsto f U (𝓝 (ul U f)) := by
  have hm : (U.map f : Filter ℝ) ≤ 𝓟 (Set.Icc (-c) c) :=
    le_principal_iff.mpr (Ultrafilter.mem_map.mpr (Eventually.of_forall fun i => abs_le.mp (h i)))
  obtain ⟨x, _, hx⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc (U.map f) hm
  have ht : Tendsto f (U : Filter I) (𝓝 x) := (Ultrafilter.coe_map f U).symm.le.trans hx
  exact (show ul U f = x from ht.limUnder_eq).symm ▸ ht

def UnitFn (f : I → ℝ) : Prop := ∀ t, |f t| ≤ 1

/-- Bounded lattice of real functions, described pointwise. -/
structure Domain (I : Type) where
  V : (I → ℝ) → Prop
  bdd : ∀ {f}, V f → ∃ b : ℝ, 0 ≤ b ∧ ∀ t, |f t| ≤ b
  one : V 1
  add : ∀ {f g}, V f → V g → V (f + g)
  scale : ∀ (a : ℝ) {f}, V f → V (a • f)
  mul : ∀ {f g}, V f → V g → V (f * g)
  abs : ∀ {f}, V f → V (fun t => |f t|)
  clip : ∀ {f g}, V f → V g → V (fun t => max (-g t) (min (f t) (g t)))

/-- A sequence of uniformly bounded forms tending pointwise to zero. -/
structure Rows (D : Domain I) where
  val : ℕ → (I → ℝ) → ℝ
  add : ∀ i {f g}, D.V f → D.V g → val i (f + g) = val i f + val i g
  scale : ∀ i (a : ℝ) {f}, D.V f → val i (a • f) = a * val i f
  C : ℝ
  pos : 0 < C
  bound : ∀ i {f : I → ℝ} {c : ℝ}, D.V f → 0 ≤ c → (∀ t, |f t| ≤ c) → |val i f| ≤ C * c
  tends : ∀ {f}, D.V f → Tendsto (fun i => val i f) atTop (𝓝 0)

def Tilt (D : Domain I) (A : Rows D) (M : Set ℕ) (d : ℝ) : Prop :=
  ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ M →
    ∃ v, D.V v ∧ UnitFn v ∧ ∀ i ∈ F, d ≤ A.val i v

section
variable {D : Domain I} (A : Rows D)

theorem Domain.sub {f g : I → ℝ} (hf : D.V f) (hg : D.V g) : D.V (f - g) :=
  (show f + (-1 : ℝ) • g = f - g by simp [sub_eq_add_neg]) ▸ D.add hf (D.scale (-1) hg)

theorem Rows.sub (i : ℕ) {f g : I → ℝ} (hf : D.V f) (hg : D.V g) :
    A.val i (f - g) = A.val i f - A.val i g := by
  rw [← show f + (-1 : ℝ) • g = f - g by simp [sub_eq_add_neg], A.add _ hf (D.scale _ hg), A.scale _ _ hg]
  simp [sub_eq_add_neg]

end

section
variable {D : Domain I} (A : Rows D)

theorem Domain.zero : D.V 0 := sub_self (1 : I → ℝ) ▸ D.sub D.one D.one

theorem Rows.nearMax (i : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ u, D.V u ∧ UnitFn u ∧
      ∀ v, D.V v → UnitFn v → A.val i v < A.val i u + e := by
  let B := {b : ℝ | ∃ v, D.V v ∧ UnitFn v ∧ A.val i v = b}
  have hn : B.Nonempty := ⟨_, 1, D.one, fun _ => le_of_eq (abs_one), rfl⟩
  have hb : BddAbove B :=
    ⟨A.C * 1, fun _ ⟨v,hv,hvb,h⟩ => h ▸ le_trans (le_abs_self _) (A.bound i hv zero_le_one hvb)⟩
  obtain ⟨b, ⟨v, hv, hvb, h⟩, hlt⟩ := exists_lt_of_lt_csSup hn (sub_lt_self (sSup B) he)
  exact ⟨v, hv, hvb, fun g hg hgb => lt_of_le_of_lt (le_csSup hb (show A.val i g ∈ B from ⟨g,hg,hgb,rfl⟩)) ((sub_lt_iff_lt_add.mp hlt).trans_eq (congrArg (· + e) h.symm))⟩

end

section
variable {D : Domain I} (A : Rows D)

def slack (i : ℕ) : ℝ := (↑(i + 1) : ℝ)⁻¹

theorem slack_pos (i : ℕ) : 0 < slack i :=
  inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos i))

theorem slack_tends : Tendsto slack atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

def Rows.sign (i : ℕ) : I → ℝ := (A.nearMax i (slack_pos i)).choose

theorem Rows.sign_mem (i : ℕ) : D.V (A.sign i) :=
  (A.nearMax i (slack_pos i)).choose_spec.1

theorem Rows.sign_bound (i : ℕ) : UnitFn (A.sign i) :=
  (A.nearMax i (slack_pos i)).choose_spec.2.1

end

section
variable {D : Domain I} (A : Rows D)

theorem Rows.dominates (i : ℕ) {g r : I → ℝ} (hg : D.V g) (hr : D.V r)
    (hb : ∀ t, |g t| ≤ r t) (ht : ∀ t, r t ≤ 1) :
    A.val i g < A.val i (A.sign i * r) + slack i := by
  let w := A.sign i
  have hw := A.sign_mem i
  have hmem := D.add (D.sub hw (D.mul hw hr)) hg
  have hball : UnitFn (w - w * r + g) := by
    intro t
    change |w t - w t * r t + g t| ≤ 1
    rw [show w t - w t * r t = w t * (1 - r t) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (ht t))]
    exact (add_le_add (mul_le_of_le_one_left (sub_nonneg.mpr (ht t)) (A.sign_bound i t)) (hb t)).trans_eq (sub_add_cancel _ _)
  have hh := (A.nearMax i (slack_pos i)).choose_spec.2.2 _ hmem hball
  change A.val i (A.sign i - A.sign i * r + g) < A.val i (A.sign i) + slack i at hh
  rw [A.add _ (D.sub hw (D.mul hw hr)) hg, A.sub _ hw (D.mul hw hr)] at hh
  linarith only [hh]

end

section
variable {D : Domain I} (A : Rows D)

theorem Rows.zero (i : ℕ) : A.val i 0 = 0 := by
  simpa using A.scale i 0 D.one

def Rows.weight (U : Ultrafilter ℕ) (f : I → ℝ) : ℝ :=
  ul U (fun i => A.val i (A.sign i * f))

theorem Rows.limWeight (U : Ultrafilter ℕ) {f : I → ℝ} (hf : D.V f) :
    Tendsto (fun i => A.val i (A.sign i * f)) U (𝓝 (A.weight U f)) := by
  obtain ⟨b, hb, hb'⟩ := D.bdd hf
  refine ul_spec U (c := A.C * b) fun i => A.bound i (D.mul (A.sign_mem i) hf) hb fun t => ?_
  rw [Pi.mul_apply, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg (f t)) (A.sign_bound i t)).trans (hb' t)

end

section
variable {D : Domain I} (A : Rows D)

theorem Rows.weight_add (U : Ultrafilter ℕ) {f g : I → ℝ} (hf : D.V f) (hg : D.V g) :
    A.weight U (f + g) = A.weight U f + A.weight U g :=
  tendsto_nhds_unique (A.limWeight U (D.add hf hg))
    (((A.limWeight U hf).add (A.limWeight U hg)).congr' (Eventually.of_forall fun i =>
      (A.add i (D.mul (A.sign_mem i) hf) (D.mul (A.sign_mem i) hg)).symm.trans
        (congrArg (A.val i) (mul_add (A.sign i) f g).symm)))

theorem Rows.weight_scale (U : Ultrafilter ℕ) (a : ℝ) {f : I → ℝ} (hf : D.V f) :
    A.weight U (a • f) = a * A.weight U f :=
  tendsto_nhds_unique (A.limWeight U (D.scale a hf))
    (((A.limWeight U hf).const_mul a).congr' (Eventually.of_forall fun i =>
      (A.scale i a (D.mul (A.sign_mem i) hf)).symm.trans
        (congrArg (A.val i) (mul_smul_comm a (A.sign i) f).symm)))

end

section
variable {D : Domain I} (A : Rows D)

theorem Rows.weight_small_pos {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {f : I → ℝ} (hf : D.V f) (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ 1) :
    0 ≤ A.weight U f :=
  (le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := (0 : ℝ)))
    ((A.limWeight U hf).add (slack_tends.mono_left hU)) fun i =>
      (A.zero i).symm.le.trans (A.dominates i D.zero hf
        (fun t => (abs_zero (α := ℝ)).le.trans (h0 t)) h1).le).trans_eq (add_zero _)

end

section
variable {D : Domain I} (A : Rows D)

theorem Rows.weight_pos {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {f : I → ℝ} (hf : D.V f) (h0 : ∀ t, 0 ≤ f t) :
    0 ≤ A.weight U f := by
  obtain ⟨b,hb,hf'⟩ := D.bdd hf
  have h : 0 < b + 1 := add_pos_of_nonneg_of_pos hb zero_lt_one
  apply nonneg_of_mul_nonneg_right _ (inv_pos.mpr h)
  rw [← A.weight_scale U _ hf]
  refine A.weight_small_pos hU (D.scale _ hf) (fun t => mul_nonneg (inv_pos.mpr h).le (h0 t)) fun t => ?_
  exact (inv_mul_le_iff₀ h).mpr ((le_abs_self _).trans ((hf' t).trans (by simp)))

end

section
variable {D : Domain I} (A : Rows D)

theorem Rows.weight_mono {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {f g : I → ℝ} (hf : D.V f) (hg : D.V g) (hfg : ∀ t, f t ≤ g t) :
    A.weight U f ≤ A.weight U g :=
  (le_add_of_nonneg_right (A.weight_pos hU (D.sub hg hf) fun t => sub_nonneg.mpr (hfg t))).trans_eq
    ((A.weight_add U hf (D.sub hg hf)).symm.trans (congrArg (A.weight U) (add_sub_cancel _ _)))

theorem Rows.weight_one (U : Ultrafilter ℕ) : A.weight U 1 ≤ A.C := by
  refine le_of_tendsto (A.limWeight U D.one) (Eventually.of_forall fun i => ?_)
  rw [mul_one]
  exact (le_abs_self _).trans ((A.bound i (A.sign_mem i) zero_le_one (A.sign_bound i)).trans_eq (mul_one _))

end

section
variable {D : Domain I} (A : Rows D)

theorem Rows.energy_limit {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {e : ℝ} (he : 0 < e) :
    ∃ z : ℝ, 0 < z ∧ ∀ g, D.V g → A.weight U (g * g) < z →
      A.weight U (fun t => |g t|) < e := by
  let t := e / A.C
  have ht : 0 < t := div_pos he A.pos
  have hte : t * A.C = e := div_mul_cancel₀ e A.pos.ne'
  refine ⟨t * e, mul_pos ht he, fun g hg h => ?_⟩
  have hk := A.weight_mono hU (D.scale (2*t) (D.abs hg)) (D.add (D.mul hg hg) (D.scale (t*t) D.one))
  have hineq : ∀ x, ((2 * t) • (fun x => |g x|)) x ≤ (g * g + (t*t) • (1 : I → ℝ)) x := fun x => by
    change 2*t * |g x| ≤ g x*g x+(t*t)*1
    nlinarith only [sq_nonneg (t - |g x|), sq_abs (g x)]
  specialize hk hineq
  rw [A.weight_scale U _ (D.abs hg), A.weight_add U (D.mul hg hg) (D.scale _ D.one), A.weight_scale U _ D.one] at hk
  have hz := mul_le_mul_of_nonneg_left (A.weight_one U) (mul_nonneg ht.le ht.le)
  rw [mul_assoc _ _ A.C, hte] at hz
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith only [hk,hz,h]

end

section
variable {D : Domain I} (A : Rows D)

def halfSum (f g : I → ℝ) := (1 / 2 : ℝ) • (f + g)

def halfDiff (f g : I → ℝ) := (1 / 2 : ℝ) • (f - g)

theorem Domain.hsum {f g} (hf : D.V f) (hg : D.V g) : D.V (halfSum f g) :=
  D.scale _ (D.add hf hg)

theorem Domain.hdiff {f g} (hf : D.V f) (hg : D.V g) : D.V (halfDiff f g) :=
  D.scale _ (D.sub hf hg)

theorem UnitFn.hsum {f g : I → ℝ} (hf : UnitFn f) (hg : UnitFn g) : UnitFn (halfSum f g) :=
  fun t => by
    change |1 / 2 * (f t + g t)| ≤ 1
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
    linarith only [abs_add_le (f t) (g t), hf t, hg t]

end

section
variable {D : Domain I} (A : Rows D)

theorem UnitFn.hdiff {f g : I → ℝ} (hf : UnitFn f) (hg : UnitFn g) : UnitFn (halfDiff f g) := by
  simpa only [halfSum, halfDiff, sub_eq_add_neg] using
    hf.hsum (g := -g) (fun t => (abs_neg (g t)).le.trans (hg t))

theorem Rows.parallelogram (U : Ultrafilter ℕ) {f g} (hf : D.V f) (hg : D.V g) :
    A.weight U (halfSum f g * halfSum f g) + A.weight U (halfDiff f g * halfDiff f g) =
    1/2 * (A.weight U (f*f) + A.weight U (g*g)) := by
  rw [← A.weight_add U (D.mul (D.hsum hf hg) (D.hsum hf hg)) (D.mul (D.hdiff hf hg) (D.hdiff hf hg)), ← A.weight_add U (D.mul hf hf) (D.mul hg hg), ← A.weight_scale U (1/2) (D.add (D.mul hf hf) (D.mul hg hg))]
  apply congrArg (A.weight U)
  funext x
  simp only [halfSum, halfDiff, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end

section
variable {D : Domain I} (A : Rows D)

def Rows.Fits (d : ℝ) (F : Finset ℕ) (v : I → ℝ) : Prop :=
  D.V v ∧ UnitFn v ∧ ∀ i ∈ F, d ≤ A.val i v

def Rows.levels (U : Ultrafilter ℕ) (M : Set ℕ) (d : ℝ) : Set ℝ :=
  {c | ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ M ∧
    ∀ v, A.Fits d F v → c ≤ A.weight U (v*v)}

theorem Rows.level_nempty {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (M : Set ℕ) (d : ℝ) : (A.levels U M d).Nonempty :=
  ⟨0, ∅, (by simp), fun _ hv => A.weight_pos hU (D.mul hv.1 hv.1)
    (fun t => mul_self_nonneg _)⟩

theorem Rows.level_bdd {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {M : Set ℕ} {d : ℝ} (hm : Tilt D A M d) : BddAbove (A.levels U M d) := by
  refine ⟨A.C, fun c ⟨F,hF,h⟩ => ?_⟩
  obtain ⟨v,hv,hb,hval⟩ := hm F hF
  refine (h v ⟨hv,hb,hval⟩).trans ((A.weight_mono hU (D.mul hv hv) D.one ?_).trans (A.weight_one U))
  intro t
  change v t * v t ≤ 1
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans ((mul_le_mul (hb t) (hb t) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)))

end

section
variable {D : Domain I} (A : Rows D)

theorem Rows.near_min {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {M : Set ℕ} {d : ℝ} (hm : Tilt D A M d) {a : ℝ}
    (ha : sSup (A.levels U M d) < a)
    {F : Finset ℕ} (hF : (↑F : Set ℕ) ⊆ M) :
    ∃ v, A.Fits d F v ∧ A.weight U (v*v) < a := by
  by_contra! he
  have hc : a ∈ A.levels U M d := ⟨F,hF,he⟩
  exact ha.not_ge (le_csSup (A.level_bdd hU hm) hc)

end

section
variable {D : Domain I} (A : Rows D)

theorem Rows.fits_sum {d : ℝ} {F : Finset ℕ} {v w : I → ℝ}
    (hv : A.Fits d F v) (hw : A.Fits d F w) : A.Fits d F (halfSum v w) := by
  refine ⟨D.hsum hv.1 hw.1, hv.2.1.hsum hw.2.1, fun i hi => ?_⟩
  rw [halfSum, A.scale i _ (D.add hv.1 hw.1), A.add i hv.1 hw.1]
  linarith only [hv.2.2 i hi, hw.2.2 i hi]

end

section
variable {D : Domain I} (A : Rows D)

theorem Rows.tiny_diff {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {M : Set ℕ} {d : ℝ} (hm : Tilt D A M d) (hd : 0 < d)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in atTop, i ∈ M → ∃ g, D.V g ∧ UnitFn g ∧ d/4 < A.val i g ∧
      A.weight U (fun t => |g t|) < e := by
  obtain ⟨z,hz,hze⟩ := A.energy_limit hU he
  let c := sSup (A.levels U M d)
  obtain ⟨b,⟨F, hF, hb⟩, hbc⟩ := exists_lt_of_lt_csSup (A.level_nempty hU M d) (show c - z/2 < c from sub_lt_self _ (half_pos hz))
  have hc : c < c + z/2 := lt_add_of_pos_right _ (half_pos hz)
  obtain ⟨v,hv,hvc⟩ := A.near_min hU hm hc hF
  filter_upwards [(A.tends hv.1).eventually (gt_mem_nhds (half_pos hd))] with i hi
  intro hM
  have hfi : (↑(insert i F : Finset ℕ) : Set ℕ) ⊆ M := by simpa using Set.insert_subset hM hF
  obtain ⟨w,hw,hwc⟩ := A.near_min hU hm hc hfi
  have hw' : A.Fits d F w := ⟨hw.1,hw.2.1,fun j hj => hw.2.2 j (Finset.mem_insert_of_mem hj)⟩
  refine ⟨halfDiff w v, D.hdiff hw.1 hv.1, hw.2.1.hdiff hv.2.1, ?_, hze _ (D.hdiff hw.1 hv.1) ?_⟩
  · rw [halfDiff, A.scale i _ (D.sub hw.1 hv.1), A.sub i hw.1 hv.1]; change A.val i v < d/2 at hi; linarith only [hi,hw.2.2 i (Finset.mem_insert_self i F)]
  have hlow := hb _ (A.fits_sum hw' hv)
  linarith only [hbc,hlow,hvc,hwc,A.parallelogram U hw.1 hv.1]

end

section
variable {D : Domain I} (A : Rows D)

def leftover (g r : I → ℝ) : I → ℝ := fun t =>
  g t - max (-r t) (min (g t) (r t))

theorem Domain.left_mem {g r} (hg : D.V g) (hr : D.V r) : D.V (leftover g r) :=
  D.sub hg (D.clip hg hr)

theorem clip_bnd {x y : ℝ} (hy : 0 ≤ y) : |max (-y) (min x y)| ≤ y :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hy) (min_le_right _ _)⟩

theorem left_abs {x y : ℝ} (hy : 0 ≤ y) :
    y + |x - max (-y) (min x y)| = max y |x| := by
  rcases le_total x (-y) with hl|hl
  · rw [min_eq_left (hl.trans (neg_le_self hy)), max_eq_left hl, abs_of_nonpos (sub_nonpos.mpr hl), abs_of_nonpos (hl.trans (neg_nonpos.mpr hy)), max_eq_right (le_neg.mpr hl)]; ring
  rcases le_total x y with hr|hr
  · rw [min_eq_left hr, max_eq_right hl, sub_self, abs_zero, add_zero, max_eq_left (abs_le.mpr ⟨hl,hr⟩)]
  rw [min_eq_right hr, max_eq_right (neg_le_self hy), abs_of_nonneg (sub_nonneg.mpr hr), abs_of_nonneg (hy.trans hr), max_eq_right hr]
  ring

end

section
variable {D : Domain I} (A : Rows D)

def Rows.Small (U : Ultrafilter ℕ) (d : ℝ) (r : I → ℝ) : Prop :=
  D.V r ∧ (∀ t, 0 ≤ r t) ∧ (∀ t, r t ≤ 1) ∧ A.weight U r < d/8

theorem Rows.step {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {M : Set ℕ} (hM : M ∈ (U : Filter ℕ))
    {d : ℝ} (hm : Tilt D A M d) (hd : 0 < d)
    {r} (hr : A.Small U d r) (n : ℕ) :
    ∃ h, D.V h ∧ (∃ i ≥ n, d/8 < A.val i h) ∧
      A.Small U d (r + fun t => |h t|) := by
  obtain ⟨hr,hr0,hr1,hw⟩ := hr
  have small := A.tiny_diff hU hm hd (sub_pos.mpr hw)
  have hl := (A.limWeight U hr).add (slack_tends.mono_left hU)
  rw [add_zero] at hl
  obtain ⟨i,⟨hi,hiM⟩,hs,hh⟩ := (((eventually_ge_atTop n |>.filter_mono hU).and (eventually_mem_set.mpr hM)).and ((small.filter_mono hU).and (hl.eventually (gt_mem_nhds hw)))).exists
  obtain ⟨g,hg,hg1,hgv,hgw⟩ := hs hiM
  let h := leftover g r
  have hmem : D.V h := D.left_mem hg hr
  have habs : ∀ t, r t + |h t| = max (r t) |g t| := fun t => left_abs (hr0 t)
  refine ⟨h, hmem, ⟨i,hi,?_⟩, D.add hr (D.abs hmem), fun t => add_nonneg (hr0 t) (abs_nonneg _), ?_, ?_⟩
  · have hc := A.dominates i (D.clip hg hr) hr (fun t => clip_bnd (hr0 t)) hr1
    change d / 8 < A.val i (g - _)
    rw [A.sub i hg (D.clip hg hr)]
    change A.val i (A.sign i * r) + slack i < d/8 at hh
    linarith only [hc,hh,hgv]
  · intro t; change r t + |h t| ≤ 1; rw [habs]; exact max_le (hr1 t) (hg1 t)
  rw [A.weight_add U hr (D.abs hmem)]
  have hb : ∀ t, |h t| ≤ |g t| := fun t => by
    apply le_of_add_le_add_left (a := r t)
    rw [habs]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (hr0 t))
  linarith only [(A.weight_mono hU (D.abs hmem) (D.abs hg) hb).trans_lt hgw]

end

section
variable {D : Domain I} (A : Rows D)

def Budget (h : ℕ → I → ℝ) : Prop :=
  ∀ t, ∀ F : Finset ℕ, ∑ j ∈ F, |h j t| ≤ 1

theorem Rows.extract {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {M : Set ℕ} (hM : M ∈ (U : Filter ℕ))
    {d : ℝ} (hm : Tilt D A M d) (hd : 0 < d) :
    ∃ h : ℕ → I → ℝ, (∀ j, D.V (h j)) ∧ Budget h ∧
      ∀ n, ∃ i ≥ n, d/8 < A.val i (h n) := by
  have hz : A.weight U 0 = 0 := by simpa using A.weight_scale U 0 D.one
  have h0 : A.Small U d 0 := ⟨D.zero, fun t => le_rfl, fun t => zero_le_one, hz.trans_lt (by positivity)⟩
  let S := {r // A.Small U d r}
  have hs (n : ℕ) (r : S) := A.step hU hM hm hd r.property n
  let p (n : ℕ) (r : S) := (hs n r).choose
  let f (n : ℕ) (r : S) : S := ⟨r.val + fun t => |p n r t|, (hs n r).choose_spec.2.2⟩
  let R : ℕ → S := Nat.rec ⟨0,h0⟩ f
  let h (n : ℕ) := p n (R n)
  refine ⟨h, fun n => (hs n (R n)).choose_spec.1, ?_, fun n => (hs n (R n)).choose_spec.2.1⟩
  intro t F
  have hsum (n : ℕ) : ∑ j ∈ Finset.range n, |h j t| = (R n).val t := by
    induction n with
    | zero => rw [Finset.range_zero, Finset.sum_empty]; rfl
    | succ m ih => rw [Finset.sum_range_succ, ih]; rfl
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range F
  exact (Finset.sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => abs_nonneg _)).trans ((hsum n).le.trans ((R n).property.2.2.1 t))

end

section
variable {D : Domain I} (A : Rows D)

def Rows.Good : Prop :=
  ∀ (M : Set ℕ) (d : ℝ), (∃ᶠ i in atTop, i ∈ M) → 0 < d → ¬ Tilt D A M d

theorem Rows.test
    (h : ∀ f : ℕ → I → ℝ, (∀ n, D.V (f n)) → Budget f →
      ∀ e : ℝ, 0 < e → ¬ ∀ n, ∃ i ≥ n, e < A.val i (f n)) :
    A.Good := by
  intro M d hM hd hm
  have : (atTop ⊓ 𝓟 M : Filter ℕ).NeBot := frequently_mem_iff_neBot.mp hM
  let U := Ultrafilter.of (atTop ⊓ 𝓟 M)
  have u : (U : Filter ℕ) ≤ atTop ⊓ 𝓟 M := Ultrafilter.of_le _
  obtain ⟨f,hf,hb,hw⟩ := A.extract (u.trans inf_le_left) (le_principal_iff.mp (u.trans inf_le_right)) hm hd
  exact h f hf hb (d/8) (by positivity) hw

end

end Rabi
end

/-!
## The case of bounded functions and the limit test

The selection argument for finitely additive set functions is a version
of Phillips' lemma. Testing on all bounded functions rules out a tilt.
For a general domain the absence of tilts forces every limit approximable
on finite sets of coordinates with uniformly bounded cost to lie in c₀.
-/

noncomputable section
namespace Rabi
open Classical Filter Topology
variable {I : Type}

theorem split_inf {W : Set ℕ} (hW : W.Infinite) :
    ∃ S T : Set ℕ, S ⊆ W ∧ T ⊆ W ∧ S.Infinite ∧ T.Infinite ∧ Disjoint S T := by
  let j := hW.natEmbedding W
  let v (n : ℕ) : ℕ := (j n).val
  have hv : Function.Injective v := fun _ _ h => j.injective (Subtype.ext h)
  refine ⟨Set.range (fun n : ℕ => v (2*n)), Set.range (fun n : ℕ => v (2*n+1)), ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact (j _).property
  · rintro _ ⟨i, rfl⟩; exact (j _).property
  · apply Set.infinite_range_of_injective; intro a b h; have := hv h; omega
  · apply Set.infinite_range_of_injective; intro a b h; have := hv h; omega
  rw [Set.disjoint_left]
  rintro _ ⟨i,rfl⟩ ⟨l,hl⟩
  have he := hv hl
  omega

def AddOnParts (ν : Set ℕ → ℝ) : Prop :=
  ∀ X Y, Disjoint X Y → ν (X ∪ Y) = ν X + ν Y

theorem thin {ν : Set ℕ → ℝ} (ha : AddOnParts ν)
    {c : ℝ} (hb : ∀ S, |ν S| ≤ c)
    {e : ℝ} (he : 0 < e) {W : Set ℕ} (hw : W.Infinite) :
    ∃ T ⊆ W, T.Infinite ∧ ∀ S ⊆ T, |ν S| < e := by
  by_contra! contra
  have step (n : ℕ) : ∃ B C U : Set ℕ, U ⊆ W ∧ U.Infinite ∧ Disjoint B U ∧ Disjoint C U ∧ n * e ≤ ν B - ν C := by
    induction n with
    | zero => exact ⟨∅, ∅, W, Set.Subset.rfl, hw, by simp, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨B, C, U, hu, hinf, hbu, hcu, hle⟩ := ih
      obtain ⟨P,Q,hp,hq,hpi,hqi,hsep⟩ := split_inf hinf
      obtain ⟨S,hsp,hS⟩ := contra P (hp.trans hu) hpi
      have hs := hsp.trans hp
      have hsq := hsep.mono_left hsp
      rw [Nat.cast_succ]
      rcases le_abs.mp hS with h | h
      · refine ⟨B ∪ S,C,Q,hq.trans hu,hqi,Set.disjoint_union_left.mpr ⟨hbu.mono_right hq,hsq⟩,hcu.mono_right hq,?_⟩
        rw [ha B S (hbu.mono_right hs)]
        linarith only [hle,h]
      · refine ⟨B,C ∪ S,Q,hq.trans hu,hqi,hbu.mono_right hq,Set.disjoint_union_left.mpr ⟨hcu.mono_right hq,hsq⟩,?_⟩
        rw [ha C S (hcu.mono_right hs)]
        linarith only [hle,h]
  obtain ⟨n,hn⟩ := exists_nat_gt ((c+c)/e)
  obtain ⟨B,C,_,_,_,_,_,hk⟩ := step n
  linarith only [(div_lt_iff₀ he).mp hn,hk,(abs_le.mp (hb B)).2,(abs_le.mp (hb C)).1]

structure Reserve where
  used : Set ℕ
  left : Set ℕ
  sep : Disjoint used left
  inf : left.Infinite

def Reserve.start : Reserve where
  used := ∅
  left := Set.univ
  sep := by simp
  inf := Set.infinite_univ

def Advance (ν : ℕ → Set ℕ → ℝ) (e : ℝ) (n : ℕ)
    (P Q : Reserve) : Prop :=
  P.used ⊆ Q.used ∧ Q.used ∪ Q.left ⊆ P.used ∪ P.left ∧
    ∃ i ≥ n, 2*e < ν i Q.used ∧ ∀ V ⊆ Q.left, |ν i V| < e

theorem extension_step {ν : ℕ → Set ℕ → ℝ}
    (ha : ∀ i, AddOnParts (ν i)) {c : ℝ} (hb : ∀ i S, |ν i S| ≤ c)
    (hc : ∀ S, Tendsto (fun i => ν i S) atTop (𝓝 0))
    {e : ℝ} (he : 0 < e) (hd : ∀ j, ∃ i ≥ j, 3*e < ν i {j})
    (n : ℕ) (P : Reserve) : ∃ Q, Advance ν e n P Q := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((hc P.used).eventually (lt_mem_nhds (neg_neg_of_pos he)))
  obtain ⟨j,hj,hjm⟩ := P.inf.exists_gt (max n m)
  obtain ⟨i,hij,hi⟩ := hd j
  have hjn := le_trans (le_max_left n m) (hjm.le.trans hij)
  have hprev : -e < ν i P.used := hm i ((le_max_right n m).trans (hjm.le.trans hij))
  have hsing := Set.singleton_subset_iff.mpr hj
  obtain ⟨T,hT,hTi,hTs⟩ := thin (ha i) (hb i) he (P.inf.sdiff (Set.finite_singleton j))
  have hu : T ⊆ P.left := fun _ h => (hT h).1
  have sep : Disjoint (P.used ∪ {j}) T := Set.disjoint_union_left.mpr ⟨P.sep.mono_right hu,Set.disjoint_left.mpr fun _ h h' => (hT h').2 h⟩
  refine ⟨⟨P.used ∪ {j},T,sep,hTi⟩,Set.subset_union_left,?_,i,hjn,?_,hTs⟩
  · exact Set.union_subset (Set.union_subset_union_right _ hsing) (hu.trans Set.subset_union_right)
  change 2 * e < ν i (P.used ∪ {j})
  rw [ha i _ _ (P.sep.mono_right hsing)]
  linarith only [hi,hprev]

theorem phillips {ν : ℕ → Set ℕ → ℝ}
    (ha : ∀ i, AddOnParts (ν i)) {c : ℝ} (hb : ∀ i S, |ν i S| ≤ c)
    (hc : ∀ S, Tendsto (fun i => ν i S) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) (hd : ∀ j, ∃ i ≥ j, δ < ν i {j}) : False := by
  let e := δ / 3
  have he : 0 < e := by unfold e; positivity
  have hd' : ∀ j, ∃ i ≥ j, 3*e < ν i {j} := by rwa [show 3*e=δ by unfold e; ring]
  let s (n : ℕ) (P : Reserve) := (extension_step ha hb hc he hd' n P).choose
  let R : ℕ → Reserve := Nat.rec Reserve.start s
  have h (n : ℕ) : Advance ν e n (R n) (R (n+1)) := (extension_step ha hb hc he hd' n (R n)).choose_spec
  have up : Monotone (fun n => (R n).used) := monotone_nat_of_le_succ fun n => (h n).1
  have dn : Antitone (fun n => (R n).used ∪ (R n).left) := antitone_nat_of_succ_le fun n => (h n).2.1
  let S := ⋃ n, (R n).used
  have hupper (n : ℕ) : S ⊆ (R n).used ∪ (R n).left := by
    refine Set.iUnion_subset fun m => ?_
    rcases le_total m n with hmn|hnm
    · exact (up hmn).trans Set.subset_union_left
    · exact Set.subset_union_left.trans (dn hnm)
  obtain ⟨n,hn⟩ := eventually_atTop.1 ((hc S).eventually (gt_mem_nhds he))
  obtain ⟨i,hi,hiP,hsmall⟩ := (h n).2.2
  let P := R (n+1)
  have hP : P.used ⊆ S := Set.subset_iUnion (fun m => (R m).used) (n+1)
  have ht : S \ P.used ⊆ P.left := fun _ hx => (hupper (n+1) hx.1).resolve_left hx.2
  have hsplit := ha i P.used (S \ P.used) (P.sep.mono_right ht)
  rw [Set.union_sdiff_cancel hP] at hsplit
  have hlt : ν i S < e := hn i hi
  linarith only [hlt,hiP,hsplit,(abs_lt.mp (hsmall _ ht)).1]

def sumAt (h : ℕ → I → ℝ) (S : Set ℕ) (t : I) : ℝ :=
  ∑' j, S.indicator (fun m => h m t) j

theorem Budget.subset_bound {h : ℕ → I → ℝ} (hb : Budget h) (S : Set ℕ) (t : I)
    (F : Finset ℕ) : ∑ j ∈ F, |S.indicator (fun m => h m t) j| ≤ 1 := by
  apply le_trans _ (hb t F)
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ S
  · exact (congrArg abs (Set.indicator_of_mem hi _)).le
  rw [Set.indicator_of_notMem hi, abs_zero]
  exact abs_nonneg _

theorem Budget.sub_sum {h : ℕ → I → ℝ} (hb : Budget h) (S : Set ℕ) (t : I) :
    Summable (S.indicator fun m => h m t) :=
  (summable_of_sum_le (fun _ => abs_nonneg _) (hb.subset_bound S t)).of_abs

theorem Budget.sumAt_bound {h : ℕ → I → ℝ} (hb : Budget h) (S : Set ℕ) :
    UnitFn (sumAt h S) := by
  intro t
  have h := (hb.sub_sum S t).hasSum
  apply le_of_tendsto h.abs
  exact Eventually.of_forall fun F => (Finset.abs_sum_le_sum_abs _ F).trans (hb.subset_bound S t F)

section
variable {D : Domain I} (A : Rows D)

theorem Rows.all_good (hD : ∀ f, UnitFn f → D.V f) : A.Good := by
  apply A.test
  intro h _ hb e he hd
  let ν (i : ℕ) (S : Set ℕ) := A.val i (sumAt h S)
  have hh (S : Set ℕ) := hD _ (hb.sumAt_bound S)
  have ha (i : ℕ) : AddOnParts (ν i) := by
    intro S T hst
    have u : sumAt h (S ∪ T) = sumAt h S + sumAt h T := by
      funext t
      simp only [sumAt, Pi.add_apply, Set.indicator_union_of_disjoint hst]
      exact (hb.sub_sum S t).tsum_add (hb.sub_sum T t)
    unfold ν
    rw [u, A.add i (hh S) (hh T)]
  have bound (i : ℕ) (S : Set ℕ) : |ν i S| ≤ A.C * 1 := A.bound i (hh S) zero_le_one (hb.sumAt_bound S)
  apply phillips ha bound (fun S => A.tends (hh S)) he
  intro j
  have sing : sumAt h {j} = h j := by
    funext t
    simp [sumAt, Set.indicator, tsum_ite_eq]
  unfold ν
  rw [sing]
  exact hd j

end

def BFn (f : I → ℝ) : Prop := ∃ b : ℝ, 0 ≤ b ∧ ∀ t, |f t| ≤ b

def ample (I : Type) : Domain I where
  V := BFn
  bdd h := h
  one := ⟨1,zero_le_one,fun _ => (abs_one).le⟩
  add := by
    rintro f g ⟨a, ha, hf⟩ ⟨b, hb, hg⟩
    exact ⟨a+b, add_nonneg ha hb, fun t => (abs_add_le (f t) (g t)).trans (add_le_add (hf t) (hg t))⟩
  scale := by
    rintro a f ⟨b,hb,hf⟩
    refine ⟨|a| * b, mul_nonneg (abs_nonneg _) hb, fun t => ?_⟩
    change |a*f t| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf t) (abs_nonneg a)
  mul := by
    rintro f g ⟨a, ha, hf⟩ ⟨b, hb, hg⟩
    refine ⟨a*b,mul_nonneg ha hb,fun t => ?_⟩
    rw [Pi.mul_apply,abs_mul]
    exact mul_le_mul (hf t) (hg t) (abs_nonneg _) ha
  abs := by
    rintro f ⟨b,hb,hf⟩
    exact ⟨b,hb,fun t => (abs_abs (f t)).le.trans (hf t)⟩
  clip := by
    rintro f g _ ⟨b,hb,hg⟩
    refine ⟨b,hb,fun t => abs_le.mpr ⟨?_,?_⟩⟩
    · exact (neg_le_neg (abs_le.mp (hg t)).2).trans (le_max_left _ _)
    exact max_le (neg_le.mpr (abs_le.mp (hg t)).1) ((min_le_right _ _).trans (abs_le.mp (hg t)).2)

section
variable {D : Domain I} (A : Rows D)

def Rows.Approx (b : ℝ) (v : ℕ → ℝ) : Prop :=
  ∀ F : Finset ℕ, ∀ e : ℝ, 0 < e → ∃ f, D.V f ∧ (∀ t, |f t| ≤ b) ∧
    ∀ i ∈ F, |A.val i f - v i| < e

theorem Rows.eventually_low {b : ℝ} {v : ℕ → ℝ} (hg : A.Good)
    (hb : 0 ≤ b) (hv : A.Approx b v) {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in atTop, v i < e := by
  by_contra h
  have hi : ∃ᶠ i in atTop, e ≤ v i := by simpa [frequently_atTop] using h
  let a := (b+1)⁻¹
  have ha : 0 < a := by unfold a; positivity
  apply hg {i | e ≤ v i} (a * (e/2)) hi (mul_pos ha (half_pos he))
  intro F hF
  obtain ⟨f,hf,hb',hf'⟩ := hv F (e/2) (half_pos he)
  refine ⟨a • f, D.scale a hf, ?_, ?_⟩
  · intro t
    change |a * f t| ≤ 1
    rw [abs_mul, abs_of_pos ha]
    have h1 := (mul_le_mul_of_nonneg_left ((hb' t).trans (le_add_of_nonneg_right zero_le_one)) ha.le)
    exact h1.trans_eq (inv_mul_cancel₀ (by positivity : b+1 ≠ 0))
  intro i hi
  rw [A.scale i a hf]
  have h2 : e ≤ v i := hF hi
  apply mul_le_mul_of_nonneg_left _ ha.le
  linarith only [h2,(abs_lt.mp (hf' i hi)).1]

end

section
variable {D : Domain I} (A : Rows D)

theorem Rows.limit {b : ℝ} {v : ℕ → ℝ} (hg : A.Good)
    (hb : 0 ≤ b) (hv : A.Approx b v) :
    Tendsto v atTop (𝓝 0) := by
  have hn : A.Approx b (-v) := by
    intro F e he
    obtain ⟨f,hf,ht,h⟩ := hv F e he
    refine ⟨(-1 : ℝ) • f,D.scale _ hf,fun t => ?_,fun i hi => ?_⟩
    · simpa only [Pi.smul_apply,smul_eq_mul,neg_one_mul,abs_neg] using ht t
    · rw [A.scale i _ hf, neg_one_mul, Pi.neg_apply, ← neg_sub', abs_neg]
      exact h i hi
  apply tendsto_order.2
  refine ⟨fun a ha => ?_,fun _ ha => A.eventually_low hg hb hv ha⟩
  filter_upwards [A.eventually_low hg hb hn (neg_pos.mpr ha)] with i hi
  exact neg_lt_neg_iff.mp hi

end

section
variable {D : Domain I} (A : Rows D)

theorem Rows.approx_lims {J : Type} {U : Filter J} [U.NeBot]
    {b : ℝ} {v : ℕ → ℝ} {y : J → ℕ → ℝ}
    (hy : ∀ j, A.Approx b (y j))
    (hl : ∀ i, Tendsto (fun j => y j i) U (𝓝 (v i))) :
    A.Approx b v := by
  intro F e he
  have hk : ∀ᶠ j in U, ∀ i ∈ F, dist (y j i) (v i) < e/2 := (eventually_all_finset F).mpr fun i _ => Metric.tendsto_nhds.mp (hl i) _ (half_pos he)
  obtain ⟨j,hj⟩ := hk.exists
  obtain ⟨f,hf,hb,hi⟩ := hy j F _ (half_pos he)
  refine ⟨f,hf,hb,fun i h => ?_⟩
  rw [← Real.dist_eq]
  apply lt_of_le_of_lt (dist_triangle _ (y j i) _)
  rw [Real.dist_eq]
  linarith only [hi i h,hj i h]

end

section
variable {D : Domain I} (A : Rows D)

theorem Rows.approx_value {b : ℝ} {f : I → ℝ}
    (hf : D.V f) (hb : ∀ t, |f t| ≤ b) :
    A.Approx b (fun i => A.val i f) :=
  fun _ _ he => ⟨f,hf,hb,fun _ _ => by rwa [sub_self, abs_zero]⟩

theorem Rows.limit_lims {J : Type} {U : Filter J} [U.NeBot]
    {b : ℝ} {v : ℕ → ℝ} {y : J → ℕ → ℝ} (hg : A.Good) (hb : 0 ≤ b)
    (hy : ∀ j, A.Approx b (y j))
    (hl : ∀ i, Tendsto (fun j => y j i) U (𝓝 (v i))) :
    Tendsto v atTop (𝓝 0) :=
  A.limit hg hb (A.approx_lims hy hl)

theorem bounded_good (A : Rows (ample I)) : A.Good :=
  A.all_good fun _ h => ⟨1,zero_le_one,h⟩

end

end Rabi
end

/-!
## Passing from a kernel and a quotient to the entire domain

A stage is a bounded averaging map with values in the kernel. Ultralimits
of stages fixing the kernel extend its rows. The difference vanishes on
the kernel and descends to the bounded sequences.
-/

noncomputable section
namespace Rabi
open Classical Filter Topology
variable {I : Type}

section
variable {D : Domain I} (A : Rows D)

/-- A sampling operator into the invariant functions. -/
structure Stage (D : Domain I) where
  P : (I → ℝ) → (I → ℝ)
  mem : ∀ f, D.V (P f)
  add : ∀ f g, P (f+g) = P f + P g
  scale : ∀ (a : ℝ) f, P (a • f) = a • P f
  bound : ∀ {f : I → ℝ} {b : ℝ}, 0 ≤ b → (∀ t, |f t| ≤ b) → ∀ t, |P f t| ≤ b

def Fixes (U : Ultrafilter (Stage D)) : Prop :=
  ∀ f, D.V f → ∀ e : ℝ, 0 < e →
    ∀ᶠ p in (U : Filter (Stage D)), ∀ t, |p.P f t - f t| ≤ e

def Rows.lift (U : Ultrafilter (Stage D)) (i : ℕ) (f : I → ℝ) : ℝ :=
  ul U (fun p => A.val i (p.P f))

theorem Rows.tend_lift (U : Ultrafilter (Stage D)) (i : ℕ)
    {f : I → ℝ} (hf : BFn f) :
    Tendsto (fun p => A.val i (p.P f)) (U : Filter (Stage D)) (𝓝 (A.lift U i f)) := by
  obtain ⟨b,hb,hf⟩ := hf
  exact ul_spec U (c:=A.C*b) fun p => A.bound i (p.mem f) hb (p.bound hb hf)

end

section
variable {D : Domain I} (A : Rows D)

theorem Rows.lift_bdd (U : Ultrafilter (Stage D)) (i : ℕ)
    {f : I → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf : ∀ t, |f t| ≤ b) :
    |A.lift U i f| ≤ A.C * b :=
  le_of_tendsto (A.tend_lift U i (f:=f) ⟨b,hb,hf⟩).abs
    (Eventually.of_forall fun p => A.bound i (p.mem f) hb (p.bound hb hf))

theorem Rows.lift_approx (U : Ultrafilter (Stage D))
    {f : I → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf : ∀ t, |f t| ≤ b) :
    A.Approx b (fun i => A.lift U i f) :=
  A.approx_lims (y:=fun p : Stage D => fun i => A.val i (p.P f))
    (fun p => A.approx_value (p.mem f) (p.bound hb hf))
    (fun i => A.tend_lift U i ⟨b,hb,hf⟩)

theorem Rows.lift_add (U : Ultrafilter (Stage D)) (i : ℕ)
    {f g : I → ℝ} (hf : BFn f) (hg : BFn g) :
    A.lift U i (f+g) = A.lift U i f + A.lift U i g := by
  refine tendsto_nhds_unique (A.tend_lift U i ((ample I).add hf hg)) ?_
  apply ((A.tend_lift U i hf).add (A.tend_lift U i hg)).congr'
  filter_upwards with p
  simp only [p.add, A.add i (p.mem f) (p.mem g)]

end

section
variable {D : Domain I} (A : Rows D)

theorem Rows.lift_scale (U : Ultrafilter (Stage D)) (i : ℕ) (a : ℝ)
    {f : I → ℝ} (hf : BFn f) :
    A.lift U i (a • f) = a * A.lift U i f := by
  refine tendsto_nhds_unique (A.tend_lift U i ((ample I).scale a hf)) ?_
  apply ((A.tend_lift U i hf).const_mul a).congr'
  filter_upwards with p
  simp only [p.scale,A.scale i a (p.mem f)]

end

section
variable {D : Domain I} (A : Rows D)

theorem Rows.lift_eq {U : Ultrafilter (Stage D)} (hU : Fixes U)
    (i : ℕ) {f : I → ℝ} (hf : D.V f) :
    A.lift U i f = A.val i f := by
  refine tendsto_nhds_unique (A.tend_lift U i (D.bdd hf)) (Metric.tendsto_nhds.mpr ?_)
  intro e he
  let d := (e/2)/A.C
  have hd : 0 < d := div_pos (half_pos he) A.pos
  filter_upwards [hU f hf d hd] with p hp
  rw [Real.dist_eq, ← A.sub i (p.mem f) hf]
  have heq : A.C*d = e/2 := mul_div_cancel₀ _ A.pos.ne'
  exact (A.bound i (D.sub (p.mem f) hf) hd.le hp).trans_lt (heq.trans_lt (half_lt_self he))

end

/-- A space of bounded functions with a contractive quotient onto
the bounded sequences and an invariant sublattice as kernel. -/
structure Ext (D : Domain I) where
  V : (I → ℝ) → Prop
  bdd : ∀ {f}, V f → BFn f
  add : ∀ {f g}, V f → V g → V (f + g)
  scale : ∀ (a : ℝ) {f}, V f → V (a • f)
  q : (I → ℝ) → (ℕ → ℝ)
  qadd : ∀ {f g}, V f → V g → q (f + g) = q f + q g
  qscale : ∀ (a : ℝ) {f}, V f → q (a • f) = a • q f
  kernel : ∀ f, D.V f ↔ V f ∧ q f = 0
  contraction : ∀ {f : I → ℝ} {b : ℝ},
    V f → 0 ≤ b → (∀ t, |f t| ≤ b) → ∀ j, |q f j| ≤ b
  onto : ∀ {x : ℕ → ℝ} {b : ℝ}, 0 ≤ b → (∀ j, |x j| ≤ b) →
    ∃ f, V f ∧ q f = x ∧ ∀ t, |f t| ≤ b

section
variable {D : Domain I} (E : Ext D)

theorem Ext.incl {f} (hf : D.V f) : E.V f := ((E.kernel f).mp hf).1

structure Output (E : Ext D) where
  val : ℕ → (I → ℝ) → ℝ
  add : ∀ i {f g}, E.V f → E.V g → val i (f + g) = val i f + val i g
  scale : ∀ i (a : ℝ) {f}, E.V f → val i (a • f) = a * val i f
  C : ℝ
  pos : 0 < C
  bound : ∀ i {f : I → ℝ} {c : ℝ}, E.V f → 0 ≤ c → (∀ t, |f t| ≤ c) → |val i f| ≤ C * c
  tends : ∀ {f}, E.V f → Tendsto (fun i => val i f) atTop (𝓝 0)

variable {E}

def Output.rows (T : Output E) : Rows D where
  val := T.val
  add := fun i {_ _} hf hg => T.add i (E.incl hf) (E.incl hg)
  scale := fun i a {_} hf => T.scale i a (E.incl hf)
  C := T.C
  pos := T.pos
  bound := fun i {_ _} hf => T.bound i (E.incl hf)
  tends hf := T.tends (E.incl hf)
end

section
variable {D : Domain I} {E : Ext D} (T : Output E)

def Output.diff (U : Ultrafilter (Stage D)) (i : ℕ) (f : I → ℝ) : ℝ :=
  T.val i f - T.rows.lift U i f

theorem Output.diff_add (U : Ultrafilter (Stage D)) (i : ℕ)
    {f g} (hf : E.V f) (hg : E.V g) :
    T.diff U i (f+g) = T.diff U i f + T.diff U i g := by
  unfold diff
  rw [T.add i hf hg, T.rows.lift_add U i (E.bdd hf) (E.bdd hg)]
  ring

theorem Output.diff_scale (U : Ultrafilter (Stage D)) (i : ℕ) (a : ℝ)
    {f} (hf : E.V f) :
    T.diff U i (a • f) = a * T.diff U i f := by
  unfold diff
  rw [T.scale i a hf, T.rows.lift_scale U i a (E.bdd hf), mul_sub]

theorem Output.diff_eq {U : Ultrafilter (Stage D)} (hu : Fixes U)
    (i : ℕ) {f g} (hf : E.V f) (hg : E.V g) (h : E.q f = E.q g) :
    T.diff U i f = T.diff U i g := by
  have hm := E.add hf (E.scale (-1) hg)
  have hzero : D.V (f + (-1 : ℝ) • g) := by
    refine (E.kernel _).mpr ⟨hm, ?_⟩
    rw [E.qadd hf (E.scale (-1) hg), E.qscale (-1) hg,h,neg_one_smul,add_neg_cancel]
  have hdiff : T.diff U i (f + (-1 : ℝ) • g) = 0 := sub_eq_zero.mpr (T.rows.lift_eq hu i hzero).symm
  rw [T.diff_add U i hf (E.scale (-1) hg), T.diff_scale U i (-1) hg] at hdiff
  linarith only [hdiff]

end

section
variable {D : Domain I} (E : Ext D)

theorem Ext.has_repr {x : ℕ → ℝ} (hx : BFn x) :
    ∃ f, E.V f ∧ E.q f = x := by
  obtain ⟨b,hb,hx⟩ := hx
  obtain ⟨f,hf,hq,_⟩ := E.onto hb hx
  exact ⟨f,hf,hq⟩

def Ext.rep (x : ℕ → ℝ) : I → ℝ :=
  if h : BFn x then (E.has_repr h).choose else 0

theorem Ext.rep_spec {x : ℕ → ℝ} (hx : BFn x) :
    E.V (E.rep x) ∧ E.q (E.rep x) = x := by
  rw [rep, dif_pos hx]
  exact (E.has_repr hx).choose_spec

theorem Ext.bq {f} (hf : E.V f) : BFn (E.q f) := by
  obtain ⟨b,hb,h⟩ := E.bdd hf
  exact ⟨b,hb,E.contraction hf hb h⟩

end

section
variable {D : Domain I} {E : Ext D} (T : Output E)

def Output.rem (U : Ultrafilter (Stage D)) (i : ℕ) (x : ℕ → ℝ) : ℝ :=
  T.diff U i (E.rep x)

theorem Output.rem_eq {U : Ultrafilter (Stage D)} (hu : Fixes U)
    (i : ℕ) {f} (hf : E.V f) :
    T.rem U i (E.q f) = T.diff U i f :=
  T.diff_eq hu i (E.rep_spec (E.bq hf)).1 hf (E.rep_spec (E.bq hf)).2

theorem Output.rem_add {U : Ultrafilter (Stage D)} (hu : Fixes U)
    (i : ℕ) {x y} (hx : BFn x) (hy : BFn y) :
    T.rem U i (x+y) = T.rem U i x + T.rem U i y := by
  obtain ⟨hf,hx'⟩ := E.rep_spec hx
  obtain ⟨hg,hy'⟩ := E.rep_spec hy
  have h := T.rem_eq hu i (E.add hf hg)
  rw [E.qadd hf hg,hx',hy',T.diff_add U i hf hg] at h
  exact h

end

section
variable {D : Domain I} {E : Ext D} (T : Output E)

theorem Output.rem_scale {U : Ultrafilter (Stage D)} (hu : Fixes U)
    (i : ℕ) (a : ℝ) {x} (hx : BFn x) :
    T.rem U i (a • x) = a * T.rem U i x := by
  obtain ⟨hf,hx'⟩ := E.rep_spec hx
  have h := T.rem_eq hu i (E.scale a hf)
  rw [E.qscale a hf,hx',T.diff_scale U i a hf] at h
  exact h

end

section
variable {D : Domain I} {E : Ext D} (T : Output E)

theorem Output.rem_bound {U : Ultrafilter (Stage D)} (hu : Fixes U)
    (i : ℕ) {x : ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hx : ∀ j, |x j| ≤ b) :
    |T.rem U i x| ≤ (T.C + T.C) * b := by
  obtain ⟨f,hf,rfl,hbf⟩ := E.onto hb hx
  rw [T.rem_eq hu i hf,diff,add_mul]
  exact (abs_sub _ _).trans (add_le_add (T.bound i hf hb hbf) (T.rows.lift_bdd U i hb hbf))

end

section
variable {D : Domain I} {E : Ext D} (T : Output E)

theorem Output.rem_tends (U : Ultrafilter (Stage D)) (h : T.rows.Good)
    {x} (hx : BFn x) :
    Tendsto (fun i => T.rem U i x) atTop (𝓝 0) := by
  have hf := (E.rep_spec hx).1
  obtain ⟨b,hb,hbf⟩ := E.bdd hf
  have hr := (T.tends hf).sub (T.rows.limit h hb (T.rows.lift_approx U hb hbf))
  rw [sub_zero] at hr
  exact hr

end

section
variable {D : Domain I} {E : Ext D} (T : Output E)

def Output.remaining {U : Ultrafilter (Stage D)}
    (hu : Fixes U) (hg : T.rows.Good) : Rows (ample ℕ) where
  val := T.rem U
  add := fun i {_ _} hx hy => T.rem_add hu i hx hy
  scale := fun i a {_} hx => T.rem_scale hu i a hx
  C := T.C + T.C
  pos := add_pos T.pos T.pos
  bound := fun i {_ _} _ hb hx => T.rem_bound hu i hb hx
  tends := fun {_} hx => T.rem_tends U hg hx

theorem Output.eval_approx {U : Ultrafilter (Stage D)}
    (hu : Fixes U) (hg : T.rows.Good) {b : ℝ} {f}
    (hf : E.V f) (hb : 0 ≤ b) (hfb : ∀ t, |f t| ≤ b) :
    (T.remaining hu hg).Approx b (fun i => T.diff U i f) := by
  have h := (T.remaining hu hg).approx_value (f:=E.q f) (E.bq hf) (E.contraction hf hb hfb)
  have he : (fun i => (T.remaining hu hg).val i (E.q f)) = (fun i => T.diff U i f) := funext fun i => T.rem_eq hu i hf
  rwa [he] at h

end

section
variable {D : Domain I} {E : Ext D} (T : Output E)

theorem Output.compact {U : Ultrafilter (Stage D)}
    (hu : Fixes U) (hg : T.rows.Good) {J : Type} (W : Ultrafilter J)
    {b : ℝ} (hb : 0 ≤ b) {f : J → I → ℝ} (hf : ∀ j, E.V (f j))
    (hfb : ∀ j t, |f j t| ≤ b) :
    Tendsto (fun i => ul W (fun j => T.val i (f j))) atTop (𝓝 0) := by
  let v (i : ℕ) := ul W fun j => T.rows.lift U i (f j)
  let w (i : ℕ) := ul W fun j => T.diff U i (f j)
  have hv (i : ℕ) : Tendsto (fun j => T.rows.lift U i (f j)) W (𝓝 (v i)) := ul_spec W (c:=T.C * b) fun j => T.rows.lift_bdd U i hb (hfb j)
  have hw (i : ℕ) : Tendsto (fun j => T.diff U i (f j)) W (𝓝 (w i)) := by
    apply ul_spec W (c:=T.C*b+T.C*b)
    intro j
    exact (abs_sub _ _).trans (add_le_add (T.bound i (hf j) hb (hfb j)) (T.rows.lift_bdd U i hb (hfb j)))
  have hc := T.rows.limit_lims (y:=fun j i => T.rows.lift U i (f j)) hg hb (fun j => T.rows.lift_approx U hb (hfb j)) hv
  have hd := (T.remaining hu hg).limit_lims (y:=fun j i => T.diff U i (f j)) (bounded_good _) hb (fun j => T.eval_approx hu hg (hf j) hb (hfb j)) hw
  have hk := hc.add hd
  rw [add_zero] at hk
  apply hk.congr'
  filter_upwards with i
  apply tendsto_nhds_unique _ (ul_spec W (c:=T.C*b) fun j => T.bound i (hf j) hb (hfb j))
  apply ((hv i).add (hw i)).congr'
  filter_upwards with j
  simp only [diff, add_sub_cancel]

end

end Rabi
end

/-!
## Finite sampling for invariant continuous functions

Finite families of invariant coordinates give partitions of unity
by taking positive parts of the differences between the desired
tolerance and the distances of the coordinate vectors.
-/

noncomputable section
namespace Rabi
open Classical Filter Topology
variable {I : Type}

section
variable [TopologicalSpace I] [CompactSpace I] [Nonempty I] (R : I → I → Prop)

def Invar (R : I → I → Prop) (f : I → ℝ) : Prop :=
  ∀ u v, R u v → f u = f v

theorem cBound {f : I → ℝ} (hf : Continuous f) : BFn f := by
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.abs.continuousOn
  exact ⟨|f u|,abs_nonneg _,fun t => hu (Set.mem_univ t)⟩

end

section
variable [TopologicalSpace I] [CompactSpace I] [Nonempty I] (R : I → I → Prop)

def fiber : Domain I where
  V f := Continuous f ∧ Invar R f
  bdd := fun {_} h => cBound h.1
  one := ⟨continuous_const,fun _ _ _ => rfl⟩
  add := by
    rintro f g ⟨hf,uf⟩ ⟨hg,ug⟩
    exact ⟨hf.add hg, fun u v h => congrArg₂ (· + ·) (uf u v h) (ug u v h)⟩
  scale := by
    rintro a f ⟨hf,uf⟩
    exact ⟨continuous_const.mul hf, fun u v h => congrArg (a * ·) (uf u v h)⟩
  mul := by
    rintro f g ⟨hf,uf⟩ ⟨hg,ug⟩
    exact ⟨hf.mul hg, fun u v h => congrArg₂ (· * ·) (uf u v h) (ug u v h)⟩
  abs := by
    rintro f ⟨hf,uf⟩
    exact ⟨hf.abs, fun u v h => congrArg abs (uf u v h)⟩
  clip := by
    rintro f g ⟨hf,uf⟩ ⟨hg,ug⟩
    refine ⟨hg.neg.max (hf.min hg), fun u v h => ?_⟩
    simp only [uf u v h,ug u v h]

end

section
variable [TopologicalSpace I] [CompactSpace I] [Nonempty I] (R : I → I → Prop)

abbrev TestVec := {f : I → ℝ // (fiber R).V f}

def site (F : Finset (TestVec R)) (e : ℝ) (a u : I) : ℝ :=
  max (e - ∑ f ∈ F, |f.val u - f.val a|) 0

theorem site_mem (F : Finset (TestVec R)) (e : ℝ) (a : I) :
    (fiber R).V (site R F e a) := by
  refine ⟨?_,fun u v h => ?_⟩
  · exact (continuous_const.sub (continuous_finsetSum _ fun f _ => (f.property.1.sub continuous_const).abs)).max continuous_const
  unfold site
  congr 2
  exact Finset.sum_congr rfl fun f _ => by rw [f.property.2 u v h]

end

section
variable [TopologicalSpace I] [CompactSpace I] [Nonempty I] (R : I → I → Prop)

theorem site_cover (F : Finset (TestVec R)) {e : ℝ} (he : 0 < e) :
    ∃ G : Finset I, ∀ u, 0 < ∑ a ∈ G, site R F e a u := by
  let W (a : I) := {u | 0 < site R F e a u}
  have ho : ∀ a, IsOpen (W a) := fun a => isOpen_lt continuous_const (site_mem R F e a).1
  have hc : Set.univ ⊆ ⋃ a, W a := by
    intro u _
    refine Set.mem_iUnion.mpr ⟨u,?_⟩
    change 0 < site R F e u u
    simp [site,he]
  obtain ⟨G,hG⟩ := isCompact_univ.elim_finite_subcover W ho hc
  refine ⟨G,fun u => ?_⟩
  obtain ⟨a,ha,hua⟩ := Set.mem_iUnion₂.mp (hG (Set.mem_univ u))
  exact Finset.sum_pos' (fun _ _ => le_max_right _ _) ⟨a,ha,hua⟩

end

section
variable [TopologicalSpace I] [CompactSpace I] [Nonempty I] (R : I → I → Prop)

theorem site_near {F : Finset (TestVec R)} {e : ℝ} {a u : I} {f : TestVec R}
    (hf : f ∈ F) (hp : 0 < site R F e a u) : |f.val a - f.val u| < e := by
  unfold site at hp
  rw [lt_max_iff] at hp
  have h := sub_pos.mp (hp.resolve_right (lt_irrefl 0))
  rw [abs_sub_comm]
  exact (Finset.single_le_sum (f:=fun f : TestVec R => |f.val u-f.val a|) (fun _ _ => abs_nonneg _) hf).trans_lt h

end

section
variable [TopologicalSpace I] [CompactSpace I] [Nonempty I] (R : I → I → Prop)

structure Weights where
  G : Finset I
  w : I → I → ℝ
  mem : ∀ a, (fiber R).V (w a)
  nonneg : ∀ a u, 0 ≤ w a u
  total : ∀ u, ∑ a ∈ G, w a u = 1

variable {R}

def Weights.eval (W : Weights R) (f : I → ℝ) (u : I) :=
  ∑ a ∈ W.G, W.w a u * f a

theorem Weights.estimate (W : Weights R) (f : I → ℝ) (u : I)
    {c e : ℝ} (h : ∀ a, 0 < W.w a u → |f a - c| ≤ e) :
    |W.eval f u - c| ≤ e := by
  have ht (r : ℝ) : ∑ a ∈ W.G, W.w a u * r = r := by rw [← Finset.sum_mul, W.total, one_mul]
  have hd : W.eval f u - c = ∑ a ∈ W.G, W.w a u * (f a - c) := by
    simp only [eval,mul_sub,Finset.sum_sub_distrib,ht]
  rw [hd]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum ?_).trans_eq (ht e)
  intro a _
  rcases (W.nonneg a u).eq_or_lt with hw|hw
  · rw [← hw,zero_mul,zero_mul,abs_zero]
  rw [abs_mul,abs_of_nonneg (W.nonneg a u)]
  exact mul_le_mul_of_nonneg_left (h a hw) (W.nonneg a u)

end

section
variable [TopologicalSpace I] [CompactSpace I] [Nonempty I] (R : I → I → Prop)

variable {R}

def Weights.op (W : Weights R) : Stage (fiber R) where
  P := W.eval
  mem := by
    intro f
    refine ⟨?_,fun u v h => ?_⟩
    · exact continuous_finsetSum _ fun a _ => (W.mem a).1.mul continuous_const
    · exact Finset.sum_congr rfl fun a _ => congrArg (· * f a) ((W.mem a).2 u v h)
  add := by
    intro f g
    funext u
    simp only [eval, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  scale := by
    intro a f
    funext u
    simp only [eval,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _
  bound := by
    intro f b _ hf u
    simpa only [sub_zero] using W.estimate f u (c:=0) (e:=b) (fun a _ => by simpa only [sub_zero] using hf a)

end

section
variable [TopologicalSpace I] [CompactSpace I] [Nonempty I] (R : I → I → Prop)

theorem sample_stage (F : Finset (TestVec R)) {e : ℝ} (he : 0 < e) :
    ∃ P : Stage (fiber R), ∀ f ∈ F, ∀ u, |P.P f.val u - f.val u| ≤ e := by
  obtain ⟨G,hG⟩ := site_cover R F he
  let w := site R F e
  let m (u : I) := ∑ a ∈ G, w a u
  have hm : ∀ u, 0 < m u := hG
  have mem (a : I) : (fiber R).V (w a) := site_mem R F e a
  have hc : Continuous m := continuous_finsetSum _ fun a _ => (mem a).1
  have hv : Invar R m := fun u v h => Finset.sum_congr rfl fun a _ => (mem a).2 u v h
  have hq (a : I) : (fiber R).V (fun u => w a u / m u) := by
    refine ⟨(mem a).1.div hc (fun u => (hm u).ne'),fun u v h => ?_⟩
    simp only [(mem a).2 u v h,hv u v h]
  have hw (a u : I) : 0 ≤ w a u := le_max_right _ _
  have ht (u : I) : ∑ a ∈ G, w a u / m u = 1 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    exact div_self (hm u).ne'
  let W : Weights R := ⟨G,fun a u => w a u / m u,hq,fun a u => div_nonneg (hw a u) (hm u).le,ht⟩
  refine ⟨W.op,fun f hf u => W.estimate f.val u (c:=f.val u) ?_⟩
  intro a ha
  have hap : 0 < w a u := (div_pos_iff_of_pos_right (hm u)).mp ha
  exact (site_near R hf hap).le

end

section
variable [TopologicalSpace I] [CompactSpace I] [Nonempty I] (R : I → I → Prop)

theorem sampling : ∃ U : Ultrafilter (Stage (fiber R)), Fixes U := by
  let J := Finset (TestVec R) × ℕ
  let P (j : J) := (sample_stage R j.1 (slack_pos j.2)).choose
  let U := Ultrafilter.of (atTop : Filter J)
  refine ⟨U.map P,fun f hf e he => ?_⟩
  rw [Ultrafilter.coe_map,eventually_map]
  obtain ⟨n,hn⟩ := eventually_atTop.1 (slack_tends.eventually (gt_mem_nhds he))
  let g : TestVec R := ⟨f,hf⟩
  apply Eventually.filter_mono (Ultrafilter.of_le (atTop : Filter J))
  filter_upwards [eventually_ge_atTop (({g},n):J)] with j hj
  have hg : g ∈ j.1 := (show ({g} : Finset _) ⊆ j.1 from hj.1) (Finset.mem_singleton_self g)
  intro u
  exact ((sample_stage R j.1 (slack_pos j.2)).choose_spec g hg u).trans (hn j.2 hj.2).le

end

end Rabi
end

/-!
## Weak convergence of bounded families in c₀

On a bounded set, convergence of coordinates to an element of c₀ implies
weak convergence. We prove this directly using a nearly maximizing vector
for a bounded functional. Compactness follows by extending to ultrafilters.
-/

noncomputable section
namespace Rabi
open Classical Filter Topology
variable {I : Type}

theorem compact_of_ul {X Y : Type} [TopologicalSpace Y] [T3Space Y] (f : X → Y)
    (lim : ∀ U : Ultrafilter X, ∃ y, Tendsto f (U : Filter X) (𝓝 y)) :
    IsCompact (closure (Set.range f)) := by
  have h (b : Ultrafilter X) : ∃ y, Tendsto f (comap pure (𝓝 b)) (𝓝 y) := by
    obtain ⟨y,h⟩ := lim b
    exact ⟨y,h.mono_left (ultrafilter_comap_pure_nhds b)⟩
  have hc : Continuous (Ultrafilter.extend f) := by
    let _ : TopologicalSpace X := ⊥
    exact isDenseInducing_pure.continuous_extend h
  have hk := isCompact_range hc
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hk.isClosed
  rintro _ ⟨x,rfl⟩
  exact ⟨pure x,ultrafilter_extend_pure f x⟩

open ZeroAtInfty

abbrev NullSeq := C₀(ℕ, ℝ)

theorem nsBound (x : NullSeq) (t : ℕ) : |x t| ≤ ‖x‖ := by
  exact x.toBCF.norm_coe_le_norm t

theorem nsNorm (x : NullSeq) {b : ℝ} (hb : 0 ≤ b) (hx : ∀ t, |x t| ≤ b) :
    ‖x‖ ≤ b := by
  exact (BoundedContinuousFunction.norm_le (f:=x.toBCF) hb).mpr hx

theorem nsPair {J : Type} {L : Filter J} {h : J → NullSeq}
    {b : ℝ} (hb : 0 ≤ b) (bdd : ∀ j t, |h j t| ≤ b)
    (co : ∀ t, Tendsto (fun j => h j t) L (𝓝 0))
    (z : NullSeq) (hz : ‖z‖ < b + 1) :
    ∀ᶠ j in L, ‖z + h j‖ < b + 1 ∧ ‖z - h j‖ < b + 1 := by
  obtain ⟨d,hd,hd'⟩ := exists_between (max_lt (show b < b + 1 by linarith) hz)
  obtain ⟨hdb,hdz⟩ := max_lt_iff.mp hd
  have ht : Tendsto z atTop (𝓝 0) := by
    rw [← cocompact_eq_atTop]
    exact zero_at_infty z
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ht (d-b) (sub_pos.mpr hdb))
  have small : ∀ᶠ j in L, ∀ t ∈ Finset.range N, |h j t| < d - ‖z‖ := by
    apply (Finset.eventually_all _).mpr
    intro t _
    simpa only [Real.dist_eq,sub_zero] using Metric.tendsto_nhds.mp (co t) (d-‖z‖) (sub_pos.mpr hdz)
  filter_upwards [small] with j hj
  have bnd (t : ℕ) : |z t| + |h j t| ≤ d := by
    rcases lt_or_ge t N with ht|ht
    · have h₀ := hj t (Finset.mem_range.mpr ht)
      linarith [nsBound z t]
    · have h₀ := hN t ht
      rw [Real.dist_eq,sub_zero] at h₀
      linarith [bdd j t]
  have dp := hb.trans hdb.le
  constructor
  · exact lt_of_le_of_lt (nsNorm _ dp (fun t => (abs_add_le (z t) (h j t)).trans (bnd t))) hd'
  · exact lt_of_le_of_lt (nsNorm _ dp (fun t => (abs_sub (z t) (h j t)).trans (bnd t))) hd'

theorem nsDual {J : Type} {L : Filter J} {h : J → NullSeq}
    {b : ℝ} (hb : 0 ≤ b) (bdd : ∀ j t, |h j t| ≤ b)
    (co : ∀ t, Tendsto (fun j => h j t) L (𝓝 0)) (φ : NullSeq →L[ℝ] ℝ) :
    Tendsto (fun j => φ (h j)) L (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  let S : Set ℝ := {x | ∃ z : NullSeq, ‖z‖ < b + 1 ∧ φ z = x}
  have hne : S.Nonempty := ⟨φ 0,0,by simp only [norm_zero]; linarith,rfl⟩
  have hs : BddAbove S := by
    refine ⟨‖φ‖ * (b + 1),?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (le_abs_self _).trans ((φ.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz.le (norm_nonneg _)))
  obtain ⟨_,⟨z,hz,rfl⟩,hl⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) he)
  filter_upwards [nsPair hb bdd co z hz] with j hj
  have hp := le_csSup hs (show φ (z + h j) ∈ S from ⟨_,hj.1,rfl⟩)
  have hm := le_csSup hs (show φ (z - h j) ∈ S from ⟨_,hj.2,rfl⟩)
  rw [map_add] at hp
  rw [map_sub] at hm
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith

theorem nsWeak {J : Type} {L : Filter J} {g : J → NullSeq} {x : NullSeq}
    {b : ℝ} (hb : 0 ≤ b) (bdd : ∀ j t, |g j t| ≤ b)
    (co : ∀ t, Tendsto (fun j => g j t) L (𝓝 (x t))) :
    Tendsto (fun j => toWeakSpace ℝ NullSeq (g j)) L (𝓝 (toWeakSpace ℝ NullSeq x)) := by
  apply (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ NullSeq).flip (separatingDual_iff_injective.mp inferInstance)).mpr
  intro φ
  change Tendsto (fun j => φ (g j)) L (𝓝 (φ x))
  let h (j : J) := g j - x
  have lim (t : ℕ) : Tendsto (fun j => h j t) L (𝓝 0) := by
    change Tendsto (fun j => g j t - x t) L (𝓝 0)
    simpa only [sub_self] using (co t).sub (tendsto_const_nhds (x:=x t))
  have bd (j : J) (t : ℕ) : |h j t| ≤ b + ‖x‖ := (abs_sub (g j t) (x t)).trans (add_le_add (bdd j t) (nsBound x t))
  have hu := nsDual (add_nonneg hb (norm_nonneg x)) bd lim φ
  simpa only [h,map_sub,sub_add_cancel,zero_add] using hu.add (tendsto_const_nhds (x:=φ x))

theorem nsCompact {J : Type} (g : J → NullSeq)
    {b : ℝ} (hb : 0 ≤ b) (bdd : ∀ j t, |g j t| ≤ b)
    (co : ∀ W : Ultrafilter J, Tendsto (fun t => ul W (fun j => g j t)) atTop (𝓝 0)) :
    IsCompact (closure (Set.range fun j => toWeakSpace ℝ NullSeq (g j))) := by
  apply compact_of_ul
  intro W
  let x : NullSeq := ⟨⟨fun t => ul W (fun j => g j t),continuous_of_discreteTopology⟩,by
      rw [cocompact_eq_atTop]
      exact co W⟩
  exact ⟨_,nsWeak (x:=x) hb bdd (fun t => ul_spec W (c:=b) fun j => bdd j t)⟩

end Rabi
end

/-!
## The closed subspace and the geometry of the cube

Each label is a sequence in the real unit ball. A point of the cube gives
a number in [−1,1] to every label. The poles are evaluations at indices.
Near any point we can realize the difference of two sufficiently close
poles by perturbing the point in opposite directions.
-/

noncomputable section
namespace Rabi
open Classical Filter Topology
variable {I : Type}

abbrev Segment := Set.Icc (-1 : ℝ) 1
abbrev Labels := ℕ → Segment
abbrev Box := Labels → Segment

def seg (x : ℝ) (hx : |x| ≤ 1) : Segment := ⟨x,abs_le.mp hx⟩

theorem seg_le (x : Segment) : |x.val| ≤ 1 := abs_le.mpr x.property

instance segmentNE : Nonempty Segment := ⟨seg 0 (by simp)⟩

def pole (i : ℕ) : Box := fun a => a i

def anti (i : ℕ) : Box := fun a => seg (-(a i).val) (by rw [abs_neg]; exact seg_le _)

def Gap (u v : Box) (i j : ℕ) : Prop :=
  ∀ a : Labels, (u a).val - (v a).val = (a i).val - (a j).val

def Related (u v : Box) : Prop :=
  (∃ i, u = pole i ∧ v = anti i) ∨ ∃ i j, Gap u v i j

def obs (f : Box → ℝ) (i : ℕ) : ℝ :=
  (f (pole i) - f (anti i)) / 2

def Preserves (f : Box → ℝ) : Prop :=
  ∀ u v i j, Gap u v i j → f u - f v = obs f i - obs f j

def Admits (f : Box → ℝ) : Prop := Continuous f ∧ Preserves f

theorem obs_add (f g : Box → ℝ) : obs (f + g) = obs f + obs g := by
  ext i
  simp only [obs,Pi.add_apply]
  ring

theorem obs_scale (a : ℝ) (f : Box → ℝ) : obs (a • f) = a • obs f := by
  ext i
  simp only [obs,Pi.smul_apply,smul_eq_mul]
  ring

theorem admit_add {f g : Box → ℝ} (hf : Admits f) (hg : Admits g) :
    Admits (f + g) := by
  refine ⟨hf.1.add hg.1,?_⟩
  intro u v i j hp
  simp only [obs_add,Pi.add_apply]
  linarith [hf.2 u v i j hp,hg.2 u v i j hp]

theorem admit_scale (a : ℝ) {f : Box → ℝ} (hf : Admits f) :
    Admits (a • f) := by
  refine ⟨continuous_const.mul hf.1,?_⟩
  intro u v i j hp
  simp only [obs_scale,Pi.smul_apply,smul_eq_mul,← mul_sub,hf.2 u v i j hp]

theorem ker_obs (f : Box → ℝ) :
    (fiber Related).V f ↔ Admits f ∧ obs f = 0 := by
  constructor
  · rintro ⟨hc,hf⟩
    have hz : obs f = 0 := by
      ext i
      simp only [obs,hf _ _ (.inl ⟨i,rfl,rfl⟩),sub_self,zero_div,Pi.zero_apply]
    refine ⟨⟨hc,?_⟩,hz⟩
    intro u v i j hp
    simp only [hf u v (.inr ⟨i,j,hp⟩),hz,Pi.zero_apply,sub_self]
  · rintro ⟨⟨hc,hp⟩,hz⟩
    refine ⟨hc,?_⟩
    rintro u v (⟨i,rfl,rfl⟩|⟨i,j,h⟩)
    · have hu := congrFun hz i
      simp only [obs,Pi.zero_apply] at hu
      linarith
    · have hu := hp u v i j h
      simp only [hz,Pi.zero_apply,sub_self] at hu
      exact sub_eq_zero.mp hu

theorem obs_bound {f : Box → ℝ} {b : ℝ} (h : ∀ u, |f u| ≤ b) (i : ℕ) :
    |obs f i| ≤ b := by
  unfold obs
  rw [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith [abs_sub (f (pole i)) (f (anti i)),h (pole i),h (anti i)]

def labelFn (a : Labels) (u : Box) : ℝ := (u a).val

theorem obs_label (a : Labels) (i : ℕ) : obs (labelFn a) i = (a i).val := by
  change ((a i).val - (-(a i).val))/2 = _
  ring

theorem admit_label (a : Labels) : Admits (labelFn a) := by
  refine ⟨continuous_subtype_val.comp (continuous_apply a),?_⟩
  intro u v i j hp
  rw [obs_label,obs_label]
  exact hp a

theorem obs_onto {x : ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hx : ∀ j, |x j| ≤ b) :
    ∃ f, Admits f ∧ obs f = x ∧ ∀ u, |f u| ≤ b := by
  rcases hb.eq_or_lt with h|h
  · subst b
    refine ⟨0,⟨continuous_const,?_⟩,?_,?_⟩
    · intro u v i j _
      simp [obs]
    · ext i
      simp [obs,abs_nonpos_iff.mp (hx i)]
    · simp
  let a : Labels := fun i => seg (x i/b) (by
      rw [abs_div,abs_of_pos h,div_le_iff₀ h,one_mul]
      exact hx i)
  refine ⟨b • labelFn a,admit_scale b (admit_label a),?_,?_⟩
  · ext i
    rw [obs_scale,Pi.smul_apply,smul_eq_mul,obs_label]
    exact mul_div_cancel₀ _ h.ne'
  · intro u
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos h]
    exact mul_le_of_le_one_right h.le (seg_le _)

def extension : Ext (fiber Related) where
  V := Admits
  bdd := fun {_} h => cBound h.1
  add := admit_add
  scale := admit_scale
  q := obs
  qadd := fun _ _ => obs_add _ _
  qscale := fun a {f} _ => obs_scale a f
  kernel := ker_obs
  contraction := fun _ _ h => obs_bound h
  onto := obs_onto

def model : Submodule ℝ C(Box, ℝ) where
  carrier := {f | Preserves f}
  zero_mem' := by
    intro u v i j hp
    simp [obs]
  add_mem' := fun {f g} hf hg =>
    (admit_add (f:=f) (g:=g) ⟨f.continuous,hf⟩ ⟨g.continuous,hg⟩).2
  smul_mem' := fun a f hf => (admit_scale a (f:=f) ⟨f.continuous,hf⟩).2

abbrev ExampleSpace := ↥model

theorem model_closed : IsClosed (model : Set C(Box, ℝ)) := by
  change IsClosed {f : C(Box, ℝ) | ∀ u v i j, Gap u v i j → f u - f v = obs f i - obs f j}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  have he (w : Box) : Continuous (fun f : C(Box, ℝ) => f w) := continuous_eval_const w
  have ho (k : ℕ) : Continuous (fun f : C(Box, ℝ) => obs f k) :=
    ((he (pole k)).sub (he (anti k))).div_const 2
  exact isClosed_eq ((he u).sub (he v)) ((ho i).sub (ho j))

instance complete_model : CompleteSpace ExampleSpace :=
  model_closed.completeSpace_coe

def atBox (x : ExampleSpace) : Box → ℝ := x.val

theorem at_mem (x : ExampleSpace) : Admits (atBox x) :=
  ⟨x.val.continuous,x.property⟩

def asModel (f : Box → ℝ) (h : Admits f) : ExampleSpace :=
  ⟨⟨f,h.1⟩, h.2⟩

theorem at_bound (x : ExampleSpace) (t : Box) : |atBox x t| ≤ ‖x‖ :=
  x.val.norm_coe_le_norm t

theorem modNorm (x : ExampleSpace) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t, |atBox x t| ≤ b) : ‖x‖ ≤ b :=
  (x.val.norm_le hb).mpr h

def coord (t : Box) : ExampleSpace →L[ℝ] ℝ where
  toFun x := atBox x t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_eval_const t).comp continuous_subtype_val

theorem coord_apply (t : Box) (x : ExampleSpace) : coord t x = atBox x t := rfl

theorem at_sum (x : ℕ → ExampleSpace) (F : Finset ℕ) (t : Box) :
    atBox (∑ i ∈ F, x i) t = ∑ i ∈ F, atBox (x i) t :=
  map_sum (coord t) x F

def halfGap (x y : Segment) : ℝ := (x.val - y.val) / 2

theorem halfGap_bound (x y : Segment) : |halfGap x y| ≤ 1 := by
  unfold halfGap
  rw [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith [abs_sub x.val y.val,seg_le x,seg_le y]

def adjust (w x y : Segment) : Segment :=
  seg ((1 - |halfGap x y|) * w.val + halfGap x y) (by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (halfGap_bound x y))]
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr (halfGap_bound x y)) (seg_le w)])

def shiftTo (w : Box) (c : Box × Box) : Box :=
  fun a => adjust (w a) (c.1 a) (c.2 a)

theorem shift_same (w x : Box) : shiftTo w (x,x) = w := by
  funext a
  apply Subtype.ext
  simp [shiftTo,adjust,seg,halfGap]

theorem shift_cont (w : Box) : Continuous (shiftTo w) := by
  apply continuous_pi
  intro a
  apply Continuous.subtype_mk
  have d : Continuous (fun c : Box × Box => halfGap (c.1 a) (c.2 a)) := by
    have h : Continuous (fun x : Box => (x a).val) := continuous_subtype_val.comp (continuous_apply a)
    exact ((h.comp continuous_fst).sub (h.comp continuous_snd)).div_const 2
  exact ((continuous_const.sub d.abs).mul continuous_const).add d

theorem shift_gap (w : Box) (i j : ℕ) :
    Gap (shiftTo w (pole i,pole j)) (shiftTo w (pole j,pole i)) i j := by
  intro a
  simp only [shiftTo,adjust,seg,halfGap,pole,abs_div,abs_sub_comm (a j).val (a i).val]
  ring

theorem near_gap {w : Box} {U : Set Box} (hu : U ∈ 𝓝 w) :
    ∃ F : Finset ℕ, ∀ i : ℕ, ∃ j ∈ F, ∃ u ∈ U, ∃ v ∈ U, Gap u v i j := by
  have loc (x : Box) : ∃ V ∈ 𝓝 x, ∀ a ∈ V, ∀ b ∈ V, shiftTo w (a,b) ∈ U := by
    have h : (shiftTo w) ⁻¹' U ∈ 𝓝 (x,x) :=
      (shift_cont w).continuousAt.preimage_mem_nhds (by rw [shift_same]; exact hu)
    rw [nhds_prod_eq,mem_prod_self_iff] at h
    obtain ⟨V,hV,hp⟩ := h
    exact ⟨V,hV,fun a ha b hb => hp ⟨ha,hb⟩⟩
  choose V hv hs using loc
  obtain ⟨G,hG⟩ := finite_cover_nhds hv
  have rep (x : Box) : ∃ j : ℕ, ∀ i, pole i ∈ V x → pole j ∈ V x := by
    by_cases h : ∃ i, pole i ∈ V x
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun _ _ => hj⟩
    · exact ⟨0,fun i hi => (h ⟨i,hi⟩).elim⟩
  choose J hj using rep
  refine ⟨G.image J,fun i => ?_⟩
  obtain ⟨x,hx,hi⟩ := Set.mem_iUnion₂.mp (show pole i ∈ ⋃ x ∈ G, V x by rw [hG]; exact Set.mem_univ _)
  have hj' := hj x i hi
  exact ⟨J x,Finset.mem_image_of_mem J hx,_,hs x _ hi _ hj',_,hs x _ hj' _ hi,shift_gap w i (J x)⟩

end Rabi
end

/-!
## Unconditionally converging operators into c₀

Choosing signs in finite sums gives a weakly unconditionally Cauchy
series whenever the pointwise absolute sum is bounded. Apply the limit
test on the kernel, then the extension argument and weak compactness.
-/

noncomputable section
namespace Rabi
open Classical Filter Topology
variable {I : Type}

theorem wuBudget (x : ℕ → ExampleSpace) (h : Budget (fun i => atBox (x i)))
    (φ : ExampleSpace →L[ℝ] ℝ) : Summable (fun i => |φ (x i)|) := by
  obtain ⟨c,hc,hb⟩ := ContinuousLinearMap.bound (E:=ExampleSpace) (F:=ℝ) (σ₁₂:=RingHom.id ℝ) φ
  apply summable_of_sum_le (c:=c) (fun i => abs_nonneg _)
  intro F
  let s (i : ℕ) : ℝ := if 0 ≤ φ (x i) then 1 else -1
  have hφ (i : ℕ) : φ (s i • x i) = |φ (x i)| := by
    rw [map_smul,smul_eq_mul]
    unfold s
    split
    · rw [one_mul,abs_of_nonneg (by assumption)]
    · rw [neg_one_mul,abs_of_neg (by linarith)]
  have ha (i : ℕ) (t : Box) : |atBox (s i • x i) t| = |atBox (x i) t| := by
    change |s i * atBox (x i) t| = _
    simp only [abs_mul]
    unfold s
    split <;> simp
  let w (i : ℕ) := s i • x i
  have hw : ‖∑ i ∈ F, w i‖ ≤ 1 := by
    apply modNorm _ zero_le_one
    intro t
    rw [at_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa only [w,ha] using h t F
  simp_rw [← hφ]
  rw [← map_sum]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact (hb _).trans (mul_le_of_le_one_right hc.le hw)

def UC {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : ExampleSpace →L[ℝ] Y) : Prop :=
  ∀ x : ℕ → ExampleSpace,
    (∀ φ : ExampleSpace →L[ℝ] ℝ, Summable (fun i => |φ (x i)|)) →
      Summable fun i => T (x i)

def realise (f : Box → ℝ) : ExampleSpace :=
  if h : Admits f then asModel f h else 0

theorem realise_val {f : Box → ℝ} (hf : Admits f) :
    atBox (realise f) = f := by
  rw [realise,dif_pos hf]
  rfl

theorem at_inj : Function.Injective atBox := by
  intro x y h
  apply Subtype.ext
  exact DFunLike.coe_injective h

theorem realise_add {f g : Box → ℝ} (hf : Admits f) (hg : Admits g) :
    realise (f + g) = realise f + realise g := by
  apply at_inj
  change atBox (realise (f + g)) = atBox (realise f) + atBox (realise g)
  rw [realise_val (admit_add hf hg),realise_val hf,realise_val hg]

theorem realise_scale (a : ℝ) {f : Box → ℝ} (hf : Admits f) :
    realise (a • f) = a • realise f := by
  apply at_inj
  change atBox (realise (a • f)) = a • atBox (realise f)
  rw [realise_val (admit_scale a hf),realise_val hf]

theorem realise_at (x : ExampleSpace) : realise (atBox x) = x :=
  at_inj (realise_val (at_mem x))

theorem linear_bound {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (f : E → F)
    (h : Continuous f) (g : IsLinearMap ℝ f) :
    ∃ b : ℝ, 0 < b ∧ ∀ x, ‖f x‖ ≤ b * ‖x‖ :=
  (⟨g.mk' _, h⟩ : E →L[ℝ] F).bound

theorem has_cost (T : ExampleSpace →L[ℝ] NullSeq) :
    ∃ b : ℝ, 0 < b ∧ ∀ x, ‖T x‖ ≤ b * ‖x‖ :=
  linear_bound (E:=ExampleSpace) (F:=NullSeq) T T.continuous ⟨map_add T, map_smul T⟩

def outCost (T : ExampleSpace →L[ℝ] NullSeq) : ℝ := Classical.choose (has_cost T)

theorem outPos (T : ExampleSpace →L[ℝ] NullSeq) : 0 < outCost T :=
  (Classical.choose_spec (has_cost T)).1

theorem outNorm (T : ExampleSpace →L[ℝ] NullSeq) (x : ExampleSpace) :
    ‖T x‖ ≤ outCost T * ‖x‖ := (Classical.choose_spec (has_cost T)).2 x

theorem out_bd (T : ExampleSpace →L[ℝ] NullSeq) (i : ℕ) {f : Box → ℝ} {b : ℝ}
    (h : Admits f) (hb : 0 ≤ b) (hf : ∀ u, |f u| ≤ b) :
    |T (realise f) i| ≤ outCost T * b := by
  apply (nsBound _ _).trans
  apply (outNorm T _).trans
  apply mul_le_mul_of_nonneg_left _ (outPos T).le
  exact modNorm _ hb (by rwa [realise_val h])

def asOut (T : ExampleSpace →L[ℝ] NullSeq) : Output extension where
  val i f := T (realise f) i
  add := by
    intro i f g hf hg
    rw [realise_add hf hg,map_add]
    rfl
  scale := by
    intro i a f hf
    rw [realise_scale a hf,map_smul]
    rfl
  C := outCost T
  pos := outPos T
  bound := out_bd T
  tends := by
    intro f _
    rw [← cocompact_eq_atTop]
    exact zero_at_infty (T (realise f))

theorem out_good (T : ExampleSpace →L[ℝ] NullSeq) (hT : UC T) :
    (asOut T).rows.Good := by
  apply Rows.test
  intro f hf hb e he hv
  let x (i : ℕ) := realise (f i)
  have hx (i : ℕ) : atBox (x i) = f i :=
    realise_val (extension.incl (hf i))
  have hh : Budget (fun i => atBox (x i)) := by
    simpa only [hx] using hb
  have h := (hT x (wuBudget x hh)).tendsto_atTop_zero
  obtain ⟨j,hj⟩ := (h.eventually (Metric.ball_mem_nhds _ he)).exists
  obtain ⟨i,_,hi⟩ := hv j
  rw [dist_zero_right] at hj
  change e < T (x j) i at hi
  exact (hi.trans_le ((le_abs_self _).trans (nsBound _ _))).not_ge hj.le

theorem out_compact (T : ExampleSpace →L[ℝ] NullSeq) (hT : UC T) :
    IsCompact (closure (toWeakSpace ℝ NullSeq '' (T '' Metric.closedBall (0 : ExampleSpace) 1))) := by
  let J := ↥(Metric.closedBall (0 : ExampleSpace) 1)
  let x (j : J) := j.val
  have hx (j : J) : ‖x j‖ ≤ 1 := by
    have h : dist (x j) (0 : ExampleSpace) ≤ 1 := j.property
    rw [dist_zero_right] at h
    exact h
  have eq : (toWeakSpace ℝ NullSeq '' (T '' Metric.closedBall (0 : ExampleSpace) 1)) =
      Set.range (fun j : J => toWeakSpace ℝ NullSeq (T (x j))) := by
    ext u
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨_,⟨x j,j.property,rfl⟩,rfl⟩
  rw [eq]
  apply nsCompact (fun j => T (x j)) (outPos T).le
  · intro j t
    exact (nsBound _ _).trans ((outNorm T _).trans (mul_le_of_le_one_right (outPos T).le (hx j)))
  intro W
  obtain ⟨U,hU⟩ := sampling Related
  have h := (asOut T).compact hU (out_good T hT) W zero_le_one
      (f:=fun j => atBox (x j)) (fun j => at_mem (x j))
      (fun j u => (at_bound _ u).trans (hx j))
  simpa only [asOut,realise_at] using h

end Rabi
end

/-!
## An unconditionally converging quotient onto ℓ∞

For every tolerance Baire gives a nonempty open set where a common finite
set controls the tails. The difference relations reduce the remaining
estimates to finitely many poles.
-/

noncomputable section
namespace Rabi
open Classical Filter Topology
variable {I : Type}

abbrev Large := lp (fun _ : ℕ => ℝ) ⊤

theorem large_bound (x : Large) (i : ℕ) : |x i| ≤ ‖x‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero x i

def vector (x : ℕ → ℝ) {b : ℝ} (h : ∀ i, |x i| ≤ b) : Large :=
  ⟨x,memℓp_infty ⟨b,Set.forall_mem_range.mpr h⟩⟩

def readout (x : ExampleSpace) : Large :=
  vector (obs (atBox x)) (obs_bound (at_bound x))

theorem readout_val (x : ExampleSpace) (i : ℕ) : readout x i = obs (atBox x) i := rfl

theorem readout_add (x y : ExampleSpace) : readout (x+y) = readout x + readout y := by
  apply lp.ext
  exact obs_add (atBox x) (atBox y)

theorem readout_scale (a : ℝ) (x : ExampleSpace) : readout (a • x) = a • readout x := by
  apply lp.ext
  exact obs_scale a (atBox x)

def Qlinear : ExampleSpace →ₗ[ℝ] Large where
  toFun := readout
  map_add' := readout_add
  map_smul' := readout_scale

theorem Qlin_bd (x : ExampleSpace) : ‖Qlinear x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  apply lp.norm_le_of_forall_le (norm_nonneg x)
  exact obs_bound (at_bound x)

def project : ExampleSpace →L[ℝ] Large := Qlinear.mkContinuous 1 Qlin_bd

theorem project_val (x : ExampleSpace) (i : ℕ) : project x i = obs (atBox x) i := rfl

theorem project_onto (y : Large) (h : ‖y‖ ≤ 1) :
    y ∈ project '' Metric.closedBall (0 : ExampleSpace) 1 := by
  obtain ⟨f,hf,he,hb⟩ := obs_onto (x:=fun i => y i) zero_le_one (fun i => (large_bound y i).trans h)
  refine ⟨asModel f hf,?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact modNorm _ zero_le_one hb
  exact lp.ext he

def tailSet (x : ℕ → ExampleSpace) (e : ℝ) (F : Finset ℕ) : Set Box :=
  {u | ∀ T : Finset ℕ, Disjoint T F → |atBox (∑ j ∈ T, x j) u| ≤ e}

theorem tail_closed (x : ℕ → ExampleSpace) (e : ℝ) (F : Finset ℕ) :
    IsClosed (tailSet x e F) := by
  unfold tailSet
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun T => isClosed_iInter fun _ => ?_
  exact isClosed_le (at_mem (∑ j ∈ T, x j)).1.abs continuous_const

def WeakSum (x : ℕ → ExampleSpace) : Prop :=
  ∀ φ : ExampleSpace →L[ℝ] ℝ, Summable (fun i => |φ (x i)|)

theorem tail_hit {x : ℕ → ExampleSpace} (h : WeakSum x) {e : ℝ} (he : 0 < e) (u : Box) :
    ∃ F : Finset ℕ, u ∈ tailSet x e F := by
  obtain ⟨F,hF⟩ := summable_iff_vanishing_norm.mp (h (coord u)) e he
  refine ⟨F,?_⟩
  intro T ht
  rw [at_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hb := hF T ht
  simp only [Real.norm_eq_abs,coord_apply] at hb
  exact (le_abs_self _).trans hb.le

theorem tail_cover {x : ℕ → ExampleSpace} (h : WeakSum x) {e : ℝ} (he : 0 < e) :
    ∃ F : Finset ℕ, ∃ S : Finset ℕ, ∀ i : ℕ, ∃ j ∈ S,
      ∃ u ∈ tailSet x e F, ∃ v ∈ tailSet x e F, Gap u v i j := by
  have hU : ⋃ F, tailSet x e F = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    exact Set.mem_iUnion.mpr (tail_hit h he u)
  obtain ⟨F,w,hw⟩ := nonempty_interior_of_iUnion_of_closed (tail_closed x e) hU
  exact ⟨F,near_gap (mem_interior_iff_mem_nhds.mp hw)⟩

theorem tail_sample {x : ℕ → ExampleSpace} (h : WeakSum x) {e : ℝ} (he : 0 < e) (S : Finset ℕ) :
    ∃ F : Finset ℕ, ∀ T, Disjoint T F → ∀ j ∈ S, |obs (atBox (∑ k ∈ T, x k)) j| ≤ e := by
  choose P hP using tail_hit h he
  let F (j : ℕ) := P (pole j) ∪ P (anti j)
  refine ⟨S.biUnion F,?_⟩
  intro T hT j hj
  have hd : Disjoint T (P (pole j) ∪ P (anti j)) :=
    hT.mono_right (Finset.subset_biUnion_of_mem F hj)
  obtain ⟨ha,hb⟩ := Finset.disjoint_union_right.mp hd
  have hu := hP (pole j) T ha
  have hv := hP (anti j) T hb
  unfold obs
  rw [abs_div,abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  linarith [abs_sub (atBox (∑ k ∈ T, x k) (pole j)) (atBox (∑ k ∈ T, x k) (anti j))]

theorem project_uc : UC project := by
  intro x h
  apply summable_iff_vanishing_norm.mpr
  intro ε hε
  let e := ε/4
  have he : 0 < e := by unfold e; linarith
  obtain ⟨F,S,hS⟩ := tail_cover h he
  obtain ⟨P,hP⟩ := tail_sample h he S
  refine ⟨F ∪ P,?_⟩
  intro T hT
  obtain ⟨ha,hb⟩ := Finset.disjoint_union_right.mp hT
  rw [← map_sum]
  refine lt_of_le_of_lt (b := 3*e) ?_ (by unfold e; linarith)
  apply lp.norm_le_of_forall_le (by positivity)
  intro i
  rw [Real.norm_eq_abs,project_val]
  obtain ⟨j,hj,u,hu,v,hv,hg⟩ := hS i
  have hr := (at_mem (∑ k ∈ T, x k)).2 u v i j hg
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hP T hb j hj)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hu T ha)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (hv T ha)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Rabi
end

/-!
## Failure of weak compactness

Every coordinate of a putative weak limit along a free ultrafilter
equals one. Evaluation along the same ultrafilter is a bounded linear
functional, and at that limit its value must be zero.
-/

noncomputable section
namespace Rabi
open Classical Filter Topology
variable {I : Type}

def rowLim (U : Ultrafilter ℕ) (x : Large) : ℝ := ul U (fun i => x i)

theorem rowLim_spec (U : Ultrafilter ℕ) (x : Large) :
    Tendsto (fun i => x i) (U : Filter ℕ) (𝓝 (rowLim U x)) :=
  ul_spec U (large_bound x)

theorem rowLim_bd (U : Ultrafilter ℕ) (x : Large) : ‖rowLim U x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul,Real.norm_eq_abs]
  exact le_of_tendsto (rowLim_spec U x).abs (Eventually.of_forall (large_bound x))

def rowLinear (U : Ultrafilter ℕ) : Large →ₗ[ℝ] ℝ where
  toFun := rowLim U
  map_add' x y := tendsto_nhds_unique (rowLim_spec U (x+y))
    ((rowLim_spec U x).add (rowLim_spec U y))
  map_smul' a x := tendsto_nhds_unique (rowLim_spec U (a • x))
    ((rowLim_spec U x).const_mul a)

def rowCLM (U : Ultrafilter ℕ) : Large →L[ℝ] ℝ :=
  (rowLinear U).mkContinuous 1 (rowLim_bd U)

theorem row_limit {U : Ultrafilter ℕ} (h : ↑U ≤ (atTop : Filter ℕ))
    {x : Large} {a : ℝ} (hx : ∀ᶠ i in atTop, x i = a) : rowCLM U x = a := by
  apply tendsto_nhds_unique (rowLim_spec U x)
  apply Tendsto.mono_left _ h
  exact tendsto_const_nhds.congr' (hx.mono fun _ hi => hi.symm)

def initial (n i : ℕ) : ℝ := if i ≤ n then 1 else 0

theorem initial_bd (n i : ℕ) : |initial n i| ≤ 1 := by
  unfold initial
  split <;> simp

def truncVec (n : ℕ) : Large := vector (initial n) (initial_bd n)

theorem trunc_bd (n : ℕ) : ‖truncVec n‖ ≤ 1 :=
  lp.norm_le_of_forall_le zero_le_one (initial_bd n)

theorem trunc_lim (n : ℕ) {U : Ultrafilter ℕ} (h : ↑U ≤ (atTop : Filter ℕ)) :
    rowCLM U (truncVec n) = 0 := by
  apply row_limit h
  filter_upwards [eventually_gt_atTop n] with i hi
  exact if_neg (not_le.mpr hi)

theorem weak_subnet {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : Set (WeakSpace ℝ Y)} (hs : IsCompact s) (f : ℕ → Y)
    (hf : ∀ n, toWeakSpace ℝ Y (f n) ∈ s) (U : Ultrafilter ℕ) :
    ∃ x : Y, ∀ φ : Y →L[ℝ] ℝ, Tendsto (fun n => φ (f n)) (U : Filter ℕ) (𝓝 (φ x)) := by
  let g (n : ℕ) := toWeakSpace ℝ Y (f n)
  have hm : ↑(U.map g) ≤ 𝓟 s := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact Eventually.of_forall hf
  obtain ⟨y,_,hy⟩ := hs.ultrafilter_le_nhds _ hm
  obtain ⟨x,rfl⟩ := (toWeakSpace ℝ Y).surjective y
  rw [Ultrafilter.coe_map] at hy
  have ht : Tendsto g (U : Filter ℕ) (𝓝 (toWeakSpace ℝ Y x)) := hy
  refine ⟨x,?_⟩
  intro φ
  exact ((WeakBilin.eval_continuous (topDualPairing ℝ Y).flip φ).tendsto _).comp ht

theorem project_not_weak :
    ¬ IsCompact (closure (toWeakSpace ℝ Large '' (project '' Metric.closedBall (0 : ExampleSpace) 1))) := by
  intro h
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : ↑U ≤ (atTop : Filter ℕ) := Ultrafilter.of_le _
  obtain ⟨x,hx⟩ := weak_subnet h truncVec
      (fun n => subset_closure ⟨_,project_onto _ (trunc_bd n),rfl⟩) U
  have h1 (i : ℕ) : x i = 1 := by
    have lim := hx (lp.evalCLM ℝ (fun _ : ℕ => ℝ) ⊤ i)
    change Tendsto (fun n => truncVec n i) (U : Filter ℕ) (𝓝 (x i)) at lim
    apply tendsto_nhds_unique lim
    apply Tendsto.mono_left _ hu
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (if_pos hn).symm
  have hx1 := row_limit hu (x:=x) (a:=1) (Eventually.of_forall h1)
  have hx0 : rowCLM U x = 0 := by
    apply tendsto_nhds_unique (hx (rowCLM U))
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (trunc_lim n hu).symm)
  exact one_ne_zero (hx1.symm.trans hx0)

end Rabi
end

open Rabi

theorem OMA.solution : type_of% @OMA.S_mo_391112.main := by
  refine ⟨ExampleSpace, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro T h
    exact out_compact T h
  intro hv
  exact project_not_weak (hv project project_uc)
