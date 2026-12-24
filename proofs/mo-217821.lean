import OMAStatements.S_mo_217821

/-!
Source: https://mathoverflow.net/questions/217821
Credit: @Cameron-Lyons (Codex)

Lift arbitrary affine lines, including through any prescribed exceptional
direction, and use Liouville. Prove the interpolation statement for the
infinitesimal calculation. Build the smooth product by scaling a smooth
diffeomorphism of a half-line and lifting the maps and their inverses.
-/

namespace OMA.S_mo_217821
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter
variable {I : Type} [Fintype I]

section Lines
variable {P : Finset (Space I)}

omit [Fintype I] in
lemma over {z : Blow P} (p : ↥P) (h : down z - p.val ≠ 0) :
    Projectivization.mk ℂ (down z - p.val) h = direction z p := z.property p h

omit [Fintype I] in
lemma identify {z w : Blow P} (h : down z = down w)
    (k : ∀ p : ↥P, down z = p.val → direction z p = direction w p) : z = w := by
  refine Subtype.ext (Prod.ext h (funext fun p => ?_))
  change direction z p = direction w p
  by_cases e : down z = p.val
  · exact k p e
  · have hw := sub_ne_zero.mpr (show down w ≠ p.val by rwa [← h])
    rw [← over p (sub_ne_zero.mpr e),← over p hw]
    congr 1
    rw [h]

omit [Fintype I] in
lemma unique_off {z w : Blow P} (h : down z = down w) (e : down z ∉ P) :
    z = w := identify h fun p hp => (e (hp.symm ▸ p.property)).elim

def promote (P : Finset (Space I)) (z : Space I)
    (l : Projectivization ℂ (Space I)) : Blow P :=
  ⟨⟨z,fun p => if hz : z - p.val ≠ 0 then Projectivization.mk ℂ _ hz else l⟩,
    fun _ hp => (dif_pos hp).symm⟩

def line (a v : Space I) (t : ℂ) : Space I := a + t • v

lemma line_diff (a v : Space I) : Differentiable ℂ (line a v) :=
  by unfold line; fun_prop

omit [Fintype I] in
lemma line_injective {a v : Space I} (hv : v ≠ 0) :
    Function.Injective (line a v) := by
  intro s t h
  have hs : s • v = t • v := add_left_cancel h
  exact smul_left_injective ℂ hv hs

def lineLift (P : Finset (Space I)) (a v : Space I) (hv : v ≠ 0)
    (t : ℂ) : Blow P := promote P (line a v t) (Projectivization.mk ℂ v hv)

lemma through (a v : Space I) (hv : v ≠ 0) (p : ↥P) (h : p.val ∈ range (line a v))
    (t : ℂ) : direction (lineLift P a v hv t) p = Projectivization.mk ℂ v hv := by
  obtain ⟨s,hs⟩ := h
  change (if h : line a v t - p.val ≠ 0 then Projectivization.mk ℂ _ h else _) = _
  split
  · apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    exact ⟨t-s,by rw [← hs, line, line, sub_smul,add_sub_add_left_eq_sub]⟩
  · rfl

lemma line_entire (P : Finset (Space I)) (a v : Space I) (hv : v ≠ 0) :
    lifted (lineLift P a v hv) := by
  refine ⟨line_diff a v,?_⟩
  intro p
  by_cases h : p.val ∈ range (line a v)
  · exact ⟨fun _ => v,differentiable_const v,fun t => ⟨hv,(through a v hv p h t).symm⟩⟩
  · refine ⟨fun t => line a v t - p.val,(line_diff a v).sub (differentiable_const _),?_⟩
    intro t
    have hne : down (lineLift P a v hv t) - p.val ≠ 0 :=
      sub_ne_zero.mpr fun e => h ⟨t,e⟩
    exact ⟨hne,over p hne⟩

end Lines

section Liouville
variable {P : Finset (Space I)}

omit [Fintype I] in
lemma unitVector (i : I) : (fun _ : I => (1:ℂ)) ≠ (0 : Space I) := by
  intro e
  exact one_ne_zero (congrFun e i : (1:ℂ) = 0)

lemma pick_direction (i : I) (z : Blow P) :
    ∃ v : Space I, ∃ hv : v ≠ 0, lineLift P (down z) v hv 0 = z := by
  by_cases hz : down z ∈ P
  · let p : ↥P := ⟨down z,hz⟩
    let l := direction z p
    refine ⟨l.rep,l.rep_nonzero,identify ?_ ?_⟩
    · change line (down z) _ 0 = _
      simp [line]
    · intro q hq
      have e : p = q := Subtype.ext (by
        change line (down z) _ 0 = q.val at hq
        change down z = q.val
        simpa [line] using hq)
      subst q
      exact (through _ _ _ p ⟨0,hq⟩ 0).trans l.mk_rep
  · refine ⟨_,unitVector i,?_⟩
    exact (unique_off (z := z) (by change down z = line _ _ 0; simp [line]) hz).symm

/-- Every exceptional direction meets the complement on an entire curve.
The finite centers impose no general-position hypothesis. -/
lemma connects (i : I) (z : Blow P) :
    ∃ γ : ℂ → Blow P, lifted γ ∧ γ 0 = z ∧ ∃ t, down (γ t) ∉ P := by
  obtain ⟨v,hv,h⟩ := pick_direction i z
  refine ⟨_,line_entire P _ v hv,h,?_⟩
  have hi := Set.infinite_range_of_injective (line_injective (a := down z) hv)
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := hi.exists_notMem_finite P.finite_toSet
  exact ⟨t,ht⟩

lemma bounded_on_lines (i : I) {g : Blow P → ℂ} (hb : ∀ z, ‖g z‖ ≤ 1)
    (hg : ∀ γ : ℂ → Blow P, lifted γ → Differentiable ℂ (fun t => g (γ t)))
    (x y : Blow P) : g x = g y := by
  have along (γ : ℂ → Blow P) (hγ : lifted γ) (s t : ℂ) : g (γ s) = g (γ t) := by
    apply (hg γ hγ).apply_eq_apply_of_bounded _ s t
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1,?_⟩
    rintro _ ⟨u,rfl⟩
    simpa [Metric.mem_closedBall] using hb (γ u)
  have pair (z w : Blow P) (hz : down z ∉ P) (hw : down w ∉ P) : g z = g w := by
    by_cases h : down w = down z
    · exact congrArg g (unique_off h hw).symm
    let v := down w - down z
    have hv : v ≠ 0 := sub_ne_zero.mpr h
    let γ := lineLift P (down z) v hv
    have z0 : z = γ 0 := unique_off (by change down z = line _ _ 0; simp [line]) hz
    have w1 : w = γ 1 := unique_off (by
      change down w = line _ _ 1
      simp [line,v]) hw
    rw [z0,w1]
    exact along γ (line_entire P _ v hv) 0 1
  obtain ⟨γ,hγ,ex,s,hs⟩ := connects i x
  obtain ⟨δ,hδ,ey,t,ht⟩ := connects i y
  exact (congrArg g ex.symm).trans ((along γ hγ 0 s).trans
    ((pair _ _ hs ht).trans ((along δ hδ t 0).trans (congrArg g ey))))

end Liouville

lemma halfplane (P : Finset (Space I)) (i : I) (b : ℝ) (t : ℂ) (ht : t ≠ 0) :
    noSurjection P i b t := by
  rintro ⟨f,hf,hd⟩
  let a := Complex.normSq t
  have ha : 0 < a := Complex.normSq_pos.mpr ht
  let D (z : Blow P) : ℂ := 2 - (a : ℂ) * (down (f z) i - (b : ℂ))
  have hD (z : Blow P) : 1 < ‖D z‖ := by
    have hp : f z ∈ part P i b t := hf ▸ Set.mem_range_self z
    change a * ((down (f z) i).re - b) < 1 at hp
    apply lt_of_lt_of_le _ (Complex.re_le_norm (D z))
    simp [D]
    linarith
  have db (z : Blow P) : ‖(D z)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (hD z).le
  have dd (γ : ℂ → Blow P) (hγ : lifted γ) :
      Differentiable ℂ (fun s => (D (γ s))⁻¹) := by
    have g : Differentiable ℂ (fun s => down (f (γ s)) i) :=
      (show Differentiable ℂ (fun v : Space I => v i) from by fun_prop).comp (hd γ hγ)
    refine Differentiable.inv ?_ ?_
    · unfold D
      fun_prop
    · intro s he
      have h := hD (γ s)
      norm_num [he] at h
  let l := Projectivization.mk ℂ _ (unitVector i)
  let p := promote P (fun _ => (b:ℂ)) l
  let q := promote P (fun _ => (b:ℂ)-1) l
  have hp : p ∈ part P i b t := by
    change a * ((b:ℂ).re - b) < 1
    simp
  have hq : q ∈ part P i b t := by
    change a * (((b:ℂ)-1).re - b) < 1
    simp
    linarith
  rw [← hf] at hp hq
  obtain ⟨z,hz⟩ := hp
  obtain ⟨w,hw⟩ := hq
  have h := bounded_on_lines i db dd z w
  have e : D z = D w := inv_injective h
  have an : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  simp [D,hz,hw,p,q,promote,down,an] at e

lemma interpolation (P : Finset (Space I)) (i : I) : evaluationOnto P := by
  intro values
  have sep (p q : ↥P) : ∃ j : I, p ≠ q → p.val j ≠ q.val j := by
    by_cases h : p = q
    · exact ⟨i,fun hn => (hn h).elim⟩
    · have hd : p.val ≠ q.val := fun he => h (Subtype.ext he)
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hd
      exact ⟨j,fun _ => hj⟩
  choose j hj using sep
  let ℓ (p q : ↥P) (z : Space I) :=
    (z (j p q) - q.val (j p q)) / (p.val (j p q) - q.val (j p q))
  let L (p : ↥P) (z : Space I) := ∏ q ∈ Finset.univ.erase p, ℓ p q z
  have ok (p : ↥P) : L p p.val = 1 := by
    apply Finset.prod_eq_one
    intro q hq
    exact div_self (sub_ne_zero.mpr (hj p q (Finset.mem_erase.mp hq).1.symm))
  have vanish (p q : ↥P) (hpq : p ≠ q) : L p q.val = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hpq.symm,Finset.mem_univ _⟩)
    simp [ℓ]
  refine ⟨fun z => ∑ p : ↥P, (L p z) • values p,?_,?_⟩
  · unfold L ℓ
    fun_prop
  · intro q
    change (∑ p : ↥P, L p q.val • values p) = values q
    rw [Finset.sum_eq_single q]
    · rw [ok,one_smul]
    · exact fun p _ h => by rw [vanish p q h,zero_smul]
    · simp

/-- A smooth monotone correction, zero on the left and unbounded
at the right endpoint. -/
def tailTerm (x : ℝ) : ℝ := expNegInvGlue (x - 1/2) / (1-x)

def stretch (x : ℝ) : ℝ := x + tailTerm x

lemma unchanged {x : ℝ} (hx : x ≤ 1/2) : stretch x = x := by
  rw [stretch,tailTerm,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx),zero_div,add_zero]

lemma tail_order : MonotoneOn tailTerm (Iio 1) := by
  intro x _ y hy h
  unfold tailTerm
  exact div_le_div₀ (expNegInvGlue.nonneg _) (expNegInvGlue.monotone (sub_le_sub_right h _))
    (sub_pos.mpr hy) (sub_le_sub_left h 1)

lemma increasing : StrictMonoOn stretch (Iio 1) :=
  fun _ hx _ hy h => add_lt_add_of_lt_of_le h (tail_order hx hy h.le)

lemma tail_smooth {x : ℝ} (hx : x < 1) : ContDiffAt ℝ ∞ tailTerm x := by
  have hf : ContDiff ℝ ∞ (fun x : ℝ => expNegInvGlue (x-1/2)) :=
    expNegInvGlue.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => x-1/2))
  exact hf.contDiffAt.div (by fun_prop : ContDiffAt ℝ ∞ (fun s : ℝ => 1-s) x)
    (sub_ne_zero.mpr hx.ne')

lemma stretch_smooth {x : ℝ} (hx : x < 1) : ContDiffAt ℝ ∞ stretch x :=
  contDiffAt_id.add (tail_smooth hx)

lemma deriv_stretch {x : ℝ} (hx : x < 1) : 0 < deriv stretch x := by
  have hn : 0 ≤ derivWithin tailTerm (Iio 1) x := tail_order.derivWithin_nonneg
  rw [derivWithin_of_mem_nhds (show Iio 1 ∈ 𝓝 x from gt_mem_nhds hx)] at hn
  have h := (tail_smooth hx).differentiableAt (by simp)
  have hde : deriv stretch x = 1 + deriv tailTerm x :=
    ((hasDerivAt_id' x).add h.hasDerivAt).deriv
  rw [hde]
  linarith

lemma high (y : ℝ) : ∃ z, 0 ≤ z ∧ z < 1 ∧ y ≤ stretch z := by
  let c := expNegInvGlue (1/4)
  have hc : 0 < c := expNegInvGlue.pos_of_pos (by norm_num)
  let d := min (1/4) (c/(|y|+1))
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have h₁ : d ≤ 1/4 := min_le_left _ _
  have h₂ : d * (|y|+1) ≤ c :=
    (le_div_iff₀ (by positivity : 0 < |y|+1)).mp (min_le_right _ _)
  have h₃ : c ≤ expNegInvGlue ((1-d) - 1/2) :=
    expNegInvGlue.monotone (by linarith : (1:ℝ)/4 ≤ 1-d-1/2)
  refine ⟨1-d,by linarith,by linarith,?_⟩
  have h₄ : |y|+1 ≤ tailTerm (1-d) := by
    unfold tailTerm
    rw [sub_sub_cancel]
    exact (le_div_iff₀ hd).mpr (by rw [mul_comm];exact h₂.trans h₃)
  unfold stretch
  linarith [le_abs_self y]

lemma onto_stretch (y : ℝ) : ∃ x, x < 1 ∧ stretch x = y := by
  obtain ⟨z,hz,hz',hy⟩ := high y
  have h : min 0 y ≤ z := (min_le_left _ _).trans hz
  have hmin : stretch (min 0 y) ≤ y := by
    rw [unchanged ((min_le_left _ _).trans (by norm_num))]
    exact min_le_right _ _
  have hc : ContinuousOn stretch (Icc (min 0 y) z) :=
    fun _ hp => (stretch_smooth (lt_of_le_of_lt hp.2 hz')).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc h hc (show y ∈ Icc _ _ from ⟨hmin,hy⟩)
  exact ⟨x,lt_of_le_of_lt hx.2 hz',he⟩

def squeeze (y : ℝ) : ℝ := (onto_stretch y).choose

lemma squeeze_lt (y : ℝ) : squeeze y < 1 := (onto_stretch y).choose_spec.1

lemma expand (y : ℝ) : stretch (squeeze y) = y := (onto_stretch y).choose_spec.2

lemma reduce {x : ℝ} (hx : x < 1) : squeeze (stretch x) = x :=
  increasing.injOn (squeeze_lt _) hx (expand _)

lemma fixed_left {y : ℝ} (hy : y ≤ 1/2) : squeeze y = y := by
  simpa only [unchanged hy] using reduce (show y < 1 by linarith)

lemma squeeze_smooth (y : ℝ) : ContDiffAt ℝ ∞ squeeze y := by
  obtain ⟨x,hx,rfl⟩ := onto_stretch y
  have hs := stretch_smooth hx
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have de := ((hs.differentiableAt hn).hasDerivAt).hasFDerivAt_equiv
    (deriv_stretch hx).ne'
  have local_smooth := hs.to_localInverse de hn
  apply local_smooth.congr_of_eventuallyEq
  have hlt : ∀ᶠ z in 𝓝 (stretch x), hs.localInverse de hn z < 1 :=
    local_smooth.continuousAt.eventually (gt_mem_nhds
      (by rw [hs.localInverse_apply_image de hn];exact hx))
  have hi : ∀ᶠ z in 𝓝 (stretch x), stretch (hs.localInverse de hn z) = z :=
    (hs.toOpenPartialHomeomorph _ de hn).eventually_right_inverse
      (hs.image_mem_toOpenPartialHomeomorph_target de hn)
  filter_upwards [hlt,hi] with z hl he
  exact increasing.injOn (squeeze_lt _) hl ((expand z).trans he.symm)

/-- Scale an end diffeomorphism by the parameter, with no change at zero. -/
def scaled (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 = 0 then p.2 else f (p.1*p.2)/p.1

lemma scaled_eq {f : ℝ → ℝ} (hf : ∀ {x}, x ≤ 1/2 → f x = x)
    {p : ℝ × ℝ} (hp : p.1*p.2 ≤ 1/2) : scaled f p = p.2 := by
  unfold scaled
  split
  · rfl
  · rename_i h
    rw [hf hp,mul_div_cancel_left₀ _ h]

lemma scaled_smooth {f : ℝ → ℝ} (hf : ∀ {x}, x ≤ 1/2 → f x = x)
    (p : ℝ × ℝ) (hs : ContDiffAt ℝ ∞ f (p.1*p.2)) :
    ContDiffAt ℝ ∞ (scaled f) p := by
  by_cases hz : p.1 = 0
  · apply (contDiffAt_snd : ContDiffAt ℝ ∞ (@Prod.snd ℝ ℝ) p).congr_of_eventuallyEq
    have hlt : ∀ᶠ w in 𝓝 p, w.1*w.2 < 1/2 :=
      (continuousAt_fst.mul continuousAt_snd).eventually
        (gt_mem_nhds (by change p.1*p.2 < 1/2;rw [hz,zero_mul];norm_num))
    exact hlt.mono fun _ hw => scaled_eq hf hw.le
  · have h := hs.comp p ((contDiffAt_fst (𝕜 := ℝ)).mul contDiffAt_snd)
    apply (h.div contDiffAt_fst hz).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually_ne hz] with q hq
    exact if_neg hq

lemma bound_scaled (q x : ℝ) : q * scaled squeeze (q,x) < 1 := by
  by_cases h : q = 0
  · simp [h]
  · simp only [scaled, if_neg h]
    rw [mul_div_cancel₀ _ h]
    exact squeeze_lt _

lemma from_scaled (q x : ℝ) :
    scaled stretch (q,scaled squeeze (q,x)) = x := by
  by_cases h : q = 0
  · simp [scaled,h]
  · simp only [scaled, if_neg h]
    rw [mul_div_cancel₀ _ h,expand,mul_div_cancel_left₀ _ h]

lemma to_scaled {q x : ℝ} (hx : q*x < 1) :
    scaled squeeze (q,scaled stretch (q,x)) = x := by
  by_cases h : q = 0
  · simp [scaled,h]
  · simp only [scaled, if_neg h]
    rw [mul_div_cancel₀ _ h,reduce hx,mul_div_cancel_left₀ _ h]

/-- Real shear along the diagonal, using the selected real coordinate. -/
def parameters (i : I) (b : ℝ) (p : ℂ × Space I) : ℝ × ℝ :=
  (Complex.normSq p.1,(p.2 i).re-b)

def move (i : I) (b : ℝ) (f : ℝ → ℝ) (p : ℂ × Space I) : Space I :=
  fun j => p.2 j + ↑(scaled f (parameters i b p) - ((p.2 i).re-b))

omit [Fintype I] in
lemma shift (i : I) (b : ℝ) (f : ℝ → ℝ) (t : ℂ) (z : Space I) :
    (move i b f (t,z) i).re - b = scaled f (Complex.normSq t,(z i).re-b) := by
  simp [move,parameters]
  ring

omit [Fintype I] in
lemma roundtrip (i : I) (b : ℝ) (f g : ℝ → ℝ) (t : ℂ) (z : Space I)
    (e : scaled g (Complex.normSq t,scaled f (parameters i b (t,z))) = (z i).re-b) :
    move i b g (t,move i b f (t,z)) = z := by
  funext j
  let w := move i b f (t,z)
  change w j + ↑(scaled g (Complex.normSq t,(w i).re-b) - ((w i).re-b)) = _
  rw [show (w i).re-b = scaled f (parameters i b (t,z)) from shift _ _ _ _ _,e]
  unfold w move
  push_cast
  ring

omit [Fintype I] in
lemma near_move (i : I) (b : ℝ) {f : ℝ → ℝ} (hf : ∀ {x}, x ≤ 1/2 → f x = x)
    (t : ℂ) (z : Space I) (hz : (z i).re < b) : move i b f (t,z) = z := by
  have hn : (parameters i b (t,z)).1 * (parameters i b (t,z)).2 ≤ 1/2 :=
    (mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) (sub_nonpos.mpr hz.le)).trans
      (by norm_num)
  funext j
  simp only [move,scaled_eq hf hn]
  simp [parameters]

lemma parameters_smooth (i : I) (b : ℝ) : ContDiff ℝ ∞ (parameters i b) := by
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  unfold parameters
  simp only [Complex.normSq_apply]
  fun_prop

lemma move_smooth (i : I) (b : ℝ) {f : ℝ → ℝ} (hf : ∀ {x}, x ≤ 1/2 → f x = x)
    (p : ℂ × Space I) (h : ContDiffAt ℝ ∞ f ((parameters i b p).1*(parameters i b p).2)) :
    ContDiffAt ℝ ∞ (move i b f) p := by
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hc : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hs : ContDiffAt ℝ ∞ (fun q => scaled f (parameters i b q)) p :=
    (scaled_smooth hf _ h).comp p (parameters_smooth i b).contDiffAt
  apply contDiffAt_pi.mpr
  intro j
  unfold move
  fun_prop

/-- Lift a transformation by leaving a fixed base point untouched and
using the unique regular direction at other images. Only transformations
which are invertible and stationary near all centers are used below. -/
def carry {P : Finset (Space I)} (i : I) (f : Space I → Space I)
    (z : Blow P) : Blow P :=
  if f (down z) = down z then z else
    promote P (f (down z)) (Projectivization.mk ℂ _ (unitVector i))

lemma carry_down {P : Finset (Space I)} (i : I) (f : Space I → Space I)
    (z : Blow P) : down (carry i f z) = f (down z) := by
  unfold carry
  split
  · exact Eq.symm ‹_›
  · rfl

lemma carry_back {P : Finset (Space I)} (i : I) (b : ℝ)
    (hb : ∀ p ∈ P, (p i).re < b) (f g : Space I → Space I)
    (hfix : ∀ z, (z i).re < b → f z = z ∧ g z = z)
    (z : Blow P) (hinv : g (f (down z)) = down z) :
    carry i g (carry i f z) = z := by
  by_cases hc : down z ∈ P
  · obtain ⟨hf,hg⟩ := hfix (down z) (hb (down z) hc)
    simp [carry,hf,hg]
  · exact (unique_off (show down z = down (carry i g (carry i f z)) by
      rw [carry_down,carry_down,hinv]) hc).symm

lemma upstairs (P : Finset (Space I)) (i : I) (b : ℝ) (hb : ∀ p ∈ P, (p i).re < b)
    (t : ℂ) (f g : Space I → Space I)
    (hinv : ∀ z, inside i b t (f z) ∧ g (f z) = z)
    (hback : ∀ z, inside i b t z → f (g z) = z)
    (hfix : ∀ z, (z i).re < b → f z = z ∧ g z = z) :
    ∃ E : Blow P ≃ ↥(part P i b t),
      (∀ z, down (E z).val = f (down z)) ∧
      (∀ z, (down z i).re < b → (E z).val = z) ∧
      (∀ w, down (E.symm w) = g (down w.val)) := by
  have hmem (z : Blow P) : carry i f z ∈ part P i b t := by
    change inside _ _ _ (down (carry i f z))
    rw [carry_down]
    exact (hinv _).1
  let E : Blow P ≃ ↥(part P i b t) :=
    { toFun := fun z => ⟨carry i f z,hmem z⟩
      invFun := fun w => carry i g w.val
      left_inv := fun z => carry_back i b hb f g hfix z (hinv _).2
      right_inv := fun w => Subtype.ext (carry_back i b hb g f
        (fun z hz => (hfix z hz).symm) w.val (hback _ w.property)) }
  refine ⟨E,carry_down i f,?_,fun w => carry_down i g w.val⟩
  intro z hz
  exact if_pos (hfix (down z) hz).1

lemma trivialization (P : Finset (Space I)) (i : I) (b : ℝ)
    (hb : ∀ p ∈ P, (p i).re < b) : smoothProduct P i b := by
  let F := move i b squeeze
  let G := move i b stretch
  have h₁ (t : ℂ) (z : Space I) :
      inside i b t (F (t,z)) ∧ G (t,F (t,z)) = z := by
    constructor
    · unfold F inside
      rw [shift]
      exact bound_scaled _ _
    · exact roundtrip i b _ _ _ _ (from_scaled _ _)
  have h₂ (t : ℂ) (z : Space I) (h : inside i b t z) : F (t,G (t,z)) = z :=
    roundtrip i b _ _ _ _ (to_scaled h)
  have h₃ (t : ℂ) (z : Space I) (h : (z i).re < b) : F (t,z) = z ∧ G (t,z) = z :=
    ⟨near_move i b fixed_left t z h,near_move i b unchanged t z h⟩
  refine ⟨F,G,?_,?_,h₁,h₂,?_,h₃,fun t =>
    upstairs P i b hb t (fun z => F (t,z)) (fun z => G (t,z)) (h₁ t) (h₂ t) (h₃ t)⟩
  · exact contDiff_iff_contDiffAt.mpr fun p => move_smooth i b fixed_left p (squeeze_smooth _)
  · intro t z hz
    exact move_smooth i b unchanged _ (stretch_smooth hz)
  · intro z
    funext j
    simp [F,move,parameters,scaled]

lemma open_family (i : I) (b : ℝ) :
    IsOpen {q : ℂ × Space I | inside i b q.1 q.2} := by
  have hc := (parameters_smooth i b).continuous
  exact isOpen_lt (hc.fst.mul hc.snd) continuous_const

theorem analytic_flexibility :
    ∀ (I : Type) [Fintype I] (P : Finset (Space I)) (i : I),
      evaluationOnto P ∧
      ∃ b : ℝ, (∀ p ∈ P, (p i).re < b) ∧
        IsOpen {q : ℂ × Space I | inside i b q.1 q.2} ∧
        part P i b 0 = Set.univ ∧ smoothProduct P i b ∧
        ∀ t : ℂ, t ≠ 0 → noSurjection P i b t := by
  intro I _ P i
  obtain ⟨c,hc⟩ := (P.finite_toSet.image (fun p => (p i).re)).bddAbove
  have hb (p : Space I) (hp : p ∈ P) : (p i).re < c+1 :=
    lt_of_le_of_lt (hc (Set.mem_image_of_mem _ hp)) (lt_add_one c)
  exact ⟨interpolation P i,c+1,hb,open_family _ _,by ext; simp [part,inside],
    trivialization P i _ hb,halfplane P i _⟩

end
end OMA.S_mo_217821

open OMA.S_mo_217821

theorem OMA.solution : type_of% @OMA.S_mo_217821.main := by
  exact @analytic_flexibility
