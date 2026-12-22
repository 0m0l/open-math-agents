import OMAStatements.S_mo_394215
import Mathlib.Analysis.Calculus.Deriv.Prod

-- Credit: @NotAnonymous33

/-!
# A one-variable description of the contact set

Source: Eduardo Longa, https://mathoverflow.net/questions/394215.

At a tangency the positive trace permits a choice of vertical slice
direction with strictly positive second derivative. Use the implicit
function theorem on the first derivative to obtain the minimum s(x).
The discriminant is D(x) = -f(x,s(x)). Use the signed square root of
the excess over this minimum as a new vertical coordinate. Strict
monotonicity, compactness and the intermediate value theorem prove
that this is a topological coordinate even across the critical set.
No assumption that the tangency is isolated is needed.
-/

namespace Contact

open OMA.S_mo_394215 Filter Topology Set
open scoped ContDiff
noncomputable section

variable {n : ℕ∞ω} {f : Plane → ℝ}

lemma one_le (hn : ∞ ≤ n) : 1 ≤ n := le_trans (by simp) hn

lemma stable (hn : ∞ ≤ n) : n + 1 ≤ n := by
  induction n using WithTop.recTopCoe with
  | top => exact le_top
  | coe m =>
    have h : (⊤ : ℕ∞) ≤ m := WithTop.coe_le_coe.mp hn
    rw [top_le_iff.mp h]
    simp

lemma partial_reg (hn : ∞ ≤ n) (hf : ContDiffAt ℝ n f 0) : ContDiffAt ℝ n (dy f) 0 :=
  (hf.fderiv_right (stable hn)).clm_apply contDiffAt_const

lemma part_deriv (x y : ℝ) (hf : DifferentiableAt ℝ f (x,y)) :
    HasDerivAt (fun t => f (x,t)) (dy f (x,y)) y := by
  have g : HasDerivAt (fun t : ℝ => (x,t)) (0,1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  exact hf.hasFDerivAt.comp_hasDerivAt y g

set_option maxHeartbeats 750000 in
lemma graph (hn : ∞ ≤ n) (hf : ContDiffAt ℝ n f 0) (hz : f 0 = 0) (hy : dy f 0 ≠ 0) :
    ∃ s : ℝ → ℝ, s 0 = 0 ∧ ContDiffAt ℝ n s 0 ∧
      (∀ᶠ p : Plane in 𝓝 0, f p = 0 ↔ p.2 = s p.1) ∧
      (∀ᶠ x : ℝ in 𝓝 0, f (x, s x) = 0) := by
  have hu : (fderiv ℝ f 0 ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (dy f 0) hy), ?_⟩
    apply ContinuousLinearMap.ext_ring
    change (1 : ℝ) • dy f 0 = dy f 0
    rw [one_smul]
  have h : n ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le hn))
  refine ⟨hf.implicitFunction h hu, hf.implicitFunction_apply_self h hu,
    hf.contDiffAt_implicitFunction h hu, ?_, ?_⟩
  · filter_upwards [hf.eventually_apply_eq_iff_implicitFunction h hu] with p hp
    rw [hz] at hp
    exact hp.trans eq_comm
  · filter_upwards [hf.eventually_apply_implicitFunction h hu] with x hx using hx.trans hz

def signedRoot (g : ℝ → ℝ) (m t : ℝ) :=
  if t ≤ m then -Real.sqrt (g t - g m) else Real.sqrt (g t - g m)

lemma signedRoot_self (g : ℝ → ℝ) (m : ℝ) : signedRoot g m m = 0 := by
  simp [signedRoot]

set_option maxHeartbeats 750000 in
lemma root_slice {a b m : ℝ} {g : ℝ → ℝ} (hm : m ∈ Icc a b)
    (hl : StrictAntiOn g (Icc a m)) (hr : StrictMonoOn g (Icc m b)) :
    StrictMonoOn (signedRoot g m) (Icc a b) ∧
    ∀ t ∈ Icc a b, (signedRoot g m t)^2 = g t - g m := by
  have hmin : ∀ t ∈ Icc a b, g m ≤ g t := by
    intro t ht
    rcases le_total t m with h|h
    · exact hl.antitoneOn ⟨ht.1,h⟩ (right_mem_Icc.mpr hm.1) h
    · exact hr.monotoneOn (left_mem_Icc.mpr hm.2) ⟨h,ht.2⟩ h
  constructor
  · intro t ht u hu h
    by_cases h₁ : u ≤ m
    · have h₂ := h.le.trans h₁
      rw [signedRoot, signedRoot, if_pos h₂, if_pos h₁, neg_lt_neg_iff]
      exact Real.sqrt_lt_sqrt (sub_nonneg.mpr (hmin u hu))
        (sub_lt_sub_right (hl ⟨ht.1,h₂⟩ ⟨hu.1,h₁⟩ h) _)
    rw [signedRoot, signedRoot, if_neg h₁]
    by_cases h₂ : t ≤ m
    · rw [if_pos h₂]
      have hmu : m < u := lt_of_not_ge h₁
      exact lt_of_le_of_lt (neg_nonpos.mpr (Real.sqrt_nonneg _))
        (Real.sqrt_pos.mpr (sub_pos.mpr (hr (left_mem_Icc.mpr hm.2) ⟨hmu.le,hu.2⟩ hmu)))
    · rw [if_neg h₂]
      exact Real.sqrt_lt_sqrt (sub_nonneg.mpr (hmin t ht))
        (sub_lt_sub_right (hr ⟨le_of_not_ge h₂,ht.2⟩ ⟨le_of_not_ge h₁,hu.2⟩ h) _)
  · intro t ht
    unfold signedRoot
    split <;> simp [Real.sq_sqrt (sub_nonneg.mpr (hmin t ht))]

set_option maxHeartbeats 750000 in
lemma convex_slice {a b m x : ℝ} (hm : m ∈ Icc a b) (hz : dy f (x,m) = 0)
    (H : ∀ y ∈ Icc a b, DifferentiableAt ℝ f (x,y) ∧
      DifferentiableAt ℝ (dy f) (x,y) ∧ 0 < dy (dy f) (x,y)) :
    let g := fun y => f (x,y)
    StrictMonoOn (signedRoot g m) (Icc a b) ∧
    ∀ t ∈ Icc a b, (signedRoot g m t)^2 = g t - g m := by
  have hmono : StrictMonoOn (fun t => dy f (x,t)) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b)
    · exact fun t ht => (part_deriv x t (H t ht).2.1).continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_, h, hp⟩ := H t (interior_subset ht)
      rw [(part_deriv x t h).deriv]
      exact hp
  have hc : ContinuousOn (fun y => f (x,y)) (Icc a b) :=
    fun t ht => (part_deriv x t (H t ht).1).continuousAt.continuousWithinAt
  apply root_slice hm
  · have hi := Icc_subset_Icc (le_refl a) hm.2
    apply strictAntiOn_of_deriv_neg (convex_Icc a m) (hc.mono hi)
    intro t ht
    have h := hi (interior_subset ht)
    rw [interior_Icc] at ht
    rw [(part_deriv x t (H t h).1).deriv, ← hz]
    exact hmono h hm ht.2
  · have hi := Icc_subset_Icc hm.1 (le_refl b)
    apply strictMonoOn_of_deriv_pos (convex_Icc m b) (hc.mono hi)
    intro t ht
    have h := hi (interior_subset ht)
    rw [interior_Icc] at ht
    rw [(part_deriv x t (H t h).1).deriv, ← hz]
    exact hmono hm h ht.1

def box (r t : ℝ) : Set Plane := Icc (-r) r ×ˢ Icc (-t) t

lemma interval {S : Set ℝ} (h : S ∈ 𝓝 (0 : ℝ)) :
    ∃ r, 0 < r ∧ Icc (-r) r ⊆ S := by
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  exact ⟨r, hr, by simpa [Real.closedBall_eq_Icc] using hs⟩

set_option maxHeartbeats 750000 in
lemma vertical_embedding {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {w : Plane → ℝ} (hw : ContinuousOn w (box r t)) (hw₀ : w 0 = 0)
    (hm : ∀ x ∈ Icc (-r) r, StrictMonoOn (fun y => w (x,y)) (Icc (-t) t)) :
    IsEmbedding (fun p : ↥(box r t) => (p.val.1, w p.val)) ∧
    (fun p : Plane => (p.1, w p)) '' box r t ∈ 𝓝 (0 : Plane) := by
  have hI : Icc (-r) r ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.mpr hr) hr
  have hJ : Icc (-t) t ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.mpr ht) ht
  constructor
  · have : CompactSpace ↥(box r t) :=
      isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
    have hc : Continuous (fun p : ↥(box r t) => (p.val.1, w p.val)) :=
      (continuous_fst.comp continuous_subtype_val).prodMk hw.domRestrict
    apply (hc.isClosedEmbedding _).isEmbedding
    rintro ⟨⟨x,y⟩,hx,hy⟩ ⟨⟨x',z⟩,_,hz⟩ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    change x = x' at h₁
    subst x'
    exact Subtype.ext (Prod.ext rfl ((hm x hx).injOn hy hz h₂))
  · have H (y : ℝ) (hy : y ∈ Icc (-t) t) :
        ContinuousAt (fun p : Plane => w (p.1,y)) 0 := by
      have hc : ContinuousOn (fun x : ℝ => w (x,y)) (Icc (-r) r) :=
        hw.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,hy⟩)
      exact (hc.continuousAt hI).comp_of_eq continuousAt_fst rfl
    have hj := mem_of_mem_nhds hJ
    have ha := left_mem_Icc.mpr (neg_le_self ht.le)
    have hb := right_mem_Icc.mpr (neg_le_self ht.le)
    have h₀ := hm 0 (mem_of_mem_nhds hI)
    have h₁ : w (0,-t) < 0 := lt_of_lt_of_eq (h₀ ha hj (neg_lt_zero.mpr ht)) hw₀
    have h₂ : 0 < w (0,t) := lt_of_eq_of_lt hw₀.symm (h₀ hj hb ht)
    have he : ∀ᶠ p : Plane in 𝓝 0, p.1 ∈ Icc (-r) r :=
      continuousAt_fst.preimage_mem_nhds hI
    filter_upwards [he, (H _ ha).eventually_lt continuousAt_snd h₁,
      continuousAt_snd.eventually_lt (H _ hb) h₂] with p hp hleft hright
    have hc : ContinuousOn (fun y => w (p.1,y)) (Icc (-t) t) :=
      hw.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨hp,h⟩)
    obtain ⟨v,hv,heq⟩ := intermediate_value_Icc (neg_le_self ht.le) hc
      (show p.2 ∈ Icc (w (p.1,-t)) (w (p.1,t)) from ⟨hleft.le,hright.le⟩)
    exact ⟨(p.1,v), ⟨hp,hv⟩, Prod.ext rfl heq⟩

def changeY (f : Plane → ℝ) (s : ℝ → ℝ) (p : Plane) :=
  signedRoot (fun y => f (p.1,y)) (s p.1) p.2

set_option maxHeartbeats 750000 in
lemma change_cont {s : ℝ → ℝ} {r t : ℝ}
    (hf : ContinuousOn f (box r t)) (hs : ContinuousOn s (Icc (-r) r))
    (hm : MapsTo s (Icc (-r) r) (Icc (-t) t)) :
    ContinuousOn (changeY f s) (box r t) := by
  let K := box r t
  have hx : Continuous (fun p : ↥K => p.val.1) := continuous_fst.comp continuous_subtype_val
  have hy : Continuous (fun p : ↥K => p.val.2) := continuous_snd.comp continuous_subtype_val
  have hu : Continuous (fun p : ↥K => s p.val.1) :=
    hs.comp_continuous hx (fun p => p.property.1)
  have hv : Continuous (fun p : ↥K => f (p.val.1,s p.val.1)) :=
    hf.comp_continuous (hx.prodMk hu) (fun p => ⟨p.property.1, hm p.property.1⟩)
  have hd : Continuous (fun p : ↥K => Real.sqrt (f p.val - f (p.val.1,s p.val.1))) :=
    (hf.domRestrict.sub hv).sqrt
  rw [continuousOn_iff_continuous_domRestrict]
  apply hd.neg.if_le hd hy hu
  intro p e
  have hp : (p.val.1, s p.val.1) = p.val := Prod.ext rfl e.symm
  simp [hp]

set_option maxHeartbeats 750000 in
lemma square (hn : ∞ ≤ n) (hf : ContDiffAt ℝ n f 0) (h₀ : f 0 = 0)
    (hy : dy f 0 = 0) (hy₂ : 0 < dy (dy f) 0) : SquareForm n f := by
  have hf' := partial_reg hn hf
  obtain ⟨s,hz,hs,_,he⟩ := graph hn hf' hy hy₂.ne'
  have h1 := one_le hn
  have ev : ∀ᶠ p : Plane in 𝓝 0, DifferentiableAt ℝ f p ∧
      DifferentiableAt ℝ (dy f) p ∧ 0 < dy (dy f) p := by
    filter_upwards [(hf.of_le h1).eventually (by simp), (hf'.of_le h1).eventually (by simp),
      (partial_reg hn hf').continuousAt.eventually (lt_mem_nhds hy₂)] with p hp hq h
    exact ⟨hp.differentiableAt one_ne_zero, hq.differentiableAt one_ne_zero, h⟩
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp ev
  obtain ⟨t,ht,hT⟩ := interval hV
  have hJ : Icc (-t) t ∈ 𝓝 (s 0) := by rw [hz]; exact Icc_mem_nhds (neg_lt_zero.mpr ht) ht
  have e : ∀ᶠ x : ℝ in 𝓝 0, x ∈ U ∧ ContinuousAt s x ∧
      s x ∈ Icc (-t) t ∧ dy f (x,s x) = 0 := by
    filter_upwards [hU, (hs.of_le h1).eventually (by simp),
      hs.continuousAt.preimage_mem_nhds hJ, he] with x hu hx ht' he'
    exact ⟨hu, hx.continuousAt, ht', he'⟩
  obtain ⟨r,hr,hR⟩ := interval e
  have hbox : ∀ p ∈ box r t, DifferentiableAt ℝ f p ∧
      DifferentiableAt ℝ (dy f) p ∧ 0 < dy (dy f) p :=
    fun _ hp => hUV ⟨(hR hp.1).1, hT hp.2⟩
  have hc : ContinuousOn (changeY f s) (box r t) :=
    change_cont (fun p hp => (hbox p hp).1.continuousAt.continuousWithinAt)
      (fun _ h => (hR h).2.1.continuousWithinAt) (fun _ h => (hR h).2.2.1)
  have hw : changeY f s 0 = 0 := by
    change signedRoot _ (s 0) 0 = 0
    rw [hz, signedRoot_self]
  have H (x) (hx : x ∈ Icc (-r) r) :=
    convex_slice (f := f) (hR hx).2.2.1 (hR hx).2.2.2 (fun y h => hbox (x,y) ⟨hx,h⟩)
  obtain ⟨hemb,him⟩ := vertical_embedding hr ht hc hw (fun x hx => (H x hx).1)
  refine ⟨fun x => -f (x,s x), changeY f s, box r t, ?_, ?_, hw, ?_, hemb, him, ?_⟩
  · dsimp only
    rw [hz]
    exact neg_eq_zero.mpr h₀
  · have hf0 : ContDiffAt ℝ n f (0,s 0) := by rw [hz]; exact hf
    exact (hf0.comp 0 (contDiffAt_id.prodMk hs)).neg
  · exact prod_mem_nhds (Icc_mem_nhds (neg_lt_zero.mpr hr) hr)
      (Icc_mem_nhds (neg_lt_zero.mpr ht) ht)
  · intro p hp
    have hi : (changeY f s p)^2 = f p - f (p.1,s p.1) := (H p.1 hp.1).2 _ hp.2
    rw [hi]
    ring

lemma regular (hn : ∞ ≤ n) (hf : ContDiffAt ℝ n f 0) (hz : f 0 = 0)
    (hy : dy f 0 ≠ 0) : LocalModel n f := by
  obtain ⟨s,h₁,h₂,h₃,_⟩ := graph hn hf hz hy
  exact Or.inl ⟨hy, s, h₁, h₂, h₃⟩

lemma models (hn : ∞ ≤ n) (hf : ContDiffAt ℝ n f 0) (hz : f 0 = 0)
    (H : dy f 0 = 0 → dy (turn f) 0 = 0 →
      0 < dy (dy f) 0 + dy (dy (turn f)) 0) :
    LocalModel n f ∨ LocalModel n (turn f) := by
  have ht : ContDiffAt ℝ n (turn f) 0 :=
    hf.comp (f := fun p : Plane => (p.2,p.1)) 0 (contDiffAt_snd.prodMk contDiffAt_fst)
  have he : turn f 0 = 0 := hz
  by_cases h : dy f 0 = 0
  · by_cases h' : dy (turn f) 0 = 0
    · by_cases hp : 0 < dy (dy f) 0
      · exact Or.inl (Or.inr ⟨h, h', square hn hf hz h hp⟩)
      · have hq : 0 < dy (dy (turn f)) 0 := by linarith [H h h']
        exact Or.inr (Or.inr ⟨h', h, square hn ht he h' hq⟩)
    · exact Or.inr (regular hn ht he h')
  · exact Or.inl (regular hn hf hz h)

end

end Contact

theorem OMA.solution : type_of% @OMA.S_mo_394215.main := by
  intro n hn f hf h₀ h
  exact Contact.models hn hf h₀ h
