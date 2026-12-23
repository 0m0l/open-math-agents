import OMAStatements.S_mo_417682
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
-- Credit: @NotAnonymous33

namespace Germ
open OMA.S_mo_417682 Set Filter Topology Metric
noncomputable section

variable {d : ℕ} {X T S : Set (Amb d)} {p q : Amb d} {C : Set (Amb d)}
lemma avoid (hf : fan p q X) (hp : p ∉ S) (hq : q ∉ S) (hs : S.Countable) :
    polygon (X \ S) p q ∧ polygon (X \ S) q p := by
  rcases hf with rfl | ⟨w, hw, hd⟩
  · exact ⟨.refl,.refl⟩
  have h : ∃ i, ∀ z ∈ route p q (w i), z ∉ S := by
    by_contra! h'
    choose f hr hS using h'
    let g : ℝ → S := fun i => ⟨f i,hS i⟩
    have hg : Function.Injective g := by
      intro i j hij
      have he : f i = f j := congrArg (fun a : S => a.val) hij
      have hi : f i ≠ p := fun h => hp (h ▸ hS i)
      have hj : f i ≠ q := fun h => hq (h ▸ hS i)
      exact hd i j (f i) (hr i) (he.symm ▸ hr j) hi hj
    have := hs.to_subtype
    exact not_countable hg.countable
  obtain ⟨i, hi⟩ := h
  have h₁ : segment ℝ p (w i) ⊆ X \ S :=
    fun z hz => ⟨hw i (Or.inl hz),hi z (Or.inl hz)⟩
  have h₂ : segment ℝ (w i) q ⊆ X \ S :=
    fun z hz => ⟨hw i (Or.inr hz),hi z (Or.inr hz)⟩
  constructor
  · exact (Relation.ReflTransGen.single (r := fun a b => segment ℝ a b ⊆ X \ S)
      h₁).trans (.single h₂)
  · rw [segment_symm] at h₁ h₂
    exact (Relation.ReflTransGen.single (r := fun a b => segment ℝ a b ⊆ X \ S)
      h₂).trans (.single h₁)

lemma connect {K : Amb d → Set (Amb d)} (h : polyhedral X K)
    (hs : S.Countable) (ht : T ⊆ X \ S) (hc : IsPreconnected T)
    (hp : p ∈ T) (hq : q ∈ T) : polygon (X \ S) p q := by
  refine hc.induction₂' (polygon (X \ S)) ?_ (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) hp hq
  intro z hz
  have hi : T ⊆ X := fun _ hm => (ht hm).1
  have hf := (h z (hi hz)).2.2.2.filter_mono (nhdsWithin_mono z hi)
  filter_upwards [hf,self_mem_nhdsWithin] with y hy hym
  exact avoid hy (ht hz).2 (ht hym).2 hs

def blown (p : Amb d) (g : ℝ → Amb d) (t : ℝ) := t⁻¹ • (g t - p)

lemma scale (p : Amb d) (g : ℝ → Amb d) (v : Amb d) :
    (fun t => dist (g t) (ray p v t) / t) =ᶠ[𝓝[>] (0:ℝ)]
      fun t => dist (blown p g t) v := by
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have h := dist_smul₀ t (blown p g t) v
  rw [Real.norm_eq_abs, abs_of_pos ht,blown,smul_inv_smul₀ ht.ne'] at h
  rw [div_eq_iff ht.ne',mul_comm,blown,← h,ray,dist_eq_norm,dist_eq_norm]
  congr 1
  abel

lemma normalized {g : ℝ → Amb d}
    (hc : IsClosed C) (h0 : (0 : Amb d) ∈ C)
    (hm : ∀ v ∈ C, ∀ a : ℝ, 0 ≤ a → a • v ∈ C)
    (hl : ∀ᶠ y in 𝓝 p, y ∈ X ↔ y-p ∈ C)
    (hg : Tendsto g (𝓝[>] (0:ℝ)) (𝓝[X] p))
    (hh : ∀ v ∈ C, ∃ a, ratio g (ray p v) a) :
    ∃! v, v ∈ C ∧ ratio g (ray p v) 0 := by
  obtain ⟨hg, hx⟩ := tendsto_nhdsWithin_iff.mp hg
  obtain ⟨R, hR⟩ := hh 0 h0
  have hd : Tendsto (fun t => dist (blown p g t) 0) (𝓝[>] (0:ℝ)) (𝓝 R) :=
    Tendsto.congr' (scale p g 0) hR
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), blown p g t ∈ closedBall 0 (R+1) ∩ C := by
    filter_upwards [hg.eventually hl,hx,hd.eventually (gt_mem_nhds (show R < R+1 by simp)),
      eventually_mem_nhdsWithin] with t hz hxt hdt ht
    change 0 < t at ht
    exact ⟨mem_closedBall.mpr hdt.le,hm _ (hz.mp hxt) _ (inv_nonneg.mpr ht.le)⟩
  obtain ⟨v,hv,hcl⟩ := ((isCompact_closedBall (0 : Amb d) (R+1)).inter_right hc).exists_mapClusterPt (u := blown p g) (f := 𝓝[>] (0:ℝ)) (le_principal_iff.mpr he)
  obtain ⟨a,ha⟩ := hh v hv.2
  have ht : Tendsto (fun t => dist (blown p g t) v) (𝓝[>] (0:ℝ)) (𝓝 a) :=
    Tendsto.congr' (scale p g v) ha
  have hzero : a = 0 := by
    by_contra hne
    have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), dist (dist (blown p g t) v) a < dist a 0 / 2 :=
      ht.eventually (ball_mem_nhds a (half_pos (dist_pos.mpr hne)))
    have hf : ∃ᶠ t in 𝓝[>] (0:ℝ), dist (blown p g t) v < dist a 0 / 2 :=
      mapClusterPt_iff_frequently.mp hcl _ (ball_mem_nhds v (half_pos (dist_pos.mpr hne)))
    obtain ⟨t,hf',hu'⟩ := (hf.and_eventually hu).exists
    have htri := dist_triangle a (dist (blown p g t) v) 0
    rw [dist_comm a (dist (blown p g t) v),Real.dist_eq (dist _ _) 0,sub_zero,abs_of_nonneg dist_nonneg] at htri
    linarith only [htri,hu',hf']
  subst a
  refine ⟨v, ⟨hv.2,ha⟩, ?_⟩
  rintro w ⟨_,hw⟩
  exact tendsto_nhds_unique
    (tendsto_iff_dist_tendsto_zero.mpr (Tendsto.congr' (scale p g w) hw))
    (tendsto_iff_dist_tendsto_zero.mpr ht)

lemma raylim (p v : Amb d) : Tendsto (ray p v) (𝓝[>] (0:ℝ)) (𝓝 p) := by
  have h : Continuous (ray p v) := continuous_const.add (continuous_id.smul continuous_const)
  simpa [ray] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

lemma axis (hp : p ∈ X) (hc : IsClosed C)
    (hm : ∀ v ∈ C, ∀ a : ℝ, 0 ≤ a → a • v ∈ C)
    (hl : ∀ᶠ y in 𝓝 p, y ∈ X ↔ y-p ∈ C) : regularAt X p C := by
  have h₀ : (0 : Amb d) ∈ C := by simpa using hl.self_of_nhds.mp hp
  refine ⟨h₀,?_,?_,fun _ => normalized hc h₀ hm hl,?_⟩
  · intro v hv
    refine ⟨?_,?_,?_⟩
    · filter_upwards [(raylim p v).eventually hl,eventually_mem_nhdsWithin] with t ht ht'
      exact ht.mpr (by simpa [ray] using hm v hv t (le_of_lt (show 0 < t from ht')))
    · intro s t
      rw [ray,ray,dist_add_left,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs]
    · intro a ha
      exact ⟨hm v hv a ha,fun t => by simp [ray,smul_smul,mul_comm t a]⟩
  · intro v _ w _
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [ray,ray,dist_add_left,dist_smul₀,Real.norm_eq_abs,abs_of_pos ht,
      mul_div_cancel_left₀ _ ht.ne']
  · intro v hv
    obtain ⟨t,hv',ht,ht'⟩ := (hv.and (((raylim p v).eventually hl).and
      eventually_mem_nhdsWithin)).exists
    change 0 < t at ht'
    have h := hm _ (ht.mp hv') t⁻¹ (inv_nonneg.mpr ht'.le)
    simpa [ray,inv_smul_smul₀ ht'.ne'] using h

lemma transfer {K : Amb d → Set (Amb d)} (hc : IsConnected X)
    (he : euclideanCharts X K) (h : polyhedral X K) : regularQuasi X K := by
  refine ⟨he,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hcl,hm,hl,_⟩ := h x hx
    exact axis hx hcl hm hl
  · intro x hx y hy
    have hsub : X ⊆ X \ (∅ : Set (Amb d)) := by simp
    simpa using connect h countable_empty hsub hc.2 hx hy
  · intro S hs T ht ht' x hx y hy
    exact connect h hs ht ht' hx hy

end
end Germ

open OMA.S_mo_417682 Germ in
theorem OMA.solution : type_of% @OMA.S_mo_417682.main := by
  constructor
  · intro d X K hc he h
    exact transfer hc he h
  · rintro ⟨n,X,K,hk,hc,he,h,hs⟩
    exact ⟨n,X,K,hk,hc,transfer hc he h,hs⟩
