import OMAStatements.S_arxiv_2008_08510
import Mathlib

open Set Filter
open scoped Topology

private lemma signs {f : ℝ → ℝ} {x : ℝ} (hd : HasDerivAt f (deriv f x) x) (hn : deriv f x < 0) (hz : f x = 0) :
    ∀ᶠ y in 𝓝[≠] x, (x < y → f y < 0) ∧ (y < x → 0 < f y) := by
  have h := (hasDerivAt_iff_tendsto_slope.mp hd).eventually_lt_const hn
  filter_upwards [h] with y hy
  rw [slope_def_field, hz, sub_zero] at hy
  constructor
  · intro hxy
    exact (div_neg_iff.mp hy).resolve_left (by intro hc; linarith [hc.2]) |>.1
  · intro hyx
    exact (div_neg_iff.mp hy).resolve_right (by intro hc; linarith [hc.2]) |>.1

private lemma orderedImpossible {b : ℝ} {f : ℝ → ℝ} (hd : ContDiffOn ℝ 1 f (Ioo 0 b))
    (hn : ∀ x ∈ Ioo 0 b, f x = 0 → deriv f x < 0) {x y : ℝ}
    (hx : x ∈ Ioo 0 b) (hy : y ∈ Ioo 0 b) (hxy : x < y) (fx : f x = 0) (fy : f y = 0) : False := by
  have hs (z : ℝ) (hz : z ∈ Ioo 0 b) (fz : f z = 0) := signs (((hd.differentiableOn one_ne_zero z hz).differentiableAt (isOpen_Ioo.mem_nhds hz)).hasDerivAt) (hn z hz fz) fz
  have hleft : ∀ᶠ t in 𝓝[<] y, 0 < f t := by
    filter_upwards [(hs y hy fy).filter_mono (nhdsWithin_mono _ (show Iio y ⊆ {y}ᶜ from fun t ht he => (ne_of_lt ht) he)), self_mem_nhdsWithin] with t ht hty using ht.2 hty
  obtain ⟨c, hcpos, hxc, hcy⟩ := (hleft.and ((eventually_gt_nhds hxy).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin)).exists
  have sub : Icc x c ⊆ Ioo 0 b := fun t ht => ⟨hx.1.trans_le ht.1, ht.2.trans_lt (hcy.trans hy.2)⟩
  let S := Icc x c ∩ f ⁻¹' Iic 0
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset ((hd.continuousOn.mono sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) (fun _ ht => ht.1)
  obtain ⟨z, hz, hmax⟩ := hcompact.exists_isGreatest (show S.Nonempty from ⟨x, ⟨⟨le_rfl,hxc.le⟩, fx.le⟩⟩)
  have hzc : z < c := lt_of_le_of_ne hz.1.2 (by intro e; have := hz.2; change f z ≤ 0 at this; subst z; linarith)
  have next : ∀ᶠ t in 𝓝[>] z, 0 < f t := by
    filter_upwards [(eventually_lt_nhds hzc).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t htc hzt
    by_contra! hh
    exact (not_le_of_gt hzt) (hmax ⟨⟨hz.1.1.trans (le_of_lt hzt), htc.le⟩, hh⟩)
  have cont := hd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds (sub hz.1))
  have fz : f z = 0 := le_antisymm hz.2 (ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds) (next.mono fun _ h => h.le))
  have neg := (hs z (sub hz.1) fz).filter_mono (nhdsWithin_mono _ (show Ioi z ⊆ {z}ᶜ from fun t ht he => (ne_of_gt ht) he))
  obtain ⟨t, h1, h2, h3⟩ := (next.and (neg.and self_mem_nhdsWithin)).exists
  exact (not_lt_of_ge h1.le) (h2.1 h3)

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_08510.main := by
  intro b f hd _ _ hex hn
  obtain ⟨x,hx,fx⟩ := hex
  refine ⟨x, ⟨hx,fx⟩, ?_⟩
  rintro y ⟨hy,fy⟩
  rcases lt_trichotomy y x with h|h|h
  · exact (orderedImpossible hd hn hy hx h fy fx).elim
  · exact h
  · exact (orderedImpossible hd hn hx hy h fx fy).elim
