import OMAStatements.S_mo_214596
import Mathlib

open Filter Topology

namespace OMA214596

open OMA.S_mo_214596

theorem sub_unif {α : Type*} {F : ℕ → α → ℝ} {f : α → ℝ} {s : Set α}
    (h : TendstoUniformlyOn F f atTop s) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoUniformlyOn (fun k => F (φ k)) f atTop s :=
  fun u hu => hφ.tendsto_atTop.eventually (h u hu)

end OMA214596

open OMA.S_mo_214596 OMA214596 in
theorem OMA.solution : type_of% @OMA.S_mo_214596.main := by
  intro n m K H G Hn Gn x xlim hK hKc hHc hHconv hGc hGconv hslater hHn hGn hx hopt hsub
  obtain ⟨φ, hφ, hlim⟩ := hsub
  have hxK : ∀ N, x N ∈ K := fun N => (hx N).1
  have hxG : ∀ N i, Gn N i (x N) ≤ 0 := fun N i => Set.mem_iInter.mp (hx N).2 i
  have hlimK : xlim ∈ K :=
    hK.isClosed.mem_of_tendsto hlim (Eventually.of_forall (fun k => hxK (φ k)))
  have hlimW : Tendsto (x ∘ φ) atTop (𝓝[K] xlim) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall (fun k => hxK (φ k))⟩
  refine ⟨hlimK, ?_, ?_⟩
  · intro i
    have ht := (sub_unif (hGn i) hφ).tendsto_comp ((hGc i) xlim hlimK) hlimW
    exact le_of_tendsto' ht (fun k => hxG (φ k) i)
  · intro z hz hGz
    obtain ⟨y, hy, hGy⟩ := hslater
    set zt : ℝ → E n := fun t => (1 - t) • z + t • y with hzt
    have hztK : ∀ t ∈ Set.Icc (0 : ℝ) 1, zt t ∈ K := by
      intro t ht
      exact hKc hz hy (by linarith [ht.2]) ht.1 (by ring)
    have hztG : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ i, G i (zt t) < 0 := by
      intro t ht i
      have h1 := (hGconv i).2 hz hy (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ht.1.le (by ring)
      simp only [smul_eq_mul] at h1
      have h2 : (1 - t) * G i z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) (hGz i)
      have h3 : t * G i y < 0 := mul_neg_of_pos_of_neg ht.1 (hGy i)
      show G i ((1 - t) • z + t • y) < 0
      linarith
    have hA : ∀ t ∈ Set.Ioo (0 : ℝ) 1, H xlim ≤ H (zt t) := by
      intro t ht
      have htK : zt t ∈ K := hztK t ⟨ht.1.le, ht.2.le⟩
      have hev : ∀ᶠ N in atTop, zt t ∈ FeasN Gn K N := by
        have : ∀ i, ∀ᶠ N in atTop, Gn N i (zt t) < 0 := by
          intro i
          have := (hGn i).tendsto_at htK
          exact this.eventually (gt_mem_nhds (hztG t ⟨ht.1, ht.2.le⟩ i))
        rw [← eventually_all] at this
        filter_upwards [this] with N hN
        exact ⟨htK, Set.mem_iInter.mpr (fun i => (hN i).le)⟩
      have hev' : ∀ᶠ k in atTop, Hn (φ k) (x (φ k)) ≤ Hn (φ k) (zt t) :=
        hφ.tendsto_atTop.eventually (by
          filter_upwards [hev] with N hN
          exact hopt N (zt t) hN)
      have t1 := (sub_unif hHn hφ).tendsto_comp (hHc xlim hlimK) hlimW
      have t2 := ((hHn.tendsto_at htK).comp hφ.tendsto_atTop)
      exact le_of_tendsto_of_tendsto t1 t2 hev'
    have hB : Tendsto (fun t => H (zt t)) (𝓝[>] 0) (𝓝 (H z)) := by
      have hc : Tendsto zt (𝓝[>] 0) (𝓝[K] z) := by
        apply tendsto_nhdsWithin_iff.mpr
        constructor
        · have : Continuous zt := by
            rw [hzt]; fun_prop
          have h0 : zt 0 = z := by simp [hzt]
          have := this.tendsto 0
          rw [h0] at this
          exact this.mono_left nhdsWithin_le_nhds
        · have : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
            nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
          filter_upwards [this, self_mem_nhdsWithin] with t ht1 ht0
          exact hztK t ⟨le_of_lt ht0, ht1.le⟩
      exact (hHc z hz).tendsto.comp hc
    apply ge_of_tendsto hB
    have : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 := nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
    filter_upwards [this, self_mem_nhdsWithin] with t ht1 ht0
    exact hA t ⟨ht0, ht1⟩
