import OMAStatements.S_arxiv_2509_04607
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_04607.main := by
  intro Λ Ξ _ _ _ _ _ _ p hp hrank Γ hanti hfin hinf
  set K := p.ker with hK
  obtain ⟨x, hxK, hx0⟩ : ∃ x ∈ K, x ≠ 0 := by
    by_contra h
    push Not at h
    have hinj : Function.Injective p.toIntLinearMap := by
      intro a b hab
      have hab' : p a = p b := hab
      have : a - b ∈ K := by
        rw [hK, AddMonoidHom.mem_ker, map_sub, hab', sub_self]
      by_contra hne
      exact sub_ne_zero.mpr hne (h _ this)
    have := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  have hratio : ∀ n, (((Γ n).map p).index : ℝ) / ((Γ n).index : ℝ) =
      ((((Γ n).relIndex K : ℕ) : ℝ))⁻¹ := by
    intro n
    rw [hK]
    have h1 := AddSubgroup.index_map (Γ n) p
    rw [AddMonoidHom.range_eq_top_of_surjective p hp, AddSubgroup.index_top, mul_one] at h1
    have h2 := AddSubgroup.relIndex_mul_index (le_sup_left : Γ n ≤ Γ n ⊔ p.ker)
    rw [AddSubgroup.relIndex_sup_left] at h2
    have hne : (Γ n).index ≠ 0 := (hfin n).index_ne_zero
    rw [← h2] at hne
    have hm : (Γ n ⊔ p.ker).index ≠ 0 := right_ne_zero_of_mul hne
    have hr : (Γ n).relIndex p.ker ≠ 0 := left_ne_zero_of_mul hne
    rw [h1, ← h2]
    push_cast
    field_simp
  have hr : Tendsto (fun n => (Γ n).relIndex K) atTop atTop := by
    apply tendsto_atTop_atTop_of_monotone
    · intro m n hmn
      have : (Γ n).relIndex K ≠ 0 := by
        have hne : (Γ n).index ≠ 0 := (hfin n).index_ne_zero
        intro h0
        exact hne (AddSubgroup.index_eq_zero_of_relIndex_eq_zero h0)
      exact AddSubgroup.relIndex_le_of_le_left (hanti hmn) this
    · intro M
      have hd : ∀ d : ℕ, ∃ n, 0 < d → d • x ∉ Γ n := by
        intro d
        by_cases hd0 : 0 < d
        · by_contra h
          push Not at h
          have hmem : d • x ∈ ⨅ n, Γ n := AddSubgroup.mem_iInf.2 fun n => (h n).2
          rw [hinf, AddSubgroup.mem_bot] at hmem
          have : (d : ℤ) • x = 0 := by rw [natCast_zsmul]; exact hmem
          rcases smul_eq_zero.mp this with h' | h'
          · omega
          · exact hx0 h'
        · exact ⟨0, fun h => absurd h hd0⟩
      choose nd hnd using hd
      set N := (Finset.range (M + 1)).sup nd with hN
      have hNd : ∀ d, 0 < d → d ≤ M → d • x ∉ Γ N := by
        intro d hd hdM hmem
        exact hnd d hd (hanti (Finset.le_sup (f := nd) (Finset.mem_range.2 (by omega))) hmem)
      refine ⟨N, ?_⟩
      have hfinN : (Γ N).relIndex K ≠ 0 := by
        have hne : (Γ N).index ≠ 0 := (hfin N).index_ne_zero
        intro h0
        exact hne (AddSubgroup.index_eq_zero_of_relIndex_eq_zero h0)
      have hQ : Finite (K ⧸ (Γ N).addSubgroupOf K) :=
        Nat.finite_of_card_ne_zero hfinN
      let y : K ⧸ (Γ N).addSubgroupOf K := ((⟨x, hxK⟩ : K) : K ⧸ (Γ N).addSubgroupOf K)
      have hord : M < addOrderOf y := by
        by_contra hle
        push Not at hle
        have hpos := addOrderOf_pos y
        have h0 := addOrderOf_nsmul_eq_zero y
        apply hNd _ hpos hle
        have h0' : ((addOrderOf y • (⟨x, hxK⟩ : K) : K) : K ⧸ (Γ N).addSubgroupOf K) = 0 := by
          rw [QuotientAddGroup.mk_nsmul]; exact h0
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0'
        simpa using h0'
      calc M ≤ addOrderOf y := hord.le
        _ ≤ Nat.card (K ⧸ (Γ N).addSubgroupOf K) := addOrderOf_le_card
        _ = (Γ N).relIndex K := rfl
  have h3 : Tendsto (fun n => ((((Γ n).relIndex K : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hr).inv_tendsto_atTop
  exact h3.congr (fun n => (hratio n).symm)
