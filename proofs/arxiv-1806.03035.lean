import OMAStatements.S_arxiv_1806_03035
import Mathlib

/-!
Proof of Lemma `prod` from arxiv:1806.03035.

Given `ℂ`-linearly independent `v₁, v₂ : Fin 2 → ℂ` and `ℝ`-linearly independent pairs
`(u₁, w₁)` in `curveLattice Λ v₁` and `(u₂, w₂)` in `curveLattice Λ v₂`:
1. The `ℂ`-linear map `A : (z₀, z₁) ↦ z₀ • v₁ + z₁ • v₂` is a `ℂ`-linear equivalence and maps
   `prodLattice (curveLattice Λ v₁) (curveLattice Λ v₂)` into `Λ`.
2. The four vectors `e = ![u₁ • v₁, w₁ • v₁, u₂ • v₂, w₂ • v₂]` lie in `Λ' = A(Γ₁ × Γ₂)` and
   form an `ℝ`-basis of `Fin 2 → ℂ`.
3. Every `x ∈ Λ` shifts by an integer combination of `e` into the compact unit parallelepiped
   `K = {y | ∀ i, b.repr y i ∈ [0, 1]}`. Since `Λ` is discrete (hence closed in `Fin 2 → ℂ`),
   `K ∩ Λ` is finite, so `Λ ⧸ Λ'.addSubgroupOf Λ` is finite.
4. Taking `m = Nat.card (Λ ⧸ Λ'.addSubgroupOf Λ) > 0`, Lagrange's theorem gives `m • x ∈ Λ'` for
   every `x ∈ Λ`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_03035.main := by
  intro Λ hdisc v₁ v₂ hv ⟨u₁, w₁, h1, hu₁, hw₁⟩ ⟨u₂, w₂, h2, hu₂, hw₂⟩
  let A_lin : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun z => z 0 • v₁ + z 1 • v₂
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply] }
  have hA_inj : Function.Injective A_lin := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hsum : ∑ i : Fin 2, z i • (![v₁, v₂] i) = 0 := by
      simpa [Fin.sum_univ_two, A_lin] using hz
    have hzero := Fintype.linearIndependent_iff.mp hv z hsum
    ext i
    exact hzero i
  have hA_bij : Function.Bijective A_lin :=
    ⟨hA_inj, LinearMap.surjective_of_injective hA_inj⟩
  let A : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) := LinearEquiv.ofBijective A_lin hA_bij
  refine ⟨A, ?_⟩
  let Γ₁ := OMA.S_arxiv_1806_03035.curveLattice Λ v₁
  let Γ₂ := OMA.S_arxiv_1806_03035.curveLattice Λ v₂
  let Λ' : AddSubgroup (Fin 2 → ℂ) :=
    (OMA.S_arxiv_1806_03035.prodLattice Γ₁ Γ₂).map A.toAddMonoidHom
  have hle : Λ' ≤ Λ := by
    rintro _ ⟨z, ⟨hz0, hz1⟩, rfl⟩
    exact Λ.add_mem hz0 hz1
  let e : Fin 4 → (Fin 2 → ℂ) := ![u₁ • v₁, w₁ • v₁, u₂ • v₂, w₂ • v₂]
  have he_mem : ∀ i : Fin 4, e i ∈ Λ' := by
    intro i
    fin_cases i
    · exact ⟨![u₁, 0], ⟨hu₁, Γ₂.zero_mem⟩, by simp [A, A_lin, e]⟩
    · exact ⟨![w₁, 0], ⟨hw₁, Γ₂.zero_mem⟩, by simp [A, A_lin, e]⟩
    · exact ⟨![0, u₂], ⟨Γ₁.zero_mem, hu₂⟩, by simp [A, A_lin, e]⟩
    · exact ⟨![0, w₂], ⟨Γ₁.zero_mem, hw₂⟩, by simp [A, A_lin, e]⟩
  have he_li : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum2 : (c 0 • u₁ + c 1 • w₁) • v₁ + (c 2 • u₂ + c 3 • w₂) • v₂ = 0 := by
      have h0 : c 0 • (u₁ • v₁) + c 1 • (w₁ • v₁) + c 2 • (u₂ • v₂) + c 3 • (w₂ • v₂) = 0 := by
        simpa [Fin.sum_univ_four, e, add_assoc] using hc
      simpa [add_smul, Complex.real_smul, mul_smul, add_assoc] using h0
    have hli2 : ∑ i : Fin 2, (![c 0 • u₁ + c 1 • w₁, c 2 • u₂ + c 3 • w₂] i) • (![v₁, v₂] i) = 0 := by
      simpa [Fin.sum_univ_two] using hsum2
    have hz2 := Fintype.linearIndependent_iff.mp hv
      ![c 0 • u₁ + c 1 • w₁, c 2 • u₂ + c 3 • w₂] hli2
    have h1_zero : ∑ i : Fin 2, (![c 0, c 1] i) • (![u₁, w₁] i) = 0 := by
      simpa [Fin.sum_univ_two] using hz2 0
    have h2_zero : ∑ i : Fin 2, (![c 2, c 3] i) • (![u₂, w₂] i) = 0 := by
      simpa [Fin.sum_univ_two] using hz2 1
    have hc1 := Fintype.linearIndependent_iff.mp h1 ![c 0, c 1] h1_zero
    have hc2 := Fintype.linearIndependent_iff.mp h2 ![c 2, c 3] h2_zero
    intro i
    fin_cases i
    · exact hc1 0
    · exact hc1 1
    · exact hc2 0
    · exact hc2 1
  have hfinrank : Fintype.card (Fin 4) = Module.finrank ℝ (Fin 2 → ℂ) := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  let b : Module.Basis (Fin 4) ℝ (Fin 2 → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank he_li hfinrank
  have hb_apply : ∀ i : Fin 4, b i = e i := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank he_li hfinrank) i
  let box : Set (Fin 4 → ℝ) := Set.pi Set.univ fun _ : Fin 4 => Set.Icc (0 : ℝ) 1
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  let K : Set (Fin 2 → ℂ) := b.equivFun.symm '' box
  have hK_comp : IsCompact K := hbox_comp.image b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional
  have hΛ_closed : IsClosed (Λ : Set (Fin 2 → ℂ)) :=
    AddSubgroup.isClosed_of_discrete (G := Fin 2 → ℂ)
  have hKΛ_comp : IsCompact (K ∩ (Λ : Set (Fin 2 → ℂ))) := hK_comp.inter_right hΛ_closed
  have hKΛ_disc : IsDiscrete (K ∩ (Λ : Set (Fin 2 → ℂ))) := by
    have hΛ_disc : IsDiscrete (Λ : Set (Fin 2 → ℂ)) :=
      isDiscrete_iff_discreteTopology.mpr hdisc
    exact hΛ_disc.mono Set.inter_subset_right
  have hKΛ_fin : Set.Finite (K ∩ (Λ : Set (Fin 2 → ℂ))) :=
    hKΛ_comp.finite hKΛ_disc
  have hfin_quot : Finite (Λ ⧸ Λ'.addSubgroupOf Λ) := by
    have : Finite ↑(K ∩ (Λ : Set (Fin 2 → ℂ))) := hKΛ_fin.to_subtype
    let φ : ↑(K ∩ (Λ : Set (Fin 2 → ℂ))) → Λ ⧸ Λ'.addSubgroupOf Λ :=
      fun y => QuotientAddGroup.mk ⟨y.1, y.2.2⟩
    refine Finite.of_surjective φ ?_
    intro q
    refine QuotientAddGroup.induction_on q fun x => ?_
    let z : Fin 2 → ℂ := ∑ i : Fin 4, ⌊b.repr x.1 i⌋ • e i
    have hz_mem : z ∈ Λ' := Λ'.sum_mem fun i _ => Λ'.zsmul_mem (he_mem i) _
    have hy_Λ : x.1 - z ∈ Λ := Λ.sub_mem x.2 (hle hz_mem)
    have hy_K : x.1 - z ∈ K := by
      refine ⟨fun i => b.repr (x.1 - z) i, ?_, ?_⟩
      · intro i _
        have hrepr : b.repr z i = (⌊b.repr x.1 i⌋ : ℝ) := by
          have hz_real : z = ∑ j : Fin 4, (⌊b.repr x.1 j⌋ : ℝ) • b j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hb_apply, Int.cast_smul_eq_zsmul]
          rw [hz_real, map_sum, Finsupp.finsetSum_apply]
          rw [Finset.sum_eq_single i]
          · simp [map_smul, Module.Basis.repr_self]
          · intro j _ hji
            simp [map_smul, Module.Basis.repr_self, Finsupp.single_eq_of_ne hji.symm]
          · simp
        change b.repr (x.1 - z) i ∈ Set.Icc (0 : ℝ) 1
        rw [map_sub, Finsupp.sub_apply, hrepr]
        exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (b.repr x.1 i)]⟩
      · exact b.equivFun.symm_apply_apply (x.1 - z)
    refine ⟨⟨x.1 - z, hy_K, hy_Λ⟩, ?_⟩
    change QuotientAddGroup.mk ⟨x.1 - z, hy_Λ⟩ = QuotientAddGroup.mk x
    rw [QuotientAddGroup.eq]
    have hdiff : -(⟨x.1 - z, hy_Λ⟩ : Λ) + x = ⟨z, hle hz_mem⟩ := by
      ext
      simp
    rw [hdiff]
    exact hz_mem
  refine ⟨hle, hfin_quot, ?_⟩
  let m : ℕ := Nat.card (Λ ⧸ Λ'.addSubgroupOf Λ)
  have : Finite (Λ ⧸ Λ'.addSubgroupOf Λ) := hfin_quot
  have hm_pos : 0 < m := Nat.card_pos
  refine ⟨m, hm_pos, fun x hx => ?_⟩
  have hzero : m • (QuotientAddGroup.mk ⟨x, hx⟩ : Λ ⧸ Λ'.addSubgroupOf Λ) = 0 := by
    have hdvd : addOrderOf (QuotientAddGroup.mk ⟨x, hx⟩ : Λ ⧸ Λ'.addSubgroupOf Λ) ∣ m :=
      addOrderOf_dvd_natCard _
    rcases hdvd with ⟨k, hk⟩
    rw [hk, mul_comm, mul_nsmul', addOrderOf_nsmul_eq_zero, nsmul_zero]
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hzero
  exact hzero
