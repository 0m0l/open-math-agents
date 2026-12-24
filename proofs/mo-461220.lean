import OMAStatements.S_mo_461220
import Mathlib
-- Credit: @pankajarm
-- Route: (3) → (4) uses that ker Γ is open in H (no small subgroups in GL(V)), so G/ker Γ → G/H is a covering with
-- deck group H/ker Γ and the monodromy map from the fundamental group onto H/ker Γ is surjective.
-- (4) → (3) uses only that the fundamental group of SO(3)/H is countable when H has a nontrivial identity component:
-- then H contains a full circle, SO(3)/H is a sphere or a projective plane, and nearby loops there are homotopic.

open scoped Topology Pointwise Matrix unitInterval

namespace MO461220


section Cover
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (H : Subgroup G) (N : Subgroup H) [N.Normal]

/-- The image of `N` in the ambient group. -/
abbrev up : Subgroup G := N.map H.subtype

lemma mem_up {g : G} : g ∈ up H N ↔ ∃ h : g ∈ H, (⟨g, h⟩ : H) ∈ N := by
  simp [up, Subgroup.mem_map]

/-- right translation action of `H ⧸ N` on `G ⧸ N`. -/
def actFun : H ⧸ N → G ⧸ up H N → G ⧸ up H N :=
  Quotient.map₂ (fun h g => g * (h : G)⁻¹) (by
    intro h₁ h₂ hh g₁ g₂ hg
    change QuotientGroup.leftRel _ _ _ at hh hg
    change QuotientGroup.leftRel _ _ _
    rw [QuotientGroup.leftRel_apply] at *
    rw [mem_up] at hg ⊢
    obtain ⟨h1, h2⟩ := hg
    have h3 : (h₁ * (⟨_, h1⟩ : H) * h₁⁻¹) * (h₁ * (h₁⁻¹ * h₂)⁻¹ * h₁⁻¹) ∈ N :=
      N.mul_mem (‹N.Normal›.conj_mem _ h2 _) (‹N.Normal›.conj_mem _ (N.inv_mem hh) _)
    have h4 : (g₁ * (h₁ : G)⁻¹)⁻¹ * (g₂ * (h₂ : G)⁻¹) =
        (((h₁ * (⟨_, h1⟩ : H) * h₁⁻¹) * (h₁ * (h₁⁻¹ * h₂)⁻¹ * h₁⁻¹) : H) : G) := by
      push_cast
      group
    rw [h4]
    exact ⟨Subtype.property _, h3⟩)

lemma actFun_mk (h : H) (g : G) :
    actFun H N (QuotientGroup.mk h) (QuotientGroup.mk g) = QuotientGroup.mk (g * (h : G)⁻¹) := rfl

instance actInst : MulAction (H ⧸ N) (G ⧸ up H N) where
  smul := actFun H N
  one_smul := by
    intro e
    induction e using QuotientGroup.induction_on with
    | H g =>
      change actFun H N (QuotientGroup.mk 1) _ = _
      rw [actFun_mk]; simp
  mul_smul := by
    intro a b e
    induction e using QuotientGroup.induction_on with
    | H g =>
      induction a using QuotientGroup.induction_on with
      | H a =>
        induction b using QuotientGroup.induction_on with
        | H b =>
          change actFun H N (QuotientGroup.mk (a * b)) _ = actFun H N _ (actFun H N _ _)
          rw [actFun_mk, actFun_mk, actFun_mk]; simp [mul_assoc]

lemma smul_mk (h : H) (g : G) :
    (QuotientGroup.mk h : H ⧸ N) • (QuotientGroup.mk g : G ⧸ up H N)
      = QuotientGroup.mk (g * (h : G)⁻¹) := rfl

lemma up_le : up H N ≤ H := by
  intro g hg
  rw [mem_up] at hg
  exact hg.1

/-- projection -/
def pr : G ⧸ up H N → G ⧸ H := Subgroup.quotientMapOfLE (up_le H N)

lemma pr_mk (g : G) : pr H N (QuotientGroup.mk g) = QuotientGroup.mk g := rfl

lemma pr_cover (hN : IsOpen (N : Set H)) : IsQuotientCoveringMap (pr H N) (H ⧸ N) where
  toIsQuotientMap := by
    have h1 : Continuous (pr H N) := by
      refine continuous_quot_lift _ ?_
      exact QuotientGroup.continuous_mk
    refine Topology.IsQuotientMap.of_comp (f := (QuotientGroup.mk : G → G ⧸ up H N)) 
      QuotientGroup.continuous_mk h1 ?_
    exact isQuotientMap_quotient_mk'
  continuous_const_smul q := by
    induction q using QuotientGroup.induction_on with
    | H h =>
      refine continuous_quot_lift _ ?_
      exact QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const)
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    induction e₁ using QuotientGroup.induction_on with
    | H g₁ =>
      induction e₂ using QuotientGroup.induction_on with
      | H g₂ =>
        rw [pr_mk, pr_mk, QuotientGroup.eq]
        constructor
        · intro h
          refine ⟨QuotientGroup.mk ⟨_, h⟩, ?_⟩
          change (QuotientGroup.mk _ : H ⧸ N) • (QuotientGroup.mk g₂ : G ⧸ up H N) = _
          rw [smul_mk]
          simp
        · rintro ⟨q, hq⟩
          induction q using QuotientGroup.induction_on with
          | H h =>
            change (QuotientGroup.mk _ : H ⧸ N) • (QuotientGroup.mk g₂ : G ⧸ up H N) = _ at hq
            rw [smul_mk, QuotientGroup.eq] at hq
            have h1 := up_le H N hq
            have h2 : g₁⁻¹ * g₂ = ((g₂ * (h : G)⁻¹)⁻¹ * g₁)⁻¹ * h := by group
            rw [h2]
            exact H.mul_mem (H.inv_mem h1) h.2
  disjoint e := by
    induction e using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨V, hVo, hV⟩ := isOpen_induced_iff.mp hN
      have h1V : (1 : G) ∈ V := by
        have : (1 : H) ∈ ((↑) : H → G) ⁻¹' V := by rw [hV]; exact N.one_mem
        simpa using this
      have hc : ContinuousAt (fun p : G × G => p.2⁻¹ * p.1) (1, 1) := by fun_prop
      have hV' : V ∈ 𝓝 ((fun p : G × G => p.2⁻¹ * p.1) (1, 1)) := by
        simpa using hVo.mem_nhds h1V
      have h2 := hc hV'
      rw [nhds_prod_eq, Filter.mem_map, Filter.mem_prod_same_iff] at h2
      obtain ⟨W, hW, hWV⟩ := h2
      refine ⟨QuotientGroup.mk '' ((g * ·) '' W), ?_, ?_⟩
      · refine QuotientGroup.isOpenMap_coe.image_mem_nhds ?_
        have := (Homeomorph.mulLeft g).isOpenMap.image_mem_nhds hW
        simpa using this
      · rintro q ⟨x, ⟨y, ⟨_, ⟨w₁, hw₁, rfl⟩, rfl⟩, hy⟩, ⟨_, ⟨w₂, hw₂, rfl⟩, rfl⟩⟩
        induction q using QuotientGroup.induction_on with
        | H h =>
          change (QuotientGroup.mk _ : H ⧸ N) • (QuotientGroup.mk (g * w₁) : G ⧸ up H N) =
            QuotientGroup.mk (g * w₂) at hy
          rw [smul_mk, QuotientGroup.eq, mem_up] at hy
          obtain ⟨h3, h4⟩ := hy
          have h5 : w₂⁻¹ * w₁ ∈ H := by
            have : w₂⁻¹ * w₁ = ((g * w₁ * (h : G)⁻¹)⁻¹ * (g * w₂))⁻¹ * h := by group
            rw [this]
            exact H.mul_mem (H.inv_mem h3) h.2
          have h6 : (⟨_, h5⟩ : H) ∈ N := by
            have h7 : w₂⁻¹ * w₁ ∈ V := hWV (Set.mk_mem_prod hw₁ hw₂)
            have : (⟨_, h5⟩ : H) ∈ ((↑) : H → G) ⁻¹' V := h7
            rw [hV] at this
            exact this
          have h8 : h = (⟨_, h3⟩ : H) * ⟨_, h5⟩ := by
            ext
            push_cast
            group
          rw [QuotientGroup.eq_one_iff, h8]
          exact N.mul_mem h4 h6

lemma exists_surj [PathConnectedSpace G] (hN : IsOpen (N : Set H)) :
    ∃ ψ : FundamentalGroup (G ⧸ H) (QuotientGroup.mk 1) →* H ⧸ N, Function.Surjective ψ := by
  have hp := pr_cover H N hN
  haveI : PathConnectedSpace (G ⧸ up H N) :=
    QuotientGroup.mk_surjective.pathConnectedSpace QuotientGroup.continuous_mk
  let e : pr H N ⁻¹' {(QuotientGroup.mk 1 : G ⧸ H)} := ⟨QuotientGroup.mk 1, rfl⟩
  refine ⟨(MulEquiv.inv' (H ⧸ N)).symm.toMonoidHom.comp (hp.fundamentalGroupToMulOpposite e), ?_⟩
  exact (MulEquiv.inv' (H ⧸ N)).symm.surjective.comp
    (hp.fundamentalGroupToMulOpposite_surjective e)

end Cover

section NSS

/-- entrywise no small subgroups -/
lemma nss {n : Type} [Fintype n] [DecidableEq n] {K : Type} [Group K]
    (M : K →* Matrix n n ℂ)
    (h : ∀ k i j, ‖M k i j - (1 : Matrix n n ℂ) i j‖ ≤ 1 / (2 * (Fintype.card n + 1))) (k : K) :
    M k = 1 := by
  set δ : ℝ := 1 / (2 * (Fintype.card n + 1)) with hδ
  have hc0 : (0 : ℝ) ≤ Fintype.card n := by positivity
  have hδ0 : 0 < δ := by positivity
  have hnδ : (Fintype.card n : ℝ) * δ ≤ 1 / 2 := by
    rw [hδ, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have key : ∀ m : ℕ, ∀ k i j, ‖M k i j - (1 : Matrix n n ℂ) i j‖ ≤ (3 / 4) ^ m * δ := by
    intro m
    induction m with
    | zero => simpa using h
    | succ m ih =>
      intro k i j
      set c := (3 / 4 : ℝ) ^ m * δ with hc
      have hcpos : 0 ≤ c := by positivity
      have hcδ : c ≤ δ := by
        have : (3 / 4 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have e1 : (M k - 1) + (M k - 1) = (M (k * k) - 1) - (M k - 1) * (M k - 1) := by
        rw [map_mul]; noncomm_ring
      have e2 := congrFun (congrFun e1 i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply] at e2
      have h1 : ‖∑ l, (M k i l - (1 : Matrix n n ℂ) i l) * (M k l j - (1 : Matrix n n ℂ) l j)‖
          ≤ Fintype.card n * (c * c) := by
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ l : n, c * c := by
              refine Finset.sum_le_sum fun l _ => ?_
              rw [norm_mul]
              exact mul_le_mul (ih k i l) (ih k l j) (norm_nonneg _) hcpos
          _ = _ := by simp
      have h2 : ‖(M k i j - (1 : Matrix n n ℂ) i j) + (M k i j - (1 : Matrix n n ℂ) i j)‖
          ≤ c + Fintype.card n * (c * c) := by
        rw [e2]
        exact (norm_sub_le _ _).trans (add_le_add (ih _ _ _) h1)
      rw [← two_mul, norm_mul] at h2
      simp only [Complex.norm_ofNat] at h2
      have h3 : (Fintype.card n : ℝ) * (c * c) ≤ 1 / 2 * c := by
        have : (Fintype.card n : ℝ) * c ≤ 1 / 2 := le_trans (by gcongr) hnδ
        nlinarith
      have h4 : (3 / 4 : ℝ) ^ (m + 1) * δ = 3 / 4 * c := by rw [hc]; ring
      rw [h4]
      linarith
  ext i j
  have h5 : ‖M k i j - (1 : Matrix n n ℂ) i j‖ ≤ 0 := by
    have ht : Filter.Tendsto (fun m : ℕ => (3 / 4 : ℝ) ^ m * δ) Filter.atTop (𝓝 (0 * δ)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
    rw [zero_mul] at ht
    exact ge_of_tendsto' ht fun m => key m k i j
  have := norm_le_zero_iff.mp h5
  exact sub_eq_zero.mp this

open OMA.S_mo_461220

variable {H : Type} [Group H] [TopologicalSpace H]
  {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [Module.Finite ℂ V]

/-- matrix form of the representation -/
noncomputable def mat (Γ : Representation ℂ H V) :
    H →* Matrix (Module.Free.ChooseBasisIndex ℂ V) (Module.Free.ChooseBasisIndex ℂ V) ℂ :=
  ((LinearMap.toMatrixAlgEquiv (Module.Free.chooseBasis ℂ V)).toAlgHom.toRingHom.toMonoidHom).comp Γ

lemma mat_eq_one (Γ : Representation ℂ H V) (h : H) : mat Γ h = 1 ↔ Γ h = 1 := by
  change LinearMap.toMatrixAlgEquiv (Module.Free.chooseBasis ℂ V) (Γ h) = 1 ↔ _
  exact map_eq_one_iff _ (LinearMap.toMatrixAlgEquiv (Module.Free.chooseBasis ℂ V)).injective

lemma mat_cont (Γ : Representation ℂ H V)
    (hc : Continuous (fun p : H × V => Γ p.1 p.2)) (i j) :
    Continuous fun h => mat Γ h i j := by
  have e : ∀ h, mat Γ h i j = (Module.Free.chooseBasis ℂ V).coord i
      (Γ h (Module.Free.chooseBasis ℂ V j)) := by
    intro h
    change LinearMap.toMatrixAlgEquiv (Module.Free.chooseBasis ℂ V) (Γ h) i j = _
    rw [LinearMap.toMatrixAlgEquiv_apply]
    rfl
  simp_rw [e]
  refine (LinearMap.continuous_of_finiteDimensional _).comp ?_
  exact hc.comp (continuous_id.prodMk continuous_const)

lemma ker_open [IsTopologicalGroup H] [CompactSpace H] [T2Space H] (Γ : Representation ℂ H V)
    (hc : Continuous (fun p : H × V => Γ p.1 p.2))
    (h0 : ∀ h ∈ connectedComponent (1 : H), Γ h = 1) :
    IsOpen (Γ.ker : Set H) := by
  classical
  set n := Module.Free.ChooseBasisIndex ℂ V
  let U : Set H := {h | ∀ i j, ‖mat Γ h i j - (1 : Matrix n n ℂ) i j‖ < 1 / (2 * (Fintype.card n + 1))}
  have hU : IsOpen U := by
    have : U = ⋂ i, ⋂ j, {h | ‖mat Γ h i j - (1 : Matrix n n ℂ) i j‖
        < 1 / (2 * (Fintype.card n + 1))} := by
      ext h; simp [U]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    exact isOpen_lt ((mat_cont Γ hc i j).sub continuous_const).norm continuous_const
  have hsub : (⋂ s : { s : Set H // IsClopen s ∧ (1 : H) ∈ s }, (s : Set H)) ⊆ U := by
    rw [← connectedComponent_eq_iInter_isClopen]
    intro h hh i j
    rw [(mat_eq_one Γ h).mpr (h0 h hh), sub_self, norm_zero]
    positivity
  haveI : Nonempty { s : Set H // IsClopen s ∧ (1 : H) ∈ s } := ⟨⟨Set.univ, isClopen_univ, trivial⟩⟩
  obtain ⟨⟨Z, hZ, h1Z⟩, hZU⟩ := exists_subset_nhds_of_isCompact
    (V := fun s : { s : Set H // IsClopen s ∧ (1 : H) ∈ s } => (s : Set H))
    (by
      intro a b
      exact ⟨⟨a.1 ∩ b.1, a.2.1.inter b.2.1, a.2.2, b.2.2⟩, Set.inter_subset_left,
        Set.inter_subset_right⟩)
    (fun s => s.2.1.isClosed.isCompact) (fun x hx => hU.mem_nhds (hsub hx))
  obtain ⟨K, hK⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hZ h1Z
  refine Subgroup.isOpen_mono (H₁ := K.toSubgroup) ?_ K.isOpen
  intro k hk
  rw [MonoidHom.mem_ker, ← mat_eq_one]
  exact nss ((mat Γ).comp K.toSubgroup.subtype)
    (fun k i j => (hZU (hK k.2) i j).le) ⟨k, hk⟩

lemma trivial_of_countable (Γ : Representation ℂ H V)
    (hc : Continuous (fun p : H × V => Γ p.1 p.2)) [Countable (H ⧸ Γ.ker)]
    (h : H) (hh : h ∈ connectedComponent (1 : H)) : Γ h = 1 := by
  rw [← mat_eq_one]
  ext i j
  have h1 : (Set.range fun h => mat Γ h i j).Countable := by
    let f : H ⧸ Γ.ker → ℂ := fun q => mat Γ q.out i j
    refine (Set.countable_range f).mono ?_
    rintro _ ⟨h, rfl⟩
    refine ⟨QuotientGroup.mk h, ?_⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul Γ.ker h
    change mat Γ (Quotient.out (QuotientGroup.mk h : H ⧸ Γ.ker)) i j = _
    rw [hk, map_mul, (mat_eq_one Γ k).mpr k.2, mul_one]
  have h2 : ((fun h => mat Γ h i j) '' connectedComponent (1 : H)).Subsingleton := by
    refine h1.isTotallyDisconnected _ (Set.image_subset_range _ _) ?_
    exact isPreconnected_connectedComponent.image _ (mat_cont Γ hc i j).continuousOn
  have h3 := h2 ⟨h, hh, rfl⟩ ⟨1, mem_connectedComponent, rfl⟩
  simpa using h3

end NSS

section SO

abbrev SO : Type := OMA.S_mo_461220.SO3

lemma so_mul_tr (g : SO) : g.1 * g.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp g.2.1
lemma so_tr_mul (g : SO) : g.1ᵀ * g.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp g.2.1
lemma so_det (g : SO) : g.1.det = 1 := g.2.2
lemma so_inv (g : SO) : (g⁻¹).1 = g.1ᵀ := rfl
lemma so_mul (g h : SO) : (g * h).1 = g.1 * h.1 := rfl
lemma so_one : (1 : SO).1 = 1 := rfl

def soMk (M : Matrix (Fin 3) (Fin 3) ℝ) (h : M * Mᵀ = 1) (hd : M.det = 1) : SO :=
  ⟨M, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr h, hd⟩

instance soTop : IsTopologicalGroup SO where
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val (p := fun M => M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)).matrix_transpose

lemma so_entry (g : SO) (i j) : |g.1 i j| ≤ 1 := by
  have h := congrFun (congrFun (so_mul_tr g) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : g.1 i j * g.1 i j ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun j => g.1 i j * g.1ᵀ j i)
      (fun j _ => mul_self_nonneg (g.1 i j)) (Finset.mem_univ j)
  exact abs_le_one_iff_mul_self_le_one.mpr h2

instance soCompact : CompactSpace SO := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin 3 => Set.pi Set.univ fun _ : Fin 3 =>
      Set.Icc (-1 : ℝ) 1) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hc : IsClosed {M : Matrix (Fin 3) (Fin 3) ℝ | M * Mᵀ = 1 ∧ M.det = 1} := by
    refine IsClosed.inter ?_ ?_
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  have h2 : IsCompact {M : Matrix (Fin 3) (Fin 3) ℝ | M * Mᵀ = 1 ∧ M.det = 1} := by
    refine hK.of_isClosed_subset hc ?_
    rintro M ⟨h1, h2⟩ i _ j _
    exact abs_le.mp (so_entry (soMk M h1 h2) i j)
  have h3 : (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) =
      {M | M * Mᵀ = 1 ∧ M.det = 1} := by
    ext M
    exact and_congr_left' (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ)
  exact isCompact_iff_compactSpace.mp (h3 ▸ h2)

instance soT2 : T2Space SO := inferInstance

/-- rotation about the last axis -/
def rz (C S : ℝ) (h : C ^ 2 + S ^ 2 = 1) : SO :=
  soMk !![C, -S, 0; S, C, 0; 0, 0, 1]
    (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;> linarith)
    (by simp [Matrix.det_fin_three]; linarith)

lemma rz_val (C S : ℝ) (h : C ^ 2 + S ^ 2 = 1) :
    (rz C S h).1 = !![C, -S, 0; S, C, 0; 0, 0, 1] := rfl

abbrev e3 : Fin 3 → ℝ := ![0, 0, 1]

lemma so_dot (g : SO) (v w : Fin 3 → ℝ) : (g.1 *ᵥ v) ⬝ᵥ (g.1 *ᵥ w) = v ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, so_tr_mul, Matrix.vecMul_one]

lemma stab_e3 (g : SO) (hg : g.1 *ᵥ e3 = e3) : ∃ C S h, g = rz C S h := by
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
  have hr := congrFun (congrFun (so_mul_tr g) 2) 2
  have c00 := congrFun (congrFun (so_tr_mul g) 0) 0
  have c11 := congrFun (congrFun (so_tr_mul g) 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_three] at hr c00 c11
  have hd := so_det g
  rw [Matrix.det_fin_three] at hd
  rw [h2] at hr
  have h20 : g.1 2 0 = 0 := by nlinarith [mul_self_nonneg (g.1 2 0), mul_self_nonneg (g.1 2 1)]
  have h21 : g.1 2 1 = 0 := by nlinarith [mul_self_nonneg (g.1 2 0), mul_self_nonneg (g.1 2 1)]
  rw [h20] at c00
  rw [h21] at c11
  rw [h0, h1, h2, h20, h21] at hd
  have hz : (g.1 0 0 - g.1 1 1) ^ 2 + (g.1 0 1 + g.1 1 0) ^ 2 = 0 := by nlinarith
  have hz1 : g.1 0 0 - g.1 1 1 = 0 := by
    nlinarith [sq_nonneg (g.1 0 0 - g.1 1 1), sq_nonneg (g.1 0 1 + g.1 1 0)]
  have hz2 : g.1 0 1 + g.1 1 0 = 0 := by
    nlinarith [sq_nonneg (g.1 0 0 - g.1 1 1), sq_nonneg (g.1 0 1 + g.1 1 0)]
  refine ⟨g.1 0 0, g.1 1 0, by nlinarith, ?_⟩
  apply Subtype.ext
  rw [rz_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, h20, h21] <;> linarith

/-- half turn about `u` -/
def half (u : Fin 3 → ℝ) (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) : SO :=
  soMk !![2 * u 0 * u 0 - 1, 2 * u 0 * u 1, 2 * u 0 * u 2;
      2 * u 1 * u 0, 2 * u 1 * u 1 - 1, 2 * u 1 * u 2;
      2 * u 2 * u 0, 2 * u 2 * u 1, 2 * u 2 * u 2 - 1]
    (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three]
      · linear_combination (4 * u 0 ^ 2) * hu
      · linear_combination (4 * u 0 * u 1) * hu
      · linear_combination (4 * u 0 * u 2) * hu
      · linear_combination (4 * u 0 * u 1) * hu
      · linear_combination (4 * u 1 ^ 2) * hu
      · linear_combination (4 * u 1 * u 2) * hu
      · linear_combination (4 * u 0 * u 2) * hu
      · linear_combination (4 * u 1 * u 2) * hu
      · linear_combination (4 * u 2 ^ 2) * hu)
    (by simp [Matrix.det_fin_three]; linear_combination 2 * hu)

lemma dot3 (v w : Fin 3 → ℝ) : v ⬝ᵥ w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [dotProduct, Fin.sum_univ_three]

lemma trans_e3 (v : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) : ∃ g : SO, g.1 *ᵥ e3 = v := by
  rw [dot3] at hv
  by_cases h : v 2 = -1
  · have h0 : v 0 = 0 := by rw [h] at hv; nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
    have h1 : v 1 = 0 := by rw [h] at hv; nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
    refine ⟨half ![1, 0, 0] (by simp), ?_⟩
    ext i
    fin_cases i <;> simp [half, soMk, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h, h0, h1]
  · have hgt : 0 < 1 + v 2 := by
      have : -1 ≤ v 2 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
      rcases this.lt_or_eq with h' | h'
      · linarith
      · exact absurd h'.symm h
    set r := Real.sqrt (2 * (1 + v 2)) with hr
    have hr2 : r ^ 2 = 2 * (1 + v 2) := Real.sq_sqrt (by linarith)
    have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
    refine ⟨half ![v 0 / r, v 1 / r, (1 + v 2) / r] (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp
      rw [hr2]; linarith), ?_⟩
    ext i
    fin_cases i <;> simp [half, soMk, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      field_simp <;> rw [hr2] <;> ring

lemma euler (g : SO) : ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ g.1 *ᵥ v = v := by
  have hd : (g.1 - 1).det = 0 := by
    have h1 : g.1 - 1 = g.1 * (1 - g.1)ᵀ := by
      rw [Matrix.transpose_sub, Matrix.mul_sub, so_mul_tr]; simp
    have h2 : (g.1 - 1).det = (1 - g.1).det := by
      conv_lhs => rw [h1, Matrix.det_mul, so_det, one_mul, Matrix.det_transpose]
    have h3 : (1 - g.1).det = - (g.1 - 1).det := by
      rw [← neg_sub, Matrix.det_neg]; simp; ring
    linarith
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hpos : 0 < w ⬝ᵥ w := by
    have h1 : 0 ≤ w ⬝ᵥ w := by
      rw [dot3]; nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1), mul_self_nonneg (w 2)]
    refine lt_of_le_of_ne h1 fun h => hw0 ?_
    exact dotProduct_self_eq_zero.mp h.symm
  have hs : Real.sqrt (w ⬝ᵥ w) ^ 2 = w ⬝ᵥ w := Real.sq_sqrt hpos.le
  have hs0 := Real.sqrt_pos.mpr hpos
  refine ⟨(Real.sqrt (w ⬝ᵥ w))⁻¹ • w, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    field_simp
    exact hs.symm
  · rw [Matrix.mulVec_smul]
    congr 1
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hw
    exact sub_eq_zero.mp hw

lemma conj_form (g : SO) : ∃ (k : SO) (C S : ℝ) (h : C ^ 2 + S ^ 2 = 1), g = k * rz C S h * k⁻¹ := by
  obtain ⟨v, hv, hgv⟩ := euler g
  obtain ⟨k, hk⟩ := trans_e3 v hv
  have h1 : (k⁻¹ * g * k).1 *ᵥ e3 = e3 := by
    rw [so_mul, so_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hk, hgv, ← hk,
      Matrix.mulVec_mulVec, ← so_mul, inv_mul_cancel, so_one, Matrix.one_mulVec]
  obtain ⟨C, S, h, e⟩ := stab_e3 _ h1
  exact ⟨k, C, S, h, by rw [← e]; group⟩

/-- rotation by angle -/
noncomputable def rot (t : ℝ) : SO := rz (Real.cos t) (Real.sin t) (Real.cos_sq_add_sin_sq t)

lemma rot_add (s t : ℝ) : rot (s + t) = rot s * rot t := by
  apply Subtype.ext
  rw [so_mul]
  simp only [rot, rz_val, Real.cos_add, Real.sin_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma rot_zero : rot 0 = 1 := by
  apply Subtype.ext
  simp only [rot, rz_val, so_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma rot_cont : Continuous rot := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

lemma rz_eq_rot (C S : ℝ) (h : C ^ 2 + S ^ 2 = 1) : ∃ t, rz C S h = rot t := by
  have hn : ‖(⟨C, S⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]; linarith
  refine ⟨Complex.arg ⟨C, S⟩, ?_⟩
  have h1 := Complex.norm_mul_cos_arg ⟨C, S⟩
  have h2 := Complex.norm_mul_sin_arg ⟨C, S⟩
  rw [hn, one_mul] at h1 h2
  simp only [rot, h1, h2]

lemma conj_rot (g : SO) : ∃ (k : SO) (t : ℝ), g = k * rot t * k⁻¹ := by
  obtain ⟨k, C, S, h, e⟩ := conj_form g
  obtain ⟨t, ht⟩ := rz_eq_rot C S h
  exact ⟨k, t, by rw [e, ht]⟩

instance soPath : PathConnectedSpace SO := by
  refine ⟨⟨1⟩, ?_⟩
  suffices h : ∀ g : SO, Joined 1 g from fun x y => (h x).symm.trans (h y)
  intro g
  obtain ⟨k, t, rfl⟩ := conj_rot g
  refine ⟨⟨⟨fun s => k * rot (s * t) * k⁻¹, ?_⟩, ?_, ?_⟩⟩
  · exact (continuous_const.mul (rot_cont.comp (by fun_prop))).mul continuous_const
  · simp [rot_zero]
  · simp

end SO

section Str

lemma rot_two_pi : rot (2 * Real.pi) = 1 := by
  rw [← rot_zero]; simp [rot]

lemma trace_conj (k : SO) (t : ℝ) : (k * rot t * k⁻¹).1.trace = 1 + 2 * Real.cos t := by
  rw [so_mul, Matrix.trace_mul_comm, ← so_mul]
  have : k⁻¹ * (k * rot t) = rot t := by group
  rw [this]
  simp [rot, rz_val, Matrix.trace, Fin.sum_univ_three]
  ring

lemma exists_circle (H : Subgroup SO) (hc : IsClosed (H : Set SO))
    (h1 : ∃ h ∈ connectedComponent (1 : H), h ≠ 1) :
    ∃ k : SO, ∀ t, k * rot t * k⁻¹ ∈ H := by
  obtain ⟨h, hh, hne⟩ := h1
  have hcont : Continuous fun h : H => (h : SO).1.trace :=
    (continuous_subtype_val.comp continuous_subtype_val).matrix_trace
  have hpre : ((fun h : H => (h : SO).1.trace) '' connectedComponent (1 : H)).OrdConnected :=
    (isPreconnected_connectedComponent.image _ hcont.continuousOn).ordConnected
  obtain ⟨k₀, t₀, e₀⟩ := conj_rot (h : SO)
  have hlt : Real.cos t₀ < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun hcos => hne ?_
    have hsin : Real.sin t₀ = 0 := by
      have := Real.sin_sq_add_cos_sq t₀
      rw [hcos] at this
      nlinarith
    have : rot t₀ = 1 := by
      rw [← rot_zero]; simp [rot, hcos, hsin]
    rw [this] at e₀
    ext1
    rw [e₀]; simp
  have hopen : IsOpen {r : ℝ | Real.cos t₀ < Real.cos (2 * Real.pi * r)} :=
    isOpen_lt continuous_const (by fun_prop)
  obtain ⟨r, hr, hri⟩ := dense_irrational.exists_mem_open hopen ⟨0, by simpa using hlt⟩
  have hmem : 1 + 2 * Real.cos (2 * Real.pi * r) ∈
      ((fun h : H => (h : SO).1.trace) '' connectedComponent (1 : H)) := by
    refine hpre.out ⟨h, hh, rfl⟩ ⟨1, mem_connectedComponent, rfl⟩ ⟨?_, ?_⟩
    · change (h : SO).1.trace ≤ _
      rw [e₀, trace_conj]
      have : Real.cos t₀ < Real.cos (2 * Real.pi * r) := hri
      linarith
    · change _ ≤ ((1 : H) : SO).1.trace
      rw [Subgroup.coe_one, so_one, Matrix.trace_one]
      have := Real.cos_le_one (2 * Real.pi * r)
      simp
      linarith
  obtain ⟨g, -, hg⟩ := hmem
  obtain ⟨k, t, e⟩ := conj_rot (g : SO)
  change (g : SO).1.trace = _ at hg
  rw [e, trace_conj] at hg
  have hcos : Real.cos (2 * Real.pi * r) = Real.cos t := by linarith
  have hirr : Irrational (t / (2 * Real.pi)) := by
    have hp := Real.pi_ne_zero
    obtain ⟨n, hn | hn⟩ := Real.cos_eq_cos_iff.mp hcos
    · have : t / (2 * Real.pi) = n + r := by rw [hn]; field_simp
      rw [this]; exact hr.intCast_add n
    · have : t / (2 * Real.pi) = n - r := by rw [hn]; field_simp
      rw [this]; exact hr.intCast_sub n
  refine ⟨k, ?_⟩
  let T : AddSubgroup ℝ :=
    { carrier := {t | k * rot t * k⁻¹ ∈ H}
      zero_mem' := by simp [rot_zero, H.one_mem]
      add_mem' := by
        intro a b ha hb
        have := H.mul_mem ha hb
        have e : k * rot a * k⁻¹ * (k * rot b * k⁻¹) = k * rot (a + b) * k⁻¹ := by
          rw [rot_add]; group
        rwa [e] at this
      neg_mem' := by
        intro a ha
        have := H.inv_mem ha
        have e : (k * rot a * k⁻¹)⁻¹ = k * rot (-a) * k⁻¹ := by
          have : rot (-a) = (rot a)⁻¹ := by
            rw [eq_inv_iff_mul_eq_one, ← rot_add]; simp [rot_zero]
          rw [this]; group
        rwa [e] at this }
  have hTc : IsClosed (T : Set ℝ) :=
    hc.preimage ((continuous_const.mul rot_cont).mul continuous_const)
  have hTd : Dense (T : Set ℝ) := by
    refine (dense_addSubgroupClosure_pair_iff.mpr hirr).mono ?_
    rw [SetLike.coe_subset_coe, AddSubgroup.closure_le]
    rintro x (rfl | hx)
    · change k * rot x * k⁻¹ ∈ H
      rw [← e]; exact g.2
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      change k * rot (2 * Real.pi) * k⁻¹ ∈ H
      rw [rot_two_pi]; simp [H.one_mem]
  intro t
  have : t ∈ (T : Set ℝ) := by rw [← hTc.closure_eq, hTd.closure_eq]; trivial
  exact this

lemma e3_apply (g : SO) (i) : (g.1 *ᵥ e3) i = g.1 i 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma row2 (g : SO) : g.1 2 0 ^ 2 + g.1 2 1 ^ 2 + g.1 2 2 ^ 2 = 1 := by
  have h := congrFun (congrFun (so_mul_tr g) 2) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h
  linarith

lemma col2 (g : SO) : g.1 0 2 ^ 2 + g.1 1 2 ^ 2 + g.1 2 2 ^ 2 = 1 := by
  have h := congrFun (congrFun (so_tr_mul g) 2) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h
  linarith

lemma lat (a b c d : ℝ) (h : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    ∃ C S : ℝ, C ^ 2 + S ^ 2 = 1 ∧ C * a - S * b = c ∧ S * a + C * b = d := by
  by_cases h0 : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hc : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    exact ⟨1, 0, by simp, by simp [ha, hc], by simp [hb, hd]⟩
  · refine ⟨(a * c + b * d) / (a ^ 2 + b ^ 2), (a * d - b * c) / (a ^ 2 + b ^ 2), ?_, ?_, ?_⟩
    · field_simp
      linear_combination (-(a ^ 2 + b ^ 2)) * h
    · field_simp; ring
    · field_simp; ring

lemma dichotomy (K : Subgroup SO) (hK : ∀ t, rot t ∈ K) :
    K = ⊤ ∨ (∀ g : SO, g ∈ K ↔ g.1 *ᵥ e3 = e3) ∨
      (∀ g : SO, g ∈ K ↔ g.1 *ᵥ e3 = e3 ∨ g.1 *ᵥ e3 = -e3) := by
  have hz : ∀ C S h, rz C S h ∈ K := by
    intro C S h
    obtain ⟨t, ht⟩ := rz_eq_rot C S h
    rw [ht]; exact hK t
  have hst : ∀ g : SO, g.1 *ᵥ e3 = e3 → g ∈ K := by
    intro g hg
    obtain ⟨C, S, h, rfl⟩ := stab_e3 g hg
    exact hz C S h
  have hinv : ∀ h : SO, (h⁻¹).1 *ᵥ (h.1 *ᵥ e3) = e3 := by
    intro h
    rw [Matrix.mulVec_mulVec, ← so_mul, inv_mul_cancel, so_one, Matrix.one_mulVec]
  by_cases A : ∀ g ∈ K, g.1 *ᵥ e3 = e3 ∨ g.1 *ᵥ e3 = -e3
  · right
    by_cases B : ∃ g ∈ K, g.1 *ᵥ e3 = -e3
    · right
      obtain ⟨h, hh, hhe⟩ := B
      refine fun g => ⟨A g, ?_⟩
      rintro (hg | hg)
      · exact hst g hg
      · have h1 : (h⁻¹ * g).1 *ᵥ e3 = e3 := by
          rw [so_mul, ← Matrix.mulVec_mulVec, hg, ← hhe, hinv]
        have h2 := K.mul_mem hh (hst _ h1)
        simpa using h2
    · left
      refine fun g => ⟨fun hg => ?_, hst g⟩
      exact (A g hg).resolve_right fun h => B ⟨g, hg, h⟩
  · left
    push Not at A
    obtain ⟨h, hh, hn1, hn2⟩ := A
    let Z : Set ℝ := {c | ∃ h ∈ K, h.1 2 2 = c}
    have D : ∀ c ∈ Z, ∀ s, 2 * c ^ 2 - 1 ≤ s → s ≤ 1 → s ∈ Z := by
      rintro c ⟨h, hh, rfl⟩ s hs1 hs2
      have hr := row2 h
      by_cases hc1 : h.1 2 2 ^ 2 = 1
      · have : s = 1 := by rw [hc1] at hs1; linarith
        rw [this]
        exact ⟨1, K.one_mem, by simp [so_one]⟩
      · have hc2 : 0 < 1 - h.1 2 2 ^ 2 := by
          refine lt_of_le_of_ne ?_ fun h => hc1 (by linarith)
          nlinarith [sq_nonneg (h.1 2 0), sq_nonneg (h.1 2 1)]
        set C := (s - h.1 2 2 ^ 2) / (1 - h.1 2 2 ^ 2) with hC
        have hC1 : C ≤ 1 := by rw [hC, div_le_one hc2]; linarith
        have hC2 : -1 ≤ C := by rw [hC, le_div_iff₀ hc2]; linarith
        have hCS : C ^ 2 + (Real.sqrt (1 - C ^ 2)) ^ 2 = 1 := by
          rw [Real.sq_sqrt (by nlinarith)]; ring
        refine ⟨h * rz C _ hCS * h⁻¹, K.mul_mem (K.mul_mem hh (hz _ _ _)) (K.inv_mem hh), ?_⟩
        have e : (h * rz C _ hCS * h⁻¹).1 2 2 = C * (h.1 2 0 ^ 2 + h.1 2 1 ^ 2) + h.1 2 2 ^ 2 := by
          rw [so_mul, so_mul, so_inv, rz_val]
          simp [Matrix.mul_apply, Fin.sum_univ_three]
          ring
        have e2 : C * (1 - h.1 2 2 ^ 2) = s - h.1 2 2 ^ 2 := by
          rw [hC]; field_simp
        rw [e, show h.1 2 0 ^ 2 + h.1 2 1 ^ 2 = 1 - h.1 2 2 ^ 2 by linarith, e2]
        ring
    have E : (0 : ℝ) ∈ Z := by
      by_contra h0
      have hpos : ∀ c ∈ Z, 0 < 2 * c ^ 2 - 1 := by
        intro c hc
        by_contra hle
        exact h0 (D c hc 0 (by linarith) (by norm_num))
      have hle1 : ∀ c ∈ Z, c ^ 2 ≤ 1 := by
        rintro c ⟨h, hh, rfl⟩
        nlinarith [row2 h, sq_nonneg (h.1 2 0), sq_nonneg (h.1 2 1)]
      have hc0 : h.1 2 2 ∈ Z := ⟨h, hh, rfl⟩
      have hlt : h.1 2 2 ^ 2 < 1 := by
        refine lt_of_le_of_ne (hle1 _ hc0) fun heq => ?_
        have hcol := col2 h
        have h02 : h.1 0 2 = 0 := by nlinarith [sq_nonneg (h.1 0 2), sq_nonneg (h.1 1 2)]
        have h12 : h.1 1 2 = 0 := by nlinarith [sq_nonneg (h.1 0 2), sq_nonneg (h.1 1 2)]
        have h22' : (h.1 2 2 - 1) * (h.1 2 2 + 1) = 0 := by linear_combination heq
        have h22'' : h.1 2 2 = 1 ∨ h.1 2 2 = -1 := by
          rcases mul_eq_zero.mp h22' with h' | h'
          · left; linarith
          · right; linarith
        rcases h22'' with h22 | h22
        · apply hn1
          ext i
          rw [e3_apply]
          fin_cases i <;> simp [h02, h12, h22]
        · apply hn2
          ext i
          rw [e3_apply]
          fin_cases i <;> simp [h02, h12, h22]
      set d := 1 - (2 * h.1 2 2 ^ 2 - 1) with hd
      have hd0 : 0 < d := by linarith
      have key : ∀ n : ℕ, ∃ c ∈ Z, 0 < c ∧ 2 ^ n * d ≤ 1 - c := by
        intro n
        induction n with
        | zero =>
          exact ⟨2 * h.1 2 2 ^ 2 - 1, D _ hc0 _ le_rfl (by linarith), hpos _ hc0, by simp [hd]⟩
        | succ n ih =>
          obtain ⟨c, hc, hcp, hcn⟩ := ih
          have := hle1 c hc
          have hc1 : c ≤ 1 := by nlinarith
          refine ⟨2 * c ^ 2 - 1, D _ hc _ le_rfl (by linarith), hpos _ hc, ?_⟩
          rw [pow_succ]
          nlinarith
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / d) (by norm_num : (1 : ℝ) < 2)
      obtain ⟨c, hc, hcp, hcn⟩ := key n
      rw [div_lt_iff₀ hd0] at hn
      linarith
    rw [eq_top_iff]
    intro g _
    have hg2 : g.1 2 2 ^ 2 ≤ 1 := by nlinarith [row2 g, sq_nonneg (g.1 2 0), sq_nonneg (g.1 2 1)]
    obtain ⟨f, hf, hfg⟩ := D 0 E (g.1 2 2) (by nlinarith) (by nlinarith)
    obtain ⟨C, S, hCS, h1, h2⟩ := lat (f.1 0 2) (f.1 1 2) (g.1 0 2) (g.1 1 2) (by
      have := col2 f; have := col2 g; rw [hfg] at *; linarith)
    have h3 : (rz C S hCS * f).1 *ᵥ e3 = g.1 *ᵥ e3 := by
      funext i
      rw [e3_apply, e3_apply, so_mul, rz_val]
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> simp <;> linarith
    have h4 : ((rz C S hCS * f)⁻¹ * g).1 *ᵥ e3 = e3 := by
      rw [so_mul, ← Matrix.mulVec_mulVec, ← h3, hinv]
    have h5 := K.mul_mem (K.mul_mem (hz C S hCS) hf) (hst _ h4)
    rwa [mul_inv_cancel_left] at h5

end Str

section Count

lemma countable_pi {X Y : Type} [TopologicalSpace X] [MetricSpace Y] [SecondCountableTopology Y]
    (x₀ : X) (ι : C(X, Y)) (ε : ℝ) (hε : 0 < ε)
    (h : ∀ γ γ' : Path x₀ x₀, (∀ s, dist (ι (γ s)) (ι (γ' s)) < ε) → γ.Homotopic γ') :
    Countable (FundamentalGroup X x₀) := by
  let r : FundamentalGroup X x₀ → Path x₀ x₀ := fun p =>
    (Quotient.out (s := Path.Homotopic.setoid x₀ x₀) p : Path x₀ x₀)
  have hr : ∀ p q, (r p).Homotopic (r q) → p = q := by
    intro p q hpq
    have h1 := Quotient.out_eq (s := Path.Homotopic.setoid x₀ x₀) p
    have h2 := Quotient.out_eq (s := Path.Homotopic.setoid x₀ x₀) q
    have h3 := Quotient.sound (s := Path.Homotopic.setoid x₀ x₀) hpq
    exact h1.symm.trans (h3.trans h2)
  let f : FundamentalGroup X x₀ → C(I, Y) := fun p => ι.comp (r p).toContinuousMap
  have hd : Pairwise fun p q => Disjoint (Metric.ball (f p) (ε / 2)) (Metric.ball (f q) (ε / 2)) := by
    intro p q hpq
    refine Metric.ball_disjoint_ball ?_
    by_contra hlt
    push Not at hlt
    refine hpq (hr p q (h _ _ fun s => ?_))
    have h1 : dist (f p) (f q) < ε := by linarith
    have h2 := ContinuousMap.dist_apply_le_dist (f := f p) (g := f q) s
    exact lt_of_le_of_lt h2 h1
  exact hd.countable_of_isOpen_disjoint (fun p => Metric.isOpen_ball)
    (fun p => ⟨f p, Metric.mem_ball_self (by linarith)⟩)

lemma homotopic_of {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} (ι : X → Y) (hi : Topology.IsInducing ι) (hinj : Function.Injective ι) (γ γ' : Path x₀ x₀)
    (Φ : I × I → Y) (hΦ : Continuous Φ) (hr : ∀ z, Φ z ∈ Set.range ι)
    (h0 : ∀ s, Φ (0, s) = ι (γ s)) (h1 : ∀ s, Φ (1, s) = ι (γ' s))
    (h2 : ∀ t, Φ (t, 0) = ι x₀) (h3 : ∀ t, Φ (t, 1) = ι x₀) : γ.Homotopic γ' := by
  choose H hH using hr
  refine ⟨⟨⟨⟨H, ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · rw [hi.continuous_iff]
    have : ι ∘ H = Φ := funext hH
    rw [this]; exact hΦ
  · intro s; exact hinj ((hH _).trans (h0 s))
  · intro s; exact hinj ((hH _).trans (h1 s))
  · rintro t s (rfl | hs)
    · apply hinj
      change ι (H (t, 0)) = ι (γ 0)
      rw [hH, h2, γ.source]
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      apply hinj
      change ι (H (t, 1)) = ι (γ 1)
      rw [hH, h3, γ.target]

lemma dot_pos_of_close (v w : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (h : dist v w < 1 / 2) : 0 < v ⬝ᵥ w := by
  have hi : ∀ i, (v i - w i) ^ 2 ≤ 1 / 4 := by
    intro i
    have h1 := (dist_le_pi_dist v w i).trans h.le
    rw [Real.dist_eq] at h1
    have := abs_le.mp h1
    nlinarith
  rw [dot3] at *
  nlinarith [hi 0, hi 1, hi 2]

lemma seg_pos (t : ℝ) (ht : t ∈ I) (v w : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (h : 0 < v ⬝ᵥ w) : 0 < ((1 - t) • v + t • w) ⬝ᵥ ((1 - t) • v + t • w) := by
  have e : ((1 - t) • v + t • w) ⬝ᵥ ((1 - t) • v + t • w)
      = (1 - t) ^ 2 * (v ⬝ᵥ v) + t ^ 2 * (w ⬝ᵥ w) + 2 * (t * (1 - t)) * (v ⬝ᵥ w) := by
    simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e, hv, hw]
  have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  have h2 : 0 < (1 - t) ^ 2 * 1 + t ^ 2 * 1 := by nlinarith [sq_nonneg (1 - 2 * t)]
  positivity

lemma normalize_unit (u : Fin 3 → ℝ) (hu : 0 < u ⬝ᵥ u) :
    ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) ⬝ᵥ ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) = 1 := by
  have hs : Real.sqrt (u ⬝ᵥ u) ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hu.le
  have hs0 := Real.sqrt_pos.mpr hu
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp
  exact hs.symm

/-- sphere case -/
lemma count_sphere (H : Subgroup SO) (k : SO)
    (h : ∀ g : SO, g ∈ H ↔ (k⁻¹ * g * k).1 *ᵥ e3 = e3) :
    Countable (FundamentalGroup (SO ⧸ H) (QuotientGroup.mk 1)) := by
  have key : ∀ a b : SO, a⁻¹ * b ∈ H ↔ (a * k).1 *ᵥ e3 = (b * k).1 *ᵥ e3 := by
    intro a b
    rw [h, show k⁻¹ * (a⁻¹ * b) * k = (a * k)⁻¹ * (b * k) by group, so_mul, ← Matrix.mulVec_mulVec]
    constructor
    · intro e
      have := congrArg (fun v => (a * k).1 *ᵥ v) e
      simp only [Matrix.mulVec_mulVec, ← so_mul] at this
      rw [← this]
      congr 2; group
    · intro e
      rw [← e, Matrix.mulVec_mulVec, ← so_mul, inv_mul_cancel, so_one, Matrix.one_mulVec]
  let ι : SO ⧸ H → (Fin 3 → ℝ) := Quotient.lift (fun a : SO => (a * k).1 *ᵥ e3) (by
    intro a b hab
    exact (key a b).mp (QuotientGroup.leftRel_apply.mp hab))
  have hι : Continuous ι := by
    refine continuous_quot_lift _ ?_
    exact Continuous.matrix_mulVec
      (continuous_subtype_val.comp (continuous_id.mul continuous_const)) continuous_const
  have hinj : Function.Injective ι := by
    intro x y hxy
    induction x using QuotientGroup.induction_on with
    | H a =>
      induction y using QuotientGroup.induction_on with
      | H b => exact QuotientGroup.eq.mpr ((key a b).mpr hxy)
  have hunit : ∀ x, ι x ⬝ᵥ ι x = 1 := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H a =>
      change ((a * k).1 *ᵥ e3) ⬝ᵥ ((a * k).1 *ᵥ e3) = 1
      rw [so_dot]; simp [dot3]
  have hrange : ∀ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 → v ∈ Set.range ι := by
    intro v hv
    obtain ⟨g, hg⟩ := trans_e3 v hv
    refine ⟨QuotientGroup.mk (g * k⁻¹), ?_⟩
    change (g * k⁻¹ * k).1 *ᵥ e3 = v
    rw [inv_mul_cancel_right, hg]
  have hemb : Topology.IsInducing ι := (hι.isClosedEmbedding hinj).isInducing
  refine countable_pi _ ⟨ι, hι⟩ (1 / 2) (by norm_num) ?_
  intro γ γ' hd
  let u : I × I → (Fin 3 → ℝ) := fun z => (1 - (z.1 : ℝ)) • ι (γ z.2) + (z.1 : ℝ) • ι (γ' z.2)
  have hu : ∀ z, 0 < u z ⬝ᵥ u z := fun z =>
    seg_pos z.1 z.1.2 _ _ (hunit _) (hunit _) (dot_pos_of_close _ _ (hunit _) (hunit _) (hd z.2))
  have huc : Continuous u := by
    have h1 : Continuous fun z : I × I => ι (γ z.2) := hι.comp (γ.continuous.comp continuous_snd)
    have h2 : Continuous fun z : I × I => ι (γ' z.2) := hι.comp (γ'.continuous.comp continuous_snd)
    have h3 : Continuous fun z : I × I => (z.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h3).smul h1).add (h3.smul h2)
  have hfix : ∀ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 → (Real.sqrt (v ⬝ᵥ v))⁻¹ • v = v := by
    intro v hv; rw [hv]; simp
  refine homotopic_of ι hemb hinj γ γ' (fun z => (Real.sqrt (u z ⬝ᵥ u z))⁻¹ • u z) ?_ ?_ ?_ ?_ ?_ ?_
  · refine Continuous.smul (Continuous.inv₀ (Real.continuous_sqrt.comp ?_) ?_) huc
    · exact huc.dotProduct huc
    · intro z; exact (Real.sqrt_pos.mpr (hu z)).ne'
  · intro z; exact hrange _ (normalize_unit _ (hu z))
  · intro s
    have : u (0, s) = ι (γ s) := by simp [u]
    simp only [this]; exact hfix _ (hunit _)
  · intro s
    have : u (1, s) = ι (γ' s) := by simp [u]
    simp only [this]; exact hfix _ (hunit _)
  · intro t
    have : u (t, 0) = ι (QuotientGroup.mk 1) := by
      simp only [u, Path.source]; rw [← add_smul]; simp
    simp only [this]; exact hfix _ (hunit _)
  · intro t
    have : u (t, 1) = ι (QuotientGroup.mk 1) := by
      simp only [u, Path.target]; rw [← add_smul]; simp
    simp only [this]; exact hfix _ (hunit _)

/-- outer square -/
def outer (v : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ := fun i j => v i * v j

lemma outer_eq (v w : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) :
    outer v = outer w ↔ w = v ∨ w = -v := by
  constructor
  · intro h
    have hij : ∀ i j, v i * v j = w i * w j := fun i j => congrFun (congrFun h i) j
    have h1 : (v ⬝ᵥ w) ^ 2 = 1 := by
      have : (v ⬝ᵥ w) ^ 2 = (v ⬝ᵥ v) * (v ⬝ᵥ v) := by
        simp only [dot3]
        linear_combination (- (v 0 * v 0)) * hij 0 0 - (v 1 * v 1) * hij 1 1
          - (v 2 * v 2) * hij 2 2 - 2 * (v 0 * v 1) * hij 0 1 - 2 * (v 0 * v 2) * hij 0 2
          - 2 * (v 1 * v 2) * hij 1 2
      rw [this, hv]; norm_num
    have h2 : (v ⬝ᵥ w - 1) * (v ⬝ᵥ w + 1) = 0 := by linear_combination h1
    rw [dot3] at *
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left
      have h4 : (w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2 + (w 2 - v 2) ^ 2 = 0 := by
        linear_combination hv + hw - 2 * h3
      ext i
      have : (w i - v i) ^ 2 = 0 := by
        fin_cases i <;> simp <;>
          nlinarith [sq_nonneg (w 0 - v 0), sq_nonneg (w 1 - v 1), sq_nonneg (w 2 - v 2)]
      exact sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp this)
    · right
      have h4 : (w 0 + v 0) ^ 2 + (w 1 + v 1) ^ 2 + (w 2 + v 2) ^ 2 = 0 := by
        linear_combination hv + hw + 2 * h3
      ext i
      have : (w i + v i) ^ 2 = 0 := by
        fin_cases i <;> simp <;>
          nlinarith [sq_nonneg (w 0 + v 0), sq_nonneg (w 1 + v 1), sq_nonneg (w 2 + v 2)]
      exact eq_neg_of_add_eq_zero_left (pow_eq_zero_iff (two_ne_zero) |>.mp this)
  · rintro (rfl | rfl)
    · rfl
    · funext i j; simp [outer]

/-- numerator of the projector homotopy -/
def pnum (P Q : Fin 3 → Fin 3 → ℝ) (t : ℝ) : Fin 3 → Fin 3 → ℝ := fun i j =>
  ∑ a, ∑ b, ((1 - t) * (if i = a then 1 else 0) + t * Q i a) * P a b *
    ((1 - t) * (if j = b then 1 else 0) + t * Q j b)

/-- trace -/
def ptr (P : Fin 3 → Fin 3 → ℝ) : ℝ := P 0 0 + P 1 1 + P 2 2

lemma ptr_outer (v) : ptr (outer v) = v ⬝ᵥ v := by rw [dot3]; rfl

lemma pnum_outer (v w : Fin 3 → ℝ) (t : ℝ) :
    pnum (outer v) (outer w) t = outer ((1 - t) • v + (t * (w ⬝ᵥ v)) • w) := by
  funext i j
  simp only [pnum, outer, dot3, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring

lemma proj_pos (v w : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (h : dist (outer v) (outer w) < 1 / 3) (t : ℝ) (ht : t ∈ I) :
    0 < ((1 - t) • v + (t * (w ⬝ᵥ v)) • w) ⬝ᵥ ((1 - t) • v + (t * (w ⬝ᵥ v)) • w) := by
  have hi : ∀ i j, (v i * v j - w i * w j) ^ 2 ≤ 1 / 9 := by
    intro i j
    have h1 := ((dist_le_pi_dist (outer v i) (outer w i) j).trans
      (dist_le_pi_dist (outer v) (outer w) i)).trans h.le
    rw [Real.dist_eq] at h1
    have := abs_le.mp h1
    simp only [outer] at this
    nlinarith
  have h1 : 0 < (w ⬝ᵥ v) ^ 2 := by
    have e : 2 * (w ⬝ᵥ v) ^ 2 = (v ⬝ᵥ v) ^ 2 + (w ⬝ᵥ w) ^ 2 -
        ((v 0 * v 0 - w 0 * w 0) ^ 2 + (v 1 * v 1 - w 1 * w 1) ^ 2 + (v 2 * v 2 - w 2 * w 2) ^ 2 +
        2 * (v 0 * v 1 - w 0 * w 1) ^ 2 + 2 * (v 0 * v 2 - w 0 * w 2) ^ 2 +
        2 * (v 1 * v 2 - w 1 * w 2) ^ 2) := by
      simp only [dot3]; ring
    rw [hv, hw] at e
    linarith [hi 0 0, hi 1 1, hi 2 2, hi 0 1, hi 0 2, hi 1 2]
  have e : ((1 - t) • v + (t * (w ⬝ᵥ v)) • w) ⬝ᵥ ((1 - t) • v + (t * (w ⬝ᵥ v)) • w)
      = (1 - t) ^ 2 * (v ⬝ᵥ v) + t ^ 2 * (w ⬝ᵥ v) ^ 2 * (w ⬝ᵥ w)
        + 2 * (t * (1 - t)) * (w ⬝ᵥ v) ^ 2 := by
    simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e, hv, hw]
  have h2 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  rcases eq_or_ne t 0 with rfl | ht0
  · norm_num
  · have : 0 < t ^ 2 * (w ⬝ᵥ v) ^ 2 := by positivity
    have : 0 ≤ (1 - t) ^ 2 := sq_nonneg _
    have : 0 ≤ 2 * (t * (1 - t)) * (w ⬝ᵥ v) ^ 2 := by positivity
    linarith

lemma outer_normalize (u : Fin 3 → ℝ) (hu : 0 < u ⬝ᵥ u) :
    (ptr (outer u))⁻¹ • outer u = outer ((Real.sqrt (u ⬝ᵥ u))⁻¹ • u) := by
  have hs : Real.sqrt (u ⬝ᵥ u) ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hu.le
  have hs0 := Real.sqrt_pos.mpr hu
  rw [ptr_outer]
  funext i j
  simp only [outer, Pi.smul_apply, smul_eq_mul]
  have : (u ⬝ᵥ u)⁻¹ = (Real.sqrt (u ⬝ᵥ u))⁻¹ * (Real.sqrt (u ⬝ᵥ u))⁻¹ := by
    rw [← mul_inv, ← sq, hs]
  rw [this]; ring

/-- projective plane case -/
lemma count_proj (H : Subgroup SO) (k : SO)
    (h : ∀ g : SO, g ∈ H ↔ (k⁻¹ * g * k).1 *ᵥ e3 = e3 ∨ (k⁻¹ * g * k).1 *ᵥ e3 = -e3) :
    Countable (FundamentalGroup (SO ⧸ H) (QuotientGroup.mk 1)) := by
  have hun : ∀ a : SO, (a.1 *ᵥ e3) ⬝ᵥ (a.1 *ᵥ e3) = 1 := by
    intro a; rw [so_dot]; simp [dot3]
  have key : ∀ a b : SO, a⁻¹ * b ∈ H ↔ outer ((a * k).1 *ᵥ e3) = outer ((b * k).1 *ᵥ e3) := by
    intro a b
    rw [outer_eq _ _ (hun _) (hun _), h,
      show k⁻¹ * (a⁻¹ * b) * k = (a * k)⁻¹ * (b * k) by group, so_mul, ← Matrix.mulVec_mulVec]
    have aux : ∀ (c : SO) (x y : Fin 3 → ℝ), (c⁻¹).1 *ᵥ x = y ↔ x = c.1 *ᵥ y := by
      intro c x y
      constructor
      · rintro rfl
        rw [Matrix.mulVec_mulVec, ← so_mul, mul_inv_cancel, so_one, Matrix.one_mulVec]
      · rintro rfl
        rw [Matrix.mulVec_mulVec, ← so_mul, inv_mul_cancel, so_one, Matrix.one_mulVec]
    rw [aux, aux, Matrix.mulVec_neg]
  let ι : SO ⧸ H → (Fin 3 → Fin 3 → ℝ) := Quotient.lift (fun a : SO => outer ((a * k).1 *ᵥ e3)) (by
    intro a b hab
    exact (key a b).mp (QuotientGroup.leftRel_apply.mp hab))
  have hι : Continuous ι := by
    refine continuous_quot_lift _ ?_
    have h1 : Continuous fun a : SO => (a * k).1 *ᵥ e3 := Continuous.matrix_mulVec
      (continuous_subtype_val.comp (continuous_id.mul continuous_const)) continuous_const
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact ((continuous_apply i).comp h1).mul ((continuous_apply j).comp h1)
  have hinj : Function.Injective ι := by
    intro x y hxy
    induction x using QuotientGroup.induction_on with
    | H a =>
      induction y using QuotientGroup.induction_on with
      | H b => exact QuotientGroup.eq.mpr ((key a b).mpr hxy)
  have hunit : ∀ x, ∃ v, v ⬝ᵥ v = 1 ∧ ι x = outer v := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H a => exact ⟨_, hun (a * k), rfl⟩
  have hrange : ∀ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 → outer v ∈ Set.range ι := by
    intro v hv
    obtain ⟨g, hg⟩ := trans_e3 v hv
    refine ⟨QuotientGroup.mk (g * k⁻¹), ?_⟩
    change outer ((g * k⁻¹ * k).1 *ᵥ e3) = outer v
    rw [inv_mul_cancel_right, hg]
  have hemb : Topology.IsInducing ι := (hι.isClosedEmbedding hinj).isInducing
  refine countable_pi _ ⟨ι, hι⟩ (1 / 3) (by norm_num) ?_
  intro γ γ' hd
  let N : I × I → (Fin 3 → Fin 3 → ℝ) := fun z => pnum (ι (γ z.2)) (ι (γ' z.2)) z.1
  have hN : ∀ z, ∃ u, 0 < u ⬝ᵥ u ∧ N z = outer u := by
    intro z
    obtain ⟨v, hv, ev⟩ := hunit (γ z.2)
    obtain ⟨w, hw, ew⟩ := hunit (γ' z.2)
    have h1 := hd z.2
    change dist (ι (γ z.2)) (ι (γ' z.2)) < _ at h1
    rw [ev, ew] at h1
    exact ⟨_, proj_pos v w hv hw h1 z.1 z.1.2, by simp only [N, ev, ew, pnum_outer]⟩
  have hNc : Continuous N := by
    have h1 : Continuous fun z : I × I => ι (γ z.2) := hι.comp (γ.continuous.comp continuous_snd)
    have h2 : Continuous fun z : I × I => ι (γ' z.2) := hι.comp (γ'.continuous.comp continuous_snd)
    have h3 : Continuous fun z : I × I => (z.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have h1' : ∀ i j, Continuous fun z : I × I => ι (γ z.2) i j := fun i j =>
      (continuous_apply j).comp ((continuous_apply i).comp h1)
    have h2' : ∀ i j, Continuous fun z : I × I => ι (γ' z.2) i j := fun i j =>
      (continuous_apply j).comp ((continuous_apply i).comp h2)
    refine continuous_pi fun i => continuous_pi fun j => ?_
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    refine (Continuous.mul (Continuous.add ?_ ?_) (h1' a b)).mul (Continuous.add ?_ ?_)
    · exact (continuous_const.sub h3).mul continuous_const
    · exact h3.mul (h2' i a)
    · exact (continuous_const.sub h3).mul continuous_const
    · exact h3.mul (h2' j b)
  have hfix : ∀ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 → (ptr (outer v))⁻¹ • outer v = outer v := by
    intro v hv; rw [ptr_outer, hv]; simp
  have hsame : ∀ (x : SO ⧸ H) (t : ℝ), pnum (ι x) (ι x) t = ι x := by
    intro x t
    obtain ⟨v, hv, ev⟩ := hunit x
    rw [ev, pnum_outer, hv, mul_one, ← add_smul]; simp
  have hfix' : ∀ x, (ptr (ι x))⁻¹ • ι x = ι x := by
    intro x
    obtain ⟨v, hv, ev⟩ := hunit x
    rw [ev]; exact hfix v hv
  refine homotopic_of ι hemb hinj γ γ' (fun z => (ptr (N z))⁻¹ • N z) ?_ ?_ ?_ ?_ ?_ ?_
  · have hcinv : Continuous fun z => (ptr (N z))⁻¹ := by
      refine Continuous.inv₀ ?_ ?_
      · have h1 : ∀ i j, Continuous fun z => N z i j := fun i j =>
          (continuous_apply j).comp ((continuous_apply i).comp hNc)
        exact ((h1 0 0).add (h1 1 1)).add (h1 2 2)
      · intro z
        obtain ⟨u, hu, e⟩ := hN z
        rw [e, ptr_outer]; exact hu.ne'
    exact hcinv.smul hNc
  · intro z
    obtain ⟨u, hu, e⟩ := hN z
    change (ptr (N z))⁻¹ • N z ∈ _
    rw [e, outer_normalize u hu]
    exact hrange _ (normalize_unit _ hu)
  · intro s
    obtain ⟨v, hv, ev⟩ := hunit (γ s)
    obtain ⟨w, hw, ew⟩ := hunit (γ' s)
    have : N (0, s) = ι (γ s) := by simp [N, ev, ew, pnum_outer]
    simp only [this]; exact hfix' _
  · intro s
    obtain ⟨v, hv, ev⟩ := hunit (γ s)
    obtain ⟨w, hw, ew⟩ := hunit (γ' s)
    have hu : 0 < ((w ⬝ᵥ v) • w) ⬝ᵥ ((w ⬝ᵥ v) • w) := by
      have h1 := hd s
      change dist (ι (γ s)) (ι (γ' s)) < _ at h1
      rw [ev, ew] at h1
      simpa using proj_pos v w hv hw h1 1 (by simp)
    have h1 : N (1, s) = outer ((w ⬝ᵥ v) • w) := by simp [N, ev, ew, pnum_outer]
    have h2 : outer ((w ⬝ᵥ v) • w) = (w ⬝ᵥ v) ^ 2 • outer w := by
      funext i j; simp [outer]; ring
    have h3 : ((w ⬝ᵥ v) • w) ⬝ᵥ ((w ⬝ᵥ v) • w) = (w ⬝ᵥ v) ^ 2 := by
      rw [smul_dotProduct, dotProduct_smul, hw]; simp [sq]
    simp only [h1]
    rw [ptr_outer, h3, h2, smul_smul, ew]
    rw [h3] at hu
    rw [inv_mul_cancel₀ hu.ne', one_smul]
  · intro t
    have : N (t, 0) = ι (QuotientGroup.mk 1) := by
      simp only [N, Path.source]; exact hsame _ _
    simp only [this]; exact hfix' _
  · intro t
    have : N (t, 1) = ι (QuotientGroup.mk 1) := by
      simp only [N, Path.target]; exact hsame _ _
    simp only [this]; exact hfix' _

end Count

section Final

open OMA.S_mo_461220

lemma count_pi1 (H : Subgroup SO) (hc : IsClosed (H : Set SO)) (hne : H ≠ ⊤)
    (h1 : ∃ h ∈ connectedComponent (1 : H), h ≠ 1) :
    Countable (FundamentalGroup (SO ⧸ H) (QuotientGroup.mk 1)) := by
  obtain ⟨k, hk⟩ := exists_circle H hc h1
  let K : Subgroup SO := H.comap (MulAut.conj k).toMonoidHom
  have hK : ∀ g, g ∈ K ↔ k * g * k⁻¹ ∈ H := fun g => Iff.rfl
  have hHK : ∀ g, g ∈ H ↔ k⁻¹ * g * k ∈ K := by
    intro g
    rw [hK, show k * (k⁻¹ * g * k) * k⁻¹ = g by group]
  rcases dichotomy K hk with h | h | h
  · exfalso
    apply hne
    rw [eq_top_iff]
    intro g _
    rw [hHK, h]; trivial
  · exact count_sphere H k fun g => (hHK g).trans (h _)
  · exact count_proj H k fun g => (hHK g).trans (h _)

lemma fwd_alg {K P : Type} [Group K] [Group P]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (Γ : Representation ℂ K V) (hi : IsIrrep Γ)
    (ψ : P →* K ⧸ MonoidHom.ker Γ) (hψ : Function.Surjective ψ) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (ρ : Representation ℂ P W),
      IsIrrep ρ ∧ Nonempty ((K ⧸ MonoidHom.ker Γ) ≃* (P ⧸ MonoidHom.ker ρ)) := by
  let Γ' : K ⧸ MonoidHom.ker Γ →* (V →ₗ[ℂ] V) := 
    QuotientGroup.lift (MonoidHom.ker Γ) Γ fun _ h => MonoidHom.mem_ker.mp h
  have hinj : ∀ q, Γ' q = 1 → q = 1 := by
    intro q hq
    induction q using QuotientGroup.induction_on with
    | H g => exact (QuotientGroup.eq_one_iff g).mpr (MonoidHom.mem_ker.mpr hq)
  let ρ : Representation ℂ P V := Γ'.comp ψ
  have hρ : ∀ g : K, ∃ p, ρ p = Γ g := by
    intro g
    obtain ⟨p, hp⟩ := hψ (QuotientGroup.mk g)
    refine ⟨p, ?_⟩
    change Γ' (ψ p) = _
    rw [hp]; rfl
  refine ⟨V, inferInstance, inferInstance, ρ, ⟨hi.1, hi.2.1, ?_⟩, ?_⟩
  · intro W hW
    refine hi.2.2 W fun g v hv => ?_
    obtain ⟨p, hp⟩ := hρ g
    rw [← hp]; exact hW p v hv
  · have hker : MonoidHom.ker ρ = MonoidHom.ker ψ := by
      ext p
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
      change Γ' (ψ p) = 1 ↔ _
      exact ⟨hinj _, fun h => by rw [h, map_one]⟩
    exact ⟨((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ)).symm⟩

lemma forward (H : Subgroup SO) (hc : IsClosed (H : Set SO))
    (V : Type) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V]
    (Γ : Representation ℂ H V) (hi : IsIrrep Γ) (hcont : IsContinuousRep Γ)
    (h : ∀ h : H, h ∈ connectedComponent (1 : H) → Γ h = 1) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (ρ : Representation ℂ (FundamentalGroup (SO ⧸ H) (QuotientGroup.mk 1)) W),
      IsIrrep ρ ∧
      Nonempty ((H ⧸ MonoidHom.ker Γ) ≃*
        (FundamentalGroup (SO ⧸ H) (QuotientGroup.mk 1) ⧸ MonoidHom.ker ρ)) := by
  have hfin : Module.Finite ℂ V := hi.2.1
  have hcomp : CompactSpace H := isCompact_iff_compactSpace.mp hc.isCompact
  have hopen := ker_open Γ hcont h
  obtain ⟨ψ, hψ⟩ := exists_surj H (MonoidHom.ker Γ) hopen
  exact fwd_alg Γ hi ψ hψ

lemma backward (H : Subgroup SO) (hc : IsClosed (H : Set SO)) (hne : H ≠ ⊤)
    (V : Type) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V]
    (Γ : Representation ℂ H V) (hi : IsIrrep Γ) (hcont : IsContinuousRep Γ)
    (W : Type) [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (FundamentalGroup (SO ⧸ H) (QuotientGroup.mk 1)) W)
    (e : (H ⧸ MonoidHom.ker Γ) ≃*
        (FundamentalGroup (SO ⧸ H) (QuotientGroup.mk 1) ⧸ MonoidHom.ker ρ)) :
    ∀ h : H, h ∈ connectedComponent (1 : H) → Γ h = 1 := by
  intro h hh
  by_cases h1 : ∃ h ∈ connectedComponent (1 : H), h ≠ 1
  · have := hi.2.1
    have := count_pi1 H hc hne h1
    have : Countable (H ⧸ Γ.ker) := by
      have h2 : Countable (FundamentalGroup (SO ⧸ H) (QuotientGroup.mk 1) ⧸ MonoidHom.ker ρ) :=
        (QuotientGroup.mk_surjective (s := MonoidHom.ker ρ)).countable
      exact e.toEquiv.countable_iff.mpr h2
    exact trivial_of_countable Γ hcont h hh
  · push Not at h1
    rw [h1 h hh, map_one]

end Final
end MO461220

theorem OMA.solution : type_of% @OMA.S_mo_461220.main := by
  intro H hc hne V _ _ _ _ _ _ Γ hi hcont
  constructor
  · intro h
    exact MO461220.forward H hc V Γ hi hcont h
  · rintro ⟨W, _, _, ρ, -, ⟨e⟩⟩
    exact MO461220.backward H hc hne V Γ hi hcont W ρ e
