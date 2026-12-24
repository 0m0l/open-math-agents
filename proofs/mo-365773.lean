import OMAStatements.S_mo_365773
import Mathlib
-- Credit: @pankajarm

open Set Filter Topology

namespace OMA.P365773

open OMA.S_mo_365773

instance factTwo365773 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- weight of a monomial at the coordinate point `e_x`. -/
noncomputable def wt (x : Point) (m : Fin 3 →₀ ℕ) : K :=
  open Classical in if ∀ i, i ≠ x → m i = 0 then 1 else 0

lemma wt_add (x : Point) (m n : Fin 3 →₀ ℕ) : wt x (m + n) = wt x m * wt x n := by
  classical
  unfold wt
  by_cases hm : ∀ i, i ≠ x → m i = 0
  · by_cases hn : ∀ i, i ≠ x → n i = 0
    · rw [if_pos, if_pos hm, if_pos hn, one_mul]
      intro i hi; simp [hm i hi, hn i hi]
    · rw [if_neg, if_neg hn, mul_zero]
      intro h; apply hn; intro i hi; have := h i hi; simp at this; omega
  · rw [if_neg, if_neg hm, zero_mul]
    intro h; apply hm; intro i hi; have := h i hi; simp at this; omega

lemma wt_zero (x : Point) : wt x 0 = 1 := by
  unfold wt; rw [if_pos]; intro i _; rfl

lemma norm_wt_le (x : Point) (m : Fin 3 →₀ ℕ) : ‖wt x m‖ ≤ 1 := by
  unfold wt; split_ifs <;> simp

lemma wt_single (x y : Point) : wt x (Finsupp.single y 1) = if y = x then 1 else 0 := by
  classical
  unfold wt
  by_cases h : y = x
  · subst h; rw [if_pos, if_pos rfl]; intro i hi; simp [Ne.symm hi]
  · rw [if_neg, if_neg h]; intro hh; have := hh y h; simp at this

lemma coeff_tendsto (F : Tate 3) :
    Tendsto (fun m => MvPowerSeries.coeff m F.1) cofinite (𝓝 0) := by
  have h : MvPowerSeries.IsRestricted (fun _ : Fin 3 => (1 : ℝ)) F.1 := F.2
  unfold MvPowerSeries.IsRestricted at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Finsupp.prod] using h

lemma term_tendsto (x : Point) (F : Tate 3) :
    Tendsto (fun m => MvPowerSeries.coeff m F.1 * wt x m) cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_zero_iff_norm_tendsto_zero.mp (coeff_tendsto F))
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) h
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_wt_le x m)

lemma term_summable (x : Point) (F : Tate 3) :
    Summable (fun m => MvPowerSeries.coeff m F.1 * wt x m) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (term_tendsto x F)

noncomputable def evF (x : Point) (F : Tate 3) : K :=
  ∑' m, MvPowerSeries.coeff m F.1 * wt x m

lemma evF_one (x : Point) : evF x 1 = 1 := by
  classical
  unfold evF
  rw [tsum_eq_single 0]
  · simp [wt_zero]
  · intro m hm
    simp [MvPowerSeries.coeff_one, hm]

lemma evF_mul (x : Point) (F G : Tate 3) : evF x (F * G) = evF x F * evF x G := by
  classical
  unfold evF
  have h1 := tendsto_mul_cofinite_nhds_zero (term_tendsto x F) (term_tendsto x G)
  have hfg := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero h1
  rw [(term_summable x F).tsum_mul_tsum_eq_tsum_sum_antidiagonal (term_summable x G) hfg]
  congr 1
  funext m
  have : (F * G).1 = F.1 * G.1 := rfl
  rw [this, MvPowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, wt_add]; ring

lemma evF_add (x : Point) (F G : Tate 3) : evF x (F + G) = evF x F + evF x G := by
  unfold evF
  rw [← (term_summable x F).tsum_add (term_summable x G)]
  congr 1; funext m
  have : (F + G).1 = F.1 + G.1 := rfl
  rw [this, map_add, add_mul]

lemma evF_zero (x : Point) : evF x 0 = 0 := by
  unfold evF
  have : (0 : Tate 3).1 = 0 := rfl
  simp

lemma evF_alg (x : Point) (r : K) : evF x (algebraMap K (Tate 3) r) = r := by
  classical
  unfold evF
  have : (algebraMap K (Tate 3) r).1 = MvPowerSeries.C r := rfl
  rw [this, tsum_eq_single 0]
  · simp [MvPowerSeries.coeff_C, wt_zero]
  · intro m hm
    simp [MvPowerSeries.coeff_C, hm]

noncomputable def evAlg (x : Point) : Tate 3 →ₐ[K] K where
  toFun := evF x
  map_one' := evF_one x
  map_mul' := evF_mul x
  map_zero' := evF_zero x
  map_add' := evF_add x
  commutes' := evF_alg x

noncomputable def Xt (y : Point) : Tate 3 :=
  ⟨MvPowerSeries.X y, MvPowerSeries.isRestricted_monomial _ _ _⟩

lemma evAlg_Xt (x y : Point) : evAlg x (Xt y) = if y = x then 1 else 0 := by
  classical
  show evF x (Xt y) = _
  unfold evF
  have : (Xt y).1 = MvPowerSeries.X y := rfl
  rw [this, tsum_eq_single (Finsupp.single y 1)]
  · simp [MvPowerSeries.coeff_X, wt_single]
  · intro m hm
    simp [MvPowerSeries.coeff_X, hm]

lemma affinoid (U : Open) : AffinoidAlgebra U := by
  classical
  refine ⟨3, AlgHom.pi (fun u : U => evAlg u.1), ?_⟩
  intro g
  have : Fintype U := Fintype.ofFinite U
  refine ⟨∑ u : U, g u • Xt u.1, ?_⟩
  funext v
  simp only [AlgHom.pi_apply, map_sum, map_smul, evAlg_Xt, smul_eq_mul]
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb
    rw [if_neg, mul_zero]
    intro h; exact hb (Subtype.ext h)
  · intro h; exact absurd (Finset.mem_univ v) h


open Classical in
lemma rational (U : Open) : RationalModel U := by
  refine ⟨fun x => if x ∈ U then 1 else 0, ?_, ?_, ?_⟩
  · funext x; simp only [Pi.mul_apply]; split_ifs <;> simp
  · ext x; simp only [mem_ofPred_eq, Pi.sub_apply, Pi.one_apply]
    by_cases h : x ∈ U <;> simp [h]
  · refine ⟨AlgHom.pi (fun u : U => Pi.evalAlgHom K (fun _ : Point => K) u.1), ?_, ?_, ?_⟩
    · intro f x; rfl
    · intro g
      refine ⟨fun x => if h : x ∈ U then g ⟨x, h⟩ else 0, ?_⟩
      funext v
      simp [v.2]
    · ext f
      simp only [RingHom.mem_ker, Ideal.mem_span_singleton']
      constructor
      · intro hf
        refine ⟨f, ?_⟩
        funext x
        simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
        by_cases h : x ∈ U
        · have := congrFun hf ⟨x, h⟩
          simp only [Pi.zero_apply] at this
          have h2 : f x = 0 := this
          simp [h2]
        · simp [h]
      · rintro ⟨a, rfl⟩
        funext v
        have h2 : ((AlgHom.pi (fun u : U => Pi.evalAlgHom K (fun _ : Point => K) u.1)).toRingHom
          (a * (1 - fun x => if x ∈ U then 1 else 0))) v =
            a v.1 * (1 - if v.1 ∈ U then 1 else 0) := rfl
        rw [h2, if_pos v.2]; simp

lemma evalIdeal_inj (U : Open) : Function.Injective (EvalIdeal U) := by
  classical
  intro x y hxy
  by_contra hne
  have hmem : (Pi.single (M := fun _ : U => K) y 1) ∈ EvalIdeal U x := by
    show Pi.single (M := fun _ : U => K) y 1 x = 0
    rw [Pi.single_apply, if_neg hne]
  rw [hxy] at hmem
  have : Pi.single (M := fun _ : U => K) y 1 y = 0 := hmem
  simp at this

lemma evalIdeal_max (U : Open) (x : U) : (EvalIdeal U x).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨fun _ => a, rfl⟩)

lemma maximal_iff (U : Open) (I : Ideal (Sections U)) :
    I.IsMaximal ↔ ∃ x : U, EvalIdeal U x = I := by
  classical
  constructor
  · intro hI
    by_contra hno
    have hx : ∀ x : U, ∃ f ∈ I, f x ≠ 0 := by
      intro x
      by_contra hc
      push Not at hc
      apply hno
      refine ⟨x, (hI.eq_of_le (evalIdeal_max U x).ne_top ?_).symm⟩
      intro f hf
      exact hc f hf
    choose f hfI hfx using hx
    have : (1 : Sections U) ∈ I := by
      have : (1 : Sections U) = ∑ x : U, Pi.single x ((f x x)⁻¹) * f x := by
        funext v
        simp only [Pi.one_apply, Finset.sum_apply, Pi.mul_apply]
        rw [Finset.sum_eq_single v]
        · simp [hfx v]
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ v) h
      rw [this]
      exact Ideal.sum_mem _ (fun x _ => I.mul_mem_left _ (hfI x))
    exact hI.ne_top ((Ideal.eq_top_iff_one I).mpr this)
  · rintro ⟨x, rfl⟩
    exact evalIdeal_max U x

lemma refines_iff (U : Open) (E : Family) :
    Refines E (On SingletonAtlas U) ↔ ∀ W ∈ E, ∃ x : Point, W ⊆ {x} ∩ U := by
  simp [Refines, On, SingletonAtlas]

lemma gtop : IsGTopology Restricted := by
  refine ⟨fun U C h => h.1, fun U => ⟨by simp [IsCover], Or.inl rfl⟩, ?_, ?_⟩
  · intro U V C hVU hC
    refine ⟨?_, ?_⟩
    · have h := hC.1
      unfold IsCover at h ⊢
      ext x
      simp only [On, sUnion_image, mem_iUnion, mem_inter_iff, exists_prop]
      constructor
      · rintro ⟨W, _, _, hx⟩; exact hx
      · intro hx
        have : x ∈ ⋃₀ C := by rw [h]; exact hVU hx
        obtain ⟨W, hW, hxW⟩ := this
        exact ⟨W, hW, hxW, hx⟩
    · rcases hC.2 with h | h
      · left; subst h; simp [On, inter_eq_right.mpr hVU]
      · right
        rw [refines_iff] at h ⊢
        rintro _ ⟨W, hW, rfl⟩
        obtain ⟨x, hx⟩ := h W hW
        exact ⟨x, fun y hy => ⟨(hx hy.1).1, hy.2⟩⟩
  · intro U C D hC hD
    refine ⟨?_, ?_⟩
    · unfold IsCover
      rw [← hC.1]
      ext x
      simp only [mem_sUnion, mem_iUnion]
      constructor
      · rintro ⟨W, ⟨V, hWV⟩, hx⟩
        refine ⟨V.1, V.2, ?_⟩
        rw [← (hD V).1]; exact ⟨W, hWV, hx⟩
      · rintro ⟨V, hV, hx⟩
        have : x ∈ ⋃₀ D ⟨V, hV⟩ := by rw [(hD ⟨V, hV⟩).1]; exact hx
        obtain ⟨W, hW, hxW⟩ := this
        exact ⟨W, ⟨⟨V, hV⟩, hW⟩, hxW⟩
    · have sub : ∀ (V : C), ∀ W ∈ D V, W ⊆ V.1 := by
        intro V W hW y hy
        rw [← (hD V).1]; exact ⟨W, hW, hy⟩
      rcases hC.2 with h | h
      · subst h
        have hU : U ∈ ({U} : Family) := rfl
        have hall : ∀ V : ({U} : Family), V = ⟨U, hU⟩ := fun V => Subtype.ext V.2
        have heq : (⋃ V : ({U} : Family), D V) = D ⟨U, hU⟩ := by
          ext W; simp only [mem_iUnion]
          constructor
          · rintro ⟨V, hV⟩; rw [hall V] at hV; exact hV
          · intro hW; exact ⟨_, hW⟩
        rw [heq]
        exact (hD ⟨U, hU⟩).2
      · right
        rw [refines_iff] at h ⊢
        intro W hW
        simp only [mem_iUnion] at hW
        obtain ⟨V, hWV⟩ := hW
        obtain ⟨x, hx⟩ := h V.1 V.2
        exact ⟨x, (sub V W hWV).trans hx⟩

lemma sheaf : IsSheaf Restricted := by
  intro U C hC f hf
  have hcov : ∀ x : U, ∃ V : C, x.1 ∈ V.1 := by
    intro x
    have : x.1 ∈ ⋃₀ C := by rw [hC.1]; exact x.2
    obtain ⟨V, hV, hxV⟩ := this
    exact ⟨⟨V, hV⟩, hxV⟩
  choose V hV using hcov
  refine ⟨fun x => f (V x) ⟨x.1, hV x⟩, ?_, ?_⟩
  · intro W x hxW hxU
    exact hf (V ⟨x, hxU⟩) W x (hV ⟨x, hxU⟩) hxW
  · intro g hg
    funext x
    exact hg (V x) x.1 (hV x) x.2

lemma atlas : HasStrongAffinoidAtlas Restricted := by
  refine ⟨⟨?_, Or.inr ?_⟩, fun x => ⟨affinoid _, fun U hU C => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩⟩⟩
  · unfold IsCover SingletonAtlas
    ext y; simp
  · rw [refines_iff]
    rintro _ ⟨x, rfl⟩
    exact ⟨x, by simp⟩
  · right
    rw [refines_iff]
    intro W hW
    have : W ⊆ U := by rw [← h]; exact subset_sUnion_of_mem hW
    exact ⟨x, fun y hy => ⟨hU (this hy), this hy⟩⟩

lemma notG2 : ¬ G2 Restricted := by
  intro h
  let U : Open := {0, 1}
  have hcov : IsCover U {U, {0}} := by
    unfold IsCover; ext y; simp [U]
  have hT : Restricted U {U, {0}} := by
    rw [h U _ hcov]
    refine ⟨{U}, ⟨by simp [IsCover], Or.inl rfl⟩, ?_⟩
    intro V hV; exact ⟨U, by simp, by rw [hV]⟩
  rcases hT.2 with h1 | h1
  · have : ({0} : Open) ∈ ({U} : Family) := by rw [← h1]; simp
    have h2 : ({0} : Open) = U := this
    have : (1 : Point) ∈ ({0} : Open) := by rw [h2]; simp [U]
    simp at this
  · rw [refines_iff] at h1
    obtain ⟨x, hx⟩ := h1 U (by simp)
    have h0 := (hx (show (0 : Point) ∈ U by simp [U])).1
    have h1' := (hx (show (1 : Point) ∈ U by simp [U])).1
    simp at h0 h1'
    rw [← h0] at h1'
    exact absurd h1' (by decide)

end OMA.P365773

open OMA.P365773 in
theorem OMA.solution : type_of% @OMA.S_mo_365773.main :=
  ⟨fun U => ⟨affinoid U, rational U, evalIdeal_inj U, maximal_iff U⟩, gtop, sheaf, atlas, notG2⟩
