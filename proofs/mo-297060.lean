import OMAStatements.S_mo_297060

/-!
Source: https://mathoverflow.net/questions/297060
Credit: @Cameron-Lyons (Codex)

We construct the map from holes into H¹ with supports in K, prove it
injective, and identify its image with the kernel of extension to
compact supports. A finite basis has representatives supported in one
fixed compact set. For the analytic case we deduce the local maximum
principle from a holomorphic real part and the maximum modulus theorem.
An extremal set argument then excludes extra components as well as
bounded holes. We also construct a compact connected envelope of the
set where harmonicity is not assumed.
-/

namespace OMA.S_mo_297060
noncomputable section
open Set Filter Module
open scoped Classical Topology

variable {X : Type} [TopologicalSpace X]

variable {K : Set X}

theorem relations_mono (hK : IsCompact K) : rel (some K) ≤ rel none := by
  rintro f ⟨g, A, ha, hg, hf⟩
  exact ⟨g, K, hK, fun x hx => hg x (fun h => hx ((show A ⊆ K from ha) h)), hf⟩

def sendClass (hK : IsCompact K) :
    (Cochain X ⧸ rel (some K)) →ₗ[ℝ] (Cochain X ⧸ rel none) :=
  (rel (some K)).liftQ (rel none).mkQ (by rw [Submodule.ker_mkQ]; exact relations_mono hK)

theorem class_apply (hK : IsCompact K) (f : Cochain X) :
    sendClass hK ((rel (some K)).mkQ f) = (rel none).mkQ f := rfl

def extend (hK : IsCompact K) : H (some K) →ₗ[ℝ] H (X := X) none :=
  ((sendClass hK).comp (H (some K)).subtype).codRestrict _ (by
    rintro ⟨_, f, ⟨hc, A, ha, hz⟩, rfl⟩
    exact ⟨f, ⟨hc, K, hK, fun x hx => hz x (fun h => hx ((show A ⊆ K from ha) h))⟩, rfl⟩)

theorem mk_zero {S : Option (Set X)} {f : Cochain X} :
    (rel S).mkQ f = 0 ↔ f ∈ rel S := Submodule.Quotient.mk_eq_zero _

theorem diff_mem (g : holes K) : diff X g ∈ closedForms (some K) := by
  refine ⟨fun x => Eventually.of_forall fun p => ?_, K, Subset.rfl, fun x hx => ?_⟩
  · change g.val p.2.1 - g.val p.1 + (g.val p.2.2 - g.val p.2.1) = g.val p.2.2 - g.val p.1
    abel
  · have hc := g.property.2.2 x hx
    have h₁ : Tendsto Prod.fst (𝓝 (x,x)) (𝓝 x) := continuous_fst.continuousAt
    have h₂ : Tendsto Prod.snd (𝓝 (x,x)) (𝓝 x) := continuous_snd.continuousAt
    filter_upwards [h₁.eventually hc, h₂.eventually hc] with p h₁ h₂
    exact sub_eq_zero.mpr (h₂.trans h₁.symm)

def connect (K : Set X) : holes K →ₗ[ℝ] H (some K) :=
  (((rel (some K)).mkQ.comp (diff X)).comp (holes K).subtype).codRestrict _ fun g =>
    ⟨diff X g, diff_mem g, rfl⟩

theorem connect_zero (hK : IsCompact K) (g : holes K) : extend hK (connect K g) = 0 := by
  apply Subtype.ext
  change (rel none).mkQ (diff X g) = 0
  obtain ⟨A, hA, ha⟩ := g.property.2.1
  exact mk_zero.mpr ⟨g, A, hA, ha, fun x => Eventually.of_forall fun _ => rfl⟩

theorem at_pair {x : X} {P : X × X → Prop} (h : ∀ᶠ p in 𝓝 (x,x), P p) :
    ∀ᶠ y in 𝓝 x, P (x,y) :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h

theorem connect_inj [ConnectedSpace X] [NoncompactSpace X] (hK : IsCompact K) :
    Function.Injective (connect K) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨g, hg⟩ hz
  change (connect K) ⟨g, hg⟩ = 0 at hz
  have hz' : (rel (some K)).mkQ (diff X g) = 0 := congrArg Subtype.val hz
  obtain ⟨k, A, ha, hk, he⟩ := mk_zero.mp hz'
  have hAK : A ⊆ K := ha
  have hl : IsLocallyConstant (g - k) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    filter_upwards [at_pair (he x)] with y hy
    change g y - g x = k y - k x at hy
    change g y - k y = g x - k x
    linarith only [hy]
  obtain ⟨B, hb, hgb⟩ := hg.2.1
  obtain ⟨z, hz⟩ := nonempty_compl.mpr (hK.union hb).ne_univ
  have hg0 := hgb z fun h => hz (Or.inr h)
  have hk0 := hk z fun h => hz (Or.inl (hAK h))
  apply Subtype.ext
  funext x
  change g x = 0
  by_cases hx : x ∈ K
  · exact hg.1 x hx
  · have e := hl.apply_eq_of_preconnectedSpace x z
    simpa only [Pi.sub_apply, hg0, hk0, hk x (fun h => hx (hAK h)), sub_zero] using e

theorem exact_at_K [T2Space X] (hK : IsCompact K) :
    (connect K).range = (extend hK).ker := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    exact connect_zero hK g
  · rintro ⟨_, f, ⟨_, A, ha, hz⟩, rfl⟩ hm
    have he : (rel none).mkQ f = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hm)
    obtain ⟨g, B, hb, hg, hc⟩ := mk_zero.mp he
    let w : X → ℝ := fun x => if x ∈ K then 0 else g x
    have hw : w ∈ holes K := by
      refine ⟨fun x hx => by simp [w, hx], ⟨B, hb, fun x hx => by simp [w, hg x hx]⟩, ?_⟩
      intro x hx
      have hAK : A ⊆ K := ha
      have ho : Kᶜ ∈ 𝓝 x := hK.isClosed.isOpen_compl.mem_nhds hx
      filter_upwards [at_pair (hc x), at_pair (hz x (fun h => hx (hAK h))), ho] with y e z hy
      have hg' : g y - g x = 0 := e.symm.trans z
      simp [w, hx, (show y ∉ K from hy), sub_eq_zero.mp hg']
    refine ⟨⟨w, hw⟩, ?_⟩
    apply Subtype.ext
    change (rel (some K)).mkQ (diff X w) = (rel (some K)).mkQ f
    rw [← sub_eq_zero, ← map_sub, mk_zero]
    refine ⟨w - g, K, Subset.rfl, fun x hx => by simp [w, hx], fun x => ?_⟩
    filter_upwards [hc x] with p hp
    simp only [map_sub, Pi.sub_apply, hp]

theorem represented (y : H (X := X) none) :
    ∃ A : Set X, IsCompact A ∧ ∀ K : Set X, ∀ hK : IsCompact K,
      A ⊆ K → y ∈ (extend hK).range := by
  rcases y with ⟨_, f, ⟨hc, A, ha, hz⟩, rfl⟩
  refine ⟨A, ha, fun K hK h => ?_⟩
  have hf : f ∈ closedForms (some K) := ⟨hc, A, h, hz⟩
  exact ⟨⟨(rel (some K)).mkQ f, f, hf, rfl⟩, rfl⟩

theorem core_surj [FiniteDimensional ℝ (H (X := X) none)] :
    ∃ A : Set X, IsCompact A ∧ ∀ K : Set X, ∀ hK : IsCompact K,
      A ⊆ K → (extend hK).range = ⊤ := by
  let b := finBasis ℝ (H (X := X) none)
  choose C hC hm using fun i => represented (b i)
  refine ⟨⋃ i, C i, isCompact_iUnion hC, fun K hK h => ?_⟩
  rw [← top_le_iff, ← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact hm i K hK ((subset_iUnion C i).trans h)

section Defect
variable [T2Space X] [ConnectedSpace X] [NoncompactSpace X]
  [FiniteDimensional ℝ (H (X := X) none)]

theorem defect [FiniteDimensional ℝ (holes K)] (hK : IsCompact K)
    (he : (extend hK).range = ⊤) :
    FiniteDimensional ℝ (H (some K)) ∧
    euler K - ambient X =
      (finrank ℝ (LocallyConstant K ℝ) : ℤ) - 1 - finrank ℝ (holes K) := by
  have hk : FiniteDimensional ℝ (extend hK).ker := by
    rw [← exact_at_K hK]
    apply Module.Finite.of_surjective (connect K).rangeRestrict
    rintro ⟨_, g, rfl⟩
    exact ⟨g, rfl⟩
  have hq : FiniteDimensional ℝ (H (some K) ⧸ (extend hK).ker) :=
    Module.Finite.equiv (extend hK).quotKerEquivRange.symm
  have hd := Module.Finite.of_submodule_quotient (extend hK).ker
  have hr := (extend hK).finrank_range_add_finrank_ker
  rw [he, finrank_top, ← exact_at_K hK, LinearMap.finrank_range_of_inj (connect_inj hK)] at hr
  refine ⟨hd, ?_⟩
  unfold euler ambient
  rw [← hr, Nat.cast_add]
  abel

theorem uniform_defect :
    ∃ A : Set X, IsCompact A ∧ ∀ K : Set X, IsCompact K → A ⊆ K →
      FiniteDimensional ℝ (holes K) →
      FiniteDimensional ℝ (H (some K)) ∧
      euler K - ambient X =
        (finrank ℝ (LocallyConstant K ℝ) : ℤ) - 1 - finrank ℝ (holes K) := by
  obtain ⟨A, ha, h⟩ := core_surj (X := X)
  exact ⟨A, ha, fun K hK hA _ => defect hK (h K hK hA)⟩

theorem sequence_iff (S : ℕ → Set X) (hc : ∀ n, IsCompact (S n))
    (hf : ∀ n, FiniteDimensional ℝ (holes (S n)))
    (he : ∀ A : Set X, IsCompact A → ∀ᶠ n in atTop, A ⊆ S n) :
    Tendsto (fun n => euler (S n)) atTop (𝓝 (ambient X)) ↔
    ∀ᶠ n in atTop, finrank ℝ (LocallyConstant (S n) ℝ) = finrank ℝ (holes (S n)) + 1 := by
  obtain ⟨A, ha, h⟩ := uniform_defect (X := X)
  rw [nhds_discrete, tendsto_pure]
  apply eventually_congr
  filter_upwards [he A ha] with n hn
  have hd := (h (S n) (hc n) hn (hf n)).2
  change euler (S n) = ambient X ↔ _
  omega
end Defect

open InnerProductSpace Metric

theorem harmonic_peak {f : ℂ → ℝ} {x : ℂ} (hf : HarmonicAt f x)
    (hm : IsLocalMax f x) : ∀ᶠ y in 𝓝 x, f y = f x := by
  obtain ⟨r, hr, he⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt f) x hf
  obtain ⟨F, hd, hF⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (f := f) (z := x) (R := r) (fun _ hy => he hy)
  have hb := ball_mem_nhds x hr
  have hx : (F x).re = f x := hF (mem_ball_self hr)
  have ha : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ (fun y => Complex.exp (F y)) z := by
    filter_upwards [hb] with z hz
    exact (hd z hz).differentiableAt.cexp
  have hmax : IsLocalMax (norm ∘ (fun y => Complex.exp (F y))) x := by
    filter_upwards [hb, hm] with z hz hz'
    have hj : (F z).re = f z := hF hz
    change ‖Complex.exp (F z)‖ ≤ ‖Complex.exp (F x)‖
    rw [Complex.norm_exp, Complex.norm_exp, hx, hj]
    exact Real.exp_le_exp.mpr hz'
  filter_upwards [hb, Complex.norm_eventually_eq_of_isLocalMax ha hmax] with z hz hz'
  have hj : (F z).re = f z := hF hz
  rw [Complex.norm_exp, Complex.norm_exp, hx, hj] at hz'
  exact Real.exp_injective hz'

theorem chart_peak {u : X → ℝ} {C : Set X} (h : harmonicOff u C) {x : X}
    (hx : x ∉ C) (hm : IsLocalMax u x) : ∀ᶠ y in 𝓝 x, u y = u x := by
  obtain ⟨e, he, hf⟩ := h x hx
  have tl : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv he] using (e.symm.continuousAt (e.map_source he)).tendsto
  have hmax : IsLocalMax (u ∘ e.symm) (e x) := by
    simpa only [IsLocalMax, IsMaxFilter, Function.comp_apply, e.left_inv he] using tl.eventually hm
  have tr : Tendsto e (𝓝 x) (𝓝 (e x)) := e.continuousAt he
  filter_upwards [e.eventually_left_inverse he, tr.eventually (harmonic_peak hf hmax)]
    with y hy hy'
  simpa only [Function.comp_apply, e.left_inv he, hy] using hy'

theorem harmonic_neg {u : X → ℝ} {C : Set X} (h : harmonicOff u C) : harmonicOff (-u) C := by
  intro x hx
  obtain ⟨e, he, hf⟩ := h x hx
  exact ⟨e, he, hf.neg⟩

section Peaks

variable [ConnectedSpace X] [NoncompactSpace X] [T2Space X]
  {u : X → ℝ} {C : Set X}

theorem exclude_peak (hu : Continuous u) (hh : harmonicOff u C) {A : Set X}
    (hc : IsCompact A)
    (h : ∀ x ∈ A, IsMaxOn u A x → x ∉ C ∧ ∀ᶠ y in 𝓝 x, u x ≤ u y → y ∈ A) :
    ¬ A.Nonempty := by
  intro hn
  obtain ⟨z, hz, hm⟩ := hc.exists_isMaxOn hn hu.continuousOn
  let M := A ∩ {x | u x = u z}
  have hM : IsClopen M := by
    refine ⟨hc.isClosed.inter (isClosed_eq hu continuous_const), isOpen_iff_mem_nhds.mpr ?_⟩
    rintro x ⟨hx, (he : u x = u z)⟩
    have ha : IsMaxOn u A x := fun y hy => (hm hy).trans he.ge
    obtain ⟨hxC, hf⟩ := h x hx ha
    have hp : IsLocalMax u x := by
      filter_upwards [hf] with y hy
      exact le_of_not_gt fun hgt => hgt.not_ge (ha (hy hgt.le))
    filter_upwards [hf, chart_peak hh hxC hp] with y hy hy'
    exact ⟨hy hy'.ge, hy'.trans he⟩
  exact hc.ne_univ (eq_univ_of_forall fun y =>
    (show y ∈ M by rw [hM.eq_univ ⟨z,hz,rfl⟩]; exact mem_univ _).1)

theorem no_island (hu : Continuous u) (hh : harmonicOff u C) (t : ℝ)
    (hc : IsCompact {x | u x ≤ t}) (U V : Set X) (ho : IsOpen U) (hv : IsOpen V)
    (hs : {x | u x ≤ t} ⊆ U ∪ V) (hd : {x | u x ≤ t} ∩ (U ∩ V) = ∅)
    (hC : C ⊆ U) : {x | u x ≤ t} ⊆ U := by
  let A := {x | u x ≤ t} ∩ Uᶜ
  have ha : IsCompact A := hc.inter_right ho.isClosed_compl
  have hn : ¬ A.Nonempty := by
    apply exclude_peak hu.neg (harmonic_neg hh) ha
    rintro x ⟨hx, hxu⟩ _
    refine ⟨fun h => hxu (hC h), ?_⟩
    have hxv : x ∈ V := (hs hx).resolve_left hxu
    filter_upwards [hv.mem_nhds hxv] with y hy hle
    have he : u y ≤ t := (neg_le_neg_iff.mp hle).trans hx
    refine ⟨he, fun h => ?_⟩
    have h' : y ∈ {x | u x ≤ t} ∩ (U ∩ V) := ⟨he, h, hy⟩
    rw [hd] at h'
    exact h'
  exact fun x hx => by_contra fun h => hn ⟨x, hx, h⟩
end Peaks

section Levels
variable [ConnectedSpace X] [NoncompactSpace X] [T2Space X]
  {u : X → ℝ} {C : Set X}

theorem level_connected (hu : Continuous u) (hh : harmonicOff u C) (t : ℝ)
    (hc : IsCompact {x | u x ≤ t}) (hC : IsConnected C) (hi : C ⊆ {x | u x ≤ t}) :
    IsConnected {x | u x ≤ t} := by
  refine ⟨hC.nonempty.mono hi, isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
  intro U V ho hv hs hd
  have hd' : C ∩ (U ∩ V) = ∅ :=
    eq_empty_of_subset_empty ((inter_subset_inter_left _ hi).trans hd.le)
  rcases isPreconnected_iff_subset_of_disjoint.mp hC.isPreconnected U V ho hv (hi.trans hs) hd'
      with h | h
  · exact Or.inl (no_island hu hh t hc U V ho hv hs hd h)
  · exact Or.inr (no_island hu hh t hc V U hv ho (by rwa [union_comm])
      (by rwa [inter_comm V U]) h)

theorem level_holes (hu : Continuous u) (hh : harmonicOff u C) (t : ℝ)
    (hi : C ⊆ {x | u x ≤ t}) : holes {x | u x ≤ t} = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  rintro g ⟨h₀, ⟨B, hB, hb⟩, hl⟩
  funext w
  change g w = 0
  by_contra hw
  have htw : t < u w := lt_of_not_ge fun he => hw (h₀ w he)
  let P := closure {y | g y ≠ 0}
  have hp : IsCompact P := hB.of_isClosed_subset isClosed_closure
    (closure_minimal (fun y hy => by_contra fun h => hy (hb y h)) hB.isClosed)
  have hwp : w ∈ P := subset_closure hw
  refine exclude_peak hu hh hp ?_ ⟨w, hwp⟩
  intro x hx hm
  have htx : t < u x := htw.trans_le (hm hwp)
  have hn : x ∉ {x | u x ≤ t} := htx.not_ge
  refine ⟨fun h => hn (hi h), ?_⟩
  have he := hl x hn
  have hx' : g x ≠ 0 := by
    obtain ⟨y, hy, hy'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually he).exists
    exact fun h => hy (hy'.trans h)
  filter_upwards [he] with y hy _
  exact subset_closure (show g y ≠ 0 from hy.symm ▸ hx')

end Levels

theorem connected_envelope [ConnectedSpace X] [LocallyConnectedSpace X]
    (s : X → ℝ) (hs : Continuous s) (hp : ∀ t, IsCompact {x | s x ≤ t})
    (hK : IsCompact K) : ∃ C : Set X, IsCompact C ∧ IsConnected C ∧ K ⊆ C := by
  have base (x : X) : ∃ D ∈ 𝓝 x, IsCompact D ∧ IsConnected D := by
    obtain ⟨r, hr⟩ := exists_gt (s x)
    have hb : {y | s y < r} ∈ 𝓝 x := (isOpen_lt hs continuous_const).mem_nhds hr
    obtain ⟨U, ⟨ho, hx, hu⟩, he⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp hb
    refine ⟨closure U, mem_of_superset (ho.mem_nhds hx) subset_closure,
      (hp r).of_isClosed_subset isClosed_closure ?_, hu.closure⟩
    exact closure_minimal (fun y hy => (show s y < r from he hy).le)
      (isClosed_le hs continuous_const)
  obtain ⟨o⟩ := (inferInstance : Nonempty X)
  let P : Set X → Prop := fun A => ∃ C : Set X, IsCompact C ∧ IsConnected C ∧ o ∈ C ∧ A ⊆ C
  let R : Set X := {x | P {x}}
  have refl : o ∈ R := ⟨{o}, isCompact_singleton, isConnected_singleton, rfl, Subset.rfl⟩
  have step {x : X} {D : Set X} (hc : IsCompact D) (hd : IsConnected D)
      (hx : x ∈ D) (h : x ∈ R) : P D := by
    obtain ⟨A, ha, hh, ho, hs⟩ := h
    exact ⟨A ∪ D, ha.union hc, hh.union ⟨x, hs rfl, hx⟩ hd, Or.inl ho, subset_union_right⟩
  have hcl : IsClopen R := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨D, hm, hc, hd⟩ := base x
      refine mem_of_superset hm (fun y hy (h : y ∈ R) => ?_)
      obtain ⟨A, ha, hh, ho, hs⟩ := step hc hd hy h
      exact hx ⟨A, ha, hh, ho, singleton_subset_iff.mpr (hs (mem_of_mem_nhds hm))⟩
    · rw [isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨D, hm, hc, hd⟩ := base x
      refine mem_of_superset hm (fun y hy => ?_)
      obtain ⟨A, ha, hh, ho, hs⟩ := step hc hd (mem_of_mem_nhds hm) hx
      exact ⟨A, ha, hh, ho, singleton_subset_iff.mpr (hs hy)⟩
  suffices P K by
    obtain ⟨A, ha, hh, _, hs⟩ := this
    exact ⟨A, ha, hh, hs⟩
  refine hK.induction_on (p := P) ⟨{o}, isCompact_singleton, isConnected_singleton, rfl,
    empty_subset _⟩ ?_ ?_ ?_
  · rintro U V huv ⟨A, ha, hh, ho, h⟩
    exact ⟨A, ha, hh, ho, huv.trans h⟩
  · rintro U V ⟨A, ha, hh, ho, h⟩ ⟨B, hb, hi, hb', h'⟩
    exact ⟨A ∪ B, ha.union hb, hh.union ⟨o, ho, hb'⟩ hi, Or.inl ho, union_subset_union h h'⟩
  · intro x _
    have hx : x ∈ R := by rw [hcl.eq_univ ⟨o,refl⟩]; exact mem_univ _
    obtain ⟨D, hm, hc, hd⟩ := base x
    exact ⟨D, mem_nhdsWithin_of_mem_nhds hm,
      step hc hd (mem_of_mem_nhds hm) hx⟩

theorem hzero_one (h : IsConnected K) : finrank ℝ (LocallyConstant K ℝ) = 1 := by
  have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp h.isPreconnected
  obtain ⟨x⟩ := h.nonempty.to_subtype
  let c : ℝ →ₗ[ℝ] LocallyConstant K ℝ := LocallyConstant.constₗ ℝ
  have hc : Function.Bijective c := by
    constructor
    · intro a b he
      exact congrArg (fun g : LocallyConstant K ℝ => g x) he
    · intro g
      exact ⟨g x, LocallyConstant.ext fun y =>
        g.isLocallyConstant.apply_eq_of_preconnectedSpace x y⟩
  exact (LinearEquiv.ofBijective c hc).finrank_eq.symm.trans (finrank_self ℝ)

theorem harmonic_exhaustion [ConnectedSpace X] [NoncompactSpace X] [T2Space X]
    [LocallyConnectedSpace X] [FiniteDimensional ℝ (H (X := X) none)]
    (s : X → ℝ) (hs : Continuous s) (hp : ∀ x, 0 < s x)
    (hk : ∀ t, IsCompact {x | s x ≤ t}) (B : Set X)
    (hb : IsCompact B) (hh : harmonicOff (Real.log ∘ s) B) :
    ∀ᶠ t in atTop, IsConnected {x | s x ≤ t} ∧ holes {x | s x ≤ t} = ⊥ ∧
      FiniteDimensional ℝ (H (some {x | s x ≤ t})) ∧ euler {x | s x ≤ t} = ambient X := by
  obtain ⟨A, ha, hd⟩ := uniform_defect (X := X)
  obtain ⟨C, hc, hc', he⟩ := connected_envelope s hs hk (ha.union hb)
  obtain ⟨r, hr⟩ := hc.bddAbove_image hs.continuousOn
  have hu : Continuous (Real.log ∘ s) := hs.log fun x => (hp x).ne'
  have hC : harmonicOff (Real.log ∘ s) C := fun x hx => hh x fun h => hx (he (Or.inr h))
  filter_upwards [eventually_ge_atTop r, eventually_gt_atTop (0 : ℝ)] with t ht ht'
  have hi : C ⊆ {x | s x ≤ t} := fun x hx => (hr ⟨x, hx, rfl⟩).trans ht
  have heq : {x | (Real.log ∘ s) x ≤ Real.log t} = {x | s x ≤ t} :=
    Set.ext fun x => Real.log_le_log_iff (hp x) ht'
  have hh' : IsConnected {x | s x ≤ t} ∧ holes {x | s x ≤ t} = ⊥ := by
    have hs' := hk t
    rw [← heq] at hs' hi ⊢
    exact ⟨level_connected hu hC _ hs' hc' hi, level_holes hu hC _ hi⟩
  have hz : FiniteDimensional ℝ (holes {x | s x ≤ t}) := by rw [hh'.2]; infer_instance
  obtain ⟨hf, h⟩ := hd _ (hk t) (fun x hx => hi (he (Or.inl hx))) hz
  rw [hzero_one hh'.1, Submodule.finrank_eq_zero.mpr hh'.2] at h
  exact ⟨hh'.1, hh'.2, hf, sub_eq_zero.mp (by simpa using h)⟩

theorem stabilization :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
      [NoncompactSpace X] [LocallyConnectedSpace X]
      [FiniteDimensional ℝ (H (X := X) none)],
    (∃ A : Set X, IsCompact A ∧ ∀ K : Set X, IsCompact K → A ⊆ K →
      FiniteDimensional ℝ (LocallyConstant K ℝ) → FiniteDimensional ℝ (holes K) →
      FiniteDimensional ℝ (H (some K)) ∧
      euler K - ambient X =
        (finrank ℝ (LocallyConstant K ℝ) : ℤ) - 1 - finrank ℝ (holes K)) ∧
    (∀ S : ℕ → Set X, (∀ n, IsCompact (S n)) →
      (∀ n, FiniteDimensional ℝ (LocallyConstant (S n) ℝ)) →
      (∀ n, FiniteDimensional ℝ (holes (S n))) →
      (∀ A : Set X, IsCompact A → ∀ᶠ n in atTop, A ⊆ S n) →
      (Tendsto (fun n => euler (S n)) atTop (𝓝 (ambient X)) ↔
        ∀ᶠ n in atTop, finrank ℝ (LocallyConstant (S n) ℝ) = finrank ℝ (holes (S n)) + 1)) ∧
    (∀ s : X → ℝ, Continuous s → (∀ x, 0 < s x) → (∀ t, IsCompact {x | s x ≤ t}) →
      ∀ B : Set X, IsCompact B → harmonicOff (Real.log ∘ s) B →
        ∀ᶠ t in atTop, IsConnected {x | s x ≤ t} ∧ holes {x | s x ≤ t} = ⊥ ∧
          FiniteDimensional ℝ (H (some {x | s x ≤ t})) ∧ euler {x | s x ≤ t} = ambient X) := by
  intro X _ _ _ _ _ _
  obtain ⟨A, ha, h⟩ := uniform_defect (X := X)
  exact ⟨⟨A, ha, fun K hk hi _ => h K hk hi⟩,
    fun S hc _ => sequence_iff S hc, harmonic_exhaustion⟩

end
end OMA.S_mo_297060

open OMA.S_mo_297060

theorem OMA.solution : type_of% @OMA.S_mo_297060.main := by
  exact stabilization
