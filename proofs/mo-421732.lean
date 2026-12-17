import OMAStatements.S_mo_421732

open OMA.S_mo_421732

namespace MO421732Disproof

universe u

/-! ### Section 1: Binary tree almost-disjoint family and Cantor diagonalization -/

abbrev T := List Bool
abbrev Γ := ℕ → Bool

def pref (α : Γ) (n : ℕ) : T := List.ofFn (fun i : Fin n => α i)

def branch (α : Γ) : Set T := Set.range (pref α)

lemma pref_length (α : Γ) (n : ℕ) : (pref α n).length = n := by
  simp [pref]

lemma pref_getElem (α : Γ) {n i : ℕ} (hi : i < n) :
    (pref α n)[i]'(by simpa [pref_length] using hi) = α i := by
  simp [pref]

lemma pref_ne_of_lt {α β : Γ} {n₀ n : ℕ} (hneq : α n₀ ≠ β n₀) (hn : n₀ < n) :
    pref α n ∉ branch β := by
  rintro ⟨m, hm⟩
  have hlen : m = n := by
    have := congrArg List.length hm
    simpa [pref_length] using this
  subst m
  have h1 : (pref β n)[n₀]? = some (β n₀) := by
    rw [List.getElem?_eq_getElem (by simpa [pref_length] using hn), pref_getElem _ hn]
  have h2 : (pref α n)[n₀]? = some (α n₀) := by
    rw [List.getElem?_eq_getElem (by simpa [pref_length] using hn), pref_getElem _ hn]
  have hget : some (β n₀) = some (α n₀) := by
    rw [← h1, ← h2, hm]
  exact hneq (Option.some.inj hget).symm

lemma branch_inter_finite {α β : Γ} (h : α ≠ β) : (branch α ∩ branch β).Finite := by
  have hex : ∃ n₀, α n₀ ≠ β n₀ := by
    by_contra hall
    push Not at hall
    exact h (funext hall)
  obtain ⟨n₀, hn₀⟩ := hex
  have hsub : branch α ∩ branch β ⊆ (Finset.range (n₀ + 1)).image (pref α) := by
    rintro t ⟨⟨n, rfl⟩, htβ⟩
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    refine ⟨n, ?_, rfl⟩
    by_contra hge
    have hlt : n₀ < n := by omega
    exact pref_ne_of_lt hn₀ hlt htβ
  exact ((Finset.range (n₀ + 1)).image (pref α)).finite_toSet.subset hsub

lemma branch_eventually_not_mem {α β : Γ} (h : α ≠ β) :
    ∀ᶠ n in Filter.atTop, pref α n ∉ branch β := by
  have hex : ∃ n₀, α n₀ ≠ β n₀ := by
    by_contra hall
    push Not at hall
    exact h (funext hall)
  obtain ⟨n₀, hn₀⟩ := hex
  exact Filter.eventually_atTop.mpr ⟨n₀ + 1, fun n hn => pref_ne_of_lt hn₀ (by omega)⟩

lemma no_inj_bool_fun (g : (Γ → Bool) → Γ) : ¬ Function.Injective g := by
  intro hg
  classical
  let p : Γ → Bool := fun x =>
    if h : ∃ f : Γ → Bool, g f = x then !(Classical.choose h x) else false
  have hex : ∃ f : Γ → Bool, g f = g p := ⟨p, rfl⟩
  have hch : Classical.choose hex = p := hg (Classical.choose_spec hex)
  have hp : p (g p) = !(p (g p)) := by
    change (if h : ∃ f : Γ → Bool, g f = g p then !(Classical.choose h (g p)) else false) =
      !(p (g p))
    rw [dif_pos hex, hch]
  cases h : p (g p) <;> simp [h] at hp

/-! ### Section 2: Elementary injections into `Γ` -/

def injNatFunGamma (f : ℕ → Γ) : Γ :=
  fun k => f (Nat.unpair k).1 (Nat.unpair k).2

lemma injNatFunGamma_injective : Function.Injective injNatFunGamma := by
  intro f g h
  funext m n
  have := congrFun h (Nat.pair m n)
  simpa [injNatFunGamma, Nat.unpair_pair] using this

def injProdGamma (p : Γ × Γ) : Γ :=
  fun n => if n % 2 = 0 then p.1 (n / 2) else p.2 (n / 2)

lemma injProdGamma_injective : Function.Injective injProdGamma := by
  intro p q h
  refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
  · have := congrFun h (2 * n)
    simpa [injProdGamma] using this
  · have := congrFun h (2 * n + 1)
    have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simpa [injProdGamma, hmod, hdiv] using this

def injOptionGamma : Option Γ → Γ
  | none => fun _ => false
  | some a => fun n => if n = 0 then true else a (n - 1)

lemma injOptionGamma_injective : Function.Injective injOptionGamma := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b =>
      have := congrFun h 0
      simp [injOptionGamma] at this
  | some a =>
    cases y with
    | none =>
      have := congrFun h 0
      simp [injOptionGamma] at this
    | some b =>
      congr 1
      funext n
      have := congrFun h (n + 1)
      simpa [injOptionGamma] using this

noncomputable def injRealGamma (r : ℝ) : Γ :=
  fun n =>
    match Encodable.decode (α := ℚ) n with
    | some q => @decide ((q : ℝ) < r) (Classical.propDecidable _)
    | none => false

lemma injRealGamma_injective : Function.Injective injRealGamma := by
  intro r₁ r₂ h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
    have := congrFun h (Encodable.encode q)
    simp only [injRealGamma, Encodable.encodek] at this
    have h1 : @decide ((q : ℝ) < r₁) (Classical.propDecidable _) = false :=
      decide_eq_false (not_lt_of_ge hq₁.le)
    have h2 : @decide ((q : ℝ) < r₂) (Classical.propDecidable _) = true :=
      decide_eq_true hq₂
    rw [h1, h2] at this
    exact Bool.noConfusion this
  · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
    have := congrFun h (Encodable.encode q)
    simp only [injRealGamma, Encodable.encodek] at this
    have h1 : @decide ((q : ℝ) < r₁) (Classical.propDecidable _) = true :=
      decide_eq_true hq₂
    have h2 : @decide ((q : ℝ) < r₂) (Classical.propDecidable _) = false :=
      decide_eq_false (not_lt_of_ge hq₁.le)
    rw [h1, h2] at this
    exact Bool.noConfusion this

def injTFunGamma (f : T → Γ) : Γ :=
  injNatFunGamma fun n =>
    match Encodable.decode (α := T) n with
    | some t => f t
    | none => fun _ => false

lemma injTFunGamma_injective : Function.Injective injTFunGamma := by
  intro f g h
  have h1 := injNatFunGamma_injective h
  funext t
  have := congrFun h1 (Encodable.encode t)
  simpa [Encodable.encodek] using this

/-! ### Section 3: Gap topology bridge -/

lemma gap_edist_eq {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M N : ClosedSubspace ℝ X) :
    edist (subspaceUnitBall M) (subspaceUnitBall N) =
      Metric.hausdorffEDist (subspaceUnitBall M : Set X) (subspaceUnitBall N : Set X) :=
  rfl

lemma gap_isOpen_ball_subset {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M : ClosedSubspace ℝ X) {U : Set (ClosedSubspace ℝ X)}
    (hU : @IsOpen _ (gapTopology ℝ X) U) (hMU : M ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ClosedSubspace ℝ X,
      Metric.hausdorffEDist (subspaceUnitBall N : Set X) (subspaceUnitBall M : Set X) <
        ENNReal.ofReal δ → N ∈ U := by
  let _ := gapTopology ℝ X
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hV, rfl⟩ := hU
  rw [EMetric.isOpen_iff] at hV
  obtain ⟨r, hr0, hrV⟩ := hV (subspaceUnitBall M) hMU
  obtain ⟨δ, hδ0, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < r := by
    by_cases hrtop : r = ⊤
    · exact ⟨1, one_pos, by simp [hrtop]⟩
    · have hpos : 0 < r.toReal := ENNReal.toReal_pos hr0.ne' hrtop
      refine ⟨r.toReal / 2, half_pos hpos, ?_⟩
      calc ENNReal.ofReal (r.toReal / 2)
          < ENNReal.ofReal r.toReal := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)
        _ = r := ENNReal.ofReal_toReal hrtop
  refine ⟨δ, hδ0, fun N hN => hrV ?_⟩
  rw [Metric.mem_eball, gap_edist_eq]
  exact hN.trans hδr

lemma gap_mem_nhds_ball {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M : ClosedSubspace ℝ X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set (ClosedSubspace ℝ X), @IsOpen _ (gapTopology ℝ X) U ∧ M ∈ U ∧
      ∀ N : ClosedSubspace ℝ X, N ∈ U →
        Metric.hausdorffEDist (subspaceUnitBall N : Set X) (subspaceUnitBall M : Set X) <
          ENNReal.ofReal δ := by
  let _ := gapTopology ℝ X
  let V : Set (TopologicalSpace.Closeds X) := Metric.eball (subspaceUnitBall M) (ENNReal.ofReal δ)
  refine ⟨subspaceUnitBall ⁻¹' V, Metric.isOpen_eball.preimage continuous_induced_dom, ?_, ?_⟩
  · show subspaceUnitBall M ∈ V
    exact Metric.mem_eball_self (ENNReal.ofReal_pos.mpr hδ)
  · intro N hN
    change edist (subspaceUnitBall N) (subspaceUnitBall M) < ENNReal.ofReal δ at hN
    rwa [gap_edist_eq] at hN

lemma gap_continuous_of_lipschitz {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Type*} [PseudoMetricSpace A] {f : A → ClosedSubspace ℝ X} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ a b : A,
      Metric.hausdorffEDist (subspaceUnitBall (f a) : Set X) (subspaceUnitBall (f b) : Set X) ≤
        ENNReal.ofReal (C * dist a b)) :
    @Continuous A (ClosedSubspace ℝ X) _ (gapTopology ℝ X) f := by
  let _ := gapTopology ℝ X
  rw [continuous_induced_rng]
  let c : NNReal := ⟨C, hC⟩
  have hlip : LipschitzWith c (subspaceUnitBall ∘ f) := by
    intro a b
    change edist (subspaceUnitBall (f a)) (subspaceUnitBall (f b)) ≤ (c : ENNReal) * edist a b
    have hrhs : (c : ENNReal) * edist a b = ENNReal.ofReal (C * dist a b) := by
      rw [edist_dist, ENNReal.ofReal_mul hC]
      congr 1
      exact (ENNReal.ofReal_coe_nnreal (p := c)).symm
    rw [gap_edist_eq, hrhs]
    exact hf a b
  exact hlip.continuous

lemma hausdorffEDist_ball_le {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M N : ClosedSubspace ℝ X} {r : ℝ} (_hr : 0 ≤ r)
    (hMN : ∀ x ∈ M.1, ‖x‖ ≤ 1 → ∃ y ∈ N.1, ‖y‖ ≤ 1 ∧ ‖x - y‖ ≤ r)
    (hNM : ∀ y ∈ N.1, ‖y‖ ≤ 1 → ∃ x ∈ M.1, ‖x‖ ≤ 1 ∧ ‖y - x‖ ≤ r) :
    Metric.hausdorffEDist (subspaceUnitBall M : Set X) (subspaceUnitBall N : Set X) ≤
      ENNReal.ofReal r := by
  apply Metric.hausdorffEDist_le_of_mem_edist
  · rintro x ⟨hxM, hxB⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hxB
    obtain ⟨y, hyN, hyB, hxy⟩ := hMN x hxM hxB
    refine ⟨y, ⟨hyN, ?_⟩, ?_⟩
    · rwa [Metric.mem_closedBall, dist_zero_right]
    · rw [edist_dist, dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal hxy
  · rintro y ⟨hyN, hyB⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hyB
    obtain ⟨x, hxM, hxB, hyx⟩ := hNM y hyN hyB
    refine ⟨x, ⟨hxM, ?_⟩, ?_⟩
    · rwa [Metric.mem_closedBall, dist_zero_right]
    · rw [edist_dist, dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal hyx

/-! ### Section 4: Johnson-Lindenstrauss space `Z`, `Q`, `K`, and cardinality bounds -/

abbrev LInf := lp (fun _ : T => ℝ) ⊤
abbrev Q := lp (fun _ : Γ => ℝ) 2

lemma two_toReal_pos : (0 : ℝ) < (2 : ENNReal).toReal := by
  norm_num

lemma two_ne_zero_ennreal : (2 : ENNReal) ≠ 0 := by
  norm_num

noncomputable def eT (t : T) : LInf :=
  ⟨fun s => if s = t then (1 : ℝ) else 0, by
    change Memℓp (fun s => if s = t then (1 : ℝ) else 0) ⊤
    rw [memℓp_infty_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨s, rfl⟩
    by_cases h : s = t <;> simp [h]⟩

lemma eT_apply (t s : T) : (eT t) s = if s = t then 1 else 0 := rfl

noncomputable def indBranch (α : Γ) : LInf :=
  ⟨fun t => @ite ℝ (t ∈ branch α) (Classical.propDecidable _) 1 0, by
    change Memℓp (fun t => @ite ℝ (t ∈ branch α) (Classical.propDecidable _) 1 0) ⊤
    rw [memℓp_infty_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    by_cases h : t ∈ branch α <;> simp [h]⟩

lemma indBranch_apply (α : Γ) (t : T) [Decidable (t ∈ branch α)] :
    (indBranch α) t = if t ∈ branch α then 1 else 0 := by
  change (@ite ℝ (t ∈ branch α) (Classical.propDecidable _) 1 0) = _
  by_cases h : t ∈ branch α <;> simp [h]

noncomputable def eG (α : Γ) : Q :=
  ⟨fun β => @ite ℝ (β = α) (Classical.propDecidable _) 1 0, by
    change Memℓp (fun β => @ite ℝ (β = α) (Classical.propDecidable _) 1 0) 2
    rw [memℓp_gen_iff two_toReal_pos]
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    simp_rw [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    refine summable_of_ne_finset_zero (s := {α}) fun β hβ => ?_
    have hne : β ≠ α := by simpa using hβ
    simp [hne]⟩

lemma eG_apply (α β : Γ) [Decidable (β = α)] : (eG α) β = if β = α then 1 else 0 := by
  change (@ite ℝ (β = α) (Classical.propDecidable _) 1 0) = _
  by_cases h : β = α <;> simp [h]

lemma eG_apply_self (α : Γ) : (eG α) α = 1 := by
  classical
  rw [eG_apply, if_pos rfl]

lemma Q_norm_sq_eq_tsum (c : Q) : ‖c‖ ^ 2 = ∑' α : Γ, (c α) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum two_toReal_pos c
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2] at h
  simpa [Real.rpow_two, sq_abs] using h

lemma Q_summable_sq (c : Q) : Summable (fun α : Γ => (c α) ^ 2) := by
  have h := (memℓp_gen_iff two_toReal_pos).mp c.2
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2] at h
  simpa [Real.rpow_two, sq_abs] using h

lemma Q_norm_le_sqrt_tsum (c : Q) {M : ℝ} (hM : 0 ≤ M)
    (hsum : ∀ F : Finset Γ, ∑ α ∈ F, (c α) ^ 2 ≤ M ^ 2) : ‖c‖ ≤ M := by
  have htsum : ∑' α : Γ, (c α) ^ 2 ≤ M ^ 2 :=
    (Q_summable_sq c).tsum_le_of_sum_le hsum
  have hsq : ‖c‖ ^ 2 ≤ M ^ 2 := by rw [Q_norm_sq_eq_tsum]; exact htsum
  nlinarith [norm_nonneg c]

noncomputable def truncQ (F : Finset Γ) (c : Q) : Q :=
  ⟨fun α => @ite ℝ (α ∈ F) (Classical.propDecidable _) (c α) 0, by
    change Memℓp (fun α => @ite ℝ (α ∈ F) (Classical.propDecidable _) (c α) 0) 2
    rw [memℓp_gen_iff two_toReal_pos]
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    simp_rw [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    refine summable_of_ne_finset_zero (s := F) fun α hα => ?_
    simp [hα]⟩

lemma truncQ_apply (F : Finset Γ) (c : Q) (α : Γ) [Decidable (α ∈ F)] :
    truncQ F c α = if α ∈ F then c α else 0 := by
  change (@ite ℝ (α ∈ F) (Classical.propDecidable _) (c α) 0) = _
  by_cases h : α ∈ F <;> simp [h]

lemma truncQ_apply_of_mem {F : Finset Γ} {c : Q} {α : Γ} (h : α ∈ F) :
    truncQ F c α = c α := by
  classical
  rw [truncQ_apply, if_pos h]

lemma truncQ_apply_of_not_mem {F : Finset Γ} {c : Q} {α : Γ} (h : α ∉ F) :
    truncQ F c α = 0 := by
  classical
  rw [truncQ_apply, if_neg h]

lemma truncQ_sdiff (c : Q) {F₁ F₂ : Finset Γ} [DecidableEq Γ] (hsub : F₁ ⊆ F₂) :
    truncQ F₂ c - truncQ F₁ c = truncQ (F₂ \ F₁) c := by
  ext α
  change truncQ F₂ c α - truncQ F₁ c α = truncQ (F₂ \ F₁) c α
  by_cases h1 : α ∈ F₂
  · by_cases h2 : α ∈ F₁
    · have h3 : α ∉ F₂ \ F₁ := by simp [Finset.mem_sdiff, h2]
      rw [truncQ_apply_of_mem (c := c) h1, truncQ_apply_of_mem (c := c) h2,
        truncQ_apply_of_not_mem (c := c) h3, sub_self]
    · have h3 : α ∈ F₂ \ F₁ := Finset.mem_sdiff.mpr ⟨h1, h2⟩
      rw [truncQ_apply_of_mem (c := c) h1, truncQ_apply_of_not_mem (c := c) h2,
        truncQ_apply_of_mem (c := c) h3, sub_zero]
  · by_cases h2 : α ∈ F₁
    · exact absurd (hsub h2) h1
    · have h3 : α ∉ F₂ \ F₁ := by simp [Finset.mem_sdiff, h1]
      rw [truncQ_apply_of_not_mem (c := c) h1, truncQ_apply_of_not_mem (c := c) h2,
        truncQ_apply_of_not_mem (c := c) h3, sub_self]

lemma norm_truncQ_sub_le (c : Q) {F₁ F₂ : Finset Γ} (hsub : F₁ ⊆ F₂) :
    ‖truncQ F₂ c - truncQ F₁ c‖ ≤ ‖c - truncQ F₁ c‖ := by
  have hsq : ‖truncQ F₂ c - truncQ F₁ c‖ ^ 2 ≤ ‖c - truncQ F₁ c‖ ^ 2 := by
    rw [Q_norm_sq_eq_tsum, Q_norm_sq_eq_tsum]
    refine (Q_summable_sq _).tsum_le_tsum (fun α => ?_) (Q_summable_sq _)
    change (truncQ F₂ c α - truncQ F₁ c α) ^ 2 ≤ (c α - truncQ F₁ c α) ^ 2
    by_cases h1 : α ∈ F₂
    · by_cases h2 : α ∈ F₁
      · rw [truncQ_apply_of_mem (c := c) h1, truncQ_apply_of_mem (c := c) h2]
      · rw [truncQ_apply_of_mem (c := c) h1, truncQ_apply_of_not_mem (c := c) h2]
    · by_cases h2 : α ∈ F₁
      · exact absurd (hsub h2) h1
      · rw [truncQ_apply_of_not_mem (c := c) h1, truncQ_apply_of_not_mem (c := c) h2]
        simp
        exact sq_nonneg _
  nlinarith [norm_nonneg (truncQ F₂ c - truncQ F₁ c), norm_nonneg (c - truncQ F₁ c)]

lemma truncQ_eq_sum (F : Finset Γ) (c : Q) :
    truncQ F c = ∑ α ∈ F, (c α) • eG α := by
  classical
  ext β
  rw [truncQ_apply]
  have hsum : (∑ α ∈ F, (c α) • eG α : Q) β = ∑ α ∈ F, ((c α) • eG α : Q) β := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change ((c a) • eG a : Q) β + (∑ α ∈ s, (c α) • eG α : Q) β = _
      rw [ih]
  rw [hsum]
  by_cases hβ : β ∈ F
  · rw [if_pos hβ, Finset.sum_eq_single β]
    · simp [eG_apply]
    · intro α _ hne; simp [eG_apply, hne.symm]
    · intro h; exact absurd hβ h
  · rw [if_neg hβ, Finset.sum_eq_zero]
    intro α hα
    have hne : β ≠ α := fun h => hβ (h ▸ hα)
    simp [eG_apply, hne]

lemma norm_truncQ_le (F : Finset Γ) (c : Q) : ‖truncQ F c‖ ≤ ‖c‖ := by
  classical
  apply Q_norm_le_sqrt_tsum _ (norm_nonneg c)
  intro G
  rw [Q_norm_sq_eq_tsum]
  calc ∑ α ∈ G, (truncQ F c α) ^ 2
      ≤ ∑ α ∈ G, (c α) ^ 2 := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [truncQ_apply]
        split_ifs
        · exact le_rfl
        · simp; exact sq_nonneg _
    _ ≤ ∑' α : Γ, (c α) ^ 2 :=
        (Q_summable_sq c).sum_le_tsum G (fun _ _ => sq_nonneg _)

lemma norm_sub_truncQ_sq (F : Finset Γ) (c : Q) :
    ‖c - truncQ F c‖ ^ 2 = (∑' α : Γ, (c α) ^ 2) - ∑ α ∈ F, (c α) ^ 2 := by
  classical
  have h1 : ∀ α : Γ, ((c - truncQ F c : Q) α) ^ 2 = if α ∈ F then 0 else (c α) ^ 2 := by
    intro α
    change (c α - truncQ F c α) ^ 2 = _
    rw [truncQ_apply]
    split_ifs <;> simp
  rw [Q_norm_sq_eq_tsum]
  have hadd := (Q_summable_sq c).sum_add_tsum_compl (s := F)
  have hcompl : (∑' α : Γ, ((c - truncQ F c : Q) α) ^ 2) =
      ∑' α : (↑(F : Set Γ)ᶜ : Type), (c α.1) ^ 2 := by
    rw [← tsum_subtype_eq_of_support_subset (s := (F : Set Γ)ᶜ)]
    · congr 1; funext x; rw [h1]; exact if_neg x.2
    · intro α hα
      simp only [Function.mem_support, ne_eq, h1] at hα
      intro hmem
      exact hα (if_pos hmem)
  rw [hcompl]
  linarith

lemma Q_exists_finset_sub_lt (c : Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset Γ, ‖c - truncQ F c‖ < ε := by
  have hsum := Q_summable_sq c
  have hhas : Filter.Tendsto (fun F : Finset Γ => ∑ α ∈ F, (c α) ^ 2) Filter.atTop
      (nhds (∑' α : Γ, (c α) ^ 2)) := hsum.hasSum
  rw [Metric.tendsto_nhds] at hhas
  have hev := hhas (ε ^ 2) (sq_pos_of_pos hε)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨F, hF⟩ := hev
  refine ⟨F, ?_⟩
  have hdist := hF F le_rfl
  rw [Real.dist_eq, abs_lt] at hdist
  have hsq : ‖c - truncQ F c‖ ^ 2 < ε ^ 2 := by
    rw [norm_sub_truncQ_sq]
    linarith
  nlinarith [norm_nonneg (c - truncQ F c)]

noncomputable def KSub : Submodule ℝ LInf :=
  (Submodule.span ℝ (Set.range eT)).topologicalClosure

lemma KSub_isClosed : IsClosed (KSub : Set LInf) :=
  (Submodule.span ℝ (Set.range eT)).isClosed_topologicalClosure

noncomputable abbrev K := KSub

instance : CompleteSpace K :=
  KSub_isClosed.completeSpace_coe

noncomputable def ZGen : Set (LInf × Q) :=
  (Set.range fun t : T => (eT t, (0 : Q))) ∪ (Set.range fun α : Γ => (indBranch α, eG α))

noncomputable def ZSub : Submodule ℝ (LInf × Q) :=
  (Submodule.span ℝ ZGen).topologicalClosure

lemma ZSub_isClosed : IsClosed (ZSub : Set (LInf × Q)) :=
  (Submodule.span ℝ ZGen).isClosed_topologicalClosure

noncomputable abbrev Z := ZSub

instance : CompleteSpace Z :=
  ZSub_isClosed.completeSpace_coe

noncomputable def qZ : Z →L[ℝ] Q :=
  (ContinuousLinearMap.snd ℝ LInf Q).comp ZSub.subtypeL

noncomputable def pi1Z : Z →L[ℝ] LInf :=
  (ContinuousLinearMap.fst ℝ LInf Q).comp ZSub.subtypeL

lemma norm_qZ_le (z : Z) : ‖qZ z‖ ≤ ‖z‖ :=
  le_max_right _ _

lemma norm_pi1Z_le (z : Z) : ‖pi1Z z‖ ≤ ‖z‖ :=
  le_max_left _ _

lemma mem_ZSub_of_mem_KSub (x : LInf) (hx : x ∈ KSub) : (x, (0 : Q)) ∈ ZSub := by
  have hle : KSub.map (LinearMap.inl ℝ LInf Q) ≤ ZSub := by
    have hcont : Continuous (ContinuousLinearMap.inl ℝ LInf Q) :=
      (ContinuousLinearMap.inl ℝ LInf Q).continuous
    rw [Submodule.map_le_iff_le_comap]
    have hclosed : IsClosed ((ZSub.comap (LinearMap.inl ℝ LInf Q) : Submodule ℝ LInf) : Set LInf) :=
      ZSub_isClosed.preimage hcont
    exact Submodule.topologicalClosure_minimal (Submodule.span ℝ (Set.range eT))
      (by
        rw [Submodule.span_le]
        rintro _ ⟨t, rfl⟩
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl ⟨t, rfl⟩)))
      hclosed
  exact hle ⟨x, hx, rfl⟩

noncomputable def iotaK : K →L[ℝ] Z :=
  LinearMap.mkContinuous
    { toFun := fun k => ⟨(k.1, 0), mem_ZSub_of_mem_KSub k.1 k.2⟩
      map_add' := fun a b => by
        apply Subtype.ext
        exact Prod.ext rfl (add_zero (0 : Q)).symm
      map_smul' := fun r a => by
        apply Subtype.ext
        exact Prod.ext rfl (smul_zero r).symm }
    1 (fun k => by
      change ‖((k.1, (0 : Q)) : LInf × Q)‖ ≤ 1 * ‖k.1‖
      simp)

lemma iotaK_val (k : K) : (iotaK k).1 = (k.1, (0 : Q)) := rfl

lemma norm_iotaK (k : K) : ‖iotaK k‖ = ‖k‖ := by
  change ‖(iotaK k).1‖ = ‖k.1‖
  rw [iotaK_val]
  simp

lemma qZ_iotaK (k : K) : qZ (iotaK k) = 0 := rfl

lemma iotaK_injective : Function.Injective iotaK := by
  intro k₁ k₂ h
  apply Subtype.ext
  have := congrArg (fun z : Z => z.1.1) h
  rw [iotaK_val, iotaK_val] at this
  exact this

lemma Z_branch_tendsto (z : Z) (α : Γ) :
    Filter.Tendsto (fun n => z.1.1 (pref α n)) Filter.atTop (nhds (z.1.2 α)) := by
  classical
  let W : Submodule ℝ (LInf × Q) :=
    { carrier := { p | Filter.Tendsto (fun n => p.1 (pref α n)) Filter.atTop (nhds (p.2 α)) }
      add_mem' := fun ha hb => by
        simpa using ha.add hb
      zero_mem' := by
        simp
      smul_mem' := fun r p hp => by
        simpa using hp.const_mul r }
  have hWclosed : IsClosed (W : Set (LInf × Q)) := by
    rw [← closure_subset_iff_isClosed]
    intro p hp
    rw [Metric.mem_closure_iff] at hp
    change Filter.Tendsto (fun n => p.1 (pref α n)) Filter.atTop (nhds (p.2 α))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨q, hqW, hqp⟩ := hp (ε / 3) (by linarith)
    change Filter.Tendsto (fun n => q.1 (pref α n)) Filter.atTop (nhds (q.2 α)) at hqW
    rw [Metric.tendsto_atTop] at hqW
    obtain ⟨N, hN⟩ := hqW (ε / 3) (by linarith)
    have hqp_norm : ‖p - q‖ < ε / 3 := by simpa [dist_eq_norm] using hqp
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 : |p.1 (pref α n) - q.1 (pref α n)| < ε / 3 := by
      have hle : ‖(p.1 - q.1) (pref α n)‖ ≤ ‖p.1 - q.1‖ :=
        lp.norm_apply_le_norm ENNReal.top_ne_zero (p.1 - q.1) (pref α n)
      have hlt : ‖p.1 - q.1‖ < ε / 3 := lt_of_le_of_lt (le_max_left _ _) hqp_norm
      simpa [Real.norm_eq_abs] using lt_of_le_of_lt hle hlt
    have h2 : |q.1 (pref α n) - q.2 α| < ε / 3 := by
      simpa [Real.dist_eq] using hN n hn
    have h3 : |q.2 α - p.2 α| < ε / 3 := by
      have hle : ‖(q.2 - p.2) α‖ ≤ ‖q.2 - p.2‖ :=
        lp.norm_apply_le_norm two_ne_zero_ennreal (q.2 - p.2) α
      have hlt : ‖q.2 - p.2‖ < ε / 3 := by
        rw [norm_sub_rev]
        exact lt_of_le_of_lt (le_max_right _ _) hqp_norm
      simpa [Real.norm_eq_abs] using lt_of_le_of_lt hle hlt
    have htri : |p.1 (pref α n) - p.2 α| ≤
        |p.1 (pref α n) - q.1 (pref α n)| + |q.1 (pref α n) - q.2 α| + |q.2 α - p.2 α| := by
      have heq : p.1 (pref α n) - p.2 α =
          (p.1 (pref α n) - q.1 (pref α n)) + (q.1 (pref α n) - q.2 α) + (q.2 α - p.2 α) := by
        ring
      rw [heq]
      linarith [abs_add_le ((p.1 (pref α n) - q.1 (pref α n)) + (q.1 (pref α n) - q.2 α))
        (q.2 α - p.2 α), abs_add_le (p.1 (pref α n) - q.1 (pref α n)) (q.1 (pref α n) - q.2 α)]
    linarith
  have hle : ZSub ≤ W := by
    apply Submodule.topologicalClosure_minimal _ _ hWclosed
    rw [Submodule.span_le]
    rintro p (⟨t, rfl⟩ | ⟨β, rfl⟩)
    · change Filter.Tendsto (fun n => eT t (pref α n)) Filter.atTop (nhds ((0 : Q) α))
      have hev : (fun n => (0 : ℝ)) =ᶠ[Filter.atTop] fun n => eT t (pref α n) := by
        refine Filter.eventually_atTop.mpr ⟨t.length + 1, fun n hn => ?_⟩
        change (0 : ℝ) = eT t (pref α n)
        rw [eT_apply]
        have hne : pref α n ≠ t := fun h => by
          have := congrArg List.length h
          rw [pref_length] at this
          omega
        exact (if_neg hne).symm
      simpa using tendsto_const_nhds.congr' hev
    · change Filter.Tendsto (fun n => indBranch β (pref α n)) Filter.atTop (nhds (eG β α))
      by_cases hαβ : α = β
      · subst hαβ
        have hev : ∀ n, indBranch α (pref α n) = 1 := fun n => by
          rw [indBranch_apply, if_pos ⟨n, rfl⟩]
        simp [hev, eG_apply_self]
      · have hev : (fun n => (0 : ℝ)) =ᶠ[Filter.atTop] fun n => indBranch β (pref α n) := by
          filter_upwards [branch_eventually_not_mem hαβ] with n hn
          rw [indBranch_apply, if_neg hn]
        simpa [eG_apply, hαβ] using tendsto_const_nhds.congr' hev
  exact hle z.2

lemma pi1Z_injective : Function.Injective pi1Z := by
  intro z₁ z₂ h
  have h1 : z₁.1.1 = z₂.1.1 := h
  ext1
  refine Prod.ext h1 ?_
  ext α
  have ht1 := Z_branch_tendsto z₁ α
  have ht2 := Z_branch_tendsto z₂ α
  rw [h1] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-! ### Section 4b: Structure of `ker qZ`, exact-norm lifts of `Q`, and cardinality of `Q`, `Z`, `L(K, Z)`, `L(Q, Z)` -/

lemma lp_finset_sum_apply {ι : Type*} {p : ENNReal} [Fact (1 ≤ p)] {s : Finset ι}
    (f : ι → lp (fun _ : T => ℝ) p) (t : T) :
    (∑ i ∈ s, f i : lp (fun _ : T => ℝ) p) t = ∑ i ∈ s, (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a) t + (∑ i ∈ s, f i : lp (fun _ : T => ℝ) p) t = _
    rw [ih]

lemma Q_finset_sum_apply {ι : Type*} {s : Finset ι} (f : ι → Q) (α : Γ) :
    (∑ i ∈ s, f i : Q) α = ∑ i ∈ s, (f i) α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a) α + (∑ i ∈ s, f i : Q) α = _
    rw [ih]

lemma mem_span_ZGen_decomp {p : LInf × Q} (hp : p ∈ Submodule.span ℝ ZGen) :
    ∃ (S : Finset T) (a : T → ℝ) (F : Finset Γ) (b : Γ → ℝ),
      p = (∑ t ∈ S, a t • (eT t, (0 : Q))) + ∑ α ∈ F, b α • (indBranch α, eG α) := by
  classical
  induction hp using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨t, rfl⟩ | ⟨α, rfl⟩
    · refine ⟨{t}, fun _ => 1, ∅, fun _ => 0, ?_⟩
      simp
    · refine ⟨∅, fun _ => 0, {α}, fun _ => 1, ?_⟩
      simp
  | zero =>
    exact ⟨∅, fun _ => 0, ∅, fun _ => 0, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨S₁, a₁, F₁, b₁, rfl⟩ := ihx
    obtain ⟨S₂, a₂, F₂, b₂, rfl⟩ := ihy
    refine ⟨S₁ ∪ S₂, fun t => (if t ∈ S₁ then a₁ t else 0) + (if t ∈ S₂ then a₂ t else 0),
      F₁ ∪ F₂, fun α => (if α ∈ F₁ then b₁ α else 0) + (if α ∈ F₂ then b₂ α else 0), ?_⟩
    have hS : (∑ t ∈ S₁ ∪ S₂,
        ((if t ∈ S₁ then a₁ t else 0) + (if t ∈ S₂ then a₂ t else 0)) • (eT t, (0 : Q))) =
        (∑ t ∈ S₁, a₁ t • (eT t, (0 : Q))) + ∑ t ∈ S₂, a₂ t • (eT t, (0 : Q)) := by
      simp_rw [add_smul, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_subset Finset.subset_union_left]
        · refine Finset.sum_congr rfl fun t ht => by simp [ht]
        · intro t _ ht; simp [ht]
      · rw [← Finset.sum_subset Finset.subset_union_right]
        · refine Finset.sum_congr rfl fun t ht => by simp [ht]
        · intro t _ ht; simp [ht]
    have hF : (∑ α ∈ F₁ ∪ F₂,
        ((if α ∈ F₁ then b₁ α else 0) + (if α ∈ F₂ then b₂ α else 0)) • (indBranch α, eG α)) =
        (∑ α ∈ F₁, b₁ α • (indBranch α, eG α)) + ∑ α ∈ F₂, b₂ α • (indBranch α, eG α) := by
      simp_rw [add_smul, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_subset Finset.subset_union_left]
        · refine Finset.sum_congr rfl fun α hα => by simp [hα]
        · intro α _ hα; simp [hα]
      · rw [← Finset.sum_subset Finset.subset_union_right]
        · refine Finset.sum_congr rfl fun α hα => by simp [hα]
        · intro α _ hα; simp [hα]
    rw [hS, hF]
    abel
  | smul r x _ ihx =>
    obtain ⟨S, a, F, b, rfl⟩ := ihx
    refine ⟨S, fun t => r * a t, F, fun α => r * b α, ?_⟩
    rw [smul_add, Finset.smul_sum, Finset.smul_sum]
    simp_rw [mul_smul]

noncomputable def pairwiseBranchInter (F : Finset Γ) : Finset T := by
  classical
  exact F.biUnion fun α => (F.erase α).biUnion fun β =>
    if h : α ≠ β then (branch_inter_finite h).toFinset else ∅

lemma mem_pairwiseBranchInter {F : Finset Γ} {α β : Γ} (hα : α ∈ F) (hβ : β ∈ F)
    (hne : α ≠ β) {t : T} (htα : t ∈ branch α) (htβ : t ∈ branch β) :
    t ∈ pairwiseBranchInter F := by
  classical
  unfold pairwiseBranchInter
  rw [Finset.mem_biUnion]
  refine ⟨α, hα, ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨β, Finset.mem_erase.mpr ⟨hne.symm, hβ⟩, ?_⟩
  rw [dif_pos hne, Set.Finite.mem_toFinset]
  exact ⟨htα, htβ⟩

lemma qZ_ker_eq_range_iotaK (z : Z) : qZ z = 0 ↔ ∃ k : K, iotaK k = z := by
  classical
  constructor
  · intro hqz
    have hxK : z.1.1 ∈ KSub := by
      change z.1.1 ∈ closure (Submodule.span ℝ (Set.range eT) : Set LInf)
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hzcl : z.1 ∈ closure (Submodule.span ℝ ZGen : Set (LInf × Q)) := z.2
      rw [Metric.mem_closure_iff] at hzcl
      obtain ⟨p, hp, hdist⟩ := hzcl (ε / 2) (by linarith)
      obtain ⟨S, a, F, b, rfl⟩ := mem_span_ZGen_decomp hp
      let p0 : LInf × Q :=
        (∑ t ∈ S, a t • (eT t, (0 : Q))) + ∑ α ∈ F, b α • (indBranch α, eG α)
      have hdist_norm : ‖z.1 - p0‖ < ε / 2 := by
        simpa [p0, dist_eq_norm] using hdist
      have hdist1 : ‖z.1.1 - p0.1‖ < ε / 2 :=
        lt_of_le_of_lt (le_max_left _ _) hdist_norm
      have hdist2 : ‖p0.2‖ < ε / 2 := by
        have hqz' : z.1.2 = 0 := hqz
        have hlt : ‖z.1.2 - p0.2‖ < ε / 2 :=
          lt_of_le_of_lt (le_max_right _ _) hdist_norm
        simpa [hqz'] using hlt
      let I : Finset T := S ∪ pairwiseBranchInter F
      let y : LInf := ∑ t ∈ I, (z.1.1 t) • eT t
      have hy : y ∈ Submodule.span ℝ (Set.range eT) :=
        Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
      refine ⟨y, hy, ?_⟩
      rw [dist_eq_norm]
      have hle : ‖z.1.1 - y‖ ≤ ε / 2 + ‖p0.2‖ := by
        apply lp.norm_le_of_forall_le (by linarith [norm_nonneg p0.2])
        intro t
        change |(z.1.1 t) - y t| ≤ ε / 2 + ‖p0.2‖
        have hyt : y t = if t ∈ I then z.1.1 t else 0 := by
          change (∑ s ∈ I, (z.1.1 s) • eT s : LInf) t = _
          rw [lp_finset_sum_apply]
          by_cases ht : t ∈ I
          · rw [if_pos ht, Finset.sum_eq_single t]
            · simp [eT_apply]
            · intro s _ hne; simp [eT_apply, hne.symm]
            · intro h; exact absurd ht h
          · rw [if_neg ht, Finset.sum_eq_zero]
            intro s hs
            have hne : t ≠ s := fun h => ht (h ▸ hs)
            simp [eT_apply, hne]
        rw [hyt]
        by_cases ht : t ∈ I
        · rw [if_pos ht, sub_self, abs_zero]
          linarith [norm_nonneg p0.2]
        · rw [if_neg ht, sub_zero]
          have htS : t ∉ S := fun h => ht (Finset.mem_union_left _ h)
          have htI : t ∉ pairwiseBranchInter F := fun h => ht (Finset.mem_union_right _ h)
          have hp01 : p0.1 t = ∑ α ∈ F, if t ∈ branch α then b α else 0 := by
            have hfst : p0.1 = (∑ s ∈ S, a s • eT s) + ∑ α ∈ F, b α • indBranch α := by
              simp [p0, Prod.fst_sum]
            rw [hfst]
            change (∑ s ∈ S, a s • eT s : LInf) t + (∑ α ∈ F, b α • indBranch α : LInf) t = _
            rw [lp_finset_sum_apply, lp_finset_sum_apply]
            have hzero : ∑ s ∈ S, (a s • eT s : LInf) t = 0 := by
              refine Finset.sum_eq_zero fun s hs => ?_
              have hne : t ≠ s := fun h => htS (h ▸ hs)
              change a s * eT s t = 0
              simp [eT_apply, hne]
            rw [hzero, zero_add]
            refine Finset.sum_congr rfl fun α _ => ?_
            change b α * indBranch α t = _
            rw [indBranch_apply]
            split_ifs <;> ring
          have hp01_le : |p0.1 t| ≤ ‖p0.2‖ := by
            rw [hp01]
            by_cases hex : ∃ α ∈ F, t ∈ branch α
            · obtain ⟨α, hαF, htα⟩ := hex
              have hsum : (∑ β ∈ F, if t ∈ branch β then b β else 0) = b α := by
                rw [Finset.sum_eq_single α]
                · exact if_pos htα
                · intro β hβF hne
                  have htβ : t ∉ branch β := fun h =>
                    htI (mem_pairwiseBranchInter hαF hβF hne.symm htα h)
                  exact if_neg htβ
                · intro h; exact absurd hαF h
              rw [hsum]
              have hp02 : p0.2 α = b α := by
                have hsnd : p0.2 = ∑ β ∈ F, b β • eG β := by
                  simp [p0, Prod.snd_sum]
                rw [hsnd, Q_finset_sum_apply, Finset.sum_eq_single α]
                · change b α * eG α α = b α; simp [eG_apply]
                · intro β _ hne; change b β * eG β α = 0; simp [eG_apply, hne.symm]
                · intro h; exact absurd hαF h
              rw [← hp02]
              simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm two_ne_zero_ennreal p0.2 α
            · push Not at hex
              have hsum : (∑ β ∈ F, if t ∈ branch β then b β else 0) = 0 :=
                Finset.sum_eq_zero fun β hβ => if_neg (hex β hβ)
              rw [hsum, abs_zero]
              exact norm_nonneg _
          have hzt : |z.1.1 t - p0.1 t| < ε / 2 := by
            have hle' : ‖(z.1.1 - p0.1) t‖ ≤ ‖z.1.1 - p0.1‖ :=
              lp.norm_apply_le_norm ENNReal.top_ne_zero (z.1.1 - p0.1) t
            simpa [Real.norm_eq_abs] using lt_of_le_of_lt hle' hdist1
          have htri : |z.1.1 t| ≤ |z.1.1 t - p0.1 t| + |p0.1 t| := by
            simpa using abs_add_le (z.1.1 t - p0.1 t) (p0.1 t)
          linarith
      linarith
    refine ⟨⟨z.1.1, hxK⟩, ?_⟩
    apply Subtype.ext
    rw [iotaK_val]
    exact Prod.ext rfl hqz.symm
  · rintro ⟨k, rfl⟩
    exact qZ_iotaK k

lemma qZ_lift_finset (F : Finset Γ) (c : Q) :
    ∃ z : Z, qZ z = truncQ F c ∧ ‖z‖ = ‖truncQ F c‖ := by
  classical
  let I : Finset T := pairwiseBranchInter F
  let p : LInf × Q :=
    (∑ α ∈ F, (c α) • (indBranch α, eG α)) -
      ∑ α ∈ F, ∑ t ∈ I.filter (fun t => t ∈ branch α), (c α) • (eT t, (0 : Q))
  have hpZ : p ∈ ZSub := by
    apply Submodule.le_topologicalClosure
    refine Submodule.sub_mem _ ?_ ?_
    · exact Submodule.sum_mem _ fun α _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨α, rfl⟩))
    · exact Submodule.sum_mem _ fun α _ =>
        Submodule.sum_mem _ fun t _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨t, rfl⟩))
  have hp2 : p.2 = truncQ F c := by
    rw [truncQ_eq_sum]
    simp [p, Prod.snd_sum]
  have hp1_le : ‖p.1‖ ≤ ‖truncQ F c‖ := by
    apply lp.norm_le_of_forall_le (norm_nonneg _)
    intro t
    have hfst : p.1 = (∑ α ∈ F, (c α) • indBranch α) -
        ∑ α ∈ F, ∑ s ∈ I.filter (fun s => s ∈ branch α), (c α) • eT s := by
      simp [p, Prod.fst_sum]
    have hval : p.1 t =
        (∑ α ∈ F, (c α) * indBranch α t) -
          ∑ α ∈ F, ∑ s ∈ I.filter (fun s => s ∈ branch α), (c α) * eT s t := by
      rw [hfst]
      change (∑ α ∈ F, (c α) • indBranch α : LInf) t -
        (∑ α ∈ F, ∑ s ∈ I.filter (fun s => s ∈ branch α), (c α) • eT s : LInf) t = _
      rw [lp_finset_sum_apply, lp_finset_sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [lp_finset_sum_apply]
      rfl
    change |p.1 t| ≤ ‖truncQ F c‖
    rw [hval]
    by_cases htI : t ∈ I
    · have hcancel : ∀ α ∈ F,
          (∑ s ∈ I.filter (fun s => s ∈ branch α), (c α) * eT s t) =
            (c α) * indBranch α t := by
        intro α _
        by_cases htα : t ∈ branch α
        · rw [Finset.sum_eq_single t]
          · simp [eT_apply, indBranch_apply, htα]
          · intro s _ hne; simp [eT_apply, hne.symm]
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨htI, htα⟩) h
        · rw [indBranch_apply, if_neg htα, mul_zero, Finset.sum_eq_zero]
          intro s hs
          have hne : t ≠ s := fun h => htα (h ▸ (Finset.mem_filter.mp hs).2)
          simp [eT_apply, hne]
      have hsum_eq : (∑ α ∈ F, ∑ s ∈ I.filter (fun s => s ∈ branch α), (c α) * eT s t) =
          ∑ α ∈ F, (c α) * indBranch α t := Finset.sum_congr rfl hcancel
      rw [hsum_eq, sub_self, abs_zero]
      exact norm_nonneg _
    · have hzero : (∑ α ∈ F, ∑ s ∈ I.filter (fun s => s ∈ branch α), (c α) * eT s t) = 0 := by
        refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun s hs => ?_
        have hne : t ≠ s := fun h => htI (h ▸ (Finset.mem_filter.mp hs).1)
        simp [eT_apply, hne]
      rw [hzero, sub_zero]
      by_cases hex : ∃ α ∈ F, t ∈ branch α
      · obtain ⟨α, hαF, htα⟩ := hex
        have hsum : (∑ β ∈ F, (c β) * indBranch β t) = c α := by
          rw [Finset.sum_eq_single α]
          · simp [indBranch_apply, htα]
          · intro β hβF hne
            have htβ : t ∉ branch β := fun h =>
              htI (mem_pairwiseBranchInter hαF hβF hne.symm htα h)
            simp [indBranch_apply, htβ]
          · intro h; exact absurd hαF h
        rw [hsum]
        have htr : truncQ F c α = c α := by rw [truncQ_apply, if_pos hαF]
        rw [← htr]
        simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm two_ne_zero_ennreal (truncQ F c) α
      · push Not at hex
        have hsum : (∑ β ∈ F, (c β) * indBranch β t) = 0 :=
          Finset.sum_eq_zero fun β hβ => by simp [indBranch_apply, hex β hβ]
        rw [hsum, abs_zero]
        exact norm_nonneg _
  refine ⟨⟨p, hpZ⟩, hp2, ?_⟩
  change max ‖p.1‖ ‖p.2‖ = ‖truncQ F c‖
  rw [hp2]
  exact max_eq_right hp1_le

lemma qZ_lift_exists (c : Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : Z, qZ z = c ∧ ‖z‖ ≤ (1 + ε) * ‖c‖ := by
  classical
  by_cases hc : c = 0
  · subst hc
    exact ⟨0, by simp, by simp⟩
  have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hex : ∀ n : ℕ, ∃ F : Finset Γ, ‖c - truncQ F c‖ < (ε / 2 ^ (n + 2)) * ‖c‖ := fun n =>
    Q_exists_finset_sub_lt c (by positivity)
  choose G hG using hex
  let F : ℕ → Finset Γ := Nat.rec (G 0) (fun n prev => prev ∪ G (n + 1))
  have hF_mono : ∀ n, F n ⊆ F (n + 1) := fun n => Finset.subset_union_left
  have hG_sub : ∀ n, G n ⊆ F n := by
    intro n
    cases n with
    | zero => exact Finset.Subset.rfl
    | succ k => exact Finset.subset_union_right
  have hF_err : ∀ n, ‖c - truncQ (F n) c‖ ≤ (ε / 2 ^ (n + 2)) * ‖c‖ := by
    intro n
    have hle : ‖c - truncQ (F n) c‖ ≤ ‖c - truncQ (G n) c‖ := by
      have hsq : ‖c - truncQ (F n) c‖ ^ 2 ≤ ‖c - truncQ (G n) c‖ ^ 2 := by
        rw [norm_sub_truncQ_sq, norm_sub_truncQ_sq]
        have hsum_le : ∑ α ∈ G n, (c α) ^ 2 ≤ ∑ α ∈ F n, (c α) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (hG_sub n) (fun _ _ _ => sq_nonneg _)
        linarith
      nlinarith [norm_nonneg (c - truncQ (F n) c), norm_nonneg (c - truncQ (G n) c)]
    exact hle.trans (hG n).le
  let d : ℕ → Q
    | 0 => truncQ (F 0) c
    | n + 1 => truncQ (F (n + 1)) c - truncQ (F n) c
  have hd_eq : ∀ n, ∃ S : Finset Γ, d n = truncQ S c := by
    intro n
    cases n with
    | zero => exact ⟨F 0, rfl⟩
    | succ k => exact ⟨F (k + 1) \ F k, truncQ_sdiff c (hF_mono k)⟩
  have hlift : ∀ n, ∃ w : Z, qZ w = d n ∧ ‖w‖ = ‖d n‖ := by
    intro n
    obtain ⟨S, hS⟩ := hd_eq n
    obtain ⟨w, hqw, hnw⟩ := qZ_lift_finset S c
    exact ⟨w, hqw.trans hS.symm, hnw.trans (congrArg norm hS.symm)⟩
  choose w hwq hwn using hlift
  have hd_bound : ∀ n, ‖d (n + 1)‖ ≤ (ε / 2 ^ (n + 2)) * ‖c‖ := fun n =>
    (norm_truncQ_sub_le c (hF_mono n)).trans (hF_err n)
  have hgeom : Summable (fun n : ℕ => (ε / 2 ^ (n + 2)) * ‖c‖) := by
    have h1 : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h2 : (fun n : ℕ => (ε / 2 ^ (n + 2)) * ‖c‖) =
        fun n : ℕ => (ε * ‖c‖ / 4) * (1 / 2 : ℝ) ^ n := by
      funext n
      rw [one_div, inv_pow]
      ring
    rw [h2]
    exact h1.mul_left _
  have hgeom_sum : (∑' n : ℕ, (ε / 2 ^ (n + 2)) * ‖c‖) = (ε / 2) * ‖c‖ := by
    have h2 : (fun n : ℕ => (ε / 2 ^ (n + 2)) * ‖c‖) =
        fun n : ℕ => (ε * ‖c‖ / 4) * (1 / 2 : ℝ) ^ n := by
      funext n
      rw [one_div, inv_pow]
      ring
    rw [h2, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hnorm_sum : Summable (fun n : ℕ => ‖w n‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
    rw [hwn (n + 1)]
    exact hd_bound n
  have hw_sum : Summable w := hnorm_sum.of_norm
  refine ⟨∑' n, w n, ?_, ?_⟩
  · have hqsum : HasSum (fun n => qZ (w n)) (qZ (∑' n, w n)) :=
      hw_sum.hasSum.map qZ qZ.continuous
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), qZ (w n) = truncQ (F N) c := by
      intro N
      induction N with
      | zero => simp [hwq, d]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, hwq]
        simp [d]
    have htend1 : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), qZ (w n))
        Filter.atTop (nhds (qZ (∑' n, w n))) :=
      hqsum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have htend2 : Filter.Tendsto (fun N : ℕ => truncQ (F N) c) Filter.atTop (nhds c) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have h0 : Filter.Tendsto (fun N : ℕ => (ε / 2 ^ (N + 2)) * ‖c‖) Filter.atTop (nhds 0) :=
        hgeom.tendsto_atTop_zero
      rw [Metric.tendsto_atTop] at h0
      obtain ⟨N, hN⟩ := h0 δ hδ
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm, norm_sub_rev]
      have hlt : (ε / 2 ^ (n + 2)) * ‖c‖ < δ := by
        have := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        exact this
      exact lt_of_le_of_lt (hF_err n) hlt
    have htend1' : Filter.Tendsto (fun N : ℕ => truncQ (F N) c)
        Filter.atTop (nhds (qZ (∑' n, w n))) := by
      simpa [hpart] using htend1
    exact tendsto_nhds_unique htend1' htend2
  · calc ‖∑' n, w n‖
        ≤ ∑' n, ‖w n‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ = ‖w 0‖ + ∑' n, ‖w (n + 1)‖ := hnorm_sum.tsum_eq_zero_add
      _ ≤ ‖c‖ + ∑' n, (ε / 2 ^ (n + 2)) * ‖c‖ :=
          add_le_add (by rw [hwn 0]; exact norm_truncQ_le (F 0) c)
            (Summable.tsum_le_tsum (fun n => by rw [hwn (n + 1)]; exact hd_bound n)
              ((summable_nat_add_iff 1).mpr hnorm_sum) hgeom)
      _ = ‖c‖ + (ε / 2) * ‖c‖ := by rw [hgeom_sum]
      _ ≤ (1 + ε) * ‖c‖ := by nlinarith

/-! ### Section 4c: Injections from `Q`, `Z`, `K →L[ℝ] Z`, `Q →L[ℝ] Z`, `(Q × K) →L[ℝ] Z` into `Γ` -/

lemma Q_countable_support (c : Q) : (Function.support (c : Γ → ℝ)).Countable := by
  have hnn : Summable (fun α : Γ => (‖c α‖₊ ^ 2 : NNReal)) := by
    rw [← NNReal.summable_coe]
    simpa [Real.norm_eq_abs, sq_abs] using Q_summable_sq c
  have hcnt := hnn.countable_support_nnreal
  have heq : Function.support (fun α : Γ => (‖c α‖₊ ^ 2 : NNReal)) =
      Function.support (c : Γ → ℝ) := by
    ext α
    simp [Function.mem_support]
  rwa [heq] at hcnt

lemma Q_exists_enum_support (c : Q) :
    ∃ s : ℕ → Option (Γ × ℝ),
      (∀ α, c α ≠ 0 → ∃ n, s n = some (α, c α)) ∧
      (∀ n α r, s n = some (α, r) → c α = r) := by
  classical
  by_cases hne : (Function.support (c : Γ → ℝ)).Nonempty
  · obtain ⟨f, hf⟩ := (Set.countable_iff_exists_surjective hne).mp (Q_countable_support c)
    refine ⟨fun n => some ((f n).1, c (f n).1), ?_, ?_⟩
    · intro α hα
      obtain ⟨n, hn⟩ := hf ⟨α, hα⟩
      refine ⟨n, ?_⟩
      have h1 : (f n).1 = α := congrArg Subtype.val hn
      simp [h1]
    · intro n α r h
      have hpair := Option.some.inj h
      have h1 : (f n).1 = α := congrArg Prod.fst hpair
      have h2 : c (f n).1 = r := congrArg Prod.snd hpair
      rw [← h1, h2]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨fun _ => none, ?_, ?_⟩
    · intro α hα
      have : α ∈ Function.support (c : Γ → ℝ) := hα
      rw [hne] at this
      exact absurd this (Set.notMem_empty α)
    · intro n α r h
      exact absurd h (by simp)

noncomputable def injQGamma (c : Q) : Γ :=
  let s := Classical.choose (Q_exists_enum_support c)
  injNatFunGamma fun n =>
    injOptionGamma ((s n).map fun p => injProdGamma (p.1, injRealGamma p.2))

lemma injQGamma_injective : Function.Injective injQGamma := by
  intro c₁ c₂ h
  dsimp only [injQGamma] at h
  have hnat := injNatFunGamma_injective h
  have hspec₁ := Classical.choose_spec (Q_exists_enum_support c₁)
  have hspec₂ := Classical.choose_spec (Q_exists_enum_support c₂)
  let s₁ := Classical.choose (Q_exists_enum_support c₁)
  let s₂ := Classical.choose (Q_exists_enum_support c₂)
  have hs_eq : s₁ = s₂ := by
    funext n
    have hn : (s₁ n).map (fun p => injProdGamma (p.1, injRealGamma p.2)) =
        (s₂ n).map (fun p => injProdGamma (p.1, injRealGamma p.2)) :=
      injOptionGamma_injective (congrFun hnat n)
    cases h1 : s₁ n with
    | none =>
      cases h2 : s₂ n with
      | none => rfl
      | some p => rw [h1, h2] at hn; simp at hn
    | some p₁ =>
      cases h2 : s₂ n with
      | none => rw [h1, h2] at hn; simp at hn
      | some p₂ =>
        rw [h1, h2] at hn
        simp only [Option.map_some, Option.some.injEq] at hn
        have hp := injProdGamma_injective hn
        obtain ⟨hp1, hp2'⟩ := Prod.mk.inj hp
        have hp2 : p₁.2 = p₂.2 := injRealGamma_injective hp2'
        congr 1
        exact Prod.ext hp1 hp2
  ext α
  by_cases h1 : c₁ α = 0
  · by_cases h2 : c₂ α = 0
    · rw [h1, h2]
    · obtain ⟨n, hn⟩ := hspec₂.1 α h2
      have hn' : s₁ n = some (α, c₂ α) := by simpa [s₁, s₂, hs_eq] using hn
      exact absurd (hspec₁.2 n α (c₂ α) hn').symm (by rw [h1]; exact h2)
  · obtain ⟨n, hn⟩ := hspec₁.1 α h1
    have hn' : s₂ n = some (α, c₁ α) := by simpa [s₁, s₂, ← hs_eq] using hn
    exact (hspec₂.2 n α (c₁ α) hn').symm

noncomputable def injLInfGamma (x : LInf) : Γ :=
  injTFunGamma fun t => injRealGamma (x t)

lemma injLInfGamma_injective : Function.Injective injLInfGamma := by
  intro x₁ x₂ h
  have ht := injTFunGamma_injective h
  ext t
  exact injRealGamma_injective (congrFun ht t)

noncomputable def injZGamma (z : Z) : Γ :=
  injLInfGamma (pi1Z z)

lemma injZGamma_injective : Function.Injective injZGamma :=
  injLInfGamma_injective.comp pi1Z_injective

noncomputable def eTK (t : T) : K :=
  ⟨eT t, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨t, rfl⟩)⟩

noncomputable def injLKZGamma (L : K →L[ℝ] Z) : Γ :=
  injTFunGamma fun t => injZGamma (L (eTK t))

lemma injLKZGamma_injective : Function.Injective injLKZGamma := by
  intro L₁ L₂ h
  have ht := injTFunGamma_injective h
  have heq_gen : ∀ t : T, L₁ (eTK t) = L₂ (eTK t) := fun t =>
    injZGamma_injective (congrFun ht t)
  let W : Submodule ℝ LInf :=
    { carrier := { x : LInf | ∃ hx : x ∈ KSub, L₁ ⟨x, hx⟩ = L₂ ⟨x, hx⟩ }
      add_mem' := by
        rintro a b ⟨ha, haeq⟩ ⟨hb, hbeq⟩
        refine ⟨KSub.add_mem ha hb, ?_⟩
        change L₁ (⟨a, ha⟩ + ⟨b, hb⟩) = L₂ (⟨a, ha⟩ + ⟨b, hb⟩)
        rw [map_add, map_add, haeq, hbeq]
      zero_mem' := ⟨KSub.zero_mem, by change L₁ 0 = L₂ 0; rw [map_zero, map_zero]⟩
      smul_mem' := by
        rintro r a ⟨ha, haeq⟩
        refine ⟨KSub.smul_mem r ha, ?_⟩
        change L₁ (r • ⟨a, ha⟩) = L₂ (r • ⟨a, ha⟩)
        rw [map_smul, map_smul, haeq] }
  have hWclosed : IsClosed (W : Set LInf) := by
    have hKeq : IsClosed { k : K | L₁ k = L₂ k } :=
      isClosed_eq L₁.continuous L₂.continuous
    have himg : (W : Set LInf) = Subtype.val '' { k : K | L₁ k = L₂ k } := by
      ext x
      constructor
      · rintro ⟨hx, heq⟩; exact ⟨⟨x, hx⟩, heq, rfl⟩
      · rintro ⟨⟨x, hx⟩, heq, rfl⟩; exact ⟨hx, heq⟩
    rw [himg]
    exact KSub_isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hKeq
  have hle : KSub ≤ W := by
    apply Submodule.topologicalClosure_minimal (Submodule.span ℝ (Set.range eT)) _ hWclosed
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact ⟨(eTK t).2, heq_gen t⟩
  ext1 k
  obtain ⟨_, heq⟩ := hle k.2
  exact heq

lemma LQZ_coord_mem_Q (L : Q →L[ℝ] Z) (t : T) :
    Memℓp (fun α : Γ => pi1Z (L (eG α)) t) 2 := by
  classical
  rw [memℓp_gen_iff two_toReal_pos]
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  simp_rw [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  apply summable_of_sum_le (c := ‖L‖ ^ 2) (fun _ => sq_nonneg _)
  intro F
  let g : Γ → ℝ := fun α => pi1Z (L (eG α)) t
  let v : Q := ∑ α ∈ F, (g α) • eG α
  have hv_norm : ‖v‖ ^ 2 = ∑ α ∈ F, (g α) ^ 2 := by
    rw [Q_norm_sq_eq_tsum]
    have hv_apply : ∀ β : Γ, v β = if β ∈ F then g β else 0 := by
      intro β
      change (∑ α ∈ F, (g α) • eG α : Q) β = _
      rw [Q_finset_sum_apply]
      by_cases hβ : β ∈ F
      · rw [if_pos hβ, Finset.sum_eq_single β]
        · change g β * eG β β = g β; simp [eG_apply]
        · intro α _ hne; change g α * eG α β = 0; simp [eG_apply, hne.symm]
        · intro h; exact absurd hβ h
      · rw [if_neg hβ, Finset.sum_eq_zero]
        intro α hα
        have hne : β ≠ α := fun h => hβ (h ▸ hα)
        change g α * eG α β = 0; simp [eG_apply, hne]
    rw [tsum_eq_sum (s := F)]
    · refine Finset.sum_congr rfl fun β hβ => by rw [hv_apply β, if_pos hβ]
    · intro β hβ; rw [hv_apply β, if_neg hβ]; simp
  have hval : pi1Z (L v) t = ∑ α ∈ F, (g α) ^ 2 := by
    have hmap : pi1Z (L v) = ∑ α ∈ F, (g α) • pi1Z (L (eG α)) := by
      simp [v, map_sum, map_smul]
    rw [hmap, lp_finset_sum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    change g α * g α = (g α) ^ 2
    ring
  have hbound : ∑ α ∈ F, (g α) ^ 2 ≤ ‖L‖ * ‖v‖ := by
    calc ∑ α ∈ F, (g α) ^ 2
        = pi1Z (L v) t := hval.symm
      _ ≤ |pi1Z (L v) t| := le_abs_self _
      _ ≤ ‖pi1Z (L v)‖ := by
          simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (pi1Z (L v)) t
      _ ≤ ‖L v‖ := norm_pi1Z_le _
      _ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
  have hsum_nonneg : 0 ≤ ∑ α ∈ F, (g α) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (∑ α ∈ F, (g α) ^ 2) ^ 2 ≤ ‖L‖ ^ 2 * (∑ α ∈ F, (g α) ^ 2) := by
    calc (∑ α ∈ F, (g α) ^ 2) ^ 2
        ≤ (‖L‖ * ‖v‖) ^ 2 := by nlinarith [norm_nonneg L, norm_nonneg v]
      _ = ‖L‖ ^ 2 * ‖v‖ ^ 2 := by ring
      _ = ‖L‖ ^ 2 * ∑ α ∈ F, (g α) ^ 2 := by rw [hv_norm]
  by_cases hz : ∑ α ∈ F, (g α) ^ 2 = 0
  · rw [hz]; positivity
  · have hpos : 0 < ∑ α ∈ F, (g α) ^ 2 := lt_of_le_of_ne hsum_nonneg (Ne.symm hz)
    nlinarith

noncomputable def injLQZGamma (L : Q →L[ℝ] Z) : Γ :=
  injTFunGamma fun t => injQGamma ⟨fun α => pi1Z (L (eG α)) t, LQZ_coord_mem_Q L t⟩

lemma injLQZGamma_injective : Function.Injective injLQZGamma := by
  intro L₁ L₂ h
  have ht := injTFunGamma_injective h
  have heq_gen : ∀ α : Γ, L₁ (eG α) = L₂ (eG α) := by
    intro α
    apply pi1Z_injective
    ext t
    have hq := injQGamma_injective (congrFun ht t)
    exact congrFun (congrArg Subtype.val hq) α
  ext1 c
  have hdiff : ∀ ε : ℝ, 0 < ε → ‖L₁ c - L₂ c‖ < ε := by
    intro ε hε
    let C : ℝ := ‖L₁ - L₂‖ + 1
    have hCpos : 0 < C := by positivity
    obtain ⟨F, hF⟩ := Q_exists_finset_sub_lt c (div_pos hε hCpos)
    have htr_eq : L₁ (truncQ F c) = L₂ (truncQ F c) := by
      rw [truncQ_eq_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun α _ => by rw [map_smul, map_smul, heq_gen α]
    have h1 : L₁ c - L₂ c = (L₁ - L₂) (c - truncQ F c) := by
      simp [map_sub, htr_eq]
    rw [h1]
    calc ‖(L₁ - L₂) (c - truncQ F c)‖
        ≤ ‖L₁ - L₂‖ * ‖c - truncQ F c‖ := (L₁ - L₂).le_opNorm _
      _ ≤ C * ‖c - truncQ F c‖ := by
          gcongr
          linarith
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hF hCpos
      _ = ε := mul_div_cancel₀ ε hCpos.ne'
  have hzero : ‖L₁ c - L₂ c‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖L₁ c - L₂ c‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    exact lt_irrefl _ (hdiff _ hpos)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

noncomputable def injLQKZGamma (L : (Q × K) →L[ℝ] Z) : Γ :=
  injProdGamma (injLQZGamma (L.comp (ContinuousLinearMap.inl ℝ Q K)),
    injLKZGamma (L.comp (ContinuousLinearMap.inr ℝ Q K)))

lemma injLQKZGamma_injective : Function.Injective injLQKZGamma := by
  intro L₁ L₂ h
  have hp := injProdGamma_injective h
  have h1 := injLQZGamma_injective (congrArg Prod.fst hp)
  have h2 := injLKZGamma_injective (congrArg Prod.snd hp)
  ext1
  · exact h1
  · exact h2

/-! ### Section 5: Universe-polymorphic Banach space `XSpace` and continuous paths `S₁`, `S₂` -/

abbrev X₀ := Z × Q × K

structure XSpace : Type u where
  val : X₀

noncomputable instance : NormedAddCommGroup XSpace where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := congrArg XSpace.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg XSpace.mk (zero_add a.val)
  add_zero a := congrArg XSpace.mk (add_zero a.val)
  nsmul_zero a := congrArg XSpace.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg XSpace.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg XSpace.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg XSpace.mk (by
    change ((n + 1 : ℕ) : ℤ) • a.val = ((n : ℕ) : ℤ) • a.val + a.val
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n a := congrArg XSpace.mk (by
    change (Int.negSucc n) • a.val = -(((n + 1 : ℕ) : ℤ) • a.val)
    rw [negSucc_zsmul, natCast_zsmul])
  sub_eq_add_neg a b := congrArg XSpace.mk (sub_eq_add_neg a.val b.val)
  neg_add_cancel a := congrArg XSpace.mk (neg_add_cancel a.val)
  add_comm a b := congrArg XSpace.mk (add_comm a.val b.val)
  norm x := ‖x.val‖
  dist x y := dist x.val y.val
  dist_self x := dist_self x.val
  dist_comm x y := dist_comm x.val y.val
  dist_triangle x y z := dist_triangle x.val y.val z.val
  eq_of_dist_eq_zero {x y} h := by
    cases x; cases y; congr 1; exact eq_of_dist_eq_zero h
  dist_eq x y := by
    change dist x.val y.val = ‖-x.val + y.val‖
    rw [dist_eq_norm, norm_sub_rev, sub_eq_add_neg, add_comm]

noncomputable instance : NormedSpace ℝ XSpace where
  smul r x := ⟨r • x.val⟩
  one_smul x := congrArg XSpace.mk (one_smul ℝ x.val)
  mul_smul r s x := congrArg XSpace.mk (mul_smul r s x.val)
  smul_zero r := congrArg XSpace.mk (smul_zero (A := X₀) r)
  smul_add r x y := congrArg XSpace.mk (smul_add r x.val y.val)
  add_smul r s x := congrArg XSpace.mk (add_smul r s x.val)
  zero_smul x := congrArg XSpace.mk (zero_smul ℝ x.val)
  norm_smul_le r x := norm_smul_le r x.val

instance : CompleteSpace XSpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc : CauchySeq (fun n => (u n).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    exact hu
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨⟨y⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hy ⊢
  exact hy

noncomputable def xZ : XSpace →L[ℝ] Z :=
  LinearMap.mkContinuous
    { toFun := fun x => x.val.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by
      change ‖x.val.1‖ ≤ 1 * ‖x.val‖
      rw [one_mul]
      exact le_max_left _ _)

noncomputable def xQ : XSpace →L[ℝ] Q :=
  LinearMap.mkContinuous
    { toFun := fun x => x.val.2.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by
      change ‖x.val.2.1‖ ≤ 1 * ‖x.val‖
      rw [one_mul]
      exact (le_max_left _ _).trans (le_max_right _ _))

noncomputable def xK : XSpace →L[ℝ] K :=
  LinearMap.mkContinuous
    { toFun := fun x => x.val.2.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by
      change ‖x.val.2.2‖ ≤ 1 * ‖x.val‖
      rw [one_mul]
      exact (le_max_right _ _).trans (le_max_right _ _))

lemma XSpace_norm_eq (x : XSpace) : ‖x‖ = max ‖x.val.1‖ (max ‖x.val.2.1‖ ‖x.val.2.2‖) := rfl

def mkX (z : Z) (u : Q) (k : K) : XSpace := ⟨(z, u, k)⟩

lemma norm_mkX (z : Z) (u : Q) (k : K) : ‖mkX z u k‖ = max ‖z‖ (max ‖u‖ ‖k‖) := rfl

lemma mkX_sub (z₁ z₂ : Z) (u₁ u₂ : Q) (k₁ k₂ : K) :
    mkX z₁ u₁ k₁ - mkX z₂ u₂ k₂ = mkX (z₁ - z₂) (u₁ - u₂) (k₁ - k₂) := rfl

lemma mkX_smul (r : ℝ) (z : Z) (u : Q) (k : K) :
    r • mkX z u k = mkX (r • z) (r • u) (r • k) := rfl

noncomputable def S1 (t : ℝ) : ClosedSubspace ℝ XSpace :=
  let φ : XSpace →L[ℝ] Q × K := (qZ.comp xZ + t • xQ).prod xK
  ⟨LinearMap.ker φ.toLinearMap, isClosed_singleton.preimage φ.continuous⟩

lemma mem_S1_iff (t : ℝ) (x : XSpace) :
    x ∈ (S1 t).1 ↔ qZ x.val.1 + t • x.val.2.1 = 0 ∧ x.val.2.2 = 0 := by
  simp [S1, xZ, xQ, xK]

noncomputable def S2 (t : ℝ) : ClosedSubspace ℝ XSpace :=
  let φ : XSpace →L[ℝ] Q × Z := (qZ.comp xZ).prod (iotaK.comp xK - t • xZ)
  ⟨LinearMap.ker φ.toLinearMap, isClosed_singleton.preimage φ.continuous⟩

lemma mem_S2_iff (t : ℝ) (x : XSpace) :
    x ∈ (S2 t).1 ↔ qZ x.val.1 = 0 ∧ iotaK x.val.2.2 = t • x.val.1 := by
  simp [S2, xZ, xK, sub_eq_zero]

lemma S1_zero_eq_S2_zero : S1 0 = S2 0 := by
  apply Subtype.ext
  ext x
  rw [mem_S1_iff, mem_S2_iff]
  simp only [zero_smul, add_zero]
  have hi0 : iotaK 0 = 0 := by
    apply Subtype.ext
    rw [iotaK_val]
    rfl
  constructor
  · rintro ⟨hq, hk⟩
    exact ⟨hq, by rw [hk, hi0]⟩
  · rintro ⟨hq, hik⟩
    exact ⟨hq, iotaK_injective (hik.trans hi0.symm)⟩

lemma S1_hausdorffEDist_le (t₁ t₂ : Set.Icc (0 : ℝ) 1) :
    Metric.hausdorffEDist (subspaceUnitBall (S1 t₁.1) : Set XSpace)
      (subspaceUnitBall (S1 t₂.1) : Set XSpace) ≤
      ENNReal.ofReal (2 * dist t₁ t₂) := by
  have hstep : ∀ (a b : ℝ) (ε : ℝ), 0 < ε →
      ∀ x ∈ (S1 a).1, ‖x‖ ≤ 1 →
        ∃ y ∈ (S1 b).1, ‖y‖ ≤ 1 ∧ ‖x - y‖ ≤ 2 * (1 + ε) * |a - b| := by
    intro a b ε hε x hx hxn
    rw [mem_S1_iff] at hx
    rcases hx with ⟨hqa, hxk⟩
    have hxz : ‖x.val.1‖ ≤ 1 := (le_max_left _ _).trans hxn
    have hxu : ‖x.val.2.1‖ ≤ 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hxn
    obtain ⟨w, hqw, hwn⟩ := qZ_lift_exists ((a - b) • x.val.2.1) hε
    have hwn' : ‖w‖ ≤ (1 + ε) * |a - b| := by
      calc ‖w‖ ≤ (1 + ε) * ‖(a - b) • x.val.2.1‖ := hwn
        _ = (1 + ε) * (|a - b| * ‖x.val.2.1‖) := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ (1 + ε) * (|a - b| * 1) := by gcongr
        _ = (1 + ε) * |a - b| := by ring
    let d : ℝ := (1 + ε) * |a - b|
    have hd : 0 ≤ d := by positivity
    let v : XSpace := mkX (x.val.1 + w) x.val.2.1 0
    have hvS : v ∈ (S1 b).1 := by
      rw [mem_S1_iff]
      refine ⟨?_, rfl⟩
      change qZ (x.val.1 + w) + b • x.val.2.1 = 0
      rw [map_add, hqw, sub_smul]
      have : qZ x.val.1 + (a • x.val.2.1 - b • x.val.2.1) + b • x.val.2.1 =
          qZ x.val.1 + a • x.val.2.1 := by abel
      rw [this, hqa]
    have hxv : ‖x - v‖ ≤ d := by
      have heq : x - v = mkX (-w) 0 0 := by
        cases x with | mk val =>
        rcases val with ⟨z, u, k⟩
        change k = 0 at hxk
        subst hxk
        apply congrArg XSpace.mk
        refine Prod.ext ?_ (Prod.ext (sub_self u) (sub_self 0))
        change z - (z + w) = -w
        abel
      rw [heq, norm_mkX]
      refine max_le ?_ (max_le (by simp [hd]) (by simp [hd]))
      rw [norm_neg]
      exact hwn'
    have hvn : ‖v‖ ≤ 1 + d := by
      rw [norm_mkX]
      refine max_le ?_ (max_le (by linarith) (by simp; linarith))
      calc ‖x.val.1 + w‖ ≤ ‖x.val.1‖ + ‖w‖ := norm_add_le _ _
        _ ≤ 1 + d := add_le_add hxz hwn'
    let y : XSpace := (1 + d)⁻¹ • v
    have hyS : y ∈ (S1 b).1 := (S1 b).1.smul_mem _ hvS
    have hyn : ‖y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc (1 + d)⁻¹ * ‖v‖ ≤ (1 + d)⁻¹ * (1 + d) := by gcongr
        _ = 1 := inv_mul_cancel₀ (by linarith)
    have hyv : ‖v - y‖ ≤ d := by
      have heq : v - y = (d / (1 + d)) • v := by
        have h1 : (1 : ℝ) - (1 + d)⁻¹ = d / (1 + d) := by
          field_simp [show (1 + d : ℝ) ≠ 0 by linarith]
          ring
        calc v - (1 + d)⁻¹ • v = (1 : ℝ) • v - (1 + d)⁻¹ • v := by rw [one_smul]
          _ = ((1 : ℝ) - (1 + d)⁻¹) • v := (sub_smul _ _ _).symm
          _ = (d / (1 + d)) • v := by rw [h1]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc d / (1 + d) * ‖v‖ ≤ d / (1 + d) * (1 + d) := by gcongr
        _ = d := div_mul_cancel₀ d (by linarith)
    refine ⟨y, hyS, hyn, ?_⟩
    calc ‖x - y‖ = ‖(x - v) + (v - y)‖ := by abel_nf
      _ ≤ ‖x - v‖ + ‖v - y‖ := norm_add_le _ _
      _ ≤ d + d := add_le_add hxv hyv
      _ = 2 * (1 + ε) * |a - b| := by ring
  have hle_eps : ∀ ε : ℝ, 0 < ε →
      Metric.hausdorffEDist (subspaceUnitBall (S1 t₁.1) : Set XSpace)
        (subspaceUnitBall (S1 t₂.1) : Set XSpace) ≤
        ENNReal.ofReal (2 * (1 + ε) * dist t₁ t₂) := by
    intro ε hε
    apply hausdorffEDist_ball_le (by positivity)
    · intro x hx hxn
      simpa [Subtype.dist_eq, Real.dist_eq] using hstep t₁.1 t₂.1 ε hε x hx hxn
    · intro y hy hyn
      simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hstep t₂.1 t₁.1 ε hε y hy hyn
  apply le_of_forall_pos_le_add
  intro δ hδ
  by_cases hdist0 : dist t₁ t₂ = 0
  · have heq : t₁ = t₂ := dist_eq_zero.mp hdist0
    subst heq
    simp [Metric.hausdorffEDist_self]
  · have hdpos : 0 < dist t₁ t₂ := lt_of_le_of_ne dist_nonneg (Ne.symm hdist0)
    by_cases hδtop : δ = ⊤
    · simp [hδtop]
    · have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδtop
      let ε : ℝ := δ.toReal / (2 * dist t₁ t₂)
      have hε : 0 < ε := by positivity
      calc Metric.hausdorffEDist (subspaceUnitBall (S1 t₁.1) : Set XSpace)
            (subspaceUnitBall (S1 t₂.1) : Set XSpace)
          ≤ ENNReal.ofReal (2 * (1 + ε) * dist t₁ t₂) := hle_eps ε hε
        _ = ENNReal.ofReal (2 * dist t₁ t₂ + δ.toReal) := by
            congr 1
            have : 2 * ε * dist t₁ t₂ = δ.toReal := by
              simp only [ε]
              field_simp [hdpos.ne']
            linarith
        _ = ENNReal.ofReal (2 * dist t₁ t₂) + ENNReal.ofReal δ.toReal :=
            ENNReal.ofReal_add (by positivity) (by positivity)
        _ = ENNReal.ofReal (2 * dist t₁ t₂) + δ := by rw [ENNReal.ofReal_toReal hδtop]

lemma S2_hausdorffEDist_le (t₁ t₂ : Set.Icc (0 : ℝ) 1) :
    Metric.hausdorffEDist (subspaceUnitBall (S2 t₁.1) : Set XSpace)
      (subspaceUnitBall (S2 t₂.1) : Set XSpace) ≤
      ENNReal.ofReal (1 * dist t₁ t₂) := by
  have hstep : ∀ (a b : Set.Icc (0 : ℝ) 1),
      ∀ x ∈ (S2 a.1).1, ‖x‖ ≤ 1 →
        ∃ y ∈ (S2 b.1).1, ‖y‖ ≤ 1 ∧ ‖x - y‖ ≤ 1 * dist a b := by
    intro a b x hx hxn
    rw [mem_S2_iff] at hx
    rcases hx with ⟨hqa, hia⟩
    obtain ⟨k, hk⟩ := (qZ_ker_eq_range_iotaK x.val.1).mp hqa
    have hk_eq : x.val.2.2 = a.1 • k := by
      apply iotaK_injective
      rw [hia, ← hk, map_smul]
    have hkn : ‖k‖ ≤ 1 := by
      rw [← norm_iotaK k, hk]
      exact (le_max_left _ _).trans hxn
    have hun : ‖x.val.2.1‖ ≤ 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hxn
    let y : XSpace := mkX x.val.1 x.val.2.1 (b.1 • k)
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [mem_S2_iff]
      refine ⟨hqa, ?_⟩
      change iotaK (b.1 • k) = b.1 • x.val.1
      rw [map_smul, hk]
    · rw [norm_mkX]
      rw [XSpace_norm_eq] at hxn
      refine max_le ((le_max_left _ _).trans hxn) (max_le hun ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b.2.1]
      nlinarith [b.2.2, norm_nonneg k]
    · have heq : x - y = mkX 0 0 ((a.1 - b.1) • k) := by
        cases x with | mk val =>
        rcases val with ⟨z, u, w⟩
        change w = a.1 • k at hk_eq
        subst hk_eq
        apply congrArg XSpace.mk
        refine Prod.ext (sub_self z) (Prod.ext (sub_self u) ?_)
        change a.1 • k - b.1 • k = (a.1 - b.1) • k
        rw [sub_smul]
      rw [heq, norm_mkX, one_mul, Subtype.dist_eq, Real.dist_eq]
      refine max_le (by simp [abs_nonneg]) (max_le (by simp [abs_nonneg]) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [abs_nonneg (a.1 - b.1)]
  apply hausdorffEDist_ball_le (by positivity)
  · exact hstep t₁ t₂
  · intro y hy hyn
    simpa [dist_comm] using hstep t₂ t₁ y hy hyn

lemma S1_one_mem_connectedComponent :
    let _ := gapTopology ℝ XSpace
    S1 1 ∈ connectedComponent (S1 0) := by
  let _ := gapTopology ℝ XSpace
  have hcont : Continuous (fun t : Set.Icc (0 : ℝ) 1 => S1 t.1) :=
    gap_continuous_of_lipschitz (by norm_num) S1_hausdorffEDist_le
  have hconn : IsPreconnected (Set.range fun t : Set.Icc (0 : ℝ) 1 => S1 t.1) := by
    have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
      Subtype.preconnectedSpace (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
    simpa [Set.image_univ] using isPreconnected_univ.image _ hcont.continuousOn
  have h0 : S1 0 ∈ Set.range (fun t : Set.Icc (0 : ℝ) 1 => S1 t.1) :=
    ⟨⟨0, by norm_num⟩, rfl⟩
  have h1 : S1 1 ∈ Set.range (fun t : Set.Icc (0 : ℝ) 1 => S1 t.1) :=
    ⟨⟨1, by norm_num⟩, rfl⟩
  exact hconn.subset_connectedComponent h0 h1

lemma S2_one_mem_connectedComponent :
    let _ := gapTopology ℝ XSpace
    S2 1 ∈ connectedComponent (S1 0) := by
  let _ := gapTopology ℝ XSpace
  rw [S1_zero_eq_S2_zero]
  have hcont : Continuous (fun t : Set.Icc (0 : ℝ) 1 => S2 t.1) :=
    gap_continuous_of_lipschitz (by norm_num) S2_hausdorffEDist_le
  have hconn : IsPreconnected (Set.range fun t : Set.Icc (0 : ℝ) 1 => S2 t.1) := by
    have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
      Subtype.preconnectedSpace (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
    simpa [Set.image_univ] using isPreconnected_univ.image _ hcont.continuousOn
  have h0 : S2 0 ∈ Set.range (fun t : Set.Icc (0 : ℝ) 1 => S2 t.1) :=
    ⟨⟨0, by norm_num⟩, rfl⟩
  have h1 : S2 1 ∈ Set.range (fun t : Set.Icc (0 : ℝ) 1 => S2 t.1) :=
    ⟨⟨1, by norm_num⟩, rfl⟩
  exact hconn.subset_connectedComponent h0 h1

/-! ### Section 6: Lower bound `(Γ → Bool) ↪ E` around `S1 1` -/

noncomputable def diagFun (ε : Γ → Bool) (c : Q) : Q :=
  ⟨fun α => if ε α then c α else 0, by
    change Memℓp (fun α => if ε α then c α else 0) 2
    rw [memℓp_gen_iff two_toReal_pos]
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    simp_rw [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun α => ?_) (Q_summable_sq c)
    split_ifs
    · exact le_rfl
    · simp; exact sq_nonneg _⟩

lemma norm_diagFun_le (ε : Γ → Bool) (c : Q) : ‖diagFun ε c‖ ≤ ‖c‖ := by
  apply Q_norm_le_sqrt_tsum _ (norm_nonneg c)
  intro F
  rw [Q_norm_sq_eq_tsum]
  calc ∑ α ∈ F, (diagFun ε c α) ^ 2
      ≤ ∑ α ∈ F, (c α) ^ 2 := by
        refine Finset.sum_le_sum fun α _ => ?_
        change (if ε α then c α else 0) ^ 2 ≤ (c α) ^ 2
        split_ifs
        · exact le_rfl
        · simp; exact sq_nonneg _
    _ ≤ ∑' α : Γ, (c α) ^ 2 :=
        (Q_summable_sq c).sum_le_tsum F (fun _ _ => sq_nonneg _)

noncomputable def diagOp (ε : Γ → Bool) : Q →L[ℝ] Q :=
  LinearMap.mkContinuous
    { toFun := diagFun ε
      map_add' := fun a b => by
        ext α
        change (if ε α then a α + b α else 0) =
          (if ε α then a α else 0) + (if ε α then b α else 0)
        split_ifs <;> ring
      map_smul' := fun r a => by
        ext α
        change (if ε α then r * a α else 0) = r * (if ε α then a α else 0)
        split_ifs <;> ring }
    1 (fun c => by rw [one_mul]; exact norm_diagFun_le ε c)

lemma norm_diagOp_le (ε : Γ → Bool) (c : Q) : ‖diagOp ε c‖ ≤ ‖c‖ :=
  norm_diagFun_le ε c

lemma diagOp_apply (ε : Γ → Bool) (c : Q) (α : Γ) :
    diagOp ε c α = if ε α then c α else 0 := rfl

noncomputable def Mpert (ε : Γ → Bool) (r : ℝ) : ClosedSubspace ℝ XSpace :=
  let φ : XSpace →L[ℝ] Q × K :=
    (xQ + qZ.comp xZ - r • ((diagOp ε).comp (qZ.comp xZ))).prod xK
  ⟨LinearMap.ker φ.toLinearMap, isClosed_singleton.preimage φ.continuous⟩

lemma mem_Mpert_iff (ε : Γ → Bool) (r : ℝ) (x : XSpace) :
    x ∈ (Mpert ε r).1 ↔
      x.val.2.1 = -qZ x.val.1 + r • diagOp ε (qZ x.val.1) ∧ x.val.2.2 = 0 := by
  simp only [Mpert, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.prod_apply, Prod.mk_eq_zero]
  change (x.val.2.1 + qZ x.val.1 - r • diagOp ε (qZ x.val.1) = 0 ∧ x.val.2.2 = 0) ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have := sub_eq_zero.mp h1
    calc x.val.2.1 = (x.val.2.1 + qZ x.val.1) - qZ x.val.1 := by abel
      _ = r • diagOp ε (qZ x.val.1) - qZ x.val.1 := by rw [this]
      _ = -qZ x.val.1 + r • diagOp ε (qZ x.val.1) := by abel
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [h1]
    abel

lemma Mpert_hausdorffEDist_le (ε : Γ → Bool) {r : ℝ} (hr : 0 ≤ r) :
    Metric.hausdorffEDist (subspaceUnitBall (Mpert.{u} ε r) : Set XSpace.{u})
      (subspaceUnitBall (S1.{u} 1) : Set XSpace.{u}) ≤ ENNReal.ofReal (2 * r) := by
  apply hausdorffEDist_ball_le (by linarith)
  · intro x hx hxn
    rw [mem_Mpert_iff] at hx
    rcases hx with ⟨hxu, hxk⟩
    have hxz : ‖x.val.1‖ ≤ 1 := (le_max_left _ _).trans hxn
    let y : XSpace.{u} := mkX.{u} x.val.1 (-qZ x.val.1) 0
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [mem_S1_iff]
      simp [y, mkX]
    · rw [norm_mkX.{u}]
      refine max_le hxz (max_le ?_ (by simp))
      rw [norm_neg]
      exact (norm_qZ_le _).trans hxz
    · have heq : x - y = mkX.{u} 0 (r • diagOp ε (qZ x.val.1)) 0 := by
        cases x with | mk val =>
        rcases val with ⟨z, u, k⟩
        change u = -qZ z + r • diagOp ε (qZ z) at hxu
        change k = 0 at hxk
        subst hxu; subst hxk
        apply congrArg XSpace.mk
        refine Prod.ext (sub_self z) (Prod.ext ?_ (sub_self 0))
        change (-qZ z + r • diagOp ε (qZ z)) - -qZ z = r • diagOp ε (qZ z)
        abel
      rw [heq, norm_mkX.{u}]
      refine max_le (by simp; linarith) (max_le ?_ (by simp; linarith))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
      have hq : ‖diagOp ε (qZ x.val.1)‖ ≤ 1 :=
        (norm_diagOp_le ε _).trans ((norm_qZ_le _).trans hxz)
      nlinarith
  · intro y hy hyn
    rw [mem_S1_iff] at hy
    rcases hy with ⟨hyq, hyk⟩
    have hyu : y.val.2.1 = -qZ y.val.1 := by
      have : qZ y.val.1 + y.val.2.1 = 0 := by simpa using hyq
      exact eq_neg_of_add_eq_zero_right this
    have hyz : ‖y.val.1‖ ≤ 1 := (le_max_left _ _).trans hyn
    have hq : ‖diagOp ε (qZ y.val.1)‖ ≤ 1 :=
      (norm_diagOp_le ε _).trans ((norm_qZ_le _).trans hyz)
    let v : XSpace.{u} := mkX.{u} y.val.1 (-qZ y.val.1 + r • diagOp ε (qZ y.val.1)) 0
    have hvM : v ∈ (Mpert.{u} ε r).1 := by
      rw [mem_Mpert_iff]
      exact ⟨rfl, rfl⟩
    have hvy : ‖y - v‖ ≤ r := by
      have heq : y - v = mkX.{u} 0 (-(r • diagOp ε (qZ y.val.1))) 0 := by
        cases y with | mk val =>
        rcases val with ⟨z, u, k⟩
        change u = -qZ z at hyu
        change k = 0 at hyk
        subst hyu; subst hyk
        apply congrArg XSpace.mk
        refine Prod.ext (sub_self z) (Prod.ext ?_ (sub_self 0))
        change -qZ z - (-qZ z + r • diagOp ε (qZ z)) = -(r • diagOp ε (qZ z))
        abel
      rw [heq, norm_mkX.{u}]
      refine max_le (by simp [hr]) (max_le ?_ (by simp [hr]))
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
      nlinarith
    have hvn : ‖v‖ ≤ 1 + r := by
      calc ‖v‖ = ‖y - (y - v)‖ := by abel_nf
        _ ≤ ‖y‖ + ‖y - v‖ := norm_sub_le _ _
        _ ≤ 1 + r := add_le_add hyn hvy
    let x : XSpace.{u} := (1 + r)⁻¹ • v
    have hxM : x ∈ (Mpert.{u} ε r).1 := (Mpert.{u} ε r).1.smul_mem _ hvM
    have hxn : ‖x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc (1 + r)⁻¹ * ‖v‖ ≤ (1 + r)⁻¹ * (1 + r) := by gcongr
        _ = 1 := inv_mul_cancel₀ (by linarith)
    have hvx : ‖v - x‖ ≤ r := by
      have heq : v - x = (r / (1 + r)) • v := by
        have h1 : (1 : ℝ) - (1 + r)⁻¹ = r / (1 + r) := by
          field_simp [show (1 + r : ℝ) ≠ 0 by linarith]
          ring
        calc v - (1 + r)⁻¹ • v = (1 : ℝ) • v - (1 + r)⁻¹ • v := by rw [one_smul]
          _ = ((1 : ℝ) - (1 + r)⁻¹) • v := (sub_smul _ _ _).symm
          _ = (r / (1 + r)) • v := by rw [h1]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc r / (1 + r) * ‖v‖ ≤ r / (1 + r) * (1 + r) := by gcongr
        _ = r := div_mul_cancel₀ r (by linarith)
    refine ⟨x, hxM, hxn, ?_⟩
    calc ‖y - x‖ = ‖(y - v) + (v - x)‖ := by abel_nf
      _ ≤ ‖y - v‖ + ‖v - x‖ := norm_add_le _ _
      _ ≤ r + r := add_le_add hvy hvx
      _ = 2 * r := by ring

lemma Mpert_injective {r : ℝ} (hr : 0 < r) :
    Function.Injective (fun ε : Γ → Bool => Mpert.{u} ε r) := by
  intro ε₁ ε₂ h
  change Mpert.{u} ε₁ r = Mpert.{u} ε₂ r at h
  funext α
  let zα : Z := ⟨(indBranch α, eG α),
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr ⟨α, rfl⟩))⟩
  have hqz : qZ zα = eG α := rfl
  let x : XSpace.{u} := mkX.{u} zα (-eG α + r • diagOp ε₁ (eG α)) 0
  have hx1 : x ∈ (Mpert.{u} ε₁ r).1 := by
    rw [mem_Mpert_iff]
    exact ⟨by simp [x, mkX, hqz], rfl⟩
  have hx2 : x ∈ (Mpert.{u} ε₂ r).1 := by
    rw [← h]; exact hx1
  rw [mem_Mpert_iff] at hx2
  have hcoord : -eG α + r • diagOp ε₁ (eG α) = -eG α + r • diagOp ε₂ (eG α) := by
    simpa [x, mkX, hqz] using hx2.1
  have hsmul : r • diagOp ε₁ (eG α) = r • diagOp ε₂ (eG α) := add_left_cancel hcoord
  have hdiag : diagOp ε₁ (eG α) = diagOp ε₂ (eG α) := smul_right_injective Q hr.ne' hsmul
  have he1 : diagOp ε₁ (eG α) α = if ε₁ α then 1 else 0 := by
    rw [diagOp_apply, eG_apply_self]
  have he2 : diagOp ε₂ (eG α) α = if ε₂ α then 1 else 0 := by
    rw [diagOp_apply, eG_apply_self]
  have heval : (if ε₁ α then (1 : ℝ) else 0) = if ε₂ α then 1 else 0 := by
    rw [← he1, ← he2, hdiag]
  cases h1 : ε₁ α <;> cases h2 : ε₂ α
  · rfl
  · simp [h1, h2] at heval
  · simp [h1, h2] at heval
  · rfl

/-! ### Section 7: Upper bound `E ↪ Γ` around `S2 1` -/

noncomputable def P2 : XSpace.{u} →L[ℝ] XSpace.{u} :=
  LinearMap.mkContinuous
    { toFun := fun x => mkX.{u} (iotaK x.val.2.2) x.val.2.1 x.val.2.2
      map_add' := fun a b => by
        change mkX.{u} (iotaK (a.val.2.2 + b.val.2.2)) _ _ = _
        rw [map_add]; rfl
      map_smul' := fun r a => by
        change mkX.{u} (iotaK (r • a.val.2.2)) _ _ = _
        rw [map_smul]; rfl }
    1 (fun x => by
      change ‖mkX.{u} (iotaK x.val.2.2) x.val.2.1 x.val.2.2‖ ≤ 1 * ‖x‖
      rw [one_mul, norm_mkX.{u}, norm_iotaK, XSpace_norm_eq]
      exact max_le ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _))

lemma norm_P2_le (x : XSpace.{u}) : ‖P2.{u} x‖ ≤ ‖x‖ := by
  change ‖mkX.{u} (iotaK x.val.2.2) x.val.2.1 x.val.2.2‖ ≤ ‖x‖
  rw [norm_mkX.{u}, norm_iotaK, XSpace_norm_eq]
  exact max_le ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _)

lemma P2_idem (x : XSpace.{u}) : P2.{u} (P2.{u} x) = P2.{u} x := rfl

lemma mem_S2_one_iff_P2 (x : XSpace.{u}) : x ∈ (S2.{u} 1).1 ↔ P2.{u} x = x := by
  rw [mem_S2_iff, one_smul]
  constructor
  · rintro ⟨_, hik⟩
    cases x with | mk val =>
    rcases val with ⟨z, u, k⟩
    change mkX (iotaK k) u k = mkX z u k
    rw [hik]
  · intro h
    have h1 : iotaK x.val.2.2 = x.val.1 := congrArg (fun y : XSpace.{u} => y.val.1) h
    refine ⟨?_, h1⟩
    rw [← h1, qZ_iotaK]

lemma P2_mem_S2_one (x : XSpace.{u}) : P2.{u} x ∈ (S2.{u} 1).1 :=
  (mem_S2_one_iff_P2 (P2.{u} x)).mpr (P2_idem x)

lemma perturbation_graph_exists (M : ClosedSubspace ℝ XSpace.{u})
    (hM : Metric.hausdorffEDist (subspaceUnitBall M : Set XSpace.{u})
      (subspaceUnitBall (S2.{u} 1) : Set XSpace.{u}) < ENNReal.ofReal (1 / 4)) :
    ∃ L : (Q × K) →L[ℝ] Z, ∀ x : XSpace.{u},
      x ∈ M.1 ↔ x.val.1 = iotaK x.val.2.2 + L (x.val.2.1, x.val.2.2) := by
  have h_below : ∀ x ∈ M.1, (1 / 2 : ℝ) * ‖x‖ ≤ ‖P2.{u} x‖ := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : XSpace := ‖x‖⁻¹ • x
    have huM : u ∈ (subspaceUnitBall M : Set XSpace) := by
      refine ⟨M.1.smul_mem _ hx, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
    obtain ⟨y, hyS, huy⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt huM hM
    have huy' : ‖u - y‖ < 1 / 4 := by
      rw [edist_dist, dist_eq_norm] at huy
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp huy
    have hPy : P2 y = y := (mem_S2_one_iff_P2 y).mp hyS.1
    have hPdiff : ‖P2 u - u‖ < 1 / 2 := by
      have heq : P2 u - u = P2 (u - y) - (u - y) := by
        rw [map_sub, hPy]; abel
      rw [heq]
      calc ‖P2 (u - y) - (u - y)‖
          ≤ ‖P2 (u - y)‖ + ‖u - y‖ := norm_sub_le _ _
        _ ≤ ‖u - y‖ + ‖u - y‖ := add_le_add (norm_P2_le _) le_rfl
        _ < 1 / 4 + 1 / 4 := add_lt_add huy' huy'
        _ = 1 / 2 := by norm_num
    have hunorm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hxpos.le),
        inv_mul_cancel₀ hxpos.ne']
    have hPu : (1 / 2 : ℝ) ≤ ‖P2 u‖ := by
      have htri : ‖u‖ ≤ ‖P2 u‖ + ‖P2 u - u‖ := by
        calc ‖u‖ = ‖P2 u - (P2 u - u)‖ := by abel_nf
          _ ≤ ‖P2 u‖ + ‖P2 u - u‖ := norm_sub_le _ _
      linarith
    have hscale : ‖P2 u‖ = ‖x‖⁻¹ * ‖P2 x‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hxpos.le)]
    rw [hscale] at hPu
    have := mul_le_mul_of_nonneg_left hPu hxpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul] at this
    linarith
  have hM_comm : Metric.hausdorffEDist (subspaceUnitBall (S2 1) : Set XSpace)
      (subspaceUnitBall M : Set XSpace) < ENNReal.ofReal (1 / 4) := by
    rwa [Metric.hausdorffEDist_comm]
  have h_approx : ∀ y ∈ (S2 1).1, ∃ x ∈ M.1, ‖x‖ ≤ ‖y‖ ∧ ‖y - P2 x‖ ≤ (1 / 4 : ℝ) * ‖y‖ := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0; exact ⟨0, M.1.zero_mem, by simp, by simp⟩
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let u : XSpace := ‖y‖⁻¹ • y
    have huS : u ∈ (subspaceUnitBall (S2 1) : Set XSpace) := by
      refine ⟨(S2 1).1.smul_mem _ hy, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hypos.le), inv_mul_cancel₀ hypos.ne']
    obtain ⟨v, hvM, huv⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt huS hM_comm
    have hvn : ‖v‖ ≤ 1 := by
      have := hvM.2
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    have huv' : ‖u - v‖ < 1 / 4 := by
      rw [edist_dist, dist_eq_norm] at huv
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp huv
    let x : XSpace := ‖y‖ • v
    refine ⟨x, M.1.smul_mem _ hvM.1, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hypos.le]
      nlinarith
    · have hPy : P2 y = y := (mem_S2_one_iff_P2 y).mp hy
      have heq : y - P2 x = ‖y‖ • P2 (u - v) := by
        simp only [x, u, map_sub, map_smul, hPy, smul_sub, smul_smul, mul_inv_cancel₀ hypos.ne',
          one_smul]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hypos.le]
      have hP : ‖P2 (u - v)‖ ≤ 1 / 4 := (norm_P2_le _).trans huv'.le
      nlinarith
  have h_surj : ∀ y ∈ (S2 1).1, ∃ x ∈ M.1, P2 x = y := by
    intro y hy
    let step : { r : XSpace // r ∈ (S2 1).1 } → { x : XSpace // x ∈ M.1 } := fun r =>
      ⟨Classical.choose (h_approx r.1 r.2), (Classical.choose_spec (h_approx r.1 r.2)).1⟩
    have hstep_norm : ∀ r, ‖(step r).1‖ ≤ ‖r.1‖ := fun r =>
      (Classical.choose_spec (h_approx r.1 r.2)).2.1
    have hstep_rem : ∀ r, ‖r.1 - P2 (step r).1‖ ≤ (1 / 4 : ℝ) * ‖r.1‖ := fun r =>
      (Classical.choose_spec (h_approx r.1 r.2)).2.2
    let rseq : ℕ → { r : XSpace // r ∈ (S2 1).1 } :=
      Nat.rec ⟨y, hy⟩ (fun _ prev =>
        ⟨prev.1 - P2 (step prev).1, (S2 1).1.sub_mem prev.2 (P2_mem_S2_one _)⟩)
    have hr_bound : ∀ n : ℕ, ‖(rseq n).1‖ ≤ (1 / 4 : ℝ) ^ n * ‖y‖ := by
      intro n
      induction n with
      | zero => simp [rseq]
      | succ k ih =>
        calc ‖(rseq (k + 1)).1‖
            = ‖(rseq k).1 - P2 (step (rseq k)).1‖ := rfl
          _ ≤ (1 / 4 : ℝ) * ‖(rseq k).1‖ := hstep_rem (rseq k)
          _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ k * ‖y‖) := by gcongr
          _ = (1 / 4 : ℝ) ^ (k + 1) * ‖y‖ := by ring
    let xseq : ℕ → M.1 := fun n => step (rseq n)
    have hgeom : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n * ‖y‖) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    have hnorm_sum : Summable (fun n : ℕ => ‖xseq n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
      exact (hstep_norm (rseq n)).trans (hr_bound n)
    have : CompleteSpace M.1 := M.2.completeSpace_coe
    have hx_sum : Summable xseq := hnorm_sum.of_norm
    let xM : M.1 := ∑' n, xseq n
    refine ⟨xM.1, xM.2, ?_⟩
    let P2M : M.1 →L[ℝ] XSpace := P2.comp M.1.subtypeL
    have hPsum : HasSum (fun n => P2M (xseq n)) (P2M xM) :=
      hx_sum.hasSum.map P2M P2M.continuous
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, P2M (xseq n) = y - (rseq N).1 := by
      intro N
      induction N with
      | zero => simp [rseq]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        change y - (rseq k).1 + P2 (step (rseq k)).1 = y - ((rseq k).1 - P2 (step (rseq k)).1)
        abel
    have htend1 : Filter.Tendsto (fun N : ℕ => y - (rseq N).1) Filter.atTop (nhds (P2 xM.1)) := by
      have h1 := hPsum.tendsto_sum_nat
      have h2 : (fun N : ℕ => ∑ n ∈ Finset.range N, P2M (xseq n)) =
          fun N : ℕ => y - (rseq N).1 := funext hpart
      rw [h2] at h1
      exact h1
    have htend2 : Filter.Tendsto (fun N : ℕ => y - (rseq N).1) Filter.atTop (nhds y) := by
      have hr0 : Filter.Tendsto (fun N : ℕ => (rseq N).1) Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        have h0 := hgeom.tendsto_atTop_zero
        rw [Metric.tendsto_atTop] at h0
        obtain ⟨N, hN⟩ := h0 δ hδ
        refine ⟨N, fun n hn => ?_⟩
        rw [dist_zero_right]
        have hlt : (1 / 4 : ℝ) ^ n * ‖y‖ < δ := by
          have := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
          exact this
        exact lt_of_le_of_lt (hr_bound n) hlt
      simpa using tendsto_const_nhds.sub hr0
    exact tendsto_nhds_unique htend1 htend2
  have h_uniq : ∀ x₁ ∈ M.1, ∀ x₂ ∈ M.1, P2 x₁ = P2 x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hP
    have hsub : x₁ - x₂ ∈ M.1 := M.1.sub_mem hx₁ hx₂
    have h0 : ‖P2 (x₁ - x₂)‖ = 0 := by rw [map_sub, hP, sub_self, norm_zero]
    have hle := h_below (x₁ - x₂) hsub
    rw [h0] at hle
    have hnorm0 : ‖x₁ - x₂‖ = 0 := by linarith [norm_nonneg (x₁ - x₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hp_mem : ∀ p : Q × K, mkX (iotaK p.2) p.1 p.2 ∈ (S2 1).1 := fun p => by
    rw [mem_S2_iff, one_smul]
    exact ⟨qZ_iotaK p.2, rfl⟩
  let J : Q × K → XSpace := fun p =>
    Classical.choose (h_surj (mkX (iotaK p.2) p.1 p.2) (hp_mem p))
  have hJM : ∀ p, J p ∈ M.1 := fun p =>
    (Classical.choose_spec (h_surj (mkX (iotaK p.2) p.1 p.2) (hp_mem p))).1
  have hJP : ∀ p, P2 (J p) = mkX (iotaK p.2) p.1 p.2 := fun p =>
    (Classical.choose_spec (h_surj (mkX (iotaK p.2) p.1 p.2) (hp_mem p))).2
  have hJ_add : ∀ p q : Q × K, J (p + q) = J p + J q := by
    intro p q
    apply h_uniq _ (hJM _) _ (M.1.add_mem (hJM p) (hJM q))
    rw [map_add, hJP, hJP, hJP]
    change mkX (iotaK (p.2 + q.2)) (p.1 + q.1) (p.2 + q.2) =
      mkX (iotaK p.2 + iotaK q.2) (p.1 + q.1) (p.2 + q.2)
    rw [map_add]
  have hJ_smul : ∀ (r : ℝ) (p : Q × K), J (r • p) = r • J p := by
    intro r p
    apply h_uniq _ (hJM _) _ (M.1.smul_mem r (hJM p))
    rw [map_smul, hJP, hJP]
    change mkX (iotaK (r • p.2)) (r • p.1) (r • p.2) =
      mkX (r • iotaK p.2) (r • p.1) (r • p.2)
    rw [map_smul]
  have hJ_norm : ∀ p : Q × K, ‖J p‖ ≤ 2 * ‖p‖ := by
    intro p
    have hb := h_below (J p) (hJM p)
    rw [hJP p, norm_mkX, norm_iotaK] at hb
    have hmax : max ‖p.2‖ (max ‖p.1‖ ‖p.2‖) = ‖p‖ := by
      change max ‖p.2‖ (max ‖p.1‖ ‖p.2‖) = max ‖p.1‖ ‖p.2‖
      exact max_eq_right (le_max_right _ _)
    rw [hmax] at hb
    linarith
  let L : (Q × K) →L[ℝ] Z :=
    LinearMap.mkContinuous
      { toFun := fun p => (J p).val.1 - iotaK p.2
        map_add' := fun p q => by
          change (J (p + q)).val.1 - iotaK (p.2 + q.2) =
            ((J p).val.1 - iotaK p.2) + ((J q).val.1 - iotaK q.2)
          rw [hJ_add, map_add]
          change (J p).val.1 + (J q).val.1 - (iotaK p.2 + iotaK q.2) =
            ((J p).val.1 - iotaK p.2) + ((J q).val.1 - iotaK q.2)
          abel
        map_smul' := fun r p => by
          change (J (r • p)).val.1 - iotaK (r • p.2) = r • ((J p).val.1 - iotaK p.2)
          rw [hJ_smul, map_smul]
          change r • (J p).val.1 - r • iotaK p.2 = r • ((J p).val.1 - iotaK p.2)
          rw [smul_sub] }
      3 (fun p => by
        change ‖(J p).val.1 - iotaK p.2‖ ≤ 3 * ‖p‖
        calc ‖(J p).val.1 - iotaK p.2‖
            ≤ ‖(J p).val.1‖ + ‖iotaK p.2‖ := norm_sub_le _ _
          _ ≤ ‖J p‖ + ‖p.2‖ := by
              rw [norm_iotaK]
              exact add_le_add (le_max_left _ _) le_rfl
          _ ≤ 2 * ‖p‖ + ‖p‖ := add_le_add (hJ_norm p) (le_max_right _ _)
          _ = 3 * ‖p‖ := by ring)
  refine ⟨L, fun x => ?_⟩
  let p : Q × K := (x.val.2.1, x.val.2.2)
  have hP2x : P2 x = mkX (iotaK p.2) p.1 p.2 := rfl
  constructor
  · intro hxM
    have hxJ : x = J p := h_uniq x hxM (J p) (hJM p) (hP2x.trans (hJP p).symm)
    have hL : L p = (J p).val.1 - iotaK p.2 := rfl
    change x.val.1 = iotaK p.2 + L p
    rw [hxJ, hL]
    abel
  · intro heq
    have hL : L p = (J p).val.1 - iotaK p.2 := rfl
    have h1 : x.val.1 = (J p).val.1 := by
      change x.val.1 = iotaK p.2 + L p at heq
      rw [heq, hL]; abel
    have h2 : (J p).val.2.1 = p.1 := by
      have h2' := congrArg (fun y : XSpace => y.val.2.1) (hJP p)
      exact h2'
    have h3 : (J p).val.2.2 = p.2 := by
      have h3' := congrArg (fun y : XSpace => y.val.2.2) (hJP p)
      exact h3'
    have hxJ : x = J p := by
      cases x with | mk val =>
      rcases val with ⟨z, u, k⟩
      cases hjp : J p with | mk jval =>
      rcases jval with ⟨jz, ju, jk⟩
      simp only [hjp, p] at h1 h2 h3
      rw [h1, h2, h3]
    rw [hxJ]
    exact hJM p

lemma ball_inj_of_normedSpace {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ f : E → E, Function.Injective f ∧ ∀ v : E, f v ∈ Metric.ball e₀ ρ := by
  let f : E → E := fun v => e₀ + (ρ / (2 * (1 + ‖v‖))) • v
  refine ⟨f, ?_, ?_⟩
  · intro v w h
    have h1 : (ρ / (2 * (1 + ‖v‖))) • v = (ρ / (2 * (1 + ‖w‖))) • w := add_left_cancel h
    have hnorm := congrArg norm h1
    have hvpos : 0 < 1 + ‖v‖ := by linarith [norm_nonneg v]
    have hwpos : 0 < 1 + ‖w‖ := by linarith [norm_nonneg w]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity), abs_of_pos (by positivity)] at hnorm
    have hnv : ‖v‖ = ‖w‖ := by
      have hmul : (ρ / (2 * (1 + ‖v‖)) * ‖v‖) * (2 * (1 + ‖v‖) * (1 + ‖w‖)) =
          (ρ / (2 * (1 + ‖w‖)) * ‖w‖) * (2 * (1 + ‖v‖) * (1 + ‖w‖)) := by rw [hnorm]
      have hsimp1 : (ρ / (2 * (1 + ‖v‖)) * ‖v‖) * (2 * (1 + ‖v‖) * (1 + ‖w‖)) =
          ρ * ‖v‖ * (1 + ‖w‖) := by
        field_simp [hvpos.ne']
      have hsimp2 : (ρ / (2 * (1 + ‖w‖)) * ‖w‖) * (2 * (1 + ‖v‖) * (1 + ‖w‖)) =
          ρ * ‖w‖ * (1 + ‖v‖) := by
        field_simp [hwpos.ne']
      rw [hsimp1, hsimp2] at hmul
      nlinarith
    rw [hnv] at h1
    exact smul_right_injective E (by positivity) h1
  · intro v
    rw [Metric.mem_ball, dist_eq_norm]
    have hvpos : 0 < 1 + ‖v‖ := by linarith [norm_nonneg v]
    change ‖e₀ + (ρ / (2 * (1 + ‖v‖))) • v - e₀‖ < ρ
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hfrac : ‖v‖ / (1 + ‖v‖) < 1 := (div_lt_one hvpos).mpr (by linarith)
    calc ρ / (2 * (1 + ‖v‖)) * ‖v‖ = (ρ / 2) * (‖v‖ / (1 + ‖v‖)) := by
          field_simp [hvpos.ne']
      _ < (ρ / 2) * 1 := mul_lt_mul_of_pos_left hfrac (by linarith)
      _ < ρ := by linarith

lemma disproof_aux :
    ¬ (∀ (𝕜 : Type) [RCLike 𝕜] (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [CompleteSpace X],
      letI := gapTopology 𝕜 X
      ∀ S : ClosedSubspace 𝕜 X,
        IsOpen (connectedComponent S) ∧
        ∃ (E : Type u) (norm : NormedAddCommGroup E),
          letI := norm
          ∃ _ : NormedSpace 𝕜 E,
            CompleteSpace E ∧ Nonempty (ChartedSpace E (connectedComponent S))) := by
  intro hmain
  let _ := gapTopology ℝ (XSpace.{u})
  obtain ⟨hopen, E, normE, hnsE, hcompE, ⟨hchart⟩⟩ :=
    hmain ℝ (XSpace.{u}) (S1 0)
  let _ : NormedAddCommGroup E := normE
  let _ : NormedSpace ℝ E := hnsE
  let _ : ChartedSpace E (connectedComponent (S1 0 : ClosedSubspace ℝ (XSpace.{u}))) := hchart
  -- Step 1: Lower bound `(Γ → Bool) ↪ E` around `S1 1`
  let x1 : connectedComponent (S1 0 : ClosedSubspace ℝ (XSpace.{u})) :=
    ⟨S1 1, S1_one_mem_connectedComponent⟩
  let e1 := chartAt E x1
  have hU1_open : IsOpen (Subtype.val '' e1.source : Set (ClosedSubspace ℝ (XSpace.{u}))) :=
    hopen.isOpenMap_subtype_val _ e1.open_source
  have hS1_mem : S1 1 ∈ (Subtype.val '' e1.source : Set (ClosedSubspace ℝ (XSpace.{u}))) :=
    ⟨x1, mem_chart_source E x1, rfl⟩
  obtain ⟨δ, hδpos, hδsub⟩ := gap_isOpen_ball_subset (S1 1) hU1_open hS1_mem
  let r : ℝ := δ / 3
  have hrpos : 0 < r := by positivity
  have hMpert_mem : ∀ ε : Γ → Bool,
      Mpert ε r ∈ (Subtype.val '' e1.source : Set (ClosedSubspace ℝ (XSpace.{u}))) := by
    intro ε
    apply hδsub
    calc Metric.hausdorffEDist (subspaceUnitBall (Mpert ε r) : Set (XSpace.{u}))
          (subspaceUnitBall (S1 1) : Set (XSpace.{u}))
        ≤ ENNReal.ofReal (2 * r) := Mpert_hausdorffEDist_le ε hrpos.le
      _ < ENNReal.ofReal δ := (ENNReal.ofReal_lt_ofReal_iff hδpos).mpr (by simp only [r]; linarith)
  let liftMpert : (Γ → Bool) → connectedComponent (S1 0 : ClosedSubspace ℝ (XSpace.{u})) :=
    fun ε => ⟨Mpert ε r, by
      obtain ⟨y, _, hy⟩ := hMpert_mem ε
      rw [← hy]; exact y.2⟩
  have hlift_src : ∀ ε : Γ → Bool, liftMpert ε ∈ e1.source := by
    intro ε
    obtain ⟨y, hy, hyeq⟩ := hMpert_mem ε
    have : liftMpert ε = y := Subtype.ext hyeq.symm
    rwa [this]
  let injLower : (Γ → Bool) → E := fun ε => e1 (liftMpert ε)
  have hinjLower : Function.Injective injLower := by
    intro ε₁ ε₂ heq
    have h1 : liftMpert ε₁ = liftMpert ε₂ :=
      e1.injOn (hlift_src ε₁) (hlift_src ε₂) heq
    exact Mpert_injective hrpos (congrArg Subtype.val h1)
  -- Step 2: Upper bound `E ↪ Γ` around `S2 1`
  let x2 : connectedComponent (S1 0 : ClosedSubspace ℝ (XSpace.{u})) :=
    ⟨S2 1, S2_one_mem_connectedComponent⟩
  let e2 := chartAt E x2
  obtain ⟨W, hWopen, hS2W, hWball⟩ := gap_mem_nhds_ball (S2 1 : ClosedSubspace ℝ (XSpace.{u}))
    (show (0 : ℝ) < 1 / 4 by norm_num)
  let Wsub : Set (connectedComponent (S1 0 : ClosedSubspace ℝ (XSpace.{u}))) :=
    Subtype.val ⁻¹' W
  have hWsub_open : IsOpen Wsub := hWopen.preimage continuous_subtype_val
  let V : Set E := e2.target ∩ e2.symm ⁻¹' Wsub
  have hV_open : IsOpen V := e2.continuousOn_invFun.isOpen_inter_preimage e2.open_target hWsub_open
  have he2x2_V : e2 x2 ∈ V := by
    refine ⟨e2.map_source (mem_chart_source E x2), ?_⟩
    change (e2.symm (e2 x2)).1 ∈ W
    rw [e2.left_inv (mem_chart_source E x2)]
    exact hS2W
  rw [Metric.isOpen_iff] at hV_open
  obtain ⟨ρ, hρpos, hρsub⟩ := hV_open (e2 x2) he2x2_V
  obtain ⟨ballMap, hballInj, hballMem⟩ := ball_inj_of_normedSpace (e2 x2) hρpos
  let toW : E → ClosedSubspace ℝ (XSpace.{u}) := fun v => (e2.symm (ballMap v)).1
  have htoW_ball : ∀ v : E,
      Metric.hausdorffEDist (subspaceUnitBall (toW v) : Set (XSpace.{u}))
        (subspaceUnitBall (S2 1) : Set (XSpace.{u})) < ENNReal.ofReal (1 / 4) := fun v =>
    hWball (toW v) (hρsub (hballMem v)).2
  have htoW_inj : Function.Injective toW := by
    intro v₁ v₂ heq
    have hsub : e2.symm (ballMap v₁) = e2.symm (ballMap v₂) := Subtype.ext heq
    have hbm : ballMap v₁ = ballMap v₂ :=
      e2.symm.injOn (hρsub (hballMem v₁)).1 (hρsub (hballMem v₂)).1 hsub
    exact hballInj hbm
  let toOp : E → ((Q × K) →L[ℝ] Z) := fun v =>
    Classical.choose (perturbation_graph_exists (toW v) (htoW_ball v))
  have htoOp_inj : Function.Injective toOp := by
    intro v₁ v₂ heq
    have hs1 := Classical.choose_spec (perturbation_graph_exists (toW v₁) (htoW_ball v₁))
    have hs2 := Classical.choose_spec (perturbation_graph_exists (toW v₂) (htoW_ball v₂))
    apply htoW_inj
    apply Subtype.ext
    ext x
    rw [hs1 x, hs2 x]
    change (x.val.1 = iotaK x.val.2.2 + toOp v₁ (x.val.2.1, x.val.2.2)) ↔
      (x.val.1 = iotaK x.val.2.2 + toOp v₂ (x.val.2.1, x.val.2.2))
    rw [heq]
  let injUpper : E → Γ := injLQKZGamma ∘ toOp
  have hinjUpper : Function.Injective injUpper := injLQKZGamma_injective.comp htoOp_inj
  -- Step 3: Cantor contradiction
  exact no_inj_bool_fun (injUpper ∘ injLower) (hinjUpper.comp hinjLower)

end MO421732Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421732.main) :=
  MO421732Disproof.disproof_aux
