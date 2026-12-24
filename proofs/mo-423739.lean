import OMAStatements.S_mo_423739

-- Problem: Functoriality of short exact sequence of fundamental groups induced by a Seifert fibered space
-- Upstream: formal-conjectures statements/mo-423739.lean:0 (declaration OMA.S_mo_423739.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Aux423739

open Set Topology unitInterval

section triv

variable {Z X Y : Type} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]

/-- The pullback of q along H is trivial over C. -/
def Triv (q : X → Y) (H : Z → Y) (C : Set Z) : Prop :=
  ∃ (θ : Z × X → Circle) (τ : Z × Circle → X),
    ContinuousOn θ {w | w.1 ∈ C ∧ H w.1 = q w.2} ∧
    ContinuousOn τ {w | w.1 ∈ C} ∧
    (∀ z ∈ C, ∀ c, q (τ (z, c)) = H z) ∧
    (∀ z ∈ C, ∀ c, θ (z, τ (z, c)) = c) ∧
    (∀ z ∈ C, ∀ x, H z = q x → τ (z, θ (z, x)) = x)

lemma Triv.of_trivialization {q : X → Y} (t : Bundle.Trivialization Circle q) {H : Z → Y}
    (hH : Continuous H) {C : Set Z} (h : ∀ z ∈ C, H z ∈ t.baseSet) : Triv q H C := by
  refine ⟨fun w => (t w.2).2, fun w => t.toPartialHomeomorph.symm (H w.1, w.2), ?_, ?_, ?_, ?_, ?_⟩
  · refine continuous_snd.comp_continuousOn (t.continuousOn_toFun.comp continuous_snd.continuousOn ?_)
    rintro ⟨z, x⟩ ⟨hz, hx⟩
    simp only [t.source_eq, mem_preimage]
    simp only at hx hz
    rw [← hx]; exact h z hz
  · refine t.continuousOn_invFun.comp (by fun_prop) ?_
    rintro ⟨z, c⟩ hz
    rw [t.target_eq]
    exact ⟨h z hz, mem_univ _⟩
  · intro z hz c
    exact t.proj_symm_apply' (h z hz)
  · intro z hz c
    have := t.apply_symm_apply' (h z hz) (x := c)
    exact congrArg Prod.snd this
  · intro z hz x hx
    have hx' : x ∈ t.source := by rw [t.source_eq, mem_preimage, ← hx]; exact h z hz
    have := t.symm_apply_mk_proj hx'
    rw [← hx] at this
    exact this

lemma Triv.union [T2Space Y] {q : X → Y} (hq : Continuous q) {H : Z → Y} (hH : Continuous H)
    {C₁ C₂ : Set Z} (h₁ : IsClosed C₁) (h₂ : IsClosed C₂) (π : Z → Z) (hπ : Continuous π)
    (hπ₁ : ∀ z ∈ C₂, π z ∈ C₁) (hπ₂ : ∀ z ∈ C₂, π z ∈ C₂) (hπi : ∀ z ∈ C₁, z ∈ C₂ → π z = z)
    (T₁ : Triv q H C₁) (T₂ : Triv q H C₂) : Triv q H (C₁ ∪ C₂) := by
  classical
  obtain ⟨θ₁, τ₁, cθ₁, cτ₁, a₁, b₁, c₁⟩ := T₁
  obtain ⟨θ₂, τ₂, cθ₂, cτ₂, a₂, b₂, c₂⟩ := T₂
  have hcl : ∀ C : Set Z, IsClosed C → IsClosed {w : Z × X | w.1 ∈ C ∧ H w.1 = q w.2} := by
    intro C hC
    exact (hC.preimage continuous_fst).inter
      (isClosed_eq (hH.comp continuous_fst) (hq.comp continuous_snd))
  have cθ' : ContinuousOn (fun w : Z × X => θ₁ (π w.1, τ₂ (π w.1, θ₂ w)))
      {w | w.1 ∈ C₂ ∧ H w.1 = q w.2} := by
    have h1 : ContinuousOn (fun w : Z × X => τ₂ (π w.1, θ₂ w))
        {w | w.1 ∈ C₂ ∧ H w.1 = q w.2} := by
      refine cτ₂.comp ((hπ.comp continuous_fst).continuousOn.prodMk cθ₂) ?_
      rintro w ⟨hw, -⟩
      exact hπ₂ _ hw
    refine cθ₁.comp ((hπ.comp continuous_fst).continuousOn.prodMk h1) ?_
    rintro w ⟨hw, -⟩
    exact ⟨hπ₁ _ hw, (a₂ _ (hπ₂ _ hw) _).symm⟩
  have cτ' : ContinuousOn (fun w : Z × Circle => τ₂ (w.1, θ₂ (π w.1, τ₁ (π w.1, w.2))))
      {w | w.1 ∈ C₂} := by
    have h1 : ContinuousOn (fun w : Z × Circle => τ₁ (π w.1, w.2)) {w | w.1 ∈ C₂} := by
      refine cτ₁.comp (by fun_prop) ?_
      intro w hw
      exact hπ₁ _ hw
    have h2 : ContinuousOn (fun w : Z × Circle => θ₂ (π w.1, τ₁ (π w.1, w.2))) {w | w.1 ∈ C₂} := by
      refine cθ₂.comp ((hπ.comp continuous_fst).continuousOn.prodMk h1) ?_
      intro w hw
      exact ⟨hπ₂ _ hw, (a₁ _ (hπ₁ _ hw) _).symm⟩
    refine cτ₂.comp (continuous_fst.continuousOn.prodMk h2) ?_
    intro w hw
    exact hw
  refine ⟨fun w => if w.1 ∈ C₁ then θ₁ w else θ₁ (π w.1, τ₂ (π w.1, θ₂ w)),
    fun w => if w.1 ∈ C₁ then τ₁ w else τ₂ (w.1, θ₂ (π w.1, τ₁ (π w.1, w.2))), ?_, ?_, ?_, ?_, ?_⟩
  · have hU : {w : Z × X | w.1 ∈ C₁ ∪ C₂ ∧ H w.1 = q w.2} =
        {w | w.1 ∈ C₁ ∧ H w.1 = q w.2} ∪ {w | w.1 ∈ C₂ ∧ H w.1 = q w.2} := by
      ext w; simp only [mem_union, mem_setOf_eq]; tauto
    rw [hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hcl _ h₁) (hcl _ h₂)
    · refine cθ₁.congr ?_
      rintro w ⟨hw, -⟩
      exact if_pos hw
    · refine cθ'.congr ?_
      rintro ⟨z, x⟩ ⟨hw, hx⟩
      simp only at hw hx ⊢
      split_ifs with h
      · rw [hπi z h hw, c₂ z hw x hx]
      · rfl
  · have hU : {w : Z × Circle | w.1 ∈ C₁ ∪ C₂} = {w | w.1 ∈ C₁} ∪ {w | w.1 ∈ C₂} := by
      ext w; simp only [mem_union, mem_setOf_eq]
    rw [hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (h₁.preimage continuous_fst)
      (h₂.preimage continuous_fst)
    · refine cτ₁.congr ?_
      intro w hw
      exact if_pos hw
    · refine cτ'.congr ?_
      rintro ⟨z, c⟩ hw
      simp only [mem_setOf_eq] at hw ⊢
      split_ifs with h
      · rw [hπi z h hw, c₂ z hw _ (a₁ z h c).symm]
      · rfl
  · intro z hz c
    by_cases h : z ∈ C₁
    · simp only [h, if_true]; exact a₁ z h c
    · have h' : z ∈ C₂ := hz.resolve_left h
      simp only [h, if_false]; exact a₂ z h' _
  · intro z hz c
    by_cases h : z ∈ C₁
    · simp only [h, if_true]; exact b₁ z h c
    · have h' : z ∈ C₂ := hz.resolve_left h
      simp only [h, if_false]
      rw [b₂ z h', c₂ _ (hπ₂ z h') _ (a₁ _ (hπ₁ z h') _).symm, b₁ _ (hπ₁ z h')]
  · intro z hz x hx
    by_cases h : z ∈ C₁
    · simp only [h, if_true]; exact c₁ z h x hx
    · have h' : z ∈ C₂ := hz.resolve_left h
      simp only [h, if_false]
      rw [c₁ _ (hπ₁ z h') _ (a₂ _ (hπ₂ z h') _).symm, b₂ _ (hπ₂ z h'), c₂ z h' x hx]

lemma triv_double [T2Space Y] {q : X → Y} (hq : Continuous q) {n : ℕ} {H : (Fin n → ℝ) → Y}
    (hH : Continuous H) (S : Set (Fin n → ℝ)) (L : Fin n → ℝ) (i : Fin n)
    (hP : ∀ a b, a ≤ b → Icc a b ⊆ S → (∀ j, b j - a j ≤ L j) → Triv q H (Icc a b)) :
    ∀ a b, a ≤ b → Icc a b ⊆ S → (∀ j, b j - a j ≤ Function.update L i (2 * L i) j) →
      Triv q H (Icc a b) := by
  intro a b hab hS hL
  set m : ℝ := (a i + b i) / 2 with hm
  have hi := hab i
  have hLi := hL i
  rw [Function.update_self] at hLi
  have e1 : a ≤ Function.update b i m := by
    rw [le_update_iff]; exact ⟨by linarith, fun j _ => hab j⟩
  have e2 : Function.update a i m ≤ b := by
    rw [update_le_iff]; exact ⟨by linarith, fun j _ => hab j⟩
  have e3 : Function.update b i m ≤ b := by
    rw [update_le_iff]; exact ⟨by linarith, fun j _ => le_rfl⟩
  have e4 : a ≤ Function.update a i m := by
    rw [le_update_iff]; exact ⟨by linarith, fun j _ => le_rfl⟩
  have T₁ := hP a (Function.update b i m) e1 ((Icc_subset_Icc_right e3).trans hS) (by
    intro j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; linarith
    · have := hL j
      rw [Function.update_of_ne hj] at this ⊢; exact this)
  have T₂ := hP (Function.update a i m) b e2 ((Icc_subset_Icc_left e4).trans hS) (by
    intro j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; linarith
    · have := hL j
      rw [Function.update_of_ne hj] at this ⊢; exact this)
  have hU : Icc a b = Icc a (Function.update b i m) ∪ Icc (Function.update a i m) b := by
    ext z
    simp only [mem_union, mem_Icc, le_update_iff, update_le_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_total (z i) m with h | h
      · exact Or.inl ⟨h1, h, fun j _ => h2 j⟩
      · exact Or.inr ⟨⟨h, fun j _ => h1 j⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨h1, fun j => ?_⟩
        by_cases hj : j = i
        · subst hj; linarith [h2.1]
        · exact h2.2 j hj
      · refine ⟨fun j => ?_, h2⟩
        by_cases hj : j = i
        · subst hj; linarith [h1.1]
        · exact h1.2 j hj
  rw [hU]
  refine Triv.union hq hH isClosed_Icc isClosed_Icc (fun z => Function.update z i m) (by fun_prop)
    ?_ ?_ ?_ T₁ T₂
  · rintro z ⟨h1, h2⟩
    rw [update_le_iff] at h1
    refine ⟨?_, ?_⟩
    · rw [le_update_iff]; exact ⟨by linarith, fun j hj => h1.2 j hj⟩
    · rw [update_le_update_iff]; exact ⟨le_rfl, fun j hj => h2 j⟩
  · rintro z ⟨h1, h2⟩
    rw [update_le_iff] at h1
    refine ⟨?_, ?_⟩
    · rw [update_le_update_iff]; exact ⟨le_rfl, fun j hj => h1.2 j hj⟩
    · rw [update_le_iff]; exact ⟨by linarith, fun j hj => h2 j⟩
  · rintro z ⟨h1, h2⟩ ⟨h3, h4⟩
    rw [le_update_iff] at h2
    rw [update_le_iff] at h3
    rw [Function.update_eq_self_iff]
    exact le_antisymm h3.1 h2.1

lemma triv_box [T2Space Y] {q : X → Y} (hq : Continuous q)
    (hloc : ∀ y : Y, ∃ t : Bundle.Trivialization Circle q, y ∈ t.baseSet)
    {n : ℕ} {H : (Fin n → ℝ) → Y} (hH : Continuous H) (a b : Fin n → ℝ) (hab : a ≤ b) :
    Triv q H (Icc a b) := by
  choose t ht using hloc
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := Icc a b) (ι := Icc a b)
    (c := fun z => H ⁻¹' (t (H z)).baseSet) isCompact_Icc
    (fun z => (t (H z)).open_baseSet.preimage hH)
    (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, ht _⟩)
  have base : ∀ a' b', a' ≤ b' → Icc a' b' ⊆ Icc a b → (∀ j, b' j - a' j ≤ (fun _ => δ / 2) j) →
      Triv q H (Icc a' b') := by
    intro a' b' hab' hsub hL
    obtain ⟨i, hi⟩ := hball a' (hsub ⟨le_rfl, hab'⟩)
    refine Triv.of_trivialization (t (H i)) hH ?_
    rintro z ⟨h1, h2⟩
    refine hi ?_
    rw [Metric.mem_ball]
    refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity : (0:ℝ) ≤ δ / 2)).2 fun j => ?_)
      (by linarith : δ / 2 < δ)
    rw [Real.dist_eq, abs_of_nonneg (by linarith [h1 j])]
    have := hL j
    simp only at this
    linarith [h2 j]
  have step : ∀ L : ℝ, (∀ a' b', a' ≤ b' → Icc a' b' ⊆ Icc a b → (∀ j, b' j - a' j ≤ L) →
      Triv q H (Icc a' b')) → (∀ a' b', a' ≤ b' → Icc a' b' ⊆ Icc a b →
      (∀ j, b' j - a' j ≤ 2 * L) → Triv q H (Icc a' b')) := by
    intro L hP
    have key : ∀ s : Finset (Fin n), ∀ a' b', a' ≤ b' → Icc a' b' ⊆ Icc a b →
        (∀ j, b' j - a' j ≤ (fun j => if j ∈ s then 2 * L else L) j) → Triv q H (Icc a' b') := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hP
      | insert i s his ih =>
        have := triv_double hq hH (Icc a b) _ i ih
        intro a' b' h1 h2 h3
        refine this a' b' h1 h2 fun j => ?_
        have h4 := h3 j
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          simpa [his] using h4
        · rw [Function.update_of_ne hj]
          simpa [hj] using h4
    intro a' b' h1 h2 h3
    exact key Finset.univ a' b' h1 h2 (by simpa using h3)
  have all : ∀ k : ℕ, ∀ a' b', a' ≤ b' → Icc a' b' ⊆ Icc a b →
      (∀ j, b' j - a' j ≤ 2 ^ k * (δ / 2)) → Triv q H (Icc a' b') := by
    intro k
    induction k with
    | zero => simpa using base
    | succ k ih =>
      have := step _ ih
      intro a' b' h1 h2 h3
      refine this a' b' h1 h2 fun j => ?_
      have := h3 j
      rw [pow_succ] at this
      linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖b - a‖ / (δ / 2)) (by norm_num : (1:ℝ) < 2)
  refine all k a b hab le_rfl fun j => ?_
  rw [div_lt_iff₀ (by positivity)] at hk
  have := norm_le_pi_norm (b - a) j
  rw [Pi.sub_apply, Real.norm_eq_abs] at this
  linarith [le_abs_self (b j - a j)]

/-- Relative lifting for compact retracts of euclidean space. -/
lemma rlp [T2Space Y] {q : X → Y} (hq : Continuous q)
    (hloc : ∀ y : Y, ∃ t : Bundle.Trivialization Circle q, y ∈ t.baseSet)
    {n : ℕ} {K : Type} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (i : K → Fin n → ℝ) (hi : Continuous i) (π : (Fin n → ℝ) → K) (hπ : Continuous π)
    (hπi : ∀ k, π (i k) = k) (ρ : K → K) (hρ : Continuous ρ) (H : K → Y) (hH : Continuous H)
    (g : K → X) (hg : Continuous g) (hgH : ∀ k, q (g (ρ k)) = H (ρ k)) :
    ∃ G : K → X, Continuous G ∧ (∀ k, q (G k) = H k) ∧ ∀ k, ρ k = k → G k = g k := by
  have hc : IsCompact (range i) := isCompact_range hi
  obtain ⟨a, ha⟩ := hc.isBounded.bddBelow
  obtain ⟨b, hb⟩ := hc.isBounded.bddAbove
  have hm : ∀ k, i k ∈ Icc a b := fun k => ⟨ha ⟨k, rfl⟩, hb ⟨k, rfl⟩⟩
  obtain ⟨k₀⟩ := ‹Nonempty K›
  obtain ⟨θ, τ, cθ, cτ, h1, h2, h3⟩ := triv_box hq hloc (hH.comp hπ) a b
    ((hm k₀).1.trans (hm k₀).2)
  refine ⟨fun k => τ (i k, θ (i (ρ k), g (ρ k))), ?_, ?_, ?_⟩
  · refine cτ.comp_continuous (hi.prodMk ?_) (fun k => hm k)
    refine cθ.comp_continuous ((hi.comp hρ).prodMk (hg.comp hρ)) (fun k => ⟨hm _, ?_⟩)
    simp only [Function.comp_apply, hπi, hgH]
  · intro k
    simpa [hπi] using h1 (i k) (hm k) (θ (i (ρ k), g (ρ k)))
  · intro k hk
    have := h3 (i k) (hm k) (g k) (by
      simp only [Function.comp_apply, hπi]
      have := hgH k
      rw [hk] at this
      exact this.symm)
    simp only [hk]
    exact this

end triv

section cube

/-- Radial projection of a prism onto its bottom and sides. -/
noncomputable def cm {n : ℕ} (w : I × (Fin n → I)) : ℝ :=
  max ‖(fun j => 2 * (w.2 j : ℝ) - 1 : Fin n → ℝ)‖ ((2 - (w.1 : ℝ)) / 2)

lemma cm_pos {n : ℕ} (w : I × (Fin n → I)) : 0 < cm w := by
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  have := w.1.2.2
  linarith

lemma cm_cont {n : ℕ} : Continuous (cm (n := n)) := by
  unfold cm
  fun_prop

noncomputable def cr {n : ℕ} (w : I × (Fin n → I)) : I × (Fin n → I) :=
  (projIcc 0 1 zero_le_one (2 - (2 - (w.1 : ℝ)) / cm w),
    fun j => projIcc 0 1 zero_le_one ((1 + (2 * (w.2 j : ℝ) - 1) / cm w) / 2))

lemma cr_cont {n : ℕ} : Continuous (cr (n := n)) := by
  have h : ∀ w : I × (Fin n → I), cm w ≠ 0 := fun w => (cm_pos w).ne'
  have hc := cm_cont (n := n)
  unfold cr
  refine Continuous.prodMk ?_ (continuous_pi fun j => ?_)
  · refine continuous_projIcc.comp ?_
    exact continuous_const.sub ((by fun_prop : Continuous fun w : I × (Fin n → I) =>
      2 - (w.1 : ℝ)).div hc h)
  · refine continuous_projIcc.comp ?_
    exact (continuous_const.add ((by fun_prop : Continuous fun w : I × (Fin n → I) =>
      2 * (w.2 j : ℝ) - 1).div hc h)).div_const _

lemma cr_mem {n : ℕ} (w : I × (Fin n → I)) :
    (cr w).1 = 0 ∨ (cr w).2 ∈ Cube.boundary (Fin n) := by
  have hpos := cm_pos w
  rcases le_or_gt ‖(fun j => 2 * (w.2 j : ℝ) - 1 : Fin n → ℝ)‖ ((2 - (w.1 : ℝ)) / 2) with h | h
  · left
    have hm : cm w = (2 - (w.1 : ℝ)) / 2 := max_eq_right h
    refine projIcc_of_le_left zero_le_one ?_
    rw [hm]
    have : (2 - (w.1 : ℝ)) ≠ 0 := by have := w.1.2.2; linarith
    field_simp
    norm_num
  · right
    have hm : cm w = ‖(fun j => 2 * (w.2 j : ℝ) - 1 : Fin n → ℝ)‖ := max_eq_left h.le
    have hex : ∃ j, cm w ≤ |2 * (w.2 j : ℝ) - 1| := by
      by_contra hcon
      push Not at hcon
      have : ‖(fun j => 2 * (w.2 j : ℝ) - 1 : Fin n → ℝ)‖ < cm w := by
        rw [pi_norm_lt_iff hpos]
        intro j
        rw [Real.norm_eq_abs]
        exact hcon j
      linarith
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, ?_⟩
    rcases le_abs.1 hj with h1 | h1
    · right
      refine projIcc_of_right_le zero_le_one ?_
      have : 1 ≤ (2 * (w.2 j : ℝ) - 1) / cm w := by rw [le_div_iff₀ hpos]; linarith
      linarith
    · left
      refine projIcc_of_le_left zero_le_one ?_
      have : (2 * (w.2 j : ℝ) - 1) / cm w ≤ -1 := by rw [div_le_iff₀ hpos]; linarith
      linarith

lemma cr_norm {n : ℕ} (w : I × (Fin n → I)) :
    ‖(fun j => 2 * (w.2 j : ℝ) - 1 : Fin n → ℝ)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [Real.norm_eq_abs, abs_le]
  have := (w.2 j).2.1
  have := (w.2 j).2.2
  constructor <;> linarith

lemma cr_of_cm {n : ℕ} (w : I × (Fin n → I)) (h : cm w = 1) : cr w = w := by
  unfold cr
  rw [h]
  refine Prod.ext ?_ (funext fun j => ?_)
  · simp only [div_one, sub_sub_cancel]
    exact projIcc_val _ _
  · have : (1 + (2 * (w.2 j : ℝ) - 1) / 1) / 2 = (w.2 j : ℝ) := by ring
    simp only [this]
    exact projIcc_val _ _

lemma cr_bot {n : ℕ} (b : Fin n → I) : cr ((0 : I), b) = (0, b) := by
  refine cr_of_cm _ ?_
  have := cr_norm ((0 : I), b)
  unfold cm
  rw [max_eq_right]
  · simp
  · simpa using this

lemma cr_side {n : ℕ} (s : I) (b : Fin n → I) (hb : b ∈ Cube.boundary (Fin n)) :
    cr (s, b) = (s, b) := by
  refine cr_of_cm _ ?_
  have h1 := cr_norm (s, b)
  obtain ⟨j, hj⟩ := hb
  have h2 := norm_le_pi_norm (fun j => 2 * (b j : ℝ) - 1 : Fin n → ℝ) j
  have h3 : ‖2 * (b j : ℝ) - 1‖ = 1 := by
    rcases hj with hj | hj <;> rw [hj] <;> norm_num
  rw [h3] at h2
  unfold cm
  rw [max_eq_left]
  · exact le_antisymm h1 h2
  · refine le_trans ?_ h2
    have := s.2.1
    linarith

end cube

section lift

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homotopy lifting for the pair (cube, boundary). -/
lemma rel_lift [T2Space Y] {q : X → Y} (hq : Continuous q)
    (hloc : ∀ y : Y, ∃ t : Bundle.Trivialization Circle q, y ∈ t.baseSet)
    {n : ℕ} (H : I × (Fin n → I) → Y) (hH : Continuous H) (g : I × (Fin n → I) → X)
    (hg : Continuous g) (h0 : ∀ b, q (g (0, b)) = H (0, b))
    (h1 : ∀ s, ∀ b ∈ Cube.boundary (Fin n), q (g (s, b)) = H (s, b)) :
    ∃ G : I × (Fin n → I) → X, Continuous G ∧ (∀ w, q (G w) = H w) ∧
      (∀ b, G (0, b) = g (0, b)) ∧ (∀ s, ∀ b ∈ Cube.boundary (Fin n), G (s, b) = g (s, b)) := by
  obtain ⟨G, cG, a, b⟩ := rlp hq hloc (n := n + 1) (K := I × (Fin n → I))
    (fun w => Fin.cons (w.1 : ℝ) (fun j => (w.2 j : ℝ)))
    (by
      refine continuous_pi fun j => ?_
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]; fun_prop
      · simp only [Fin.cons_succ]; fun_prop)
    (fun z => (projIcc 0 1 zero_le_one (z 0), fun j => projIcc 0 1 zero_le_one (z j.succ)))
    (by
      refine Continuous.prodMk (continuous_projIcc.comp (continuous_apply _))
        (continuous_pi fun j => continuous_projIcc.comp (continuous_apply _)))
    (by
      intro w
      refine Prod.ext ?_ (funext fun j => ?_)
      · simp only [Fin.cons_zero]; exact projIcc_val _ _
      · simp only [Fin.cons_succ]; exact projIcc_val _ _)
    cr cr_cont H hH g hg (by
      intro w
      rcases cr_mem w with h | h
      · have : cr w = (0, (cr w).2) := Prod.ext h rfl
        rw [this]; exact h0 _
      · exact h1 (cr w).1 (cr w).2 h)
  exact ⟨G, cG, a, fun c => b _ (cr_bot c), fun s c hc => b _ (cr_side s c hc)⟩

end lift

section paths

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Points of one fibre are joined inside the fibre. -/
lemma fib_path {q : X → Y} (t : Bundle.Trivialization Circle q) {x x' : X}
    (hx : q x ∈ t.baseSet) (h : q x' = q x) :
    ∃ φ : Path x x', ∀ s, q (φ s) = q x := by
  obtain ⟨α, hα⟩ := Circle.exp_surjective (t x).2
  obtain ⟨β, hβ⟩ := Circle.exp_surjective (t x').2
  have hs : x ∈ t.source := by rw [t.source_eq]; exact hx
  have hs' : x' ∈ t.source := by rw [t.source_eq, mem_preimage, h]; exact hx
  refine ⟨⟨⟨fun s => t.toPartialHomeomorph.symm
    (q x, Circle.exp ((1 - (s : ℝ)) * α + (s : ℝ) * β)), ?_⟩, ?_, ?_⟩, ?_⟩
  · refine t.continuousOn_invFun.comp_continuous (by fun_prop) (fun s => ?_)
    rw [t.target_eq]
    exact ⟨hx, mem_univ _⟩
  · have := t.symm_apply_mk_proj hs
    simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, hα]
    exact this
  · have := t.symm_apply_mk_proj hs'
    simp only [Set.Icc.coe_one, sub_self, one_mul, zero_mul, zero_add, hβ]
    rw [h] at this
    exact this
  · intro s
    exact t.proj_symm_apply' hx

/-- Path lifting up to homotopy with prescribed end point. -/
lemma path_lift [T2Space Y] (q : C(X, Y))
    (hloc : ∀ y : Y, ∃ t : Bundle.Trivialization Circle q, y ∈ t.baseSet)
    {x x' : X} (η : Path (q x) (q x')) :
    ∃ ξ : Path x x', Path.Homotopic (ξ.map q.continuous) η := by
  obtain ⟨G, cG, h1, h2, -⟩ := rel_lift (n := 0) q.continuous hloc (fun w => η w.1) (by fun_prop)
    (fun _ => x) continuous_const (fun b => by simp) (fun s b hb => by
      obtain ⟨j, -⟩ := hb; exact j.elim0)
  let b₀ : Fin 0 → I := fun j => 0
  let ξ₁ : Path x (G (1, b₀)) := ⟨⟨fun s => G (s, b₀), by fun_prop⟩, h2 _, rfl⟩
  have e1 : q (G (1, b₀)) = q x' := by rw [h1]; simp
  obtain ⟨t, ht⟩ := hloc (q (G (1, b₀)))
  obtain ⟨φ, hφ⟩ := fib_path t ht e1.symm
  refine ⟨ξ₁.trans φ, ?_⟩
  have a1 : ξ₁.map q.continuous = η.cast rfl e1 := by
    ext s; exact h1 (s, b₀)
  have a2 : φ.map q.continuous = (Path.refl (q x')).cast e1 rfl := by
    ext s; simp only [Path.map_coe, Function.comp_apply, hφ, Path.cast_coe, Path.refl_apply, e1]
  rw [Path.map_trans, a1, a2]
  have : (η.cast rfl e1).trans ((Path.refl (q x')).cast e1 rfl) = η.trans (Path.refl (q x')) := by
    ext s; simp [Path.trans_apply]
  rw [this]
  exact ⟨Path.Homotopy.transRefl η⟩

/-- A loop which becomes null in the base deforms into the fibre. -/
lemma loop_deform [T2Space Y] (q : C(X, Y))
    (hloc : ∀ y : Y, ∃ t : Bundle.Trivialization Circle q, y ∈ t.baseSet)
    {x : X} (ξ : Path x x) (h : Path.Homotopic (ξ.map q.continuous) (Path.refl (q x))) :
    ∃ φ : Path (⟨x, rfl⟩ : {z : X // q z = q x}) ⟨x, rfl⟩,
      Path.Homotopic ξ (φ.map continuous_subtype_val) := by
  obtain ⟨H⟩ := h
  have b01 : ∀ b ∈ Cube.boundary (Fin 1), b 0 = 0 ∨ b 0 = 1 := by
    rintro b ⟨j, hj⟩
    rw [Subsingleton.elim (0 : Fin 1) j]; exact hj
  obtain ⟨G, cG, h1, h2, h3⟩ := rel_lift (n := 1) q.continuous hloc (fun w => H (w.1, w.2 0))
    (by fun_prop) (fun w => ξ (w.2 0)) (by fun_prop) (fun b => by simp) (fun s b hb => by
      simp only; rcases b01 b hb with h | h <;> rw [h] <;> simp)
  have m0 : ∀ t : I, (t = 0 ∨ t = 1) → (fun _ : Fin 1 => t) ∈ Cube.boundary (Fin 1) :=
    fun t ht => ⟨0, ht⟩
  refine ⟨⟨⟨fun t => ⟨G (1, fun _ => t), ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [h1]; simp
  · refine Continuous.subtype_mk ?_ _
    fun_prop
  · refine Subtype.ext ?_
    simp [h3 1 _ (m0 0 (Or.inl rfl))]
  · refine Subtype.ext ?_
    simp [h3 1 _ (m0 1 (Or.inr rfl))]
  · refine ⟨⟨⟨⟨fun w => G (w.1, fun _ => w.2), by fun_prop⟩, ?_, ?_⟩, ?_⟩⟩
    · intro t; simp [h2]
    · intro t; rfl
    · intro s t ht
      have : t = 0 ∨ t = 1 := ht
      simp only [ContinuousMap.coe_mk]
      rw [h3 s _ (m0 t this)]
      rfl

/-- A loop of the fibre that is null in the total space is null in the fibre,
when the second homotopy group of the base vanishes. -/
lemma fibre_null [T2Space Y] (q : C(X, Y))
    (hloc : ∀ y : Y, ∃ t : Bundle.Trivialization Circle q, y ∈ t.baseSet)
    {x : X} (hpi : Subsingleton (HomotopyGroup.Pi 2 Y (q x)))
    (φ : Path (⟨x, rfl⟩ : {z : X // q z = q x}) ⟨x, rfl⟩)
    (h : Path.Homotopic (φ.map continuous_subtype_val) (Path.refl x)) :
    Path.Homotopic φ (Path.refl _) := by
  obtain ⟨K⟩ := h
  have bd : ∀ b ∈ Cube.boundary (Fin 2), q (K (b 0, b 1)) = q x := by
    rintro b ⟨j, hj⟩
    fin_cases j
    · rcases hj with hj | hj
      · simp only [Fin.zero_eta] at hj
        rw [hj, K.apply_zero]
        exact (φ (b 1)).2
      · simp only [Fin.zero_eta] at hj
        rw [hj]; simp
    · rcases hj with hj | hj <;> simp only [Fin.mk_one] at hj <;> rw [hj] <;> simp
  let u : GenLoop (Fin 2) Y (q x) := ⟨⟨fun b => q (K (b 0, b 1)), by fun_prop⟩, bd⟩
  have hu : (Quotient.mk _ u : HomotopyGroup (Fin 2) Y (q x)) = Quotient.mk _ GenLoop.const :=
    hpi.elim _ _
  obtain ⟨H⟩ : GenLoop.Homotopic u GenLoop.const := Quotient.exact hu
  obtain ⟨G, cG, h1, h2, h3⟩ := rel_lift (n := 2) q.continuous hloc (fun w => H w)
    (by fun_prop) (fun w => K (w.2 0, w.2 1)) (by fun_prop) (fun b => by
      rw [H.apply_zero]; rfl) (fun s b hb => by
      rw [H.eq_fst s hb]; rfl)
  have G1 : ∀ b, q (G (1, b)) = q x := by
    intro b; rw [h1, H.apply_one]; rfl
  have m0 : ∀ s t : I, (s = 0 ∨ s = 1) → (![s, t] : Fin 2 → I) ∈ Cube.boundary (Fin 2) :=
    fun s t hs => ⟨0, hs⟩
  have m1 : ∀ s t : I, (t = 0 ∨ t = 1) → (![s, t] : Fin 2 → I) ∈ Cube.boundary (Fin 2) :=
    fun s t hs => ⟨1, hs⟩
  refine ⟨⟨⟨⟨fun w => ⟨G (1, ![w.1, w.2]), G1 _⟩, ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · refine Continuous.subtype_mk (cG.comp (continuous_const.prodMk ?_)) _
    refine continuous_pi fun j => ?_
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd
  · intro t
    refine Subtype.ext ?_
    simp [h3 1 _ (m0 0 t (Or.inl rfl))]
  · intro t
    refine Subtype.ext ?_
    simp [h3 1 _ (m0 1 t (Or.inr rfl))]
  · intro s t ht
    have : t = 0 ∨ t = 1 := ht
    refine Subtype.ext ?_
    simp only [ContinuousMap.coe_mk]
    rw [h3 1 _ (m1 s t this)]
    rcases this with rfl | rfl <;> simp

end paths

section groups

variable {X Y E B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
  [TopologicalSpace B]

/-- The class of a loop. -/
def cl {x : X} (γ : Path x x) : FundamentalGroup X x := Path.Homotopic.Quotient.mk γ

lemma cl_surj {x : X} (α : FundamentalGroup X x) : ∃ γ : Path x x, cl γ = α := by
  obtain ⟨γ⟩ := α
  exact ⟨γ, rfl⟩

lemma cl_eq {x : X} {γ γ' : Path x x} : cl γ = cl γ' ↔ Path.Homotopic γ γ' :=
  Path.Homotopic.Quotient.eq

lemma cl_one {x : X} : cl (Path.refl x) = 1 := rfl

lemma map_cl (f : C(X, Y)) {x : X} (γ : Path x x) :
    FundamentalGroup.map f x (cl γ) = cl (γ.map f.continuous) := rfl

lemma mapOfEq_cl (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (γ : Path x x) :
    FundamentalGroup.mapOfEq f h (cl γ) = cl ((γ.map f.continuous).cast h.symm h.symm) := by
  rw [FundamentalGroup.mapOfEq_apply]
  subst h
  rfl

lemma cov_lift {p : E → B} (cov : IsCoveringMap p) {e : E} {b : B} (hb : p e = b)
    (γ : Path b b) : ∃ e' : E, ∃ h' : p e' = b, ∃ Γ : Path e e',
      (Γ.map cov.continuous).cast hb.symm h'.symm = γ := by
  have h0 : γ 0 = p e := by simp [hb]
  have hl := cov.liftPath_lifts γ e h0
  refine ⟨cov.liftPath γ e h0 1, ?_, ⟨cov.liftPath γ e h0, cov.liftPath_zero γ e h0, rfl⟩, ?_⟩
  · have := congrFun hl 1
    simpa using this
  · ext s
    exact congrFun hl s

lemma cov_null {p : E → B} (cov : IsCoveringMap p) {e e' : E} {b : B} (hb : p e = b)
    (h' : p e' = b) (Γ : Path e e')
    (h : Path.Homotopic ((Γ.map cov.continuous).cast hb.symm h'.symm) (Path.refl b)) :
    ∃ he : e = e', Path.Homotopic (Γ.cast rfl he) (Path.refl e) := by
  subst hb
  have key : e = e' := by
    have h1 := cov.liftPath_apply_one_eq_of_homotopicRel h e (by simp) (by simp)
    have h2 : Γ.toContinuousMap = cov.liftPath ((Γ.map cov.continuous).cast rfl h'.symm).toContinuousMap e
        (by simp) := by
      rw [cov.eq_liftPath_iff']
      exact ⟨rfl, Γ.source⟩
    have h3 : (ContinuousMap.const I e : C(I, E)) = cov.liftPath (Path.refl (p e)).toContinuousMap e
        (by simp) := by
      rw [cov.eq_liftPath_iff']
      exact ⟨rfl, rfl⟩
    rw [← h2, ← h3] at h1
    have h4 : Γ 1 = e := h1
    rw [Γ.target] at h4
    exact h4.symm
  refine ⟨key, ?_⟩
  subst key
  exact (cov.homotopicRel_iff_comp (f₀ := (Γ.cast rfl rfl).toContinuousMap) (f₁ := (Path.refl e).toContinuousMap)
    (S := {0, 1}) ⟨0, Or.inl rfl, by simp⟩).2 h

/-- The fundamental group of a fibre of a circle bundle is infinite cyclic. -/
lemma fibre_group {q : X → Y} (t : Bundle.Trivialization Circle q) {y : Y}
    (hy : y ∈ t.baseSet) (z : {z : X // q z = y}) :
    Nonempty (Multiplicative ℤ ≃* FundamentalGroup {z : X // q z = y} z) := by
  let φ : Circle ≃ₜ {z : X // q z = y} := (t.preimageSingletonHomeomorph hy).symm
  have hc := Circle.isAddQuotientCoveringMap_exp.homeomorph_comp φ
  obtain ⟨r, hr⟩ := hc.surjective z
  have e1 := hc.fundamentalGroupEquiv (x := z) ⟨r, hr⟩
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  let e2 : ℤ ≃+ AddSubgroup.zmultiples (2 * Real.pi) :=
    AddEquiv.ofBijective (zmultiplesHom (AddSubgroup.zmultiples (2 * Real.pi))
      ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩) ⟨by
        intro m n hmn
        have := congrArg Subtype.val hmn
        simp only [zmultiplesHom_apply, AddSubgroup.coe_zsmul, zsmul_eq_mul] at this
        exact_mod_cast mul_right_cancel₀ hpi this, by
        rintro ⟨x, n, rfl⟩
        exact ⟨n, rfl⟩⟩
  exact ⟨((AddEquiv.toMultiplicative e2).trans (MulEquiv.inv' _)).trans e1.symm⟩

end groups

section main

variable {G X Y M E A D : Type} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace M] [TopologicalSpace E] [TopologicalSpace A] [TopologicalSpace D]
  [MulAction G X] [MulAction G Y] [MulAction G E]

lemma lift_prod {a : E × X → A} (ha : IsQuotientCoveringMap a G) (e : E) (x : X)
    (α : Path (a (e, x)) (a (e, x))) : ∃ g : G, ∃ e' : E, ∃ x' : X, g • e = e' ∧ g • x = x' ∧
      ∃ (h' : a (e', x') = a (e, x)) (Γ₁ : Path e e') (Γ₂ : Path x x'),
        ((Γ₁.prod Γ₂).map ha.isCoveringMap.continuous).cast rfl h'.symm = α := by
  obtain ⟨⟨e', x'⟩, h', Γ, hΓ⟩ := cov_lift ha.isCoveringMap rfl α
  obtain ⟨g, hg⟩ := ha.apply_eq_iff_mem_orbit.1 h'
  refine ⟨g, e', x', congrArg Prod.fst hg, congrArg Prod.snd hg, h', Γ.map continuous_fst,
    Γ.map continuous_snd, ?_⟩
  rw [← hΓ]
  rfl

lemma free_of {p : X → M} (hp : IsQuotientCoveringMap p G) {g : G} {x : X} (h : g • x = x) :
    g = 1 := by
  have := hp.isCancelSMul
  exact IsCancelSMul.right_cancel g 1 x (by rw [h, one_smul])

lemma loop_simply [SimplyConnectedSpace E] {e : E} (γ : Path e e) :
    Path.Homotopic γ (Path.refl e) := SimplyConnectedSpace.paths_homotopic _ _

/-- The projection of the Borel construction to the quotient is injective on loops. -/
lemma r_inj [SimplyConnectedSpace E] {p : C(X, M)} (hp : IsQuotientCoveringMap p G)
    {a : E × X → A} (ha : IsQuotientCoveringMap a G) (r : C(A, M))
    (hr : ∀ e x, r (a (e, x)) = p x) (e : E) (x : X) :
    Function.Injective (FundamentalGroup.mapOfEq r (hr e x)) := by
  rw [injective_iff_map_eq_one]
  intro α' h
  obtain ⟨α, rfl⟩ := cl_surj α'
  rw [mapOfEq_cl, ← cl_one, cl_eq] at h
  obtain ⟨g, e', x', he, hx, h', Γ₁, Γ₂, rfl⟩ := lift_prod ha e x α
  have h'' : p x' = p x := by rw [← hr e' x', h', hr]
  have e1 : ((((Γ₁.prod Γ₂).map ha.isCoveringMap.continuous).cast rfl h'.symm).map
      r.continuous).cast (hr e x).symm (hr e x).symm =
      (Γ₂.map hp.isCoveringMap.continuous).cast rfl h''.symm := by
    ext s
    simp [hr]
  rw [e1] at h
  obtain ⟨hxx, hΓ₂⟩ := cov_null hp.isCoveringMap rfl h'' Γ₂ h
  have hg : g = 1 := free_of hp (hx.trans hxx.symm)
  subst hg
  rw [one_smul] at he
  subst he
  subst hxx
  rw [← cl_one, cl_eq]
  have := (Path.Homotopic.prodHomotopy (loop_simply Γ₁).some hΓ₂.some)
  exact Path.Homotopic.map ⟨this⟩ ⟨a, ha.isCoveringMap.continuous⟩

lemma r_surj [SimplyConnectedSpace E] {p : C(X, M)} (hp : IsQuotientCoveringMap p G)
    {a : E × X → A} (ha : IsQuotientCoveringMap a G) (r : C(A, M))
    (hr : ∀ e x, r (a (e, x)) = p x) (e : E) (x : X) :
    Function.Surjective (FundamentalGroup.mapOfEq r (hr e x)) := by
  intro γ'
  obtain ⟨γ, rfl⟩ := cl_surj γ'
  obtain ⟨x', h', Γ, hΓ⟩ := cov_lift hp.isCoveringMap rfl γ
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 h'
  let ε : Path e (g • e) := PathConnectedSpace.somePath _ _
  have h2 : a (g • e, x') = a (e, x) := ha.apply_eq_iff_mem_orbit.2 ⟨g, Prod.ext rfl hg⟩
  refine ⟨cl (((ε.prod Γ).map ha.isCoveringMap.continuous).cast rfl h2.symm), ?_⟩
  rw [mapOfEq_cl, ← hΓ]
  congr 1
  ext s
  simp [hr]

lemma f_surj [SimplyConnectedSpace E] [T2Space Y] {q : C(X, Y)}
    (hq : ∀ g : G, ∀ x : X, q (g • x) = g • q x)
    (hloc : ∀ y : Y, ∃ t : Bundle.Trivialization Circle q, y ∈ t.baseSet)
    {a : E × X → A} (ha : IsQuotientCoveringMap a G)
    {d : E × Y → D} (hd : IsQuotientCoveringMap d G) (BQ : C(A, D))
    (hBQ : ∀ e x, BQ (a (e, x)) = d (e, q x)) (e : E) (x : X) :
    Function.Surjective (FundamentalGroup.mapOfEq BQ (hBQ e x)) := by
  intro δ'
  obtain ⟨δ, rfl⟩ := cl_surj δ'
  obtain ⟨g, e', y', he, hy, h', Γ₁, Γ₂, rfl⟩ := lift_prod hd e (q x) δ
  subst he
  rw [← hq] at hy
  subst hy
  obtain ⟨ξ, hξ⟩ := path_lift q hloc Γ₂
  have h2 : a (g • e, g • x) = a (e, x) := ha.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  refine ⟨cl (((Γ₁.prod ξ).map ha.isCoveringMap.continuous).cast rfl h2.symm), ?_⟩
  rw [mapOfEq_cl, cl_eq]
  have e1 : ((((Γ₁.prod ξ).map ha.isCoveringMap.continuous).cast rfl h2.symm).map
      BQ.continuous).cast (hBQ e x).symm (hBQ e x).symm =
      ((Γ₁.prod (ξ.map q.continuous)).map hd.isCoveringMap.continuous).cast rfl h'.symm := by
    ext s
    simp [hBQ]
  rw [e1]
  obtain ⟨K⟩ := Path.Homotopic.map
    ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.refl Γ₁) hξ.some⟩
    ⟨d, hd.isCoveringMap.continuous⟩
  exact ⟨K.cast rfl rfl⟩

lemma ker_f [SimplyConnectedSpace E] [T2Space Y] {q : C(X, Y)} {p : C(X, M)}
    (hp : IsQuotientCoveringMap p G)
    (hloc : ∀ y : Y, ∃ t : Bundle.Trivialization Circle q, y ∈ t.baseSet)
    {BG : Type} [TopologicalSpace BG] {u : E → BG} (hu : IsQuotientCoveringMap u G)
    {a : E × X → A} (ha : IsQuotientCoveringMap a G)
    {d : E × Y → D} (hd : IsQuotientCoveringMap d G) (BQ : C(A, D)) (r : C(A, M))
    (hBQ : ∀ e x, BQ (a (e, x)) = d (e, q x)) (hr : ∀ e x, r (a (e, x)) = p x)
    (e : E) (x : X) (i : C({z : X // q z = q x}, M)) (hi : ∀ z, i z = p z.1)
    (hix : i ⟨x, rfl⟩ = p x)
    (α : FundamentalGroup A (a (e, x))) :
    FundamentalGroup.mapOfEq BQ (hBQ e x) α = 1 ↔
      ∃ φ : FundamentalGroup {z : X // q z = q x} ⟨x, rfl⟩,
        FundamentalGroup.mapOfEq i hix φ = FundamentalGroup.mapOfEq r (hr e x) α := by
  constructor
  · intro h
    obtain ⟨α, rfl⟩ := cl_surj α
    rw [mapOfEq_cl, ← cl_one, cl_eq] at h
    obtain ⟨g, e', x', he, hx, h', Γ₁, Γ₂, rfl⟩ := lift_prod ha e x α
    have h'' : d (e', q x') = d (e, q x) := by rw [← hBQ e' x', h', hBQ]
    have e1 : ((((Γ₁.prod Γ₂).map ha.isCoveringMap.continuous).cast rfl h'.symm).map
        BQ.continuous).cast (hBQ e x).symm (hBQ e x).symm =
        ((Γ₁.prod (Γ₂.map q.continuous)).map hd.isCoveringMap.continuous).cast rfl h''.symm := by
      ext s
      simp [hBQ]
    rw [e1] at h
    obtain ⟨hee, hΓ⟩ := cov_null hd.isCoveringMap rfl h'' _ h
    have hee1 : e = e' := congrArg Prod.fst hee
    have hg : g = 1 := free_of hu (he.trans hee1.symm)
    subst hg
    rw [one_smul] at he hx
    subst he
    subst hx
    have h3 : Path.Homotopic (Γ₂.map q.continuous) (Path.refl (q x)) :=
      Path.Homotopic.map hΓ ⟨Prod.snd, continuous_snd⟩
    obtain ⟨φ, hφ⟩ := loop_deform q hloc Γ₂ h3
    refine ⟨cl φ, ?_⟩
    rw [mapOfEq_cl, mapOfEq_cl, cl_eq]
    have e2 : (φ.map i.continuous).cast hix.symm hix.symm =
        (φ.map continuous_subtype_val).map p.continuous := by
      ext s
      simp [hi]
    have e3 : ((((Γ₁.prod Γ₂).map ha.isCoveringMap.continuous).cast rfl h'.symm).map
        r.continuous).cast (hr e x).symm (hr e x).symm = Γ₂.map p.continuous := by
      ext s
      simp [hr]
    rw [e2, e3]
    exact Path.Homotopic.map hφ.symm p
  · rintro ⟨φ', h⟩
    obtain ⟨φ, rfl⟩ := cl_surj φ'
    have h1 : α = cl (((Path.refl e).prod (φ.map continuous_subtype_val)).map
        ha.isCoveringMap.continuous) := by
      apply r_inj hp ha r hr e x
      rw [← h, mapOfEq_cl, mapOfEq_cl]
      congr 1
      ext s
      simp [hi, hr]
    rw [h1, mapOfEq_cl, ← cl_one]
    congr 1
    ext s
    have := (φ s).2
    simp [hBQ, this]

lemma j_inj [T2Space Y] {q : C(X, Y)} {p : C(X, M)}
    (hp : IsQuotientCoveringMap p G)
    (hloc : ∀ y : Y, ∃ t : Bundle.Trivialization Circle q, y ∈ t.baseSet)
    (x : X) (hpi : Subsingleton (HomotopyGroup.Pi 2 Y (q x)))
    (i : C({z : X // q z = q x}, M)) (hi : ∀ z, i z = p z.1)
    (hix : i ⟨x, rfl⟩ = p x) :
    Function.Injective (FundamentalGroup.mapOfEq i hix) := by
  rw [injective_iff_map_eq_one]
  intro φ' h
  obtain ⟨φ, rfl⟩ := cl_surj φ'
  rw [mapOfEq_cl, ← cl_one, cl_eq] at h
  have e2 : (φ.map i.continuous).cast hix.symm hix.symm =
      ((φ.map continuous_subtype_val).map hp.isCoveringMap.continuous).cast rfl rfl := by
    ext s
    simp [hi]
  rw [e2] at h
  obtain ⟨_, h3⟩ := cov_null hp.isCoveringMap rfl rfl _ h
  rw [← cl_one, cl_eq]
  exact fibre_null q hloc hpi φ h3

lemma mapOfEq_rfl' (f : C(X, Y)) (x : X) :
    FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x := by
  ext α
  obtain ⟨γ, rfl⟩ := cl_surj α
  rw [mapOfEq_cl]
  rfl

end main

end OMA.Aux423739

theorem OMA.solution : type_of% @OMA.S_mo_423739.main := by
  intro G _ X Y M _ _ _ _ _ _ _ _ _ _ q p hp hq hloc hpi E BG A D _ _ _ _ _ _ u a d hu ha hd
    BQ r hBQ hr e x _ _
  intro F i j f
  have hj : j = FundamentalGroup.mapOfEq i (rfl : i ⟨x, rfl⟩ = p x) :=
    (OMA.Aux423739.mapOfEq_rfl' i (⟨x, rfl⟩ : F)).symm
  obtain ⟨t, ht⟩ := hloc (q x)
  obtain ⟨s⟩ := OMA.Aux423739.fibre_group t ht (⟨x, rfl⟩ : {z : X // q z = q x})
  let c : FundamentalGroup A (a (e, x)) ≃* FundamentalGroup M (p x) :=
    MulEquiv.ofBijective (FundamentalGroup.mapOfEq r (hr e x))
      ⟨OMA.Aux423739.r_inj hp ha r hr e x, OMA.Aux423739.r_surj hp ha r hr e x⟩
  refine ⟨c, fun γ => rfl, s, ?_, ?_, OMA.Aux423739.f_surj hq hloc ha hd BQ hBQ e x⟩
  · rw [hj]
    exact (OMA.Aux423739.j_inj hp hloc x (hpi _) i (fun _ => rfl) rfl).comp s.injective
  · intro α
    refine (OMA.Aux423739.ker_f hp hloc hu ha hd BQ r hBQ hr e x i (fun _ => rfl) rfl α).trans ?_
    constructor
    · rintro ⟨φ, hφ⟩
      refine ⟨s.symm φ, ?_⟩
      change c.symm (j (s (s.symm φ))) = α
      rw [s.apply_symm_apply, MulEquiv.symm_apply_eq, hj, hφ]
      rfl
    · rintro ⟨n, hn⟩
      refine ⟨s n, ?_⟩
      change c.symm (j (s n)) = α at hn
      rw [MulEquiv.symm_apply_eq, hj] at hn
      exact hn
