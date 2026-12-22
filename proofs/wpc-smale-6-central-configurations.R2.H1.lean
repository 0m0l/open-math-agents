import OMAReductions.R_wpc_smale_6_central_configurations_R2

-- Step wpc-smale-6-central-configurations.R2.H1: hypothesis H1 of reduction wpc-smale-6-central-configurations.R2
-- Credit: @rongou (building on reduction R2 by @perturbedmuffin, the Cohen-Hormander / Thom-lemma
-- Tarski-Seidenberg projection engine by @zaileron in merged proofs/mo-249414.lean, and the polynomial
-- encoding of central configurations noted by @chenran818, @gabrielmontufar, and @joce)

/-!
# Interval projection of planar central-configuration edge ratios (`wpc-smale-6-central-configurations.R2.H1`)

We prove that for every `n : ℕ`, positive masses `m : Fin n → ℝ`, distinct reference bodies `x ≠ y`,
and indices `i, j : Fin n`, if the normalized edge-ratio set
`S = {t | ∃ q, IsCentralConfiguration m q ∧ ‖q i - q j‖ / ‖q x - q y‖ = t}`
is infinite, then `S` contains a nonempty open interval `Set.Ioo l r`.

1. **Semialgebraic sets and Tarski-Seidenberg projection (`SAK` and `proj`):**
   Using Thom's lemma on derivative-closed families of real polynomials and pseudo-remainder
   induction (Cohen-Hormander quantifier elimination), the class `SAK` of sets defined by sign
   conditions on finitely many polynomials is closed under Boolean operations, variable renaming,
   and existential projection over any finite family of real variables.
2. **One-dimensional interval property (`exists_Ioo_subset_of_SAK_infinite`):**
   Any infinite semialgebraic subset `S ⊆ ℝ` contains a point `t₀` outside the finite union of zero
   sets of the defining nonzero univariate polynomials; local sign constancy gives an open interval
   `(t₀ - ε, t₀ + ε) ⊆ S`.
3. **Polynomial encoding of planar central configurations:**
   For `i = j`, `S ⊆ {0}` is finite. For `i ≠ j`, writing `q a = (u a, v a)` and introducing
   auxiliary variables `d a b > 0` (`d a b ^ 2 = |q a - q b|^2`), reciprocals `r a b`
   (`r a b * d a b = 1`), and central multiplier `l` represents `S` as the projection of a finite
   polynomial sign system, so `proj` and `exists_Ioo_subset_of_SAK_infinite` conclude.
-/

namespace Smale6R2H1

open Filter Topology Set Polynomial OMA.S_wpc_smale_6_central_configurations

/- ### Part 1: Semialgebraic sets over a coefficient ring and Tarski-Seidenberg projection -/

private def SAK {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ) (S : Set (V → ℝ)) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (p : κ → MvPolynomial V K) (W : Set (κ → SignType)),
    S = {y | (fun j => SignType.sign (MvPolynomial.eval₂ f y (p j))) ∈ W}

private lemma SAK.of_signs {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ}
    {κ : Type} [Fintype κ] (p : κ → MvPolynomial V K) (W : Set (κ → SignType)) :
    SAK f {y | (fun j => SignType.sign (MvPolynomial.eval₂ f y (p j))) ∈ W} :=
  ⟨κ, inferInstance, p, W, rfl⟩

private lemma SAK.compl {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ}
    {S : Set (V → ℝ)} (h : SAK f S) : SAK f Sᶜ := by
  obtain ⟨κ, _, p, W, rfl⟩ := h
  exact ⟨κ, inferInstance, p, Wᶜ, by ext y; simp⟩

private lemma SAK.inter {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ}
    {S T : Set (V → ℝ)} (hS : SAK f S) (hT : SAK f T) : SAK f (S ∩ T) := by
  obtain ⟨κ, _, p, W, rfl⟩ := hS
  obtain ⟨κ', _, p', W', rfl⟩ := hT
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim p p',
    {v | (fun j => v (Sum.inl j)) ∈ W ∧ (fun j => v (Sum.inr j)) ∈ W'}, ?_⟩
  ext y; simp

private lemma SAK.union {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ}
    {S T : Set (V → ℝ)} (hS : SAK f S) (hT : SAK f T) : SAK f (S ∪ T) := by
  obtain ⟨κ, _, p, W, rfl⟩ := hS
  obtain ⟨κ', _, p', W', rfl⟩ := hT
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim p p',
    {v | (fun j => v (Sum.inl j)) ∈ W ∨ (fun j => v (Sum.inr j)) ∈ W'}, ?_⟩
  ext y; simp

private lemma SAK.empty {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ} :
    SAK f (∅ : Set (V → ℝ)) :=
  ⟨Empty, inferInstance, Empty.elim, ∅, by ext; simp⟩

private lemma SAK.iUnion {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ}
    {ι : Type} [Finite ι] {S : ι → Set (V → ℝ)} (h : ∀ i, SAK f (S i)) :
    SAK f (⋃ i, S i) := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, SAK f (⋃ i ∈ s, S i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using SAK.empty
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert]
      exact (h a).union ih
  simpa using key Finset.univ

private lemma SAK.iInter {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ}
    {ι : Type} [Finite ι] {S : ι → Set (V → ℝ)} (h : ∀ i, SAK f (S i)) :
    SAK f (⋂ i, S i) := by
  have : (⋂ i, S i) = (⋃ i, (S i)ᶜ)ᶜ := by simp
  rw [this]
  exact (SAK.iUnion fun i => (h i).compl).compl

private lemma SAK.of_fibers {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ}
    {β : Type} [Finite β] (g : (V → ℝ) → β) (hg : ∀ b, SAK f {y | g y = b})
    (S : Set (V → ℝ)) (hS : ∀ y₁ y₂, g y₁ = g y₂ → y₁ ∈ S → y₂ ∈ S) : SAK f S := by
  classical
  have key : S = ⋃ b : β, (if ∃ y ∈ S, g y = b then {y | g y = b} else ∅) := by
    ext y
    simp only [mem_iUnion]
    constructor
    · intro hy
      exact ⟨g y, by rw [if_pos ⟨y, hy, rfl⟩]; rfl⟩
    · rintro ⟨b, hb⟩
      split_ifs at hb with h
      · obtain ⟨y', hy', rfl⟩ := h
        exact hS y' y hb.symm hy'
      · simp at hb
  rw [key]
  exact SAK.iUnion fun b => by split_ifs; exacts [hg b, SAK.empty]

private lemma ev_nhds_sign {Q : ℝ[X]} {c : ℝ} (h : Q.eval c ≠ 0) :
    ∀ᶠ t in 𝓝 c, SignType.sign (Q.eval t) = SignType.sign (Q.eval c) := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [(Q.continuous.tendsto c).eventually_lt_const h] with t ht
    rw [sign_neg ht, sign_neg h]
  · filter_upwards [(Q.continuous.tendsto c).eventually_const_lt h] with t ht
    rw [sign_pos ht, sign_pos h]

private lemma rs_deriv {Q : ℝ[X]} {c : ℝ} {s : SignType} (h0 : Q.eval c = 0)
    (h : ∀ᶠ t in 𝓝[>] c, SignType.sign (Q.derivative.eval t) = s) :
    ∀ᶠ t in 𝓝[>] c, SignType.sign (Q.eval t) = s := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsGT hu] with t ht
  obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope (fun x => Q.eval x) ht.1
    Q.continuous.continuousOn Q.differentiable.differentiableOn
  rw [Polynomial.deriv, h0, sub_zero] at hd
  have hξs : SignType.sign (Q.derivative.eval ξ) = s := hsub ⟨hξ.1, hξ.2.trans ht.2⟩
  have htc : 0 < t - c := sub_pos.mpr ht.1
  have : Q.eval t = Q.derivative.eval ξ * (t - c) := by rw [hd, div_mul_cancel₀ _ htc.ne']
  rw [this, sign_mul, hξs, sign_pos htc, mul_one]

private lemma ls_deriv {Q : ℝ[X]} {c : ℝ} {s : SignType} (h0 : Q.eval c = 0)
    (h : ∀ᶠ t in 𝓝[<] c, SignType.sign (Q.derivative.eval t) = s) :
    ∀ᶠ t in 𝓝[<] c, SignType.sign (Q.eval t) = -s := by
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsLT hl] with t ht
  obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope (fun x => Q.eval x) ht.2
    Q.continuous.continuousOn Q.differentiable.differentiableOn
  rw [Polynomial.deriv, h0, zero_sub] at hd
  have hξs : SignType.sign (Q.derivative.eval ξ) = s := hsub ⟨ht.1.trans hξ.1, hξ.2⟩
  have htc : 0 < c - t := sub_pos.mpr ht.2
  have : Q.eval t = -(Q.derivative.eval ξ * (c - t)) := by
    rw [hd, neg_div, neg_mul, div_mul_cancel₀ _ htc.ne', neg_neg]
  rw [this, Left.sign_neg, sign_mul, hξs, sign_pos htc, mul_one]

private lemma rs_transfer {ι : Type} (G₁ G₂ : ι → ℝ[X]) (d : ι → ι)
    (hd₁ : ∀ i, G₁ (d i) = derivative (G₁ i)) (hd₂ : ∀ i, G₂ (d i) = derivative (G₂ i))
    (hz : ∀ i, G₁ i = 0 → G₂ i = 0) {c₁ c₂ : ℝ}
    (hc : ∀ i, SignType.sign ((G₁ i).eval c₁) = SignType.sign ((G₂ i).eval c₂)) (i : ι) :
    ∃ s, (∀ᶠ t in 𝓝[>] c₁, SignType.sign ((G₁ i).eval t) = s) ∧
      (∀ᶠ t in 𝓝[>] c₂, SignType.sign ((G₂ i).eval t) = s) := by
  induction' hN : (G₁ i).natDegree using Nat.strong_induction_on with N ih generalizing i
  by_cases h1 : (G₁ i).eval c₁ = 0
  · by_cases hG : G₁ i = 0
    · refine ⟨0, Eventually.of_forall fun t => by simp [hG],
        Eventually.of_forall fun t => by simp [hz i hG]⟩
    · have hN0 : N ≠ 0 := by
        rintro rfl
        apply hG
        rw [eq_C_of_natDegree_eq_zero hN] at h1 ⊢
        simp only [eval_C] at h1
        simp [h1]
      have hlt : (G₁ (d i)).natDegree < N := by
        rw [hd₁, ← hN]; exact natDegree_derivative_lt (by rw [hN]; exact hN0)
      obtain ⟨s, hs₁, hs₂⟩ := ih _ hlt (d i) rfl
      have h2 : (G₂ i).eval c₂ = 0 := by
        have := hc i
        rw [h1, sign_zero] at this
        exact sign_eq_zero_iff.mp this.symm
      exact ⟨s, rs_deriv h1 (by rw [← hd₁]; exact hs₁), rs_deriv h2 (by rw [← hd₂]; exact hs₂)⟩
  · have h2 : (G₂ i).eval c₂ ≠ 0 := fun h => h1 (sign_eq_zero_iff.mp (by rw [hc i, h, sign_zero]))
    refine ⟨_, (ev_nhds_sign h1).filter_mono nhdsWithin_le_nhds, ?_⟩
    rw [hc i]
    exact (ev_nhds_sign h2).filter_mono nhdsWithin_le_nhds

private lemma ls_transfer {ι : Type} (G₁ G₂ : ι → ℝ[X]) (d : ι → ι)
    (hd₁ : ∀ i, G₁ (d i) = derivative (G₁ i)) (hd₂ : ∀ i, G₂ (d i) = derivative (G₂ i))
    (hz : ∀ i, G₁ i = 0 → G₂ i = 0) {c₁ c₂ : ℝ}
    (hc : ∀ i, SignType.sign ((G₁ i).eval c₁) = SignType.sign ((G₂ i).eval c₂)) (i : ι) :
    ∃ s, (∀ᶠ t in 𝓝[<] c₁, SignType.sign ((G₁ i).eval t) = s) ∧
      (∀ᶠ t in 𝓝[<] c₂, SignType.sign ((G₂ i).eval t) = s) := by
  induction' hN : (G₁ i).natDegree using Nat.strong_induction_on with N ih generalizing i
  by_cases h1 : (G₁ i).eval c₁ = 0
  · by_cases hG : G₁ i = 0
    · refine ⟨0, Eventually.of_forall fun t => by simp [hG],
        Eventually.of_forall fun t => by simp [hz i hG]⟩
    · have hN0 : N ≠ 0 := by
        rintro rfl
        apply hG
        rw [eq_C_of_natDegree_eq_zero hN] at h1 ⊢
        simp only [eval_C] at h1
        simp [h1]
      have hlt : (G₁ (d i)).natDegree < N := by
        rw [hd₁, ← hN]; exact natDegree_derivative_lt (by rw [hN]; exact hN0)
      obtain ⟨s, hs₁, hs₂⟩ := ih _ hlt (d i) rfl
      have h2 : (G₂ i).eval c₂ = 0 := by
        have := hc i
        rw [h1, sign_zero] at this
        exact sign_eq_zero_iff.mp this.symm
      exact ⟨-s, ls_deriv h1 (by rw [← hd₁]; exact hs₁), ls_deriv h2 (by rw [← hd₂]; exact hs₂)⟩
  · have h2 : (G₂ i).eval c₂ ≠ 0 := fun h => h1 (sign_eq_zero_iff.mp (by rw [hc i, h, sign_zero]))
    refine ⟨_, (ev_nhds_sign h1).filter_mono nhdsWithin_le_nhds, ?_⟩
    rw [hc i]
    exact (ev_nhds_sign h2).filter_mono nhdsWithin_le_nhds

private lemma deriv_zero_of_Icc {Q : ℝ[X]} {a b : ℝ} (hab : a < b) (h : ∀ x ∈ Icc a b, Q.eval x = 0) :
    Q = 0 := by
  apply eq_zero_of_infinite_isRoot
  exact (Set.Icc_infinite hab).mono fun x hx => h x hx

private lemma strictMonoOn_of_sign {Q : ℝ[X]} {a b : ℝ}
    (h : ∀ x ∈ Icc a b, SignType.sign (Q.derivative.eval x) = 1) :
    StrictMonoOn (fun x => Q.eval x) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) Q.continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [Polynomial.deriv]
  exact sign_eq_one_iff.mp (h x (Ioo_subset_Icc_self hx))

private lemma strictAntiOn_of_sign {Q : ℝ[X]} {a b : ℝ}
    (h : ∀ x ∈ Icc a b, SignType.sign (Q.derivative.eval x) = -1) :
    StrictAntiOn (fun x => Q.eval x) (Icc a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc a b) Q.continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [Polynomial.deriv]
  exact sign_eq_neg_one_iff.mp (h x (Ioo_subset_Icc_self hx))

private lemma signType_cases (e : SignType) : e = 0 ∨ e = 1 ∨ e = -1 := by
  cases e <;> simp

private lemma cell_convex {ι : Type} (G : ι → ℝ[X]) (d : ι → ι) (hd : ∀ i, G (d i) = derivative (G i))
    {a b : ℝ} (hab : ∀ i, SignType.sign ((G i).eval a) = SignType.sign ((G i).eval b)) (i : ι) :
    ∀ t ∈ Icc a b, SignType.sign ((G i).eval t) = SignType.sign ((G i).eval a) := by
  induction' hN : (G i).natDegree using Nat.strong_induction_on with N ih generalizing i
  intro t ht
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [eq_C_of_natDegree_eq_zero hN]; simp
  have hlt : (G (d i)).natDegree < N := by
    rw [hd, ← hN]; exact natDegree_derivative_lt (by rw [hN]; exact hN0)
  have hD : ∀ x ∈ Icc a b, SignType.sign ((derivative (G i)).eval x) =
      SignType.sign ((derivative (G i)).eval a) := by
    rw [← hd]; exact ih _ hlt (d i) rfl
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with hab' | hab'
  · have : t = a := le_antisymm (hab' ▸ ht.2) ht.1
    rw [this]
  have ha : a ∈ Icc a b := ⟨le_rfl, hab'.le⟩
  have hb : b ∈ Icc a b := ⟨hab'.le, le_rfl⟩
  have hs := hab i
  rcases signType_cases (SignType.sign ((derivative (G i)).eval a)) with he | he | he
  · exfalso
    have h0 : derivative (G i) = 0 := deriv_zero_of_Icc hab' fun x hx => by
      have := hD x hx; rw [he, sign_eq_zero_iff] at this; exact this
    rw [derivative_eq_zero] at h0
    exact hN0 (hN ▸ h0)
  · have hmono := strictMonoOn_of_sign (Q := G i) fun x hx => (hD x hx).trans he
    have h1 : (G i).eval a ≤ (G i).eval t := hmono.monotoneOn ha ht ht.1
    have h2 : (G i).eval t ≤ (G i).eval b := hmono.monotoneOn ht hb ht.2
    have h3 : (G i).eval a < (G i).eval b := hmono ha hb hab'
    rcases lt_trichotomy ((G i).eval a) 0 with h | h | h
    · rw [sign_neg h] at hs ⊢
      exact sign_neg (h2.trans_lt (sign_eq_neg_one_iff.mp hs.symm))
    · rw [h, sign_zero] at hs
      have := sign_eq_zero_iff.mp hs.symm
      linarith
    · rw [sign_pos h]; exact sign_pos (h.trans_le h1)
  · have hanti := strictAntiOn_of_sign (Q := G i) fun x hx => (hD x hx).trans he
    have h1 : (G i).eval t ≤ (G i).eval a := hanti.antitoneOn ha ht ht.1
    have h2 : (G i).eval b ≤ (G i).eval t := hanti.antitoneOn ht hb ht.2
    have h3 : (G i).eval b < (G i).eval a := hanti ha hb hab'
    rcases lt_trichotomy ((G i).eval a) 0 with h | h | h
    · rw [sign_neg h]; exact sign_neg (h1.trans_lt h)
    · rw [h, sign_zero] at hs
      have := sign_eq_zero_iff.mp hs.symm
      linarith
    · rw [sign_pos h] at hs ⊢
      exact sign_pos ((sign_eq_one_iff.mp hs.symm).trans_le h2)

private def Cell {ι : Type} (G : ι → ℝ[X]) (τ : ι → SignType) : Set ℝ :=
  {t | ∀ i, SignType.sign ((G i).eval t) = τ i}

private lemma cell_conn {ι : Type} (G : ι → ℝ[X]) (d : ι → ι) (hd : ∀ i, G (d i) = derivative (G i))
    (τ : ι → SignType) :
    ∀ s ∈ Cell G τ, ∀ u ∈ Cell G τ, ∀ t, s ≤ t → t ≤ u → t ∈ Cell G τ := by
  intro s hs u hu t hst htu i
  rw [cell_convex G d hd (fun j => by rw [hs j, hu j]) i t ⟨hst, htu⟩]
  exact hs i

private lemma ev_atTop (Q : ℝ[X]) :
    ∀ᶠ t in atTop, SignType.sign (Q.eval t) = SignType.sign Q.leadingCoeff := by
  rcases eq_or_ne Q.natDegree 0 with h | h
  · rw [eq_C_of_natDegree_eq_zero h]; simp
  have hQ : Q ≠ 0 := by rintro rfl; simp at h
  have hdeg : 0 < Q.degree := by
    rw [degree_eq_natDegree hQ]; exact_mod_cast Nat.pos_of_ne_zero h
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hQ) with hl | hl
  · filter_upwards [(Q.tendsto_atBot_of_leadingCoeff_nonpos hdeg hl.le).eventually_lt_atBot 0]
      with t ht
    rw [sign_neg ht, sign_neg hl]
  · filter_upwards [(Q.tendsto_atTop_of_leadingCoeff_nonneg hdeg hl.le).eventually_gt_atTop 0]
      with t ht
    rw [sign_pos ht, sign_pos hl]

private lemma ev_atBot (Q : ℝ[X]) :
    ∀ᶠ t in atBot, SignType.sign (Q.eval t) = SignType.sign (Q.comp (-X)).leadingCoeff := by
  filter_upwards [tendsto_neg_atBot_atTop.eventually (ev_atTop (Q.comp (-X)))] with t ht
  simpa using ht

private lemma lc_comp_negX (Q : ℝ[X]) :
    (Q.comp (-X)).leadingCoeff = Q.leadingCoeff * (-1) ^ Q.natDegree := by
  rw [leadingCoeff_comp (by simp)]
  simp

private lemma atTop_transfer {Q₁ Q₂ : ℝ[X]}
    (h : SignType.sign Q₁.leadingCoeff = SignType.sign Q₂.leadingCoeff) :
    ∃ s, (∀ᶠ t in atTop, SignType.sign (Q₁.eval t) = s) ∧
      (∀ᶠ t in atTop, SignType.sign (Q₂.eval t) = s) :=
  ⟨_, ev_atTop Q₁, h ▸ ev_atTop Q₂⟩

private lemma atBot_transfer {Q₁ Q₂ : ℝ[X]} (hd : Q₁.natDegree = Q₂.natDegree)
    (h : SignType.sign Q₁.leadingCoeff = SignType.sign Q₂.leadingCoeff) :
    ∃ s, (∀ᶠ t in atBot, SignType.sign (Q₁.eval t) = s) ∧
      (∀ᶠ t in atBot, SignType.sign (Q₂.eval t) = s) := by
  refine ⟨_, ev_atBot Q₁, ?_⟩
  rw [lc_comp_negX, sign_mul, h, hd, ← sign_mul, ← lc_comp_negX]
  exact ev_atBot Q₂

private def LeftEnd (J : Set ℝ) (P : ℝ[X]) (a : SignType) : Prop :=
  ∃ s₀ ∈ J, ∀ s ∈ J, s ≤ s₀ → SignType.sign (P.eval s) = a

private def RightEnd (J : Set ℝ) (P : ℝ[X]) (b : SignType) : Prop :=
  ∃ u₀ ∈ J, ∀ u ∈ J, u₀ ≤ u → SignType.sign (P.eval u) = b

private lemma mono_analysis {J : Set ℝ} (hJ : ∀ s ∈ J, ∀ u ∈ J, ∀ t, s ≤ t → t ≤ u → t ∈ J)
    {P : ℝ[X]} {e : SignType} (hP' : ∀ t ∈ J, SignType.sign (P.derivative.eval t) = e)
    {a b : SignType} (ha : LeftEnd J P a) (hb : RightEnd J P b) {t : ℝ} (ht : t ∈ J) :
    SignType.sign (P.eval t) = a ∨ SignType.sign (P.eval t) = b ∨
      (SignType.sign (P.eval t) = 0 ∧ a = -1 ∧ b = 1) ∨
      (SignType.sign (P.eval t) = 0 ∧ a = 1 ∧ b = -1) := by
  obtain ⟨s₀, hs₀, hs⟩ := ha
  obtain ⟨u₀, hu₀, hu⟩ := hb
  by_cases h1 : t ≤ s₀
  · exact Or.inl (hs t ht h1)
  by_cases h2 : u₀ ≤ t
  · exact Or.inr (Or.inl (hu t ht h2))
  push Not at h1 h2
  have hsu : s₀ < u₀ := h1.trans h2
  have hIcc : ∀ x ∈ Icc s₀ u₀, SignType.sign (P.derivative.eval x) = e :=
    fun x hx => hP' x (hJ s₀ hs₀ u₀ hu₀ x hx.1 hx.2)
  have hsa := hs s₀ hs₀ le_rfl
  have hub := hu u₀ hu₀ le_rfl
  have hsm : s₀ ∈ Icc s₀ u₀ := ⟨le_rfl, hsu.le⟩
  have hum : u₀ ∈ Icc s₀ u₀ := ⟨hsu.le, le_rfl⟩
  have htm : t ∈ Icc s₀ u₀ := ⟨h1.le, h2.le⟩
  rcases signType_cases e with he | he | he
  · have h0 : derivative P = 0 := deriv_zero_of_Icc hsu fun x hx => by
      have := hIcc x hx; rw [he, sign_eq_zero_iff] at this; exact this
    rw [eq_C_of_derivative_eq_zero h0] at hsa ⊢
    left
    simpa using hsa
  · have hmono := strictMonoOn_of_sign (Q := P) fun x hx => (hIcc x hx).trans he
    have hst : P.eval s₀ < P.eval t := hmono hsm htm h1
    have htu : P.eval t < P.eval u₀ := hmono htm hum h2
    rcases lt_trichotomy (P.eval t) 0 with h | h | h
    · left; rw [← hsa, sign_neg h, sign_neg (hst.trans h)]
    · right; right; left
      refine ⟨by rw [h, sign_zero], ?_, ?_⟩
      · rw [← hsa, sign_neg (h ▸ hst)]
      · rw [← hub, sign_pos (h ▸ htu)]
    · right; left; rw [← hub, sign_pos h, sign_pos (h.trans htu)]
  · have hanti := strictAntiOn_of_sign (Q := P) fun x hx => (hIcc x hx).trans he
    have hst : P.eval t < P.eval s₀ := hanti hsm htm h1
    have htu : P.eval u₀ < P.eval t := hanti htm hum h2
    rcases lt_trichotomy (P.eval t) 0 with h | h | h
    · right; left; rw [← hub, sign_neg h, sign_neg (htu.trans h)]
    · right; right; right
      refine ⟨by rw [h, sign_zero], ?_, ?_⟩
      · rw [← hsa, sign_pos (h ▸ hst)]
      · rw [← hub, sign_neg (h ▸ htu)]
    · left; rw [← hsa, sign_pos h, sign_pos (h.trans hst)]

private lemma realize {J : Set ℝ} (hJ : ∀ s ∈ J, ∀ u ∈ J, ∀ t, s ≤ t → t ≤ u → t ∈ J)
    {P : ℝ[X]} {a b σ : SignType} (ha : LeftEnd J P a) (hb : RightEnd J P b)
    (h : σ = a ∨ σ = b ∨ (σ = 0 ∧ a = -1 ∧ b = 1) ∨ (σ = 0 ∧ a = 1 ∧ b = -1)) :
    ∃ t ∈ J, SignType.sign (P.eval t) = σ := by
  obtain ⟨s₀, hs₀, hs⟩ := ha
  obtain ⟨u₀, hu₀, hu⟩ := hb
  have hsa := hs s₀ hs₀ le_rfl
  have hub := hu u₀ hu₀ le_rfl
  rcases h with rfl | rfl | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨s₀, hs₀, hsa⟩
  · exact ⟨u₀, hu₀, hub⟩
  · have hle : s₀ ≤ u₀ := by
      by_contra hc
      push Not at hc
      have := hs u₀ hu₀ hc.le
      rw [hub] at this
      exact absurd this (by decide)
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hle P.continuous.continuousOn
      (show (0 : ℝ) ∈ Icc (P.eval s₀) (P.eval u₀) from
        ⟨(sign_eq_neg_one_iff.mp hsa).le, (sign_eq_one_iff.mp hub).le⟩)
    exact ⟨t, hJ s₀ hs₀ u₀ hu₀ t ht.1 ht.2, by simp only at ht0; rw [ht0, sign_zero]⟩
  · have hle : s₀ ≤ u₀ := by
      by_contra hc
      push Not at hc
      have := hs u₀ hu₀ hc.le
      rw [hub] at this
      exact absurd this (by decide)
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hle P.continuous.continuousOn
      (show (0 : ℝ) ∈ Icc (P.eval u₀) (P.eval s₀) from
        ⟨(sign_eq_neg_one_iff.mp hub).le, (sign_eq_one_iff.mp hsa).le⟩)
    exact ⟨t, hJ s₀ hs₀ u₀ hu₀ t ht.1 ht.2, by simp only at ht0; rw [ht0, sign_zero]⟩

private structure Good {ι κ : Type} (G₁ G₂ : ι → ℝ[X]) (P₁ P₂ : ℝ[X]) (H₁ H₂ : ι ⊕ κ → ℝ[X])
    (d : ι → ι) (j₀ : ι) (r : ι → ι ⊕ κ) : Prop where
  hG₁ : ∀ i, H₁ (Sum.inl i) = G₁ i
  hG₂ : ∀ i, H₂ (Sum.inl i) = G₂ i
  hd₁ : ∀ i, G₁ (d i) = derivative (G₁ i)
  hd₂ : ∀ i, G₂ (d i) = derivative (G₂ i)
  hP₁ : G₁ j₀ = derivative P₁
  hP₂ : G₂ j₀ = derivative P₂
  hz : ∀ i, G₁ i = 0 ↔ G₂ i = 0
  hdeg : ∀ i, (G₁ i).natDegree = (G₂ i).natDegree
  hlc : ∀ i, SignType.sign (G₁ i).leadingCoeff = SignType.sign (G₂ i).leadingCoeff
  hPdeg : P₁.natDegree = P₂.natDegree
  hPlc : SignType.sign P₁.leadingCoeff = SignType.sign P₂.leadingCoeff
  hr₁ : ∀ q t, G₁ q ≠ 0 → (G₁ q).eval t = 0 →
    SignType.sign (P₁.eval t) = SignType.sign ((H₁ (r q)).eval t)
  hr₂ : ∀ q t, G₂ q ≠ 0 → (G₂ q).eval t = 0 →
    SignType.sign (P₂.eval t) = SignType.sign ((H₂ (r q)).eval t)
  hreal : ∀ t₁, ∃ t₂, ∀ h, SignType.sign ((H₁ h).eval t₁) = SignType.sign ((H₂ h).eval t₂)

private lemma Good.signs_at {ι κ : Type} {G₁ G₂ : ι → ℝ[X]} {P₁ P₂ : ℝ[X]} {H₁ H₂ : ι ⊕ κ → ℝ[X]}
    {d : ι → ι} {j₀ : ι} {r : ι → ι ⊕ κ}
    (hg : Good G₁ G₂ P₁ P₂ H₁ H₂ d j₀ r) (c₁ : ℝ) :
    ∃ c₂, (∀ i, SignType.sign ((G₁ i).eval c₁) = SignType.sign ((G₂ i).eval c₂)) ∧
      ((∃ q, G₁ q ≠ 0 ∧ (G₁ q).eval c₁ = 0) →
        SignType.sign (P₁.eval c₁) = SignType.sign (P₂.eval c₂)) := by
  obtain ⟨c₂, hc⟩ := hg.hreal c₁
  have hG : ∀ i, SignType.sign ((G₁ i).eval c₁) = SignType.sign ((G₂ i).eval c₂) := fun i => by
    rw [← hg.hG₁, ← hg.hG₂]; exact hc (Sum.inl i)
  refine ⟨c₂, hG, fun ⟨q, hq, hq0⟩ => ?_⟩
  have hq2 : (G₂ q).eval c₂ = 0 := sign_eq_zero_iff.mp (by rw [← hG q, hq0, sign_zero])
  rw [hg.hr₁ q c₁ hq hq0, hg.hr₂ q c₂ ((hg.hz q).not.mp hq) hq2, hc]

private lemma Good.left_end {ι κ : Type} [Finite ι] {G₁ G₂ : ι → ℝ[X]} {P₁ P₂ : ℝ[X]}
    {H₁ H₂ : ι ⊕ κ → ℝ[X]} {d : ι → ι} {j₀ : ι} {r : ι → ι ⊕ κ}
    (hg : Good G₁ G₂ P₁ P₂ H₁ H₂ d j₀ r) {t₁ : ℝ}
    (hB : ∀ q, G₁ q ≠ 0 → (G₁ q).eval t₁ ≠ 0) :
    ∃ a, LeftEnd (Cell G₁ (fun i => SignType.sign ((G₁ i).eval t₁))) P₁ a ∧
      LeftEnd (Cell G₂ (fun i => SignType.sign ((G₁ i).eval t₁))) P₂ a := by
  set τ := fun i => SignType.sign ((G₁ i).eval t₁)
  have conv₁ := cell_conn G₁ d hg.hd₁ τ
  have conv₂ := cell_conn G₂ d hg.hd₂ τ
  have ht₁ : t₁ ∈ Cell G₁ τ := fun i => rfl
  by_cases hbdd : BddBelow (Cell G₁ τ)
  · set α := sInf (Cell G₁ τ)
    have hne : (Cell G₁ τ).Nonempty := ⟨t₁, ht₁⟩
    have hαle : ∀ s ∈ Cell G₁ τ, α ≤ s := fun s hs => csInf_le hbdd hs
    have hIoc : ∀ t, α < t → t ≤ t₁ → t ∈ Cell G₁ τ := by
      intro t hαt' htt
      obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne hαt'
      exact conv₁ s hs t₁ ht₁ t hst.le htt
    have hαJ : α ∉ Cell G₁ τ := by
      intro hα
      have hev : ∀ᶠ t in 𝓝 α, t ∈ Cell G₁ τ := by
        refine eventually_all.mpr fun i => ?_
        by_cases hG : G₁ i = 0
        · exact Eventually.of_forall fun t => by simp [τ, hG]
        · have hne0 : (G₁ i).eval α ≠ 0 := by
            intro h0
            have := hα i
            rw [h0, sign_zero] at this
            exact hB i hG (sign_eq_zero_iff.mp this.symm)
          have := ev_nhds_sign hne0
          rw [hα i] at this
          exact this
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
      have hm : α - ε / 2 ∈ Cell G₁ τ := hball (by
        rw [Real.dist_eq, show α - ε / 2 - α = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
        linarith)
      have := hαle _ hm
      linarith
    have hαlt : α < t₁ := lt_of_le_of_ne (hαle _ ht₁) (fun h => hαJ (h ▸ ht₁))
    have hright : ∀ᶠ t in 𝓝[>] α, t ∈ Cell G₁ τ := by
      filter_upwards [Ioo_mem_nhdsGT hαlt] with t ht using hIoc t ht.1 ht.2.le
    obtain ⟨q, hq, hq0⟩ : ∃ q, G₁ q ≠ 0 ∧ (G₁ q).eval α = 0 := by
      by_contra hcon
      push Not at hcon
      apply hαJ
      intro i
      by_cases hG : G₁ i = 0
      · simp [τ, hG]
      · have h1 := (ev_nhds_sign (hcon i hG)).filter_mono (nhdsWithin_le_nhds (s := Ioi α))
        obtain ⟨t, h2, h3⟩ := (h1.and hright).exists
        rw [← h2, h3 i]
    obtain ⟨α₂, hGα, hPα⟩ := hg.signs_at α
    have hPα := hPα ⟨q, hq, hq0⟩
    have hrs := rs_transfer G₁ G₂ d hg.hd₁ hg.hd₂ (fun i => (hg.hz i).mp) hGα
    have hright₂ : ∀ᶠ t in 𝓝[>] α₂, t ∈ Cell G₂ τ := by
      refine eventually_all.mpr fun i => ?_
      obtain ⟨s, hs₁, hs₂⟩ := hrs i
      have : s = τ i := by
        obtain ⟨t, h1, h2⟩ := (hs₁.and hright).exists
        rw [← h1, h2 i]
      rw [← this]
      exact hs₂
    have hα₂J : α₂ ∉ Cell G₂ τ := fun h => hαJ (fun i => by rw [hGα i]; exact h i)
    obtain ⟨a, ha₁, ha₂⟩ : ∃ a, (∀ᶠ t in 𝓝[>] α, SignType.sign (P₁.eval t) = a) ∧
        (∀ᶠ t in 𝓝[>] α₂, SignType.sign (P₂.eval t) = a) := by
      by_cases h0 : P₁.eval α = 0
      · have h0' : P₂.eval α₂ = 0 := sign_eq_zero_iff.mp (by rw [← hPα, h0, sign_zero])
        obtain ⟨s, hs₁, hs₂⟩ := hrs j₀
        exact ⟨s, rs_deriv h0 (by rw [← hg.hP₁]; exact hs₁),
          rs_deriv h0' (by rw [← hg.hP₂]; exact hs₂)⟩
      · have h0' : P₂.eval α₂ ≠ 0 := fun h => h0 (sign_eq_zero_iff.mp (by rw [hPα, h, sign_zero]))
        refine ⟨_, (ev_nhds_sign h0).filter_mono nhdsWithin_le_nhds, ?_⟩
        rw [hPα]
        exact (ev_nhds_sign h0').filter_mono nhdsWithin_le_nhds
    refine ⟨a, ?_, ?_⟩
    · obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ha₁.and hright)
      have hu' : α < u := hu
      have hm : α < min u t₁ := lt_min hu' hαlt
      refine ⟨(α + min u t₁) / 2, (hsub ⟨by linarith, by linarith [min_le_left u t₁]⟩).2,
        fun s hs hss => ?_⟩
      have hαs : α < s := lt_of_le_of_ne (hαle s hs) (fun h => hαJ (h ▸ hs))
      exact (hsub ⟨hαs, by linarith [min_le_left u t₁]⟩).1
    · obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ha₂.and hright₂)
      have hu' : α₂ < u := hu
      have hs₀ : (α₂ + u) / 2 ∈ Cell G₂ τ := (hsub ⟨by linarith, by linarith⟩).2
      refine ⟨(α₂ + u) / 2, hs₀, fun s hs hss => ?_⟩
      have hαs : α₂ < s := by
        by_contra hcon
        push Not at hcon
        exact hα₂J (conv₂ s hs _ hs₀ α₂ hcon (by linarith))
      exact (hsub ⟨hαs, by linarith⟩).1
  · have hall : ∀ t ≤ t₁, t ∈ Cell G₁ τ := by
      intro t ht
      rw [not_bddBelow_iff] at hbdd
      obtain ⟨s, hs, hst⟩ := hbdd t
      exact conv₁ s hs t₁ ht₁ t hst.le ht
    have hbot₁ : ∀ᶠ t in atBot, t ∈ Cell G₁ τ := eventually_atBot.mpr ⟨t₁, hall⟩
    have hbot₂ : ∀ᶠ t in atBot, t ∈ Cell G₂ τ := by
      refine eventually_all.mpr fun i => ?_
      obtain ⟨s, hs₁, hs₂⟩ := atBot_transfer (hg.hdeg i) (hg.hlc i)
      have : s = τ i := by
        obtain ⟨t, h1, h2⟩ := (hs₁.and hbot₁).exists
        rw [← h1, h2 i]
      rw [← this]
      exact hs₂
    obtain ⟨a, ha₁, ha₂⟩ := atBot_transfer hg.hPdeg hg.hPlc
    refine ⟨a, ?_, ?_⟩
    · obtain ⟨T, hT⟩ := eventually_atBot.mp (ha₁.and hbot₁)
      exact ⟨min T t₁, hall _ (min_le_right _ _),
        fun s hs hss => (hT s (hss.trans (min_le_left _ _))).1⟩
    · obtain ⟨T, hT⟩ := eventually_atBot.mp (ha₂.and hbot₂)
      exact ⟨T, (hT T le_rfl).2, fun s hs hss => (hT s hss).1⟩

private lemma Good.right_end {ι κ : Type} [Finite ι] {G₁ G₂ : ι → ℝ[X]} {P₁ P₂ : ℝ[X]}
    {H₁ H₂ : ι ⊕ κ → ℝ[X]} {d : ι → ι} {j₀ : ι} {r : ι → ι ⊕ κ}
    (hg : Good G₁ G₂ P₁ P₂ H₁ H₂ d j₀ r) {t₁ : ℝ}
    (hB : ∀ q, G₁ q ≠ 0 → (G₁ q).eval t₁ ≠ 0) :
    ∃ b, RightEnd (Cell G₁ (fun i => SignType.sign ((G₁ i).eval t₁))) P₁ b ∧
      RightEnd (Cell G₂ (fun i => SignType.sign ((G₁ i).eval t₁))) P₂ b := by
  set τ := fun i => SignType.sign ((G₁ i).eval t₁)
  have conv₁ := cell_conn G₁ d hg.hd₁ τ
  have conv₂ := cell_conn G₂ d hg.hd₂ τ
  have ht₁ : t₁ ∈ Cell G₁ τ := fun i => rfl
  by_cases hbdd : BddAbove (Cell G₁ τ)
  · set β := sSup (Cell G₁ τ)
    have hne : (Cell G₁ τ).Nonempty := ⟨t₁, ht₁⟩
    have hβle : ∀ s ∈ Cell G₁ τ, s ≤ β := fun s hs => le_csSup hbdd hs
    have hIco : ∀ t, t < β → t₁ ≤ t → t ∈ Cell G₁ τ := by
      intro t htβ htt
      obtain ⟨s, hs, hst⟩ := exists_lt_of_lt_csSup hne htβ
      exact conv₁ t₁ ht₁ s hs t htt hst.le
    have hβJ : β ∉ Cell G₁ τ := by
      intro hβ
      have hev : ∀ᶠ t in 𝓝 β, t ∈ Cell G₁ τ := by
        refine eventually_all.mpr fun i => ?_
        by_cases hG : G₁ i = 0
        · exact Eventually.of_forall fun t => by simp [τ, hG]
        · have hne0 : (G₁ i).eval β ≠ 0 := by
            intro h0
            have := hβ i
            rw [h0, sign_zero] at this
            exact hB i hG (sign_eq_zero_iff.mp this.symm)
          have := ev_nhds_sign hne0
          rw [hβ i] at this
          exact this
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
      have hm : β + ε / 2 ∈ Cell G₁ τ := hball (by
        rw [Real.dist_eq, show β + ε / 2 - β = ε / 2 by ring, abs_of_pos (by linarith)]
        linarith)
      have := hβle _ hm
      linarith
    have hβlt : t₁ < β := lt_of_le_of_ne (hβle _ ht₁) (fun h => hβJ (h ▸ ht₁))
    have hleft : ∀ᶠ t in 𝓝[<] β, t ∈ Cell G₁ τ := by
      filter_upwards [Ioo_mem_nhdsLT hβlt] with t ht using hIco t ht.2 ht.1.le
    obtain ⟨q, hq, hq0⟩ : ∃ q, G₁ q ≠ 0 ∧ (G₁ q).eval β = 0 := by
      by_contra hcon
      push Not at hcon
      apply hβJ
      intro i
      by_cases hG : G₁ i = 0
      · simp [τ, hG]
      · have h1 := (ev_nhds_sign (hcon i hG)).filter_mono (nhdsWithin_le_nhds (s := Iio β))
        obtain ⟨t, h2, h3⟩ := (h1.and hleft).exists
        rw [← h2, h3 i]
    obtain ⟨β₂, hGβ, hPβ⟩ := hg.signs_at β
    have hPβ := hPβ ⟨q, hq, hq0⟩
    have hls := ls_transfer G₁ G₂ d hg.hd₁ hg.hd₂ (fun i => (hg.hz i).mp) hGβ
    have hleft₂ : ∀ᶠ t in 𝓝[<] β₂, t ∈ Cell G₂ τ := by
      refine eventually_all.mpr fun i => ?_
      obtain ⟨s, hs₁, hs₂⟩ := hls i
      have : s = τ i := by
        obtain ⟨t, h1, h2⟩ := (hs₁.and hleft).exists
        rw [← h1, h2 i]
      rw [← this]
      exact hs₂
    have hβ₂J : β₂ ∉ Cell G₂ τ := fun h => hβJ (fun i => by rw [hGβ i]; exact h i)
    obtain ⟨b, hb₁, hb₂⟩ : ∃ b, (∀ᶠ t in 𝓝[<] β, SignType.sign (P₁.eval t) = b) ∧
        (∀ᶠ t in 𝓝[<] β₂, SignType.sign (P₂.eval t) = b) := by
      by_cases h0 : P₁.eval β = 0
      · have h0' : P₂.eval β₂ = 0 := sign_eq_zero_iff.mp (by rw [← hPβ, h0, sign_zero])
        obtain ⟨s, hs₁, hs₂⟩ := hls j₀
        exact ⟨-s, ls_deriv h0 (by rw [← hg.hP₁]; exact hs₁),
          ls_deriv h0' (by rw [← hg.hP₂]; exact hs₂)⟩
      · have h0' : P₂.eval β₂ ≠ 0 := fun h => h0 (sign_eq_zero_iff.mp (by rw [hPβ, h, sign_zero]))
        refine ⟨_, (ev_nhds_sign h0).filter_mono nhdsWithin_le_nhds, ?_⟩
        rw [hPβ]
        exact (ev_nhds_sign h0').filter_mono nhdsWithin_le_nhds
    refine ⟨b, ?_, ?_⟩
    · obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hb₁.and hleft)
      have hl' : l < β := hl
      have hm : max l t₁ < β := max_lt hl' hβlt
      refine ⟨(β + max l t₁) / 2, (hsub ⟨by linarith [le_max_left l t₁], by linarith⟩).2,
        fun s hs hss => ?_⟩
      have hsβ : s < β := lt_of_le_of_ne (hβle s hs) (fun h => hβJ (h ▸ hs))
      exact (hsub ⟨by linarith [le_max_left l t₁], hsβ⟩).1
    · obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hb₂.and hleft₂)
      have hl' : l < β₂ := hl
      have hs₀ : (β₂ + l) / 2 ∈ Cell G₂ τ := (hsub ⟨by linarith, by linarith⟩).2
      refine ⟨(β₂ + l) / 2, hs₀, fun s hs hss => ?_⟩
      have hsβ : s < β₂ := by
        by_contra hcon
        push Not at hcon
        exact hβ₂J (conv₂ _ hs₀ s hs β₂ (by linarith) hcon)
      exact (hsub ⟨by linarith, hsβ⟩).1
  · have hall : ∀ t ≥ t₁, t ∈ Cell G₁ τ := by
      intro t ht
      rw [not_bddAbove_iff] at hbdd
      obtain ⟨s, hs, hst⟩ := hbdd t
      exact conv₁ t₁ ht₁ s hs t ht hst.le
    have htop₁ : ∀ᶠ t in atTop, t ∈ Cell G₁ τ := eventually_atTop.mpr ⟨t₁, hall⟩
    have htop₂ : ∀ᶠ t in atTop, t ∈ Cell G₂ τ := by
      refine eventually_all.mpr fun i => ?_
      obtain ⟨s, hs₁, hs₂⟩ := atTop_transfer (hg.hlc i)
      have : s = τ i := by
        obtain ⟨t, h1, h2⟩ := (hs₁.and htop₁).exists
        rw [← h1, h2 i]
      rw [← this]
      exact hs₂
    obtain ⟨b, hb₁, hb₂⟩ := atTop_transfer hg.hPlc
    refine ⟨b, ?_, ?_⟩
    · obtain ⟨T, hT⟩ := eventually_atTop.mp (hb₁.and htop₁)
      exact ⟨max T t₁, hall _ (le_max_right _ _),
        fun s hs hss => (hT s ((le_max_left _ _).trans hss)).1⟩
    · obtain ⟨T, hT⟩ := eventually_atTop.mp (hb₂.and htop₂)
      exact ⟨T, (hT T le_rfl).2, fun s hs hss => (hT s hss).1⟩

private lemma Good.transfer {ι κ : Type} [Finite ι] {G₁ G₂ : ι → ℝ[X]} {P₁ P₂ : ℝ[X]}
    {H₁ H₂ : ι ⊕ κ → ℝ[X]} {d : ι → ι} {j₀ : ι} {r : ι → ι ⊕ κ}
    (hg : Good G₁ G₂ P₁ P₂ H₁ H₂ d j₀ r) (t₁ : ℝ) :
    ∃ t₂, (∀ i, SignType.sign ((G₂ i).eval t₂) = SignType.sign ((G₁ i).eval t₁)) ∧
      SignType.sign (P₂.eval t₂) = SignType.sign (P₁.eval t₁) := by
  by_cases hA : ∃ q, G₁ q ≠ 0 ∧ (G₁ q).eval t₁ = 0
  · obtain ⟨t₂, hG, hP⟩ := hg.signs_at t₁
    exact ⟨t₂, fun i => (hG i).symm, (hP hA).symm⟩
  · push Not at hA
    set τ := fun i => SignType.sign ((G₁ i).eval t₁)
    obtain ⟨a, ha₁, ha₂⟩ := hg.left_end hA
    obtain ⟨b, hb₁, hb₂⟩ := hg.right_end hA
    have hP' : ∀ t ∈ Cell G₁ τ, SignType.sign (P₁.derivative.eval t) = τ j₀ :=
      fun t ht => by rw [← hg.hP₁]; exact ht j₀
    have key := mono_analysis (cell_conn G₁ d hg.hd₁ τ) hP' ha₁ hb₁
      (show t₁ ∈ Cell G₁ τ from fun i => rfl)
    obtain ⟨t₂, ht₂, hs⟩ := realize (cell_conn G₂ d hg.hd₂ τ) ha₂ hb₂ key
    exact ⟨t₂, ht₂, hs⟩

private lemma coeff_data {Q₁ Q₂ : ℝ[X]}
    (h : ∀ j, SignType.sign (Q₁.coeff j) = SignType.sign (Q₂.coeff j)) :
    (Q₁ = 0 ↔ Q₂ = 0) ∧ Q₁.natDegree = Q₂.natDegree ∧
      SignType.sign Q₁.leadingCoeff = SignType.sign Q₂.leadingCoeff := by
  have hz : ∀ j, Q₁.coeff j = 0 ↔ Q₂.coeff j = 0 := fun j => by
    rw [← sign_eq_zero_iff, h j, sign_eq_zero_iff]
  have hdeg : Q₁.natDegree = Q₂.natDegree := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hz]
      exact coeff_eq_zero_of_natDegree_lt hN
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [← hz]
      exact coeff_eq_zero_of_natDegree_lt hN
  refine ⟨⟨fun h0 => ?_, fun h0 => ?_⟩, hdeg, ?_⟩
  · ext j; rw [coeff_zero, ← hz, h0, coeff_zero]
  · ext j; rw [coeff_zero, hz, h0, coeff_zero]
  · rw [leadingCoeff, leadingCoeff, hdeg, h]

private noncomputable def truncP {R : Type} [Semiring R] (Q : R[X]) (k : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (k + 1), monomial j (Q.coeff j)

private lemma coeff_truncP {R : Type} [Semiring R] (Q : R[X]) (k j : ℕ) :
    (truncP Q k).coeff j = if j ≤ k then Q.coeff j else 0 := by
  simp only [truncP, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp

private noncomputable def remP {R : Type} [CommRing R] (P Q : R[X]) (k : ℕ) : R[X] :=
  C (Q.coeff k ^ 2) * P - C (Q.coeff k * P.leadingCoeff) * (X ^ (P.natDegree - k) * truncP Q k)

private lemma natDegree_remP {R : Type} [CommRing R] (P Q : R[X]) (k : ℕ) (hk : k ≤ P.natDegree)
    (hP : P.natDegree ≠ 0) : (remP P Q k).natDegree < P.natDegree := by
  have : (remP P Q k).natDegree ≤ P.natDegree - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    simp only [remP, coeff_sub, coeff_C_mul, coeff_X_pow_mul', coeff_truncP]
    by_cases hNd : N = P.natDegree
    · rw [if_pos (by omega), if_pos (by omega), show N - (P.natDegree - k) = k by omega, hNd]
      rw [leadingCoeff]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (p := P) (show P.natDegree < N by omega), if_pos (by omega),
        if_neg (by omega)]
      ring
  omega

private lemma map_truncP {R : Type} [CommRing R] (φ : R →+* ℝ) (Q : R[X]) :
    (truncP Q (Q.map φ).natDegree).map φ = Q.map φ := by
  ext j
  rw [coeff_map, coeff_truncP]
  split_ifs with h
  · rw [coeff_map]
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma sign_remP {R : Type} [CommRing R] (φ : R →+* ℝ) (P Q : R[X]) (hQ : Q.map φ ≠ 0) (t : ℝ)
    (ht : (Q.map φ).eval t = 0) :
    SignType.sign ((P.map φ).eval t) =
      SignType.sign (((remP P Q (Q.map φ).natDegree).map φ).eval t) := by
  have hc : φ (Q.coeff (Q.map φ).natDegree) ≠ 0 := by
    rw [← coeff_map]
    exact leadingCoeff_ne_zero.mpr hQ
  have hmt := map_truncP φ Q
  simp only [remP, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, hmt, eval_sub, eval_mul, eval_C, eval_pow, eval_X, ht, mul_zero, sub_zero,
    map_pow]
  rw [sign_mul, sign_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc))), one_mul]

private noncomputable def spec {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ) (y : V → ℝ) :
    MvPolynomial V K →+* ℝ := MvPolynomial.eval₂Hom f y

private lemma spec_apply {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ) (y : V → ℝ)
    (p : MvPolynomial V K) : spec f y p = MvPolynomial.eval₂ f y p := rfl

private def RealSet {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ)
    {ι : Type} (F : ι → Polynomial (MvPolynomial V K)) (σ : ι → SignType) :
    Set (V → ℝ) :=
  {y | ∃ t : ℝ, ∀ i, SignType.sign (((F i).map (spec f y)).eval t) = σ i}

private lemma map_coeff_signs {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ)
    {Q : Polynomial (MvPolynomial V K)} {D : ℕ} (hQ : Q.natDegree ≤ D)
    {y₁ y₂ : V → ℝ}
    (h : ∀ j : Fin (D + 1), SignType.sign (spec f y₁ (Q.coeff j)) =
      SignType.sign (spec f y₂ (Q.coeff j))) (j : ℕ) :
    SignType.sign ((Q.map (spec f y₁)).coeff j) = SignType.sign ((Q.map (spec f y₂)).coeff j) := by
  rw [coeff_map, coeff_map]
  by_cases hj : j ≤ D
  · exact h ⟨j, by omega⟩
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), (spec f y₁).map_zero, (spec f y₂).map_zero]

private noncomputable def Gfam {K : Type} [CommRing K] {V ι : Type} [DecidableEq ι]
    (F : ι → Polynomial (MvPolynomial V K)) (i₀ : ι) : ι → Polynomial (MvPolynomial V K) :=
  fun i => if i = i₀ then 0 else F i

private def dG {ι : Type} [DecidableEq ι] (dF : ι → ι) (i₀ : ι) : ι → ι :=
  fun i => if i = i₀ then i₀ else dF i

private def dR (M : ℕ) (j : Fin (M + 2)) : Fin (M + 2) := ⟨min (j.val + 1) (M + 1), by omega⟩

private noncomputable def Hfam {K : Type} [CommRing K] {V ι : Type} [DecidableEq ι]
    (F : ι → Polynomial (MvPolynomial V K)) (i₀ : ι) (M : ℕ) :
    ι ⊕ (ι × Fin (M + 1) × Fin (M + 2)) → Polynomial (MvPolynomial V K) :=
  Sum.elim (Gfam F i₀) (fun x => derivative^[x.2.2.val] (remP (F i₀) (Gfam F i₀ x.1) x.2.1.val))

private def dH {ι : Type} [DecidableEq ι] (dF : ι → ι) (i₀ : ι) (M : ℕ) :
    ι ⊕ (ι × Fin (M + 1) × Fin (M + 2)) → ι ⊕ (ι × Fin (M + 1) × Fin (M + 2)) :=
  Sum.elim (fun i => Sum.inl (dG dF i₀ i)) (fun x => Sum.inr (x.1, x.2.1, dR M x.2.2))

private lemma dF_ne {K : Type} [CommRing K] {V ι : Type}
    {F : ι → Polynomial (MvPolynomial V K)} {dF : ι → ι} {M : ℕ} {i₀ : ι}
    (hdF : ∀ i, F (dF i) = derivative (F i)) (hM : ∀ i, (F i).natDegree ≤ M)
    (hi₀ : (F i₀).natDegree = M) (hM0 : M ≠ 0) (i : ι) : dF i ≠ i₀ := by
  intro h
  have h1 := natDegree_derivative_le (F i)
  rw [← hdF i, h, hi₀] at h1
  have := hM i
  omega

private lemma Gfam_closed {K : Type} [CommRing K] {V ι : Type} [DecidableEq ι]
    {F : ι → Polynomial (MvPolynomial V K)} {dF : ι → ι} {M : ℕ} {i₀ : ι}
    (hdF : ∀ i, F (dF i) = derivative (F i)) (hM : ∀ i, (F i).natDegree ≤ M)
    (hi₀ : (F i₀).natDegree = M) (hM0 : M ≠ 0) (i : ι) :
    Gfam F i₀ (dG dF i₀ i) = derivative (Gfam F i₀ i) := by
  unfold Gfam dG
  by_cases hi : i = i₀
  · simp [hi]
  · rw [if_neg hi, if_neg hi, if_neg (dF_ne hdF hM hi₀ hM0 i), hdF]

private lemma Hfam_closed {K : Type} [CommRing K] {V ι : Type} [DecidableEq ι]
    {F : ι → Polynomial (MvPolynomial V K)} {dF : ι → ι} {M : ℕ} {i₀ : ι}
    (hdF : ∀ i, F (dF i) = derivative (F i)) (hM : ∀ i, (F i).natDegree ≤ M)
    (hi₀ : (F i₀).natDegree = M) (hM0 : M ≠ 0) (h : ι ⊕ (ι × Fin (M + 1) × Fin (M + 2))) :
    Hfam F i₀ M (dH dF i₀ M h) = derivative (Hfam F i₀ M h) := by
  rcases h with i | ⟨q, k, j⟩
  · exact Gfam_closed hdF hM hi₀ hM0 i
  · simp only [Hfam, dH, Sum.elim_inr, dR]
    have hR : (remP (F i₀) (Gfam F i₀ q) k.val).natDegree < M + 1 := by
      have := natDegree_remP (F i₀) (Gfam F i₀ q) k.val (by rw [hi₀]; omega) (by rw [hi₀]; exact hM0)
      omega
    by_cases hj : j.val + 1 ≤ M + 1
    · rw [min_eq_left hj, Function.iterate_succ_apply']
    · have hj' : j.val = M + 1 := by omega
      rw [min_eq_right (by omega), hj', iterate_derivative_eq_zero hR, derivative_zero]

private lemma Hfam_deg {K : Type} [CommRing K] {V ι : Type} [DecidableEq ι]
    {F : ι → Polynomial (MvPolynomial V K)} {M : ℕ} {i₀ : ι}
    (hM : ∀ i, (F i).natDegree ≤ M) (hi₀ : (F i₀).natDegree = M) (hM0 : M ≠ 0)
    (h : ι ⊕ (ι × Fin (M + 1) × Fin (M + 2))) :
    (Hfam F i₀ M h).natDegree ≤ M ∧ (h.isRight → (Hfam F i₀ M h).natDegree < M) := by
  rcases h with i | ⟨q, k, j⟩
  · refine ⟨?_, by simp⟩
    simp only [Hfam, Sum.elim_inl, Gfam]
    split_ifs
    · simp
    · exact hM i
  · simp only [Hfam, Sum.elim_inr]
    have h1 := natDegree_iterate_derivative (remP (F i₀) (Gfam F i₀ q) k.val) j.val
    have h2 := natDegree_remP (F i₀) (Gfam F i₀ q) k.val (by rw [hi₀]; omega) (by rw [hi₀]; exact hM0)
    rw [hi₀] at h2
    constructor
    · omega
    · intro _; omega

private lemma count_le_card {K : Type} [CommRing K] {V ι : Type} [Fintype ι]
    (F : ι → Polynomial (MvPolynomial V K)) (M : ℕ) :
    (∑ i, if (F i).natDegree = M then 1 else 0) ≤ Fintype.card ι := by
  calc (∑ i, if (F i).natDegree = M then 1 else 0) ≤ ∑ _i : ι, 1 :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = Fintype.card ι := by simp

private lemma Hfam_count {K : Type} [CommRing K] {V ι : Type} [Fintype ι] [DecidableEq ι]
    {F : ι → Polynomial (MvPolynomial V K)} {M : ℕ} {i₀ : ι}
    (hM : ∀ i, (F i).natDegree ≤ M) (hi₀ : (F i₀).natDegree = M) (hM0 : M ≠ 0) :
    (∑ h, if (Hfam F i₀ M h).natDegree = M then 1 else 0) + 1 =
      ∑ i, if (F i).natDegree = M then 1 else 0 := by
  rw [Fintype.sum_sum_type]
  have h2 : (∑ x : ι × Fin (M + 1) × Fin (M + 2),
      if (Hfam F i₀ M (Sum.inr x)).natDegree = M then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hx := (Hfam_deg hM hi₀ hM0 (Sum.inr x)).2 rfl
    rw [if_neg hx.ne]
  rw [h2, add_zero,
    Fintype.sum_eq_add_sum_subtype_ne
      (fun i => if (Hfam F i₀ M (Sum.inl i)).natDegree = M then 1 else 0) i₀,
    Fintype.sum_eq_add_sum_subtype_ne (fun i => if (F i).natDegree = M then 1 else 0) i₀]
  have e1 : (if (Hfam F i₀ M (Sum.inl i₀)).natDegree = M then 1 else 0) = 0 := by
    simp [Hfam, Gfam, Ne.symm hM0]
  have e2 : ∀ i : {i // i ≠ i₀}, (if (Hfam F i₀ M (Sum.inl i.1)).natDegree = M then 1 else 0) =
      (if (F i.1).natDegree = M then 1 else 0) := by
    intro i
    simp [Hfam, Gfam, i.2]
  simp only [e1, e2, if_pos hi₀]
  omega

private lemma base_case {K : Type} [CommRing K] {V ι : Type} [Fintype ι]
    (f : K →+* ℝ) (F : ι → Polynomial (MvPolynomial V K)) (hF : ∀ i, (F i).natDegree = 0)
    (σ : ι → SignType) : SAK f (RealSet f F σ) := by
  have : RealSet f F σ =
      {y | (fun i => SignType.sign (MvPolynomial.eval₂ f y ((F i).coeff 0))) ∈ ({σ} : Set _)} := by
    ext y
    simp only [RealSet, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨t, ht⟩
      funext i
      rw [← ht i, eq_C_of_natDegree_eq_zero (hF i)]
      simp [spec_apply]
    · intro h
      refine ⟨0, fun i => ?_⟩
      rw [← h, eq_C_of_natDegree_eq_zero (hF i)]
      simp [spec_apply]
  rw [this]
  exact SAK.of_signs _ _

private lemma step {K : Type} [CommRing K] {V ι : Type} [Fintype ι] [DecidableEq ι]
    (f : K →+* ℝ) {F : ι → Polynomial (MvPolynomial V K)} {dF : ι → ι} {M : ℕ} {i₀ : ι}
    (hdF : ∀ i, F (dF i) = derivative (F i)) (hM : ∀ i, (F i).natDegree ≤ M)
    (hi₀ : (F i₀).natDegree = M) (hM0 : M ≠ 0)
    (ih : ∀ σ', SAK f (RealSet f (Hfam F i₀ M) σ')) (σ : ι → SignType) :
    SAK f (RealSet f F σ) := by
  classical
  set G := Gfam F i₀
  set P := F i₀
  set H := Hfam F i₀ M
  have hGdeg : ∀ q, (G q).natDegree ≤ M := fun q => by
    simp only [G, Gfam]; split_ifs
    · simp
    · exact hM q
  let g : (V → ℝ) → Set (ι ⊕ (ι × Fin (M + 1) × Fin (M + 2)) → SignType) ×
      (ι × Fin (M + 1) → SignType) × (Fin (M + 1) → SignType) :=
    fun y => ({τ | y ∈ RealSet f H τ},
      fun x => SignType.sign (MvPolynomial.eval₂ f y ((G x.1).coeff x.2)),
      fun j => SignType.sign (MvPolynomial.eval₂ f y (P.coeff j)))
  refine SAK.of_fibers g ?_ _ ?_
  · rintro ⟨W, v, w⟩
    have hfib : {y | g y = (W, v, w)} =
        ((⋂ τ, (if τ ∈ W then RealSet f H τ else (RealSet f H τ)ᶜ)) ∩
          {y | (fun x : ι × Fin (M + 1) =>
            SignType.sign (MvPolynomial.eval₂ f y ((G x.1).coeff x.2))) ∈ ({v} : Set _)}) ∩
          {y | (fun j : Fin (M + 1) =>
            SignType.sign (MvPolynomial.eval₂ f y (P.coeff j))) ∈ ({w} : Set _)} := by
      ext y
      simp only [g, mem_ofPred_eq, Prod.mk.injEq, mem_inter_iff, mem_iInter, mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨fun τ => ?_, h2⟩, h3⟩
        split_ifs with hτ
        · rw [← h1] at hτ; exact hτ
        · intro hy; rw [← h1] at hτ; exact hτ hy
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨?_, h2, h3⟩
        ext τ
        simp only [mem_ofPred_eq]
        have := h1 τ
        split_ifs at this with hτ
        · exact ⟨fun _ => hτ, fun _ => this⟩
        · exact ⟨fun hy => absurd hy this, fun h => absurd h hτ⟩
    rw [hfib]
    refine ((SAK.iInter fun τ => ?_).inter (SAK.of_signs _ _)).inter (SAK.of_signs _ _)
    split_ifs
    · exact ih τ
    · exact (ih τ).compl
  · intro y₁ y₂ hy hy₁
    obtain ⟨t₁, ht₁⟩ := hy₁
    simp only [g, Prod.mk.injEq] at hy
    obtain ⟨hW, hv, hw⟩ := hy
    have hGc : ∀ q j, SignType.sign (((G q).map (spec f y₁)).coeff j) =
        SignType.sign (((G q).map (spec f y₂)).coeff j) := fun q =>
      map_coeff_signs f (hGdeg q) fun j => by
        simpa [spec_apply] using congrFun hv (q, j)
    have hPc : ∀ j, SignType.sign ((P.map (spec f y₁)).coeff j) =
        SignType.sign ((P.map (spec f y₂)).coeff j) :=
      map_coeff_signs f (hM i₀) fun j => by
        simpa [spec_apply] using congrFun hw j
    have hk : ∀ q, ((G q).map (spec f y₁)).natDegree < M + 1 := fun q =>
      Nat.lt_succ_of_le ((natDegree_map_le).trans (hGdeg q))
    have hgood : Good (fun i => (G i).map (spec f y₁)) (fun i => (G i).map (spec f y₂))
        (P.map (spec f y₁)) (P.map (spec f y₂))
        (fun h => (H h).map (spec f y₁)) (fun h => (H h).map (spec f y₂))
        (dG dF i₀) (dF i₀)
        (fun q => Sum.inr (q, ⟨((G q).map (spec f y₁)).natDegree, hk q⟩, 0)) := by
      refine
        { hG₁ := fun i => rfl
          hG₂ := fun i => rfl
          hd₁ := fun i => by
            rw [derivative_map, ← Gfam_closed hdF hM hi₀ hM0 i]
          hd₂ := fun i => by
            rw [derivative_map, ← Gfam_closed hdF hM hi₀ hM0 i]
          hP₁ := by
            simp only [G, Gfam, if_neg (dF_ne hdF hM hi₀ hM0 i₀)]
            rw [derivative_map, hdF]
          hP₂ := by
            simp only [G, Gfam, if_neg (dF_ne hdF hM hi₀ hM0 i₀)]
            rw [derivative_map, hdF]
          hz := fun i => (coeff_data (hGc i)).1
          hdeg := fun i => (coeff_data (hGc i)).2.1
          hlc := fun i => (coeff_data (hGc i)).2.2
          hPdeg := (coeff_data hPc).2.1
          hPlc := (coeff_data hPc).2.2
          hr₁ := fun q t hq ht => ?_
          hr₂ := fun q t hq ht => ?_
          hreal := fun t => ?_ }
      · show SignType.sign ((P.map (spec f y₁)).eval t) = SignType.sign
          (((remP P (G q) ((G q).map (spec f y₁)).natDegree).map (spec f y₁)).eval t)
        exact sign_remP (spec f y₁) P (G q) hq t ht
      · show SignType.sign ((P.map (spec f y₂)).eval t) = SignType.sign
          (((remP P (G q) ((G q).map (spec f y₁)).natDegree).map (spec f y₂)).eval t)
        rw [(coeff_data (hGc q)).2.1]
        exact sign_remP (spec f y₂) P (G q) hq t ht
      · have hmem : y₁ ∈ RealSet f H (fun h => SignType.sign (((H h).map (spec f y₁)).eval t)) :=
          ⟨t, fun h => rfl⟩
        have hmem' : (fun h => SignType.sign (((H h).map (spec f y₁)).eval t)) ∈
            {τ | y₁ ∈ RealSet f H τ} := hmem
        rw [hW] at hmem'
        obtain ⟨t₂, ht₂⟩ := hmem'
        exact ⟨t₂, fun h => (ht₂ h).symm⟩
    obtain ⟨t₂, hG2, hP2⟩ := hgood.transfer t₁
    refine ⟨t₂, fun i => ?_⟩
    by_cases hi : i = i₀
    · subst hi
      rw [← ht₁]
      exact hP2
    · have h1 := hG2 i
      simp only [G, Gfam, if_neg hi] at h1
      rw [← ht₁ i]
      exact h1

private theorem claim {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ) (M : ℕ) :
    ∀ (c : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (F : ι → Polynomial (MvPolynomial V K)) (dF : ι → ι),
    (∀ i, F (dF i) = derivative (F i)) → (∀ i, (F i).natDegree ≤ M) →
    (∑ i, if (F i).natDegree = M then 1 else 0) ≤ c → ∀ σ, SAK f (RealSet f F σ) := by
  induction M using Nat.strong_induction_on with
  | _ M ihM =>
  intro c
  induction c with
  | zero =>
    intro ι _ _ F dF hdF hM hc σ
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · exact base_case f F (fun i => Nat.le_zero.mp (hM i)) σ
    · have hlow : ∀ i, (F i).natDegree ≤ M - 1 := by
        intro i
        have h0 := Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hc) i (Finset.mem_univ i)
        have := hM i
        by_cases h : (F i).natDegree = M
        · rw [if_pos h] at h0; exact absurd h0 one_ne_zero
        · omega
      exact ihM (M - 1) (by omega) (Fintype.card ι) ι F dF hdF hlow (count_le_card F _) σ
  | succ c ihc =>
    intro ι _ _ F dF hdF hM hc σ
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · exact base_case f F (fun i => Nat.le_zero.mp (hM i)) σ
    by_cases hex : ∃ i₀, (F i₀).natDegree = M
    · obtain ⟨i₀, hi₀⟩ := hex
      refine step f hdF hM hi₀ hMpos.ne' (fun σ' => ?_) σ
      refine ihc _ (Hfam F i₀ M) (dH dF i₀ M) (Hfam_closed hdF hM hi₀ hMpos.ne')
        (fun h => (Hfam_deg hM hi₀ hMpos.ne' h).1) ?_ σ'
      have := Hfam_count hM hi₀ hMpos.ne'
      omega
    · push Not at hex
      have hlow : ∀ i, (F i).natDegree ≤ M - 1 := fun i => by
        have := hM i; have := hex i; omega
      exact ihM (M - 1) (by omega) (Fintype.card ι) ι F dF hdF hlow (count_le_card F _) σ

private lemma realset_SAK {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → Polynomial (MvPolynomial V K))
    (σ : ι → SignType) : SAK f (RealSet f F σ) := by
  classical
  set D := Finset.univ.sup (fun i => (F i).natDegree)
  have hD : ∀ i, (F i).natDegree ≤ D := fun i =>
    Finset.le_sup (f := fun i => (F i).natDegree) (Finset.mem_univ i)
  let F' : ι × Fin (D + 2) → Polynomial (MvPolynomial V K) := fun x => derivative^[x.2.val] (F x.1)
  let dF' : ι × Fin (D + 2) → ι × Fin (D + 2) := fun x => (x.1, dR D x.2)
  have hdF' : ∀ x, F' (dF' x) = derivative (F' x) := by
    rintro ⟨i, j⟩
    simp only [F', dF', dR]
    by_cases hj : j.val + 1 ≤ D + 1
    · rw [min_eq_left hj, Function.iterate_succ_apply']
    · have hj' : j.val = D + 1 := by omega
      rw [min_eq_right (by omega), hj', iterate_derivative_eq_zero (by have := hD i; omega),
        derivative_zero]
  have hdeg' : ∀ x, (F' x).natDegree ≤ D := fun x =>
    (natDegree_iterate_derivative _ _).trans (by have := hD x.1; omega)
  have hall := fun σ' => claim f D (Fintype.card _) _ F' dF' hdF' hdeg' (count_le_card F' D) σ'
  have key : RealSet f F σ =
      ⋃ σ' : {σ' : ι × Fin (D + 2) → SignType // ∀ i, σ' (i, 0) = σ i}, RealSet f F' σ'.1 := by
    ext y
    simp only [mem_iUnion, RealSet, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨⟨fun x => SignType.sign (((F' x).map (spec f y)).eval t),
        fun i => by simpa [F'] using ht i⟩, t, fun x => rfl⟩
    · rintro ⟨⟨σ', hσ'⟩, t, ht⟩
      exact ⟨t, fun i => by rw [← hσ' i]; simpa [F'] using ht (i, 0)⟩
  rw [key]
  exact SAK.iUnion fun σ' => hall σ'.1

private lemma exists_signs_SAK {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : ι → Polynomial (MvPolynomial V K)) (W : Set (ι → SignType)) :
    SAK f {y | ∃ t : ℝ, (fun i => SignType.sign (((F i).map (spec f y)).eval t)) ∈ W} := by
  have key : {y | ∃ t : ℝ, (fun i => SignType.sign (((F i).map (spec f y)).eval t)) ∈ W} =
      ⋃ σ : W, RealSet f F σ.1 := by
    ext y
    simp only [mem_iUnion, RealSet, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨⟨_, ht⟩, t, fun i => rfl⟩
    · rintro ⟨⟨σ, hσ⟩, t, ht⟩
      refine ⟨t, ?_⟩
      have h1 : (fun i => SignType.sign (((F i).map (spec f y)).eval t)) = σ := funext ht
      rw [h1]
      exact hσ
  rw [key]
  exact SAK.iUnion fun σ => realset_SAK f F σ.1

private lemma eval_map_aeval {K : Type} [CommRing K] {V U : Type} (f : K →+* ℝ)
    (g : U → Polynomial (MvPolynomial V K)) (p : MvPolynomial U K)
    (y : V → ℝ) (u : ℝ) :
    ((MvPolynomial.aeval g p).map (spec f y)).eval u =
      MvPolynomial.eval₂ f (fun v => ((g v).map (spec f y)).eval u) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [spec_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp]

private lemma SAK_rename {K : Type} [CommRing K] (f : K →+* ℝ) {V V' : Type} (k : V' → V)
    {S : Set (V' → ℝ)} (h : SAK f S) :
    SAK f {y : V → ℝ | y ∘ k ∈ S} := by
  obtain ⟨κ, _, p, W, rfl⟩ := h
  refine ⟨κ, inferInstance, fun j => MvPolynomial.rename k (p j), W, ?_⟩
  ext y
  simp only [mem_ofPred_eq, MvPolynomial.eval₂_rename]

private lemma proj_option {K : Type} [CommRing K] (f : K →+* ℝ) {V : Type} {S : Set (Option V → ℝ)}
    (h : SAK f S) :
    SAK f {y : V → ℝ | ∃ t : ℝ, (fun o => o.elim t y) ∈ S} := by
  classical
  obtain ⟨κ, _, p, W, rfl⟩ := h
  let g : Option V → Polynomial (MvPolynomial V K) := fun o =>
    o.elim Polynomial.X (fun v => Polynomial.C (MvPolynomial.X v))
  have hg : ∀ (y : V → ℝ) (t : ℝ),
      (fun o => ((g o).map (spec f y)).eval t) = (fun o => o.elim t y) := by
    intro y t
    funext o
    cases o <;> simp [g, spec_apply]
  have key : {y : V → ℝ | ∃ t : ℝ, (fun o => o.elim t y) ∈
      {u | (fun j => SignType.sign (MvPolynomial.eval₂ f u (p j))) ∈ W}} =
      {y | ∃ t : ℝ, (fun j => SignType.sign
        (((MvPolynomial.aeval g (p j)).map (spec f y)).eval t)) ∈ W} := by
    ext y
    simp only [mem_ofPred_eq, eval_map_aeval, hg]
  rw [key]
  exact exists_signs_SAK f _ W

private lemma proj_fin {K : Type} [CommRing K] (f : K →+* ℝ) (k : ℕ) :
    ∀ {V : Type} {S : Set (V ⊕ Fin k → ℝ)}, SAK f S →
    SAK f {y : V → ℝ | ∃ z : Fin k → ℝ, Sum.elim y z ∈ S} := by
  induction k with
  | zero =>
    intro V S h
    have key : {y : V → ℝ | ∃ z : Fin 0 → ℝ, Sum.elim y z ∈ S} =
        {y : V → ℝ | y ∘ (Sum.elim id Fin.elim0) ∈ S} := by
      ext y
      simp only [mem_ofPred_eq]
      have he : ∀ z : Fin 0 → ℝ, Sum.elim y z = y ∘ (Sum.elim id Fin.elim0) := by
        intro z
        funext v
        cases v with
        | inl v => rfl
        | inr i => exact i.elim0
      constructor
      · rintro ⟨z, hz⟩
        rw [← he z]
        exact hz
      · intro hy
        exact ⟨Fin.elim0, by rw [he]; exact hy⟩
    rw [key]
    exact SAK_rename f (Sum.elim id Fin.elim0) h
  | succ k ih =>
    intro V S h
    let km : V ⊕ Fin (k + 1) → Option (V ⊕ Fin k) :=
      Sum.elim (fun v => some (Sum.inl v)) (fun i => Fin.cases none (fun j => some (Sum.inr j)) i)
    have hT := proj_option f (SAK_rename f km h)
    have hcomb : ∀ (y : V → ℝ) (z' : Fin k → ℝ) (t : ℝ),
        (fun o => o.elim t (Sum.elim y z')) ∘ km = Sum.elim y (Fin.cons t z') := by
      intro y z' t
      funext v
      cases v with
      | inl v => rfl
      | inr i =>
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [km]
        · simp [km]
    have key : {y : V → ℝ | ∃ z : Fin (k + 1) → ℝ, Sum.elim y z ∈ S} =
        {y | ∃ z' : Fin k → ℝ, Sum.elim y z' ∈
          {w : V ⊕ Fin k → ℝ | ∃ t : ℝ, (fun o => o.elim t w) ∈ {u | u ∘ km ∈ S}}} := by
      ext y
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨Fin.tail z, z 0, ?_⟩
        rw [hcomb, Fin.cons_self_tail]
        exact hz
      · rintro ⟨z', t, hz⟩
        rw [hcomb] at hz
        exact ⟨_, hz⟩
    rw [key]
    exact ih hT

private lemma proj {K : Type} [CommRing K] (f : K →+* ℝ) {V U : Type} [Fintype U]
    {S : Set (V ⊕ U → ℝ)} (h : SAK f S) :
    SAK f {y : V → ℝ | ∃ z : U → ℝ, Sum.elim y z ∈ S} := by
  let e := Fintype.equivFin U
  have h' := SAK_rename f (Sum.map id e) h
  have key : {y : V → ℝ | ∃ z : U → ℝ, Sum.elim y z ∈ S} =
      {y | ∃ z' : Fin (Fintype.card U) → ℝ, Sum.elim y z' ∈
        {w : V ⊕ Fin (Fintype.card U) → ℝ | w ∘ Sum.map id e ∈ S}} := by
    ext y
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z ∘ e.symm, ?_⟩
      convert hz using 1
      funext v
      cases v <;> simp
    · rintro ⟨z', hz'⟩
      refine ⟨z' ∘ e, ?_⟩
      convert hz' using 1
      funext v
      cases v <;> simp
  rw [key]
  exact proj_fin f _ h'

private lemma SAK_poly {V : Type} (q : MvPolynomial V ℝ) (T : Set SignType) :
    SAK (RingHom.id ℝ) {u : V → ℝ | SignType.sign (MvPolynomial.eval u q) ∈ T} :=
  SAK.of_signs (f := RingHom.id ℝ) (fun _ : Unit => q) {s | s () ∈ T}

/- ### Part 2: One-dimensional infinite semialgebraic sets contain an open interval -/

private lemma eval_mvUnit_eq_eval_poly (p : MvPolynomial Unit ℝ) (t : ℝ) :
    (MvPolynomial.aeval (fun _ : Unit => (Polynomial.X : ℝ[X])) p).eval t =
      MvPolynomial.eval (fun _ : Unit => t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p u hp => simp [hp]

private lemma exists_Ioo_subset_of_SAK_infinite {S : Set ℝ}
    (hSA : SAK (RingHom.id ℝ) {y : Unit → ℝ | y () ∈ S}) (hinf : S.Infinite) :
    ∃ l r : ℝ, l < r ∧ Set.Ioo l r ⊆ S := by
  classical
  obtain ⟨κ, _, p, W, hS⟩ := hSA
  let q : κ → ℝ[X] := fun k => MvPolynomial.aeval (fun _ : Unit => (Polynomial.X : ℝ[X])) (p k)
  have hmem : ∀ t : ℝ, t ∈ S ↔ (fun k : κ => SignType.sign ((q k).eval t)) ∈ W := by
    intro t
    have h1 : (fun _ : Unit => t) ∈ ({y : Unit → ℝ | y () ∈ S}) ↔
        (fun _ : Unit => t) ∈
          {y : Unit → ℝ | (fun k => SignType.sign (MvPolynomial.eval₂ (RingHom.id ℝ) y (p k))) ∈ W} := by
      rw [hS]
    simp only [mem_ofPred_eq] at h1
    rw [h1]
    have hfun : (fun k => SignType.sign (MvPolynomial.eval₂ (RingHom.id ℝ) (fun _ : Unit => t) (p k))) =
        (fun k => SignType.sign ((q k).eval t)) := by
      funext k
      congr 1
      change MvPolynomial.eval (fun _ : Unit => t) (p k) = (q k).eval t
      exact (eval_mvUnit_eq_eval_poly (p k) t).symm
    rw [hfun]
  let R : Set ℝ := ⋃ k : κ, if q k = 0 then (∅ : Set ℝ) else {t : ℝ | (q k).eval t = 0}
  have hRfin : R.Finite := by
    refine Set.finite_iUnion fun k => ?_
    split_ifs with hqk
    · exact Set.finite_empty
    · have hsub : {t : ℝ | (q k).eval t = 0} ⊆ ((q k).roots.toFinset : Set ℝ) := by
        intro t ht
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqk).mpr ht))
      exact ((q k).roots.toFinset.finite_toSet).subset hsub
  have hdiff_ne : (S \ R).Nonempty := (hinf.sdiff hRfin).nonempty
  obtain ⟨t₀, ht₀S, ht₀R⟩ := hdiff_ne
  have hev : ∀ᶠ t in 𝓝 t₀, ∀ k : κ, SignType.sign ((q k).eval t) = SignType.sign ((q k).eval t₀) := by
    refine eventually_all.mpr fun k => ?_
    by_cases hqk : q k = 0
    · exact Eventually.of_forall fun t => by simp [hqk]
    · have hne0 : (q k).eval t₀ ≠ 0 := by
        intro h0
        apply ht₀R
        refine mem_iUnion.mpr ⟨k, ?_⟩
        rw [if_neg hqk]
        exact h0
      exact ev_nhds_sign hne0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨t₀ - ε, t₀ + ε, by linarith, fun t ht => ?_⟩
  have hdist : dist t t₀ < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hsigns : (fun k => SignType.sign ((q k).eval t)) = (fun k => SignType.sign ((q k).eval t₀)) :=
    funext (hball hdist)
  rw [hmem, hsigns, ← hmem]
  exact ht₀S

/- ### Part 3: Polynomial encoding of planar central configurations -/

private abbrev AuxVar (n : ℕ) :=
  (Fin n ⊕ Fin n) ⊕ (((Fin n × Fin n) ⊕ (Fin n × Fin n)) ⊕ Unit)

private lemma complex_norm_sq_eq (z w : ℂ) :
    ‖z - w‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

private lemma centralConfig_ratio_SAK (n : ℕ) (m : Fin n → ℝ)
    (x y : Fin n) (hxy : x ≠ y) (i j : Fin n) (hij : i ≠ j) :
    let S : Set ℝ := {t | ∃ q, IsCentralConfiguration m q ∧ ‖q i - q j‖ / ‖q x - q y‖ = t}
    SAK (RingHom.id ℝ) {v : Unit → ℝ | v () ∈ S} := by
  classical
  intro S
  let V := Unit ⊕ AuxVar n
  let vT : V := Sum.inl ()
  let vRe : Fin n → V := fun a => Sum.inr (Sum.inl (Sum.inl a))
  let vIm : Fin n → V := fun a => Sum.inr (Sum.inl (Sum.inr a))
  let vD : Fin n → Fin n → V := fun a b => Sum.inr (Sum.inr (Sum.inl (Sum.inl (a, b))))
  let vR : Fin n → Fin n → V := fun a b => Sum.inr (Sum.inr (Sum.inl (Sum.inr (a, b))))
  let vL : V := Sum.inr (Sum.inr (Sum.inr ()))
  let M_inv : ℝ := (∑ k : Fin n, m k)⁻¹
  let cRe : MvPolynomial V ℝ :=
    MvPolynomial.C M_inv * ∑ k : Fin n, MvPolynomial.C (m k) * MvPolynomial.X (vRe k)
  let cIm : MvPolynomial V ℝ :=
    MvPolynomial.C M_inv * ∑ k : Fin n, MvPolynomial.C (m k) * MvPolynomial.X (vIm k)
  let pDistSq (a b : Fin n) : MvPolynomial V ℝ :=
    MvPolynomial.X (vD a b) ^ 2 -
      ((MvPolynomial.X (vRe a) - MvPolynomial.X (vRe b)) ^ 2 +
       (MvPolynomial.X (vIm a) - MvPolynomial.X (vIm b)) ^ 2)
  let pInv (a b : Fin n) : MvPolynomial V ℝ :=
    MvPolynomial.X (vR a b) * MvPolynomial.X (vD a b) - 1
  let pEqRe (a : Fin n) : MvPolynomial V ℝ :=
    (∑ b ∈ Finset.univ.erase a,
      MvPolynomial.C (m b) * MvPolynomial.X (vR b a) ^ 3 *
        (MvPolynomial.X (vRe b) - MvPolynomial.X (vRe a))) -
    MvPolynomial.X vL * (MvPolynomial.X (vRe a) - cRe)
  let pEqIm (a : Fin n) : MvPolynomial V ℝ :=
    (∑ b ∈ Finset.univ.erase a,
      MvPolynomial.C (m b) * MvPolynomial.X (vR b a) ^ 3 *
        (MvPolynomial.X (vIm b) - MvPolynomial.X (vIm a))) -
    MvPolynomial.X vL * (MvPolynomial.X (vIm a) - cIm)
  let pRatio : MvPolynomial V ℝ :=
    MvPolynomial.X vT * MvPolynomial.X (vD x y) - MvPolynomial.X (vD i j)
  let Off := {p : Fin n × Fin n // p.1 ≠ p.2}
  let BigSet : Set (V → ℝ) :=
    ((⋂ p : Off, {z | SignType.sign (MvPolynomial.eval z (MvPolynomial.X (vD p.1.1 p.1.2))) ∈ ({1} : Set SignType)}) ∩
     (⋂ p : Off, {z | SignType.sign (MvPolynomial.eval z (pDistSq p.1.1 p.1.2)) ∈ ({0} : Set SignType)})) ∩
    ((⋂ p : Off, {z | SignType.sign (MvPolynomial.eval z (pInv p.1.1 p.1.2)) ∈ ({0} : Set SignType)}) ∩
     ((⋂ a : Fin n, {z | SignType.sign (MvPolynomial.eval z (pEqRe a)) ∈ ({0} : Set SignType)}) ∩
      ((⋂ a : Fin n, {z | SignType.sign (MvPolynomial.eval z (pEqIm a)) ∈ ({0} : Set SignType)}) ∩
       {z | SignType.sign (MvPolynomial.eval z pRatio) ∈ ({0} : Set SignType)})))
  have hBig : SAK (RingHom.id ℝ) BigSet :=
    ((SAK.iInter fun p : Off => SAK_poly _ _).inter
     (SAK.iInter fun p : Off => SAK_poly _ _)).inter
    ((SAK.iInter fun p : Off => SAK_poly _ _).inter
     ((SAK.iInter fun a : Fin n => SAK_poly _ _).inter
      ((SAK.iInter fun a : Fin n => SAK_poly _ _).inter (SAK_poly _ _))))
  have heq : {v : Unit → ℝ | v () ∈ S} = {v : Unit → ℝ | ∃ u : AuxVar n → ℝ, Sum.elim v u ∈ BigSet} := by
    ext v
    simp only [mem_ofPred_eq, S]
    constructor
    · rintro ⟨q, ⟨hq_inj, l, hcc⟩, hrat⟩
      let u : AuxVar n → ℝ :=
        Sum.elim
          (Sum.elim (fun a => (q a).re) (fun a => (q a).im))
          (Sum.elim
            (Sum.elim (fun p => ‖q p.1 - q p.2‖) (fun p => ‖q p.1 - q p.2‖⁻¹))
            (fun _ => l))
      refine ⟨u, ?_⟩
      set z : V → ℝ := Sum.elim v u
      have hzT : z vT = v () := rfl
      have hzRe : ∀ a, z (vRe a) = (q a).re := fun _ => rfl
      have hzIm : ∀ a, z (vIm a) = (q a).im := fun _ => rfl
      have hzD : ∀ a b, z (vD a b) = ‖q a - q b‖ := fun _ _ => rfl
      have hzR : ∀ a b, z (vR a b) = ‖q a - q b‖⁻¹ := fun _ _ => rfl
      have hzL : z vL = l := rfl
      have hcRe_ev : MvPolynomial.eval z cRe = (centreOfMass m q).re := by
        simp only [cRe, map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X, hzRe,
          centreOfMass, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.re_sum, M_inv]
      have hcIm_ev : MvPolynomial.eval z cIm = (centreOfMass m q).im := by
        simp only [cIm, map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X, hzIm,
          centreOfMass, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.im_sum, M_inv]
      simp only [BigSet, mem_inter_iff, mem_iInter, mem_singleton_iff,
        sign_eq_one_iff, sign_eq_zero_iff]
      refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro p
        change 0 < MvPolynomial.eval z (MvPolynomial.X (vD p.1.1 p.1.2))
        rw [MvPolynomial.eval_X, hzD]
        exact norm_sub_pos_iff.mpr (hq_inj.ne p.2)
      · intro p
        change MvPolynomial.eval z (pDistSq p.1.1 p.1.2) = 0
        simp only [pDistSq, map_sub, map_add, map_pow, MvPolynomial.eval_X]
        rw [hzD, hzRe, hzRe, hzIm, hzIm, complex_norm_sq_eq, sub_self]
      · intro p
        change MvPolynomial.eval z (pInv p.1.1 p.1.2) = 0
        simp only [pInv, map_sub, map_mul, map_one, MvPolynomial.eval_X]
        rw [hzR, hzD]
        have hpos : ‖q p.1.1 - q p.1.2‖ ≠ 0 := (norm_sub_pos_iff.mpr (hq_inj.ne p.2)).ne'
        rw [inv_mul_cancel₀ hpos, sub_self]
      · intro a
        have hre := congrArg Complex.re (hcc a)
        simp only [Complex.re_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero] at hre
        change MvPolynomial.eval z (pEqRe a) = 0
        simp only [pEqRe, map_sub, map_sum, map_mul, map_pow, MvPolynomial.eval_C,
          MvPolynomial.eval_X]
        rw [hcRe_ev]
        have hsum_eq : ∑ b ∈ Finset.univ.erase a, m b * z (vR b a) ^ 3 * (z (vRe b) - z (vRe a)) =
            ∑ b ∈ Finset.univ.erase a, m b / ‖q b - q a‖ ^ 3 * ((q b).re - (q a).re) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hzR, hzRe, hzRe, inv_pow, div_eq_mul_inv]
        rw [hsum_eq, hzL, hzRe, hre, sub_self]
      · intro a
        have him := congrArg Complex.im (hcc a)
        simp only [Complex.im_sum, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero] at him
        change MvPolynomial.eval z (pEqIm a) = 0
        simp only [pEqIm, map_sub, map_sum, map_mul, map_pow, MvPolynomial.eval_C,
          MvPolynomial.eval_X]
        rw [hcIm_ev]
        have hsum_eq : ∑ b ∈ Finset.univ.erase a, m b * z (vR b a) ^ 3 * (z (vIm b) - z (vIm a)) =
            ∑ b ∈ Finset.univ.erase a, m b / ‖q b - q a‖ ^ 3 * ((q b).im - (q a).im) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hzR, hzIm, hzIm, inv_pow, div_eq_mul_inv]
        rw [hsum_eq, hzL, hzIm, him, sub_self]
      · change MvPolynomial.eval z pRatio = 0
        simp only [pRatio, map_sub, map_mul, MvPolynomial.eval_X]
        rw [hzT, hzD, hzD]
        have hpos : ‖q x - q y‖ ≠ 0 := (norm_sub_pos_iff.mpr (hq_inj.ne hxy)).ne'
        rw [← hrat, div_mul_cancel₀ _ hpos, sub_self]
    · rintro ⟨u, hu⟩
      set z : V → ℝ := Sum.elim v u
      simp only [BigSet, mem_inter_iff, mem_iInter, mem_singleton_iff,
        sign_eq_one_iff, sign_eq_zero_iff] at hu
      obtain ⟨⟨hDpos, hDsq⟩, hRinv, hEqRe, hEqIm, hRat⟩ := hu
      let q : Fin n → ℂ := fun a => ⟨z (vRe a), z (vIm a)⟩
      let l : ℝ := z vL
      have hD_eq : ∀ a b : Fin n, a ≠ b → z (vD a b) = ‖q a - q b‖ := by
        intro a b hab
        have h1 : 0 < MvPolynomial.eval z (MvPolynomial.X (vD a b)) := hDpos ⟨(a, b), hab⟩
        rw [MvPolynomial.eval_X] at h1
        have h2 : MvPolynomial.eval z (pDistSq a b) = 0 := hDsq ⟨(a, b), hab⟩
        simp only [pDistSq, map_sub, map_add, map_pow, MvPolynomial.eval_X, sub_eq_zero] at h2
        have hsq : z (vD a b) ^ 2 = ‖q a - q b‖ ^ 2 := by
          rw [h2, complex_norm_sq_eq]
        nlinarith [norm_nonneg (q a - q b)]
      have hq_inj : Function.Injective q := by
        intro a b hab
        by_contra hne
        have h1 : 0 < MvPolynomial.eval z (MvPolynomial.X (vD a b)) := hDpos ⟨(a, b), hne⟩
        rw [MvPolynomial.eval_X] at h1
        rw [hD_eq a b hne, hab, sub_self, norm_zero] at h1
        exact lt_irrefl 0 h1
      have hR_eq : ∀ a b : Fin n, a ≠ b → z (vR a b) = ‖q a - q b‖⁻¹ := by
        intro a b hab
        have h1 : MvPolynomial.eval z (pInv a b) = 0 := hRinv ⟨(a, b), hab⟩
        simp only [pInv, map_sub, map_mul, map_one, MvPolynomial.eval_X, sub_eq_zero] at h1
        rw [hD_eq a b hab] at h1
        exact eq_inv_of_mul_eq_one_left h1
      have hcRe_ev : MvPolynomial.eval z cRe = (centreOfMass m q).re := by
        simp only [cRe, map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
          centreOfMass, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.re_sum, M_inv, q]
      have hcIm_ev : MvPolynomial.eval z cIm = (centreOfMass m q).im := by
        simp only [cIm, map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
          centreOfMass, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.im_sum, M_inv, q]
      refine ⟨q, ⟨hq_inj, l, fun a => ?_⟩, ?_⟩
      · apply Complex.ext
        · have hre := hEqRe a
          change MvPolynomial.eval z (pEqRe a) = 0 at hre
          simp only [pEqRe, map_sub, map_sum, map_mul, map_pow, MvPolynomial.eval_C,
            MvPolynomial.eval_X, sub_eq_zero] at hre
          rw [hcRe_ev] at hre
          simp only [Complex.re_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
          rw [← hre]
          refine Finset.sum_congr rfl fun b hb => ?_
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          rw [hR_eq b a hba, inv_pow, div_eq_mul_inv]
        · have him := hEqIm a
          change MvPolynomial.eval z (pEqIm a) = 0 at him
          simp only [pEqIm, map_sub, map_sum, map_mul, map_pow, MvPolynomial.eval_C,
            MvPolynomial.eval_X, sub_eq_zero] at him
          rw [hcIm_ev] at him
          simp only [Complex.im_sum, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]
          rw [← him]
          refine Finset.sum_congr rfl fun b hb => ?_
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          rw [hR_eq b a hba, inv_pow, div_eq_mul_inv]
      · change MvPolynomial.eval z pRatio = 0 at hRat
        simp only [pRatio, map_sub, map_mul, MvPolynomial.eval_X, sub_eq_zero] at hRat
        rw [hD_eq x y hxy, hD_eq i j hij] at hRat
        have hpos : ‖q x - q y‖ ≠ 0 := (norm_sub_pos_iff.mpr (hq_inj.ne hxy)).ne'
        exact (div_eq_iff hpos).mpr hRat.symm
  rw [heq]
  exact proj (RingHom.id ℝ) hBig

private lemma smale6_R2_H1 : OMA.R_wpc_smale_6_central_configurations_R2.H1 := by
  intro n m _ x y hxy i j S hinf
  by_cases hij : i = j
  · exfalso
    subst hij
    apply hinf
    refine (Set.finite_singleton (0 : ℝ)).subset ?_
    rintro t ⟨q, _, rfl⟩
    simp
  · exact exists_Ioo_subset_of_SAK_infinite (centralConfig_ratio_SAK n m x y hxy i j hij) hinf

end Smale6R2H1

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R2.H1 :=
  Smale6R2H1.smale6_R2_H1
