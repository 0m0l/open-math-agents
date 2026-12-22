import OMAStatements.S_mo_196195

namespace OMA.S_mo_196195.Proof

section Part1
open scoped Manifold ContDiff Topology
open Set Filter Metric OMA.S_mo_196195
/-! ### Part 1: The Hopf manifold `(ℝⁿ \ {0}) / ℤ` -/

abbrev ER (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev EC (m : ℕ) := EuclideanSpace ℂ (Fin m)
abbrev NonzeroVec (n : ℕ) := {x : ER n // x ≠ 0}

noncomputable instance instVAddHopf (n : ℕ) : VAdd ℤ (NonzeroVec n) where
  vadd k x := ⟨(2 : ℝ) ^ k • x.1, smul_ne_zero (zpow_ne_zero k two_ne_zero) x.2⟩

noncomputable instance instAddActionHopf (n : ℕ) : AddAction ℤ (NonzeroVec n) where
  zero_vadd x := Subtype.ext (by change (2 : ℝ) ^ (0 : ℤ) • x.1 = x.1; simp)
  add_vadd k l x := Subtype.ext (by
    change (2 : ℝ) ^ (k + l) • x.1 = (2 : ℝ) ^ k • ((2 : ℝ) ^ l • x.1)
    rw [zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), mul_smul])

lemma vadd_val {n : ℕ} (k : ℤ) (x : NonzeroVec n) :
    (k +ᵥ x).1 = (2 : ℝ) ^ k • x.1 := rfl

lemma continuous_vadd_const {n : ℕ} (k : ℤ) :
    Continuous (fun x : NonzeroVec n ↦ k +ᵥ x) := by
  change Continuous (fun x : NonzeroVec n ↦
    (⟨(2 : ℝ) ^ k • x.1, smul_ne_zero (zpow_ne_zero k two_ne_zero) x.2⟩ : NonzeroVec n))
  exact Continuous.subtype_mk (continuous_subtype_val.const_smul ((2 : ℝ) ^ k)) _

/-- The Hopf manifold `Hopf n = (ℝⁿ \ {0}) / (x ~ 2^k x)`. -/
def Hopf (n : ℕ) : Type :=
  AddAction.orbitRel.Quotient ℤ (NonzeroVec n)

instance instTopologicalSpaceHopf (n : ℕ) : TopologicalSpace (Hopf n) :=
  inferInstanceAs (TopologicalSpace (Quotient (AddAction.orbitRel ℤ (NonzeroVec n))))

noncomputable def hopfMk {n : ℕ} : NonzeroVec n → Hopf n :=
  Quotient.mk (AddAction.orbitRel ℤ (NonzeroVec n))

lemma hopfMk_surjective (n : ℕ) : Function.Surjective (@hopfMk n) :=
  Quotient.mk_surjective

lemma hopfMk_eq_iff {n : ℕ} (x y : NonzeroVec n) :
    hopfMk x = hopfMk y ↔ ∃ k : ℤ, (2 : ℝ) ^ k • y.1 = x.1 := by
  change Quotient.mk _ x = Quotient.mk _ y ↔ _
  rw [Quotient.eq]
  simp only [AddAction.orbitRel_apply, AddAction.mem_orbit_iff, Subtype.ext_iff, vadd_val]

lemma hopfMk_zpow_smul {n : ℕ} (k : ℤ) (x : NonzeroVec n) :
    hopfMk (k +ᵥ x) = hopfMk x :=
  (hopfMk_eq_iff _ _).2 ⟨k, rfl⟩

lemma hopfMk_zpow_smul_mk {n : ℕ} (k : ℤ) {x : ER n} (hx : x ≠ 0) (hkx : (2 : ℝ) ^ k • x ≠ 0) :
    hopfMk ⟨(2 : ℝ) ^ k • x, hkx⟩ = hopfMk ⟨x, hx⟩ :=
  (hopfMk_eq_iff _ _).2 ⟨k, rfl⟩

lemma continuous_hopfMk (n : ℕ) : Continuous (@hopfMk n) :=
  continuous_quotient_mk'

lemma isOpenMap_hopfMk (n : ℕ) : IsOpenMap (@hopfMk n) := by
  intro V hV
  have hq := @isQuotientMap_quotient_mk' (NonzeroVec n) _ (AddAction.orbitRel ℤ (NonzeroVec n))
  have hpre : (@Quotient.mk' (NonzeroVec n) (AddAction.orbitRel ℤ (NonzeroVec n))) ⁻¹'
      ((@Quotient.mk' (NonzeroVec n) (AddAction.orbitRel ℤ (NonzeroVec n))) '' V) =
      ⋃ k : ℤ, (fun x : NonzeroVec n ↦ k +ᵥ x) ⁻¹' V := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨k, hk⟩ := (hopfMk_eq_iff y x).1 hyx
      refine ⟨k, ?_⟩
      have : k +ᵥ x = y := Subtype.ext hk
      rwa [this]
    · rintro ⟨k, hk⟩
      exact ⟨k +ᵥ x, hk, hopfMk_zpow_smul k x⟩
  have hopen : IsOpen ((@Quotient.mk' (NonzeroVec n) (AddAction.orbitRel ℤ (NonzeroVec n))) '' V) := by
    rw [← hq.isOpen_preimage, hpre]
    exact isOpen_iUnion fun k ↦ hV.preimage (continuous_vadd_const k)
  exact hopen

instance instSecondCountableHopf (n : ℕ) : SecondCountableTopology (Hopf n) := by
  obtain ⟨B, hBcount, -, hBbasis⟩ := TopologicalSpace.exists_countable_basis (NonzeroVec n)
  refine ⟨⟨(fun U ↦ hopfMk '' U) '' B, hBcount.image _, ?_⟩⟩
  refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).eq_generateFrom
  · rintro _ ⟨U, hU, rfl⟩
    exact isOpenMap_hopfMk n U (hBbasis.isOpen hU)
  · intro p W hpW hW
    obtain ⟨x, rfl⟩ := hopfMk_surjective n p
    have hx : x ∈ hopfMk ⁻¹' W := hpW
    have hpreW : IsOpen (hopfMk ⁻¹' W) := hW.preimage (continuous_hopfMk n)
    obtain ⟨U, hUB, hxU, hUW⟩ := hBbasis.exists_subset_of_mem_open hx hpreW
    exact ⟨hopfMk '' U, ⟨U, hUB, rfl⟩, ⟨x, hxU, rfl⟩, Set.image_subset_iff.2 hUW⟩

lemma zpow_two_eq_one_of_bounds {k : ℤ} (h1 : (1 / 2 : ℝ) < (2 : ℝ) ^ k)
    (h2 : (2 : ℝ) ^ k < 2) : k = 0 := by
  by_contra hk
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have hle : k ≤ -1 := by omega
    have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) hle
    norm_num at hpow
    linarith
  · have hge : (1 : ℤ) ≤ k := by omega
    have hpow : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ k :=
      zpow_le_zpow_right₀ (by norm_num) hge
    norm_num at hpow
    linarith

lemma finite_zpow_two_Icc (a b : ℝ) (ha : 0 < a) :
    {k : ℤ | a ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ b}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt b
  obtain ⟨M, hM⟩ := exists_nat_gt a⁻¹
  refine (Set.finite_Icc (-(M : ℤ)) (N : ℤ)).subset fun k ⟨hka, hkb⟩ ↦ ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    have h1 : (2 : ℝ) ^ k < (2 : ℝ) ^ (-(M : ℤ)) :=
      zpow_lt_zpow_right₀ (by norm_num) h
    have h2 : (M : ℝ) < (2 : ℝ) ^ M := by
      exact_mod_cast Nat.lt_two_pow_self (n := M)
    have h3 : (2 : ℝ) ^ (-(M : ℤ)) < a := by
      rw [zpow_neg, zpow_natCast]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      have : a⁻¹ < (2 : ℝ) ^ M := hM.trans h2
      rw [inv_lt_comm₀ ha hpos] at this
      exact this
    linarith
  · by_contra h
    push Not at h
    have h1 : (2 : ℝ) ^ (N : ℤ) < (2 : ℝ) ^ k :=
      zpow_lt_zpow_right₀ (by norm_num) h
    have h2 : (N : ℝ) < (2 : ℝ) ^ N := by
      exact_mod_cast Nat.lt_two_pow_self (n := N)
    rw [zpow_natCast] at h1
    linarith

instance instT2SpaceHopf (n : ℕ) : T2Space (Hopf n) := by
  refine ⟨fun p₁ p₂ hp ↦ ?_⟩
  obtain ⟨x₁, rfl⟩ := hopfMk_surjective n p₁
  obtain ⟨x₂, rfl⟩ := hopfMk_surjective n p₂
  have hne : ∀ k : ℤ, (2 : ℝ) ^ k • x₁.1 ≠ x₂.1 := fun k hk ↦
    hp ((hopfMk_eq_iff x₂ x₁).2 ⟨k, hk⟩).symm
  have hx₁ : 0 < ‖x₁.1‖ := norm_pos_iff.2 x₁.2
  have hx₂ : 0 < ‖x₂.1‖ := norm_pos_iff.2 x₂.2
  let S : Set ℤ := {k : ℤ | (1 / 2 : ℝ) * ‖x₂.1‖ / ‖x₁.1‖ ≤ (2 : ℝ) ^ k ∧
      (2 : ℝ) ^ k ≤ 2 * ‖x₂.1‖ / ‖x₁.1‖}
  have hSfin : S.Finite := finite_zpow_two_Icc _ _ (by positivity)
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      ∀ k ∈ S, δ * (3 * ‖x₂.1‖) < ‖(2 : ℝ) ^ k • x₁.1 - x₂.1‖ := by
    by_cases hSne : S.Nonempty
    · let F : Finset ℤ := hSfin.toFinset
      have hFne : F.Nonempty := by simpa [F] using hSne
      let m := F.inf' hFne (fun k ↦ ‖(2 : ℝ) ^ k • x₁.1 - x₂.1‖)
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro k _
        exact norm_pos_iff.2 (sub_ne_zero.2 (hne k))
      refine ⟨min (1 / 4) (m / (6 * ‖x₂.1‖)), lt_min (by norm_num) (by positivity),
        min_le_left _ _, fun k hk ↦ ?_⟩
      have hkF : k ∈ F := hSfin.mem_toFinset.2 hk
      have hmk : m ≤ ‖(2 : ℝ) ^ k • x₁.1 - x₂.1‖ := Finset.inf'_le _ hkF
      calc min (1 / 4) (m / (6 * ‖x₂.1‖)) * (3 * ‖x₂.1‖)
          ≤ (m / (6 * ‖x₂.1‖)) * (3 * ‖x₂.1‖) := by
            gcongr; exact min_le_right _ _
        _ = m / 2 := by field_simp; ring
        _ < m := by linarith
        _ ≤ ‖(2 : ℝ) ^ k • x₁.1 - x₂.1‖ := hmk
    · refine ⟨1 / 4, by norm_num, le_rfl, fun k hk ↦ (hSne ⟨k, hk⟩).elim⟩
  obtain ⟨δ, hδ_pos, hδ_le, hδ_sep⟩ := hδ_ex
  let U₁ : Set (NonzeroVec n) := Subtype.val ⁻¹' Metric.ball x₁.1 (δ * ‖x₁.1‖)
  let U₂ : Set (NonzeroVec n) := Subtype.val ⁻¹' Metric.ball x₂.1 (δ * ‖x₂.1‖)
  refine ⟨hopfMk '' U₁, hopfMk '' U₂,
    isOpenMap_hopfMk n U₁ (Metric.isOpen_ball.preimage continuous_subtype_val),
    isOpenMap_hopfMk n U₂ (Metric.isOpen_ball.preimage continuous_subtype_val),
    ⟨x₁, Metric.mem_ball_self (by positivity), rfl⟩,
    ⟨x₂, Metric.mem_ball_self (by positivity), rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hEq⟩
  obtain ⟨k, hk⟩ := (hopfMk_eq_iff w₂ w₁).1 hEq
  have h1 : ‖w₁.1 - x₁.1‖ < δ * ‖x₁.1‖ := by
    have : dist w₁.1 x₁.1 < δ * ‖x₁.1‖ := Metric.mem_ball.1 hw₁
    rwa [dist_eq_norm] at this
  have h2 : ‖w₂.1 - x₂.1‖ < δ * ‖x₂.1‖ := by
    have : dist w₂.1 x₂.1 < δ * ‖x₂.1‖ := Metric.mem_ball.1 hw₂
    rwa [dist_eq_norm] at this
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have htri : ‖(2 : ℝ) ^ k • x₁.1 - x₂.1‖ < δ * ((2 : ℝ) ^ k * ‖x₁.1‖ + ‖x₂.1‖) := by
    have heq : (2 : ℝ) ^ k • x₁.1 - x₂.1 = (2 : ℝ) ^ k • (x₁.1 - w₁.1) + (w₂.1 - x₂.1) := by
      rw [← hk]; module
    rw [heq]
    calc ‖(2 : ℝ) ^ k • (x₁.1 - w₁.1) + (w₂.1 - x₂.1)‖
        ≤ ‖(2 : ℝ) ^ k • (x₁.1 - w₁.1)‖ + ‖w₂.1 - x₂.1‖ := norm_add_le _ _
      _ = (2 : ℝ) ^ k * ‖w₁.1 - x₁.1‖ + ‖w₂.1 - x₂.1‖ := by
          rw [norm_smul, Real.norm_of_nonneg h2k_pos.le, norm_sub_rev]
      _ < (2 : ℝ) ^ k * (δ * ‖x₁.1‖) + δ * ‖x₂.1‖ := by gcongr
      _ = δ * ((2 : ℝ) ^ k * ‖x₁.1‖ + ‖x₂.1‖) := by ring
  by_cases hlow : (2 : ℝ) ^ k * ‖x₁.1‖ < (1 / 2 : ℝ) * ‖x₂.1‖
  · have hrev : ‖x₂.1‖ - (2 : ℝ) ^ k * ‖x₁.1‖ ≤ ‖(2 : ℝ) ^ k • x₁.1 - x₂.1‖ := by
      have := norm_sub_norm_le x₂.1 ((2 : ℝ) ^ k • x₁.1)
      rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg h2k_pos.le] at this
      exact this
    have : δ * ((2 : ℝ) ^ k * ‖x₁.1‖ + ‖x₂.1‖) ≤ (1 / 4) * ((1 / 2) * ‖x₂.1‖ + ‖x₂.1‖) := by
      nlinarith
    linarith
  · by_cases hhigh : 2 * ‖x₂.1‖ < (2 : ℝ) ^ k * ‖x₁.1‖
    · have hrev : (2 : ℝ) ^ k * ‖x₁.1‖ - ‖x₂.1‖ ≤ ‖(2 : ℝ) ^ k • x₁.1 - x₂.1‖ := by
        have := norm_sub_norm_le ((2 : ℝ) ^ k • x₁.1) x₂.1
        rw [norm_smul, Real.norm_of_nonneg h2k_pos.le] at this
        exact this
      have : δ * ((2 : ℝ) ^ k * ‖x₁.1‖ + ‖x₂.1‖) ≤ (1 / 4) * ((2 : ℝ) ^ k * ‖x₁.1‖ + ‖x₂.1‖) := by
        nlinarith
      linarith
    · push Not at hlow hhigh
      have hkS : k ∈ S := by
        refine ⟨?_, ?_⟩
        · rw [div_le_iff₀ hx₁]; linarith
        · rw [le_div_iff₀ hx₁]; linarith
      have hsep := hδ_sep k hkS
      have : δ * ((2 : ℝ) ^ k * ‖x₁.1‖ + ‖x₂.1‖) ≤ δ * (3 * ‖x₂.1‖) := by nlinarith
      linarith

/-! ### Explicit real charts and manifold structure on `Hopf n` -/

def hopfBall {n : ℕ} (x₀ : NonzeroVec n) : Set (ER n) :=
  Metric.ball x₀.1 (‖x₀.1‖ / 3)

lemma mem_hopfBall_norm_bounds {n : ℕ} {x₀ : NonzeroVec n} {y : ER n}
    (hy : y ∈ hopfBall x₀) :
    (2 / 3 : ℝ) * ‖x₀.1‖ < ‖y‖ ∧ ‖y‖ < (4 / 3 : ℝ) * ‖x₀.1‖ := by
  have hd : ‖y - x₀.1‖ < ‖x₀.1‖ / 3 := by simpa [hopfBall, dist_eq_norm] using hy
  have h1 : ‖x₀.1‖ - ‖y‖ ≤ ‖y - x₀.1‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le x₀.1 y
  have h2 : ‖y‖ - ‖x₀.1‖ ≤ ‖y - x₀.1‖ := norm_sub_norm_le y x₀.1
  constructor <;> linarith

lemma ne_zero_of_mem_hopfBall {n : ℕ} {x₀ : NonzeroVec n} {y : ER n}
    (hy : y ∈ hopfBall x₀) : y ≠ 0 := by
  have hx₀ : 0 < ‖x₀.1‖ := norm_pos_iff.2 x₀.2
  have h1 := (mem_hopfBall_norm_bounds hy).1
  exact norm_pos_iff.1 (by linarith)

lemma hopfMk_injOn_hopfBall {n : ℕ} (x₀ : NonzeroVec n) :
    ∀ {y₁ y₂ : NonzeroVec n}, y₁.1 ∈ hopfBall x₀ → y₂.1 ∈ hopfBall x₀ →
      hopfMk y₁ = hopfMk y₂ → y₁ = y₂ := by
  intro y₁ y₂ h₁ h₂ heq
  obtain ⟨k, hk⟩ := (hopfMk_eq_iff y₁ y₂).1 heq
  have hx₀ : 0 < ‖x₀.1‖ := norm_pos_iff.2 x₀.2
  have hb₁ := mem_hopfBall_norm_bounds h₁
  have hb₂ := mem_hopfBall_norm_bounds h₂
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hnorm : (2 : ℝ) ^ k * ‖y₂.1‖ = ‖y₁.1‖ := by
    have := congrArg norm hk
    simpa [norm_smul, Real.norm_of_nonneg h2k_pos.le] using this
  have hlo : (1 / 2 : ℝ) < (2 : ℝ) ^ k := by nlinarith
  have hhi : (2 : ℝ) ^ k < 2 := by nlinarith
  have hk0 : k = 0 := zpow_two_eq_one_of_bounds hlo hhi
  subst hk0
  exact Subtype.ext (by simpa using hk.symm)

def hopfChartSource {n : ℕ} (x₀ : NonzeroVec n) : Set (Hopf n) :=
  hopfMk '' (Subtype.val ⁻¹' hopfBall x₀)

lemma isOpen_hopfChartSource {n : ℕ} (x₀ : NonzeroVec n) :
    IsOpen (hopfChartSource x₀) :=
  isOpenMap_hopfMk n _ (Metric.isOpen_ball.preimage continuous_subtype_val)

open Classical in
noncomputable def hopfChartToFun {n : ℕ} (x₀ : NonzeroVec n) (p : Hopf n) : ER n :=
  if hp : ∃ y : NonzeroVec n, y.1 ∈ hopfBall x₀ ∧ hopfMk y = p then (Classical.choose hp).1 else x₀.1

noncomputable def hopfChartInvFun {n : ℕ} (x₀ : NonzeroVec n) (y : ER n) : Hopf n :=
  if hy : y ≠ 0 then hopfMk ⟨y, hy⟩ else hopfMk x₀

lemma hopfChartToFun_apply_mk {n : ℕ} (x₀ : NonzeroVec n) {y : NonzeroVec n}
    (hy : y.1 ∈ hopfBall x₀) : hopfChartToFun x₀ (hopfMk y) = y.1 := by
  have hex : ∃ z : NonzeroVec n, z.1 ∈ hopfBall x₀ ∧ hopfMk z = hopfMk y := ⟨y, hy, rfl⟩
  unfold hopfChartToFun
  rw [dif_pos hex]
  have hspec := Classical.choose_spec hex
  exact congrArg Subtype.val (hopfMk_injOn_hopfBall x₀ hspec.1 hy hspec.2)

lemma hopfChartInvFun_apply {n : ℕ} (x₀ : NonzeroVec n) {y : ER n} (hy : y ≠ 0) :
    hopfChartInvFun x₀ y = hopfMk ⟨y, hy⟩ := by
  unfold hopfChartInvFun
  rw [dif_pos hy]

noncomputable def hopfChart {n : ℕ} (x₀ : NonzeroVec n) :
    OpenPartialHomeomorph (Hopf n) (ER n) where
  toFun := hopfChartToFun x₀
  invFun := hopfChartInvFun x₀
  source := hopfChartSource x₀
  target := hopfBall x₀
  map_source' p hp := by
    obtain ⟨y, hyB, rfl⟩ := hp
    rw [hopfChartToFun_apply_mk x₀ hyB]
    exact hyB
  map_target' y hy := by
    have hne := ne_zero_of_mem_hopfBall hy
    rw [hopfChartInvFun_apply x₀ hne]
    exact ⟨⟨y, hne⟩, hy, rfl⟩
  left_inv' p hp := by
    obtain ⟨y, hyB, rfl⟩ := hp
    rw [hopfChartToFun_apply_mk x₀ hyB, hopfChartInvFun_apply x₀ y.2]
  right_inv' y hy := by
    have hne := ne_zero_of_mem_hopfBall hy
    rw [hopfChartInvFun_apply x₀ hne, hopfChartToFun_apply_mk x₀ (y := ⟨y, hne⟩) hy]
  open_source := isOpen_hopfChartSource x₀
  open_target := Metric.isOpen_ball
  continuousOn_toFun := by
    rw [_root_.continuousOn_iff]
    intro p hp t ht hpt
    obtain ⟨y₀, hy₀B, rfl⟩ := hp
    rw [hopfChartToFun_apply_mk x₀ hy₀B] at hpt
    refine ⟨hopfMk '' (Subtype.val ⁻¹' (t ∩ hopfBall x₀)),
      isOpenMap_hopfMk n _ ((ht.inter Metric.isOpen_ball).preimage continuous_subtype_val),
      ⟨y₀, ⟨hpt, hy₀B⟩, rfl⟩, ?_⟩
    rintro q ⟨⟨y, ⟨hyt, hyB⟩, rfl⟩, _⟩
    change hopfChartToFun x₀ (hopfMk y) ∈ t
    rwa [hopfChartToFun_apply_mk x₀ hyB]
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (hopfBall x₀).domRestrict (hopfChartInvFun x₀) =
        fun y : hopfBall x₀ ↦ hopfMk ⟨y.1, ne_zero_of_mem_hopfBall y.2⟩ := by
      ext y
      exact hopfChartInvFun_apply x₀ (ne_zero_of_mem_hopfBall y.2)
    rw [hEq]
    exact (continuous_hopfMk n).comp (Continuous.subtype_mk continuous_subtype_val _)

lemma hopfChart_symm_apply {n : ℕ} (x₀ : NonzeroVec n) {y : ER n} (hy : y ≠ 0) :
    (hopfChart x₀).symm y = hopfMk ⟨y, hy⟩ :=
  hopfChartInvFun_apply x₀ hy

lemma hopfChart_apply_mk {n : ℕ} (x₀ : NonzeroVec n) {y : NonzeroVec n}
    (hy : y.1 ∈ hopfBall x₀) :
    hopfChart x₀ (hopfMk y) = y.1 :=
  hopfChartToFun_apply_mk x₀ hy

lemma hopfChart_transition_eventuallyEq {n : ℕ} (x₁ x₂ : NonzeroVec n) {y : ER n}
    (hy1 : y ∈ hopfBall x₁) (hy2 : (hopfChart x₁).symm y ∈ hopfChartSource x₂) :
    ∃ k : ℤ, (fun w : ER n ↦ hopfChart x₂ ((hopfChart x₁).symm w)) =ᶠ[𝓝 y]
      fun w : ER n ↦ (2 : ℝ) ^ k • w := by
  have hyne : y ≠ 0 := ne_zero_of_mem_hopfBall hy1
  rw [hopfChart_symm_apply x₁ hyne] at hy2
  obtain ⟨z, hzB, hzeq⟩ := hy2
  obtain ⟨k, hk⟩ := (hopfMk_eq_iff z ⟨y, hyne⟩).1 hzeq
  refine ⟨k, ?_⟩
  let V : Set (ER n) := hopfBall x₁ ∩ (fun w : ER n ↦ (2 : ℝ) ^ k • w) ⁻¹' hopfBall x₂
  have hVopen : IsOpen V :=
    Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (continuous_id.const_smul ((2 : ℝ) ^ k)))
  have hyV : y ∈ V := ⟨hy1, by simpa [hk] using hzB⟩
  filter_upwards [hVopen.mem_nhds hyV] with w hw
  have hwne : w ≠ 0 := ne_zero_of_mem_hopfBall hw.1
  have hkwne : (2 : ℝ) ^ k • w ≠ 0 := smul_ne_zero (zpow_ne_zero k two_ne_zero) hwne
  rw [hopfChart_symm_apply x₁ hwne]
  have hmk : hopfMk ⟨w, hwne⟩ = hopfMk ⟨(2 : ℝ) ^ k • w, hkwne⟩ :=
    (hopfMk_zpow_smul_mk k hwne hkwne).symm
  rw [hmk, hopfChart_apply_mk x₂ (y := ⟨(2 : ℝ) ^ k • w, hkwne⟩) hw.2]

noncomputable instance instChartedSpaceHopf (n : ℕ) :
    ChartedSpace (ER n) (Hopf n) where
  atlas := Set.range (@hopfChart n)
  chartAt p := hopfChart (Quotient.out p)
  mem_chart_source p := by
    refine ⟨Quotient.out p, ?_, Quotient.out_eq p⟩
    exact Metric.mem_ball_self (by have := norm_pos_iff.2 (Quotient.out p).2; positivity)
  chart_mem_atlas p := ⟨Quotient.out p, rfl⟩

instance instIsManifoldHopf (n : ℕ) : IsManifold (𝓡 n) ∞ (Hopf n) := by
  refine isManifold_of_contDiffOn (𝓡 n) ∞ (Hopf n) fun e₁ e₂ he₁ he₂ ↦ ?_
  obtain ⟨x₁, rfl⟩ := he₁
  obtain ⟨x₂, rfl⟩ := he₂
  intro y hy
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ] at hy ⊢
  obtain ⟨k, hev⟩ := hopfChart_transition_eventuallyEq x₁ x₂ hy.1 hy.2
  have hcd : ContDiffAt ℝ ∞ (fun w : ER n ↦ (2 : ℝ) ^ k • w) y :=
    contDiffAt_id.const_smul ((2 : ℝ) ^ k)
  exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt

/-! ### Complex structure on `Hopf n` when `2 * m = n` -/

noncomputable def complexToReal (m n : ℕ) (hmn : 2 * m = n) : EC m ≃L[ℝ] ER n where
  toFun z := WithLp.toLp 2 fun k : Fin n ↦
    if hk : k.val < m then (z ⟨k.val, hk⟩).re else (z ⟨k.val - m, by omega⟩).im
  invFun x := WithLp.toLp 2 fun j : Fin m ↦
    ⟨x ⟨j.val, by omega⟩, x ⟨j.val + m, by omega⟩⟩
  left_inv z := by
    ext j
    apply Complex.ext
    · simp only [Fin.is_lt, ↓reduceDIte]
    · have hnot : ¬ (j.val + m < m) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; apply congrArg z.ofLp; apply Fin.ext; dsimp; omega
  right_inv x := by
    ext k
    simp only
    split_ifs with hk
    · rfl
    · apply congrArg x.ofLp; apply Fin.ext; dsimp; omega
  map_add' z₁ z₂ := by
    ext k
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c z := by
    ext k
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
    split_ifs with hk
    · exact Complex.continuous_re.comp ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℂ) _))
    · exact Complex.continuous_im.comp ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℂ) _))
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℂ)).comp (continuous_pi fun j ↦ ?_)
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) _).prodMk
        (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) _))

noncomputable def hopfComplexChart {m n : ℕ} (hmn : 2 * m = n) (x₀ : NonzeroVec n) :
    OpenPartialHomeomorph (Hopf n) (EC m) :=
  (hopfChart x₀).transHomeomorph (complexToReal m n hmn).symm.toHomeomorph

noncomputable def hopfComplexStructure {m n : ℕ} (hmn : 2 * m = n) :
    ComplexStructure n (Hopf n) :=
  let cs : ChartedSpace (EC m) (Hopf n) :=
    { atlas := Set.range (hopfComplexChart hmn)
      chartAt := fun p ↦ hopfComplexChart hmn (Quotient.out p)
      mem_chart_source := fun p ↦ by
        change p ∈ (hopfChart (Quotient.out p)).source
        exact mem_chart_source (ER n) p
      chart_mem_atlas := fun p ↦ ⟨Quotient.out p, rfl⟩ }
  { complexDim := m
    dim_eq := hmn
    chartedSpace := cs
    isComplexManifold := by
      let _ := cs
      refine isManifold_of_contDiffOn 𝓘(ℂ, EC m) ∞ (Hopf n) fun e₁ e₂ he₁ he₂ ↦ ?_
      obtain ⟨x₁, rfl⟩ := he₁
      obtain ⟨x₂, rfl⟩ := he₂
      intro z hz
      simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
        Function.id_comp, preimage_id, range_id, inter_univ] at hz ⊢
      let eCR := complexToReal m n hmn
      have hy1 : eCR z ∈ hopfBall x₁ := hz.1
      have hy2 : (hopfChart x₁).symm (eCR z) ∈ hopfChartSource x₂ := hz.2
      obtain ⟨k, hev⟩ := hopfChart_transition_eventuallyEq x₁ x₂ hy1 hy2
      have hevC : (fun u : EC m ↦ (hopfComplexChart hmn x₂) ((hopfComplexChart hmn x₁).symm u)) =ᶠ[𝓝 z]
          fun u : EC m ↦ (((2 : ℝ) ^ k : ℂ) • u) := by
        filter_upwards [eCR.continuous.continuousAt.preimage_mem_nhds hev] with u hu
        change eCR.symm (hopfChart x₂ ((hopfChart x₁).symm (eCR u))) = _
        have hu' : hopfChart x₂ ((hopfChart x₁).symm (eCR u)) = (2 : ℝ) ^ k • eCR u := hu
        rw [hu', eCR.symm.map_smul, eCR.symm_apply_apply]
        ext j
        simp [Complex.real_smul]
      have hcd : ContDiffAt ℂ ∞ (fun u : EC m ↦ (((2 : ℝ) ^ k : ℂ) • u)) z :=
        contDiffAt_id.const_smul (((2 : ℝ) ^ k : ℂ))
      exact (hcd.congr_of_eventuallyEq hevC).contDiffWithinAt
    smooth_to_real := by
      let _ := cs
      intro p
      rw [contMDiffAt_iff]
      refine ⟨continuousAt_id, ?_⟩
      simp only [extChartAt_coe, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.comp_id, Function.id_comp, range_id, extChartAt_coe_symm]
      let x₀ := Quotient.out p
      let eCR := complexToReal m n hmn
      have hz : eCR.symm (hopfChart x₀ p) ∈ eCR ⁻¹' (hopfChart x₀).target := by
        show eCR (eCR.symm (hopfChart x₀ p)) ∈ (hopfChart x₀).target
        rw [eCR.apply_symm_apply]
        exact (hopfChart x₀).map_source (mem_chart_source (ER n) p)
      have hopen : IsOpen (eCR ⁻¹' (hopfChart x₀).target) :=
        (hopfChart x₀).open_target.preimage eCR.continuous
      have hev : (fun z : EC m ↦ (hopfChart x₀) ((hopfComplexChart hmn x₀).symm z)) =ᶠ[𝓝 (eCR.symm (hopfChart x₀ p))]
          (eCR : EC m → ER n) := by
        filter_upwards [hopen.mem_nhds hz] with u hu
        change (hopfChart x₀) ((hopfChart x₀).symm (eCR u)) = eCR u
        exact (hopfChart x₀).right_inv hu
      exact (eCR.contDiff.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
    smooth_from_real := by
      let _ := cs
      intro p
      rw [contMDiffAt_iff]
      refine ⟨continuousAt_id, ?_⟩
      simp only [extChartAt_coe, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.comp_id, Function.id_comp, range_id, extChartAt_coe_symm]
      let x₀ := Quotient.out p
      let eCR := complexToReal m n hmn
      have hy : hopfChart x₀ p ∈ (hopfChart x₀).target :=
        (hopfChart x₀).map_source (mem_chart_source (ER n) p)
      have hev : (fun y : ER n ↦ (hopfComplexChart hmn x₀) ((hopfChart x₀).symm y)) =ᶠ[𝓝 (hopfChart x₀ p)]
          (eCR.symm : ER n → EC m) := by
        filter_upwards [(hopfChart x₀).open_target.mem_nhds hy] with u hu
        change eCR.symm ((hopfChart x₀) ((hopfChart x₀).symm u)) = eCR.symm u
        rw [(hopfChart x₀).right_inv hu]
      exact (eCR.symm.contDiff.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt }

/-! ### Part 2: Pulling back a symplectic form on `Hopf n` to `ℝⁿ \ {0}` -/

noncomputable def baseVec (n : ℕ) (hn : 0 < n) : NonzeroVec n :=
  ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by
    intro h
    have := congrFun (congrArg WithLp.ofLp h) ⟨0, hn⟩
    simp at this⟩

noncomputable def hopfProj (n : ℕ) (hn : 0 < n) (x : ER n) : Hopf n :=
  if hx : x ≠ 0 then hopfMk ⟨x, hx⟩ else hopfMk (baseVec n hn)

lemma hopfProj_apply {n : ℕ} (hn : 0 < n) {x : ER n} (hx : x ≠ 0) :
    hopfProj n hn x = hopfMk ⟨x, hx⟩ := by
  simp [hopfProj, hx]

lemma hopfProj_zpow_smul {n : ℕ} (hn : 0 < n) (k : ℤ) {x : ER n} (hx : x ≠ 0) :
    hopfProj n hn ((2 : ℝ) ^ k • x) = hopfProj n hn x := by
  have hkx : (2 : ℝ) ^ k • x ≠ 0 := smul_ne_zero (zpow_ne_zero k two_ne_zero) hx
  rw [hopfProj_apply hn hkx, hopfProj_apply hn hx]
  exact hopfMk_zpow_smul k ⟨x, hx⟩

lemma hopfProj_eventuallyEq_chart_symm {n : ℕ} (hn : 0 < n) {x₀ : ER n} (hx₀ : x₀ ≠ 0) :
    ∃ k : ℤ, (2 : ℝ) ^ k • x₀ ∈ (chartAt (ER n) (hopfProj n hn x₀)).target ∧
      hopfProj n hn =ᶠ[𝓝 x₀] fun x ↦ (chartAt (ER n) (hopfProj n hn x₀)).symm ((2 : ℝ) ^ k • x) := by
  set p := hopfProj n hn x₀
  set q := Quotient.out p
  have hp : p = hopfMk ⟨x₀, hx₀⟩ := hopfProj_apply hn hx₀
  have hq : hopfMk q = hopfMk ⟨x₀, hx₀⟩ := (Quotient.out_eq p).trans hp
  obtain ⟨k, hk⟩ := (hopfMk_eq_iff q ⟨x₀, hx₀⟩).1 hq
  have hmemB : (2 : ℝ) ^ k • x₀ ∈ hopfBall q := by
    rw [hk]
    exact Metric.mem_ball_self (by have := norm_pos_iff.2 q.2; positivity)
  refine ⟨k, hmemB, ?_⟩
  have hopen : IsOpen ((fun x : ER n ↦ (2 : ℝ) ^ k • x) ⁻¹' hopfBall q) :=
    Metric.isOpen_ball.preimage (continuous_id.const_smul ((2 : ℝ) ^ k))
  filter_upwards [hopen.mem_nhds hmemB] with x hx
  have hxB : (2 : ℝ) ^ k • x ∈ hopfBall q := hx
  have hkx_ne : (2 : ℝ) ^ k • x ≠ 0 := ne_zero_of_mem_hopfBall hxB
  have hx_ne : x ≠ 0 := by
    intro h0; subst h0; simp at hkx_ne
  rw [hopfProj_apply hn hx_ne, ← hopfMk_zpow_smul_mk k hx_ne hkx_ne]
  exact (hopfChart_symm_apply q hkx_ne).symm

lemma alternating_map_smul_fun {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (α : E [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ) (v : Fin 2 → E) :
    α (fun i ↦ c • v i) = c ^ 2 * α v := by
  have h1 : (fun i : Fin 2 ↦ c • v i) = fun i ↦ (fun _ : Fin 2 ↦ c) i • v i := rfl
  rw [h1, α.map_smul_univ]
  simp [sq]

lemma pullbackTwoForm_eq_of_eventuallyEq_comp_smul {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ER n) M] {f g : ER n → M} {c : ℝ} {x : ER n}
    (form : ∀ q : M, TangentSpace (𝓡 n) q [⋀^Fin 2]→L[ℝ] ℝ)
    (hev : f =ᶠ[𝓝 x] fun w ↦ g (c • w))
    (hmd_g : MDifferentiableAt (𝓡 n) (𝓡 n) g (c • x)) :
    pullbackTwoForm f form x = c ^ 2 • pullbackTwoForm g form (c • x) := by
  have hfx : f x = g (c • x) := hev.self_of_nhds
  have hmd_s : MDifferentiableAt (𝓡 n) (𝓡 n) (fun w : ER n ↦ c • w) x :=
    ((hasFDerivAt_id x).const_smul c).differentiableAt.mdifferentiableAt
  have hcomp_eq : mfderiv (𝓡 n) (𝓡 n) (g ∘ fun w : ER n ↦ c • w) x =
      (mfderiv (𝓡 n) (𝓡 n) g (c • x)).comp (mfderiv (𝓡 n) (𝓡 n) (fun w : ER n ↦ c • w) x) :=
    mfderiv_comp x hmd_g hmd_s
  have hmf_eq : mfderiv (𝓡 n) (𝓡 n) f x = mfderiv (𝓡 n) (𝓡 n) (g ∘ fun w : ER n ↦ c • w) x :=
    hev.mfderiv_eq
  have hlin : ∀ v : ER n, (mfderiv (𝓡 n) (𝓡 n) (fun w : ER n ↦ c • w) x v : ER n) = c • v := by
    intro v
    have h1 : mfderiv (𝓡 n) (𝓡 n) (fun w : ER n ↦ c • w) x =
        fderiv ℝ (fun w : ER n ↦ c • w) x := mfderiv_eq_fderiv
    have h2 : fderiv ℝ (fun w : ER n ↦ c • w) x = c • ContinuousLinearMap.id ℝ (ER n) :=
      ((hasFDerivAt_id x).const_smul c).fderiv
    have h3 : mfderiv (𝓡 n) (𝓡 n) (fun w : ER n ↦ c • w) x =
        (c • ContinuousLinearMap.id ℝ (ER n) : ER n →L[ℝ] ER n) := h1.trans h2
    exact congrFun (congrArg DFunLike.coe h3) v
  have hpt : ∀ (q₁ q₂ : M) (hq : q₁ = q₂)
      (L₁ : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) q₁)
      (L₂ : TangentSpace (𝓡 n) (c • x) →L[ℝ] TangentSpace (𝓡 n) q₂),
      (∀ u : ER n, (L₁ u : ER n) = c • (L₂ u : ER n)) →
      (form q₁).compContinuousLinearMap L₁ = c ^ 2 • (form q₂).compContinuousLinearMap L₂ := by
    rintro q _ rfl L₁ L₂ hL
    ext v
    change form q (fun i ↦ L₁ (v i)) = c ^ 2 * form q (fun i ↦ L₂ (v i))
    have hfn : (fun i : Fin 2 ↦ L₁ (v i)) = fun i ↦ c • L₂ (v i) :=
      funext fun i ↦ hL (v i)
    rw [hfn, alternating_map_smul_fun]
  refine hpt (f x) (g (c • x)) hfx (mfderiv (𝓡 n) (𝓡 n) f x) (mfderiv (𝓡 n) (𝓡 n) g (c • x)) ?_
  intro u
  have h1 : (mfderiv (𝓡 n) (𝓡 n) f x u : ER n) =
      (mfderiv (𝓡 n) (𝓡 n) (g ∘ fun w : ER n ↦ c • w) x u : ER n) := by
    rw [hmf_eq]
    rfl
  rw [h1, hcomp_eq]
  change ((mfderiv (𝓡 n) (𝓡 n) g (c • x)) (mfderiv (𝓡 n) (𝓡 n) (fun w : ER n ↦ c • w) x u) : ER n) = _
  have h2 : (mfderiv (𝓡 n) (𝓡 n) (fun w : ER n ↦ c • w) x u : TangentSpace (𝓡 n) (c • x)) =
      c • (u : TangentSpace (𝓡 n) (c • x)) := hlin u
  rw [h2]
  exact (mfderiv (𝓡 n) (𝓡 n) g (c • x)).map_smul c (u : TangentSpace (𝓡 n) (c • x))

lemma extDeriv_smul_comp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E [⋀^Fin 2]→L[ℝ] ℝ} {c a : ℝ} {x : E}
    (hg : DifferentiableAt ℝ g (a • x)) :
    extDeriv (fun y ↦ c • g (a • y)) x = (c * a) • extDeriv g (a • x) := by
  have hcomp : HasFDerivAt (fun y : E ↦ g (a • y))
      ((fderiv ℝ g (a • x)).comp (a • ContinuousLinearMap.id ℝ E)) x :=
    hg.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul a)
  have hfull : HasFDerivAt (fun y : E ↦ c • g (a • y))
      (c • ((fderiv ℝ g (a • x)).comp (a • ContinuousLinearMap.id ℝ E))) x :=
    hcomp.const_smul c
  have hf : fderiv ℝ (fun y : E ↦ c • g (a • y)) x = (c * a) • fderiv ℝ g (a • x) := by
    rw [hfull.fderiv]
    ext v w
    simp [mul_smul, smul_eq_mul]
  simp only [extDeriv, hf, ContinuousAlternatingMap.alternatizeUncurryFin_smul]

lemma pullback_symplectic_properties {n : ℕ} (hn : 0 < n) (symp : SymplecticForm n (Hopf n)) :
    let omega := pullbackTwoForm (hopfProj n hn) symp.toFun
    ContDiffOn ℝ ∞ omega {(0 : ER n)}ᶜ ∧
    (∀ x : ER n, x ≠ 0 → extDeriv omega x = 0) ∧
    (∀ x : ER n, x ≠ 0 → ∀ v : ER n, (∀ w : ER n, omega x ![v, w] = 0) → v = 0) ∧
    (∀ x : ER n, x ≠ 0 → (4 : ℝ) • omega ((2 : ℝ) • x) = omega x) := by
  intro omega
  have hlocal : ∀ x₀ : ER n, x₀ ≠ 0 →
      let e := chartAt (ER n) (hopfProj n hn x₀)
      ∃ k : ℤ, (2 : ℝ) ^ k • x₀ ∈ e.target ∧
        omega =ᶠ[𝓝 x₀] fun x ↦ ((2 : ℝ) ^ k) ^ 2 •
          pullbackTwoForm e.symm symp.toFun ((2 : ℝ) ^ k • x) := by
    intro x₀ hx₀ e
    obtain ⟨k, hmem, hev⟩ := hopfProj_eventuallyEq_chart_symm hn hx₀
    refine ⟨k, hmem, ?_⟩
    have hopen : IsOpen ((fun x : ER n ↦ (2 : ℝ) ^ k • x) ⁻¹' e.target) :=
      e.open_target.preimage (continuous_id.const_smul ((2 : ℝ) ^ k))
    filter_upwards [hev.eventuallyEq_nhds, hopen.mem_nhds hmem] with x hxe hxmem
    have hmd_e : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm ((2 : ℝ) ^ k • x) :=
      ((contMDiffOn_chart_symm (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
        (e.open_target.mem_nhds hxmem)
    exact pullbackTwoForm_eq_of_eventuallyEq_comp_smul symp.toFun hxe hmd_e
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Smooth
    intro x₀ hx₀
    have hx₀' : x₀ ≠ 0 := hx₀
    obtain ⟨k, hmem, hev⟩ := hlocal x₀ hx₀'
    let e := chartAt (ER n) (hopfProj n hn x₀)
    have hsm : ContDiffAt ℝ ∞ (pullbackTwoForm e.symm symp.toFun) ((2 : ℝ) ^ k • x₀) :=
      (symp.smooth (hopfProj n hn x₀)).contDiffAt (e.open_target.mem_nhds hmem)
    have hcd : ContDiffAt ℝ ∞
        (fun x ↦ ((2 : ℝ) ^ k) ^ 2 • pullbackTwoForm e.symm symp.toFun ((2 : ℝ) ^ k • x)) x₀ :=
      (hsm.comp x₀ (contDiffAt_id.const_smul ((2 : ℝ) ^ k))).const_smul _
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  · -- Closed
    intro x₀ hx₀
    obtain ⟨k, hmem, hev⟩ := hlocal x₀ hx₀
    let e := chartAt (ER n) (hopfProj n hn x₀)
    have hdiff : DifferentiableAt ℝ (pullbackTwoForm e.symm symp.toFun) ((2 : ℝ) ^ k • x₀) :=
      ((symp.smooth (hopfProj n hn x₀)).contDiffAt (e.open_target.mem_nhds hmem)).differentiableAt
        (by simp)
    rw [hev.extDeriv_eq, extDeriv_smul_comp_smul hdiff, symp.closed (hopfProj n hn x₀) _ hmem,
      smul_zero]
  · -- Nondegenerate
    intro x₀ hx₀ v hv
    let p := hopfProj n hn x₀
    let e := chartAt (ER n) p
    obtain ⟨k, hmem, hev_proj⟩ := hopfProj_eventuallyEq_chart_symm hn hx₀
    have hproj_eq : p = e.symm ((2 : ℝ) ^ k • x₀) := hev_proj.self_of_nhds
    have hep : e p = (2 : ℝ) ^ k • x₀ := by
      rw [hproj_eq, e.right_inv hmem]
    have hmd_e : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm ((2 : ℝ) ^ k • x₀) :=
      ((contMDiffOn_chart_symm (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
        (e.open_target.mem_nhds hmem)
    have hom_eq : omega x₀ = ((2 : ℝ) ^ k) ^ 2 • pullbackTwoForm e.symm symp.toFun (e p) := by
      rw [hep]
      exact pullbackTwoForm_eq_of_eventuallyEq_comp_smul symp.toFun hev_proj hmd_e
    have hmf_id : ∀ z : ER n, (mfderiv (𝓡 n) (𝓡 n) e.symm (e p) z : ER n) = z := by
      intro z
      have hhas : HasMFDerivAt (𝓡 n) (𝓡 n) e.symm (e p)
          (ContinuousLinearMap.id ℝ (ER n) :
            TangentSpace (𝓡 n) (e p) →L[ℝ] TangentSpace (𝓡 n) (e.symm (e p))) := by
        refine ⟨e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (hep ▸ hmem)), ?_⟩
        have hev1 : (extChartAt (𝓡 n) (e.symm (e p)) ∘ e.symm ∘ (extChartAt (𝓡 n) (e p)).symm) =ᶠ[𝓝 (e p)] id := by
          have hleft : e.symm (e p) = p := e.left_inv (mem_chart_source (ER n) p)
          filter_upwards [e.open_target.mem_nhds (hep ▸ hmem)] with y hy
          simp only [Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
            modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq, hleft]
          exact e.right_inv hy
        exact ((hasFDerivAt_id (e p)).congr_of_eventuallyEq hev1).hasFDerivWithinAt
      have heq := hhas.mfderiv
      exact congrFun (congrArg DFunLike.coe heq) z
    have hpb_eq : ∀ u w : ER n, pullbackTwoForm e.symm symp.toFun (e p) ![u, w] =
        symp.toFun p ![u, w] := by
      intro u w
      have hleft : e.symm (e p) = p := e.left_inv (mem_chart_source (ER n) p)
      have hpt : ∀ (q₁ q₂ : Hopf n) (hq : q₁ = q₂)
          (L : TangentSpace (𝓡 n) (e p) →L[ℝ] TangentSpace (𝓡 n) q₁),
          (∀ z : ER n, (L z : ER n) = z) →
          (symp.toFun q₁).compContinuousLinearMap L ![u, w] = symp.toFun q₂ ![u, w] := by
        rintro q _ rfl L hL
        change symp.toFun q (fun i ↦ L (![u, w] i)) = symp.toFun q ![u, w]
        congr 1; ext i; exact hL (![u, w] i)
      exact hpt (e.symm (e p)) p hleft (mfderiv (𝓡 n) (𝓡 n) e.symm (e p)) hmf_id
    have hpow_ne : ((2 : ℝ) ^ k) ^ 2 ≠ 0 := pow_ne_zero 2 (zpow_ne_zero k two_ne_zero)
    apply symp.nondegenerate p v
    intro w
    have h1 := hv w
    rw [hom_eq] at h1
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h1
    have h2 : pullbackTwoForm e.symm symp.toFun (e p) ![v, w] = 0 :=
      (mul_eq_zero.1 h1).resolve_left hpow_ne
    rwa [hpb_eq v w] at h2
  · -- Scaling invariance: 4 • omega (2 • x) = omega x
    intro x₀ hx₀
    have h2x₀ : (2 : ℝ) • x₀ ≠ 0 := smul_ne_zero two_ne_zero hx₀
    have hev : hopfProj n hn =ᶠ[𝓝 x₀] fun w : ER n ↦ hopfProj n hn ((2 : ℝ) • w) := by
      filter_upwards [isOpen_ne.mem_nhds hx₀] with w hw
      exact (hopfProj_zpow_smul hn 1 hw).symm.trans (by simp)
    obtain ⟨k, hmem, hev2⟩ := hopfProj_eventuallyEq_chart_symm hn h2x₀
    let e2 := chartAt (ER n) (hopfProj n hn ((2 : ℝ) • x₀))
    have hmd2 : MDifferentiableAt (𝓡 n) (𝓡 n) (hopfProj n hn) ((2 : ℝ) • x₀) := by
      have hmd_e : MDifferentiableAt (𝓡 n) (𝓡 n) e2.symm ((2 : ℝ) ^ k • ((2 : ℝ) • x₀)) :=
        ((contMDiffOn_chart_symm (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
          (e2.open_target.mem_nhds hmem)
      have hmd_s : MDifferentiableAt (𝓡 n) (𝓡 n) (fun w : ER n ↦ (2 : ℝ) ^ k • w) ((2 : ℝ) • x₀) :=
        ((hasFDerivAt_id ((2 : ℝ) • x₀)).const_smul ((2 : ℝ) ^ k)).differentiableAt.mdifferentiableAt
      exact (hmd_e.comp _ hmd_s).congr_of_eventuallyEq hev2
    have hres := pullbackTwoForm_eq_of_eventuallyEq_comp_smul symp.toFun hev hmd2
    change (4 : ℝ) • pullbackTwoForm (hopfProj n hn) symp.toFun ((2 : ℝ) • x₀) =
      pullbackTwoForm (hopfProj n hn) symp.toFun x₀
    rw [hres]
    norm_num

end Part1

section Part3
open scoped ContDiff Topology
open Set Filter Metric MeasureTheory intervalIntegral
/-! ### 3.1 Connectedness of `{x : ER n | ∃ j, k ≤ j.val ∧ x j ≠ 0}` when `k + 2 ≤ n` -/

lemma isPreconnected_tail_ne_zero {n k : ℕ} (hk : k + 2 ≤ n) :
    IsPreconnected {x : ER n | ∃ j : Fin n, k ≤ j.val ∧ x j ≠ 0} := by
  let S : Set (ER n) := {x : ER n | ∃ j : Fin n, k ≤ j.val ∧ x j ≠ 0}
  let a : Fin n := ⟨k, by omega⟩
  let b : Fin n := ⟨k + 1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
  let ea : ER n := EuclideanSpace.single a 1
  let eb : ER n := EuclideanSpace.single b 1
  have hea_S : ea ∈ S := ⟨a, le_rfl, by simp [ea]⟩
  have hseg : ∀ x y : ER n, (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ S) →
      JoinedIn S x y := by
    intro x y hxy
    refine ⟨{
      toFun := fun t ↦ (1 - (t : ℝ)) • x + (t : ℝ) • y
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp
    }, fun t ↦ hxy t.1 t.2⟩
  have hjoin : ∀ x ∈ S, JoinedIn S x ea := by
    intro x hx
    by_cases hgood : 0 ≤ x a ∨ ∃ j : Fin n, k ≤ j.val ∧ j ≠ a ∧ x j ≠ 0
    · apply hseg x ea
      intro t ht
      by_cases ht1 : t = 1
      · subst ht1; simpa using hea_S
      · have h1mt : 0 < 1 - t := by linarith [ht.2, lt_of_le_of_ne ht.2 ht1]
        rcases hgood with hxa | ⟨j, hjk, hja, hxj⟩
        · by_cases hother : ∃ j : Fin n, k ≤ j.val ∧ j ≠ a ∧ x j ≠ 0
          · rcases hother with ⟨j, hjk, hja, hxj⟩
            refine ⟨j, hjk, ?_⟩
            simp [ea, hja, h1mt.ne', hxj]
          · push Not at hother
            obtain ⟨j, hjk, hxj⟩ := hx
            have hja : j = a := by
              by_contra hne
              exact hxj (hother j hjk hne)
            subst hja
            have hpos : 0 < x a := lt_of_le_of_ne hxa (Ne.symm hxj)
            refine ⟨a, hjk, ?_⟩
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ea,
              PiLp.single_apply, ↓reduceIte]
            have : 0 < (1 - t) * x a + t * 1 := by nlinarith [ht.1]
            exact this.ne'
        · refine ⟨j, hjk, ?_⟩
          simp [ea, hja, h1mt.ne', hxj]
    · push Not at hgood
      rcases hgood with ⟨hxa_neg, hother⟩
      have h1 : JoinedIn S x eb := by
        apply hseg x eb
        intro t ht
        by_cases ht0 : t = 0
        · subst ht0; simpa using hx
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          refine ⟨b, by simp [b], ?_⟩
          have hxb : x b = 0 := hother b (by simp [b]) hab.symm
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eb,
            PiLp.single_apply, ↓reduceIte, hxb, mul_zero, zero_add, mul_one]
          exact ht_pos.ne'
      have h2 : JoinedIn S eb ea := by
        apply hseg eb ea
        intro t ht
        by_cases ht1 : t = 1
        · subst ht1; simpa using hea_S
        · have h1mt : 0 < 1 - t := by linarith [ht.2, lt_of_le_of_ne ht.2 ht1]
          refine ⟨b, by simp [b], ?_⟩
          simp [ea, eb, hab.symm, h1mt.ne']
      exact h1.trans h2
  have hpc : IsPathConnected S := ⟨ea, hea_S, fun x hx ↦ (hjoin x hx).symm⟩
  exact hpc.isConnected.isPreconnected

/-! ### 3.2 Parametric interval integral `C^1` helper -/

lemma hasFDerivAt_and_contDiffOn_intervalIntegral {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {U : Set E} (hU : IsOpen U)
    {F : E → ℝ → V} {F' : E → ℝ → (E →L[ℝ] V)}
    (hF_cont : ContinuousOn (fun p : E × ℝ ↦ F p.1 p.2) (U ×ˢ Icc (0 : ℝ) 1))
    (hF'_cont : ContinuousOn (fun p : E × ℝ ↦ F' p.1 p.2) (U ×ˢ Icc (0 : ℝ) 1))
    (hdiff : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun y ↦ F y t) (F' x t) x) :
    (∀ x ∈ U, HasFDerivAt (fun y ↦ ∫ t in (0 : ℝ)..1, F y t) (∫ t in (0 : ℝ)..1, F' x t) x) ∧
    ContDiffOn ℝ 1 (fun y ↦ ∫ t in (0 : ℝ)..1, F y t) U ∧
    (∀ x ∈ U, IntervalIntegrable (F' x) volume 0 1) := by
  have hlocal : ∀ x₀ ∈ U,
      HasFDerivAt (fun y ↦ ∫ t in (0 : ℝ)..1, F y t) (∫ t in (0 : ℝ)..1, F' x₀ t) x₀ ∧
      ContinuousAt (fun y ↦ ∫ t in (0 : ℝ)..1, F' y t) x₀ := by
    intro x₀ hx₀
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
    have hcb_sub : Metric.closedBall x₀ (r / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
    have hK_comp : IsCompact (Metric.closedBall x₀ (r / 2) ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall x₀ (r / 2)).prod isCompact_Icc
    have hK_sub : Metric.closedBall x₀ (r / 2) ×ˢ Icc (0 : ℝ) 1 ⊆ U ×ˢ Icc (0 : ℝ) 1 :=
      Set.prod_mono hcb_sub Subset.rfl
    have hF'_norm_cont : ContinuousOn (fun p : E × ℝ ↦ ‖F' p.1 p.2‖)
        (Metric.closedBall x₀ (r / 2) ×ˢ Icc (0 : ℝ) 1) :=
      (hF'_cont.mono hK_sub).norm
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hF'_norm_cont
    have hM' : ∀ x ∈ Metric.closedBall x₀ (r / 2), ∀ t ∈ Icc (0 : ℝ) 1, ‖F' x t‖ ≤ M := by
      intro x hx t ht
      have := hM (x, t) ⟨hx, ht⟩
      rwa [Real.norm_of_nonneg (norm_nonneg _)] at this
    have hs_nhds : Metric.closedBall x₀ (r / 2) ∈ 𝓝 x₀ :=
      Metric.closedBall_mem_nhds x₀ (by linarith)
    have hF_meas : ∀ᶠ x in 𝓝 x₀,
        AEStronglyMeasurable (F x) (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
      filter_upwards [hs_nhds] with x hx
      have hcont_t : ContinuousOn (fun t : ℝ ↦ F x t) (Icc 0 1) :=
        hF_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht ↦ ⟨hcb_sub hx, ht⟩)
      have : Set.uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
        rw [Set.uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
      exact (hcont_t.mono this).aestronglyMeasurable measurableSet_uIoc
    have hF_int : IntervalIntegrable (F x₀) volume 0 1 := by
      have hcont_t : ContinuousOn (fun t : ℝ ↦ F x₀ t) (Icc 0 1) :=
        hF_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht ↦ ⟨hx₀, ht⟩)
      exact hcont_t.intervalIntegrable_of_Icc zero_le_one
    have hF'_meas : ∀ x ∈ Metric.closedBall x₀ (r / 2),
        AEStronglyMeasurable (F' x) (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
      intro x hx
      have hcont_t : ContinuousOn (fun t : ℝ ↦ F' x t) (Icc 0 1) :=
        hF'_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht ↦ ⟨hcb_sub hx, ht⟩)
      have : Set.uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
        rw [Set.uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
      exact (hcont_t.mono this).aestronglyMeasurable measurableSet_uIoc
    have hfd : HasFDerivAt (fun y ↦ ∫ t in (0 : ℝ)..1, F y t) (∫ t in (0 : ℝ)..1, F' x₀ t) x₀ := by
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ ↦ M)
        hs_nhds hF_meas hF_int (hF'_meas x₀ (Metric.mem_closedBall_self (by linarith)))
        ?_ intervalIntegrable_const ?_
      · exact Eventually.of_forall fun t ht x hx ↦
          hM' x hx t (by rw [Set.uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht)
      · exact Eventually.of_forall fun t ht x hx ↦
          hdiff x (hcb_sub hx) t
            (by rw [Set.uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht)
    have hcont' : ContinuousAt (fun y ↦ ∫ t in (0 : ℝ)..1, F' y t) x₀ := by
      refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ M)
        (by filter_upwards [hs_nhds] with x hx; exact hF'_meas x hx)
        (by filter_upwards [hs_nhds] with x hx
            exact Eventually.of_forall fun t ht ↦
              hM' x hx t (by rw [Set.uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht))
        intervalIntegrable_const ?_
      refine Eventually.of_forall fun t ht ↦ ?_
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
      have h1 : ContinuousOn (fun y : E ↦ F' y t) U :=
        hF'_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun y hy ↦ ⟨hy, ht_icc⟩)
      exact h1.continuousAt (hU.mem_nhds hx₀)
    exact ⟨hfd, hcont'⟩
  refine ⟨fun x hx ↦ (hlocal x hx).1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hc1 : ContDiffAt ℝ 1 (fun y ↦ ∫ t in (0 : ℝ)..1, F y t) x := by
      rw [contDiffAt_one_iff]
      refine ⟨fun y ↦ ∫ t in (0 : ℝ)..1, F' y t, U, hU.mem_nhds hx,
        fun y hy ↦ (hlocal y hy).2.continuousWithinAt, fun y hy ↦ (hlocal y hy).1⟩
    exact hc1.contDiffWithinAt
  · have hcont_t : ContinuousOn (fun t : ℝ ↦ F' x t) (Icc 0 1) :=
      hF'_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht ↦ ⟨hx, ht⟩)
    exact hcont_t.intervalIntegrable_of_Icc zero_le_one

/-! ### 3.3 Poincaré Lemma for 1-forms and 2-forms on star-shaped open sets -/

def IsStarShaped {E : Type*} [AddCommGroup E] [Module ℝ E] (U : Set E) (p : E) : Prop :=
  ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, p + t • (x - p) ∈ U

lemma er_eq_sum_single {n : ℕ} (x : ER n) :
    x = ∑ j : Fin n, x j • EuclideanSpace.single j (1 : ℝ) := by
  ext k
  simp [Pi.single_apply]

lemma clm_er_apply_eq_sum {n : ℕ} (L : ER n →L[ℝ] ℝ) (x : ER n) :
    L x = ∑ j : Fin n, x j * L (EuclideanSpace.single j (1 : ℝ)) := by
  conv_lhs => rw [er_eq_sum_single x]
  simp [map_sum, map_smul]

lemma er_proj_apply {n : ℕ} (j : Fin n) (x : ER n) :
    (EuclideanSpace.proj j : ER n →L[ℝ] ℝ) x = x j := rfl

lemma clm_intervalIntegrable_comp {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : ℝ → F} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t ↦ L (f t)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

lemma poincare_one_form {n : ℕ}
    {U : Set (ER n)} (hU : IsOpen U) {p : ER n} (hstar : IsStarShaped U p)
    {gamma : ER n → ER n →L[ℝ] ℝ} (hgamma_c1 : ContDiffOn ℝ 1 gamma U)
    (hclosed : ∀ x ∈ U, ∀ v w : ER n, fderiv ℝ gamma x v w = fderiv ℝ gamma x w v) :
    ∃ f : ER n → ℝ, ContDiffOn ℝ 2 f U ∧ ∀ x ∈ U, fderiv ℝ f x = gamma x := by
  let e : Fin n → ER n := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  let γc : Fin n → ER n → ℝ := fun j y ↦ gamma y (e j)
  have hγ_diff : ∀ y ∈ U, DifferentiableAt ℝ gamma y := fun y hy ↦
    (hgamma_c1.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hγc_c1 : ∀ j, ContDiffOn ℝ 1 (γc j) U := fun j ↦
    ((ContinuousLinearMap.apply ℝ ℝ (e j)).contDiff.contDiffOn).comp hgamma_c1 (mapsTo_univ _ _)
  have hγc_diff : ∀ j, ∀ y ∈ U, DifferentiableAt ℝ (γc j) y := fun j y hy ↦
    ((hγc_c1 j).contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hγc_fderiv : ∀ j, ∀ y ∈ U, ∀ v : ER n, fderiv ℝ (γc j) y v = fderiv ℝ gamma y v (e j) := by
    intro j y hy v
    have h1 : HasFDerivAt (γc j)
        ((ContinuousLinearMap.apply ℝ ℝ (e j)).comp (fderiv ℝ gamma y)) y :=
      (ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp y (hγ_diff y hy).hasFDerivAt
    have h2 := congrArg (fun L : ER n →L[ℝ] ℝ ↦ L v) h1.fderiv
    simpa using h2
  have hγc_fderiv_cont : ∀ j, ContinuousOn (fderiv ℝ (γc j)) U := fun j y hy ↦
    (((hγc_c1 j).contDiffAt (hU.mem_nhds hy)).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  let F : ER n → ℝ → ℝ := fun x t ↦ ∑ j : Fin n, (x j - p j) * γc j (p + t • (x - p))
  let F' : ER n → ℝ → (ER n →L[ℝ] ℝ) := fun x t ↦
    ∑ j : Fin n,
      (((x j - p j) * t) • fderiv ℝ (γc j) (p + t • (x - p)) +
        γc j (p + t • (x - p)) • EuclideanSpace.proj j)
  have hmap : ContinuousOn (fun q : ER n × ℝ ↦ p + q.2 • (q.1 - p)) (U ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const.add (continuousOn_snd.smul (continuousOn_fst.sub continuousOn_const))
  have hF_cont : ContinuousOn (fun q : ER n × ℝ ↦ F q.1 q.2) (U ×ˢ Icc (0 : ℝ) 1) := by
    refine continuousOn_finsetSum _ fun j _ ↦ ?_
    have hc1 : ContinuousOn (fun q : ER n × ℝ ↦ q.1 j - p j) (U ×ˢ Icc (0 : ℝ) 1) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp continuous_fst).continuousOn.sub
        continuousOn_const
    have hc2 : ContinuousOn (fun q : ER n × ℝ ↦ γc j (p + q.2 • (q.1 - p))) (U ×ˢ Icc (0 : ℝ) 1) :=
      (hγc_c1 j).continuousOn.comp hmap (fun q hq ↦ hstar q.1 hq.1 q.2 hq.2)
    exact hc1.mul hc2
  have hF'_cont : ContinuousOn (fun q : ER n × ℝ ↦ F' q.1 q.2) (U ×ˢ Icc (0 : ℝ) 1) := by
    refine continuousOn_finsetSum _ fun j _ ↦ ?_
    have hc1 : ContinuousOn (fun q : ER n × ℝ ↦ (q.1 j - p j) * q.2) (U ×ˢ Icc (0 : ℝ) 1) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp continuous_fst).continuousOn.sub
        continuousOn_const).mul continuousOn_snd
    have hd1 : ContinuousOn (fun q : ER n × ℝ ↦ fderiv ℝ (γc j) (p + q.2 • (q.1 - p)))
        (U ×ˢ Icc (0 : ℝ) 1) :=
      (hγc_fderiv_cont j).comp hmap (fun q hq ↦ hstar q.1 hq.1 q.2 hq.2)
    have hc2 : ContinuousOn (fun q : ER n × ℝ ↦ γc j (p + q.2 • (q.1 - p))) (U ×ˢ Icc (0 : ℝ) 1) :=
      (hγc_c1 j).continuousOn.comp hmap (fun q hq ↦ hstar q.1 hq.1 q.2 hq.2)
    exact (hc1.smul hd1).add (hc2.smul continuousOn_const)
  have hdiff : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun y ↦ F y t) (F' x t) x := by
    intro x hx t ht
    have hpt : p + t • (x - p) ∈ U := hstar x hx t ht
    have hlin : HasFDerivAt (fun y : ER n ↦ p + t • (y - p)) (t • ContinuousLinearMap.id ℝ (ER n)) x :=
      (((hasFDerivAt_id x).sub_const p).const_smul t).const_add p
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hcoord : HasFDerivAt (fun y : ER n ↦ y j - p j) (EuclideanSpace.proj j : ER n →L[ℝ] ℝ) x := by
      have h1 : HasFDerivAt (fun y : ER n ↦ (EuclideanSpace.proj j : ER n →L[ℝ] ℝ) y - p j)
          (EuclideanSpace.proj j : ER n →L[ℝ] ℝ) x :=
        (EuclideanSpace.proj j : ER n →L[ℝ] ℝ).hasFDerivAt.sub_const (p j)
      simpa using h1
    have hcomp0 := (hγc_diff j (p + t • (x - p)) hpt).hasFDerivAt.comp x hlin
    have hcomp : HasFDerivAt (fun y : ER n ↦ γc j (p + t • (y - p)))
        ((fderiv ℝ (γc j) (p + t • (x - p))).comp (t • ContinuousLinearMap.id ℝ (ER n))) x :=
      hcomp0
    have hmul := hcoord.mul hcomp
    have heq : (x j - p j) •
          ((fderiv ℝ (γc j) (p + t • (x - p))).comp (t • ContinuousLinearMap.id ℝ (ER n))) +
        γc j (p + t • (x - p)) • EuclideanSpace.proj j =
        ((x j - p j) * t) • fderiv ℝ (γc j) (p + t • (x - p)) +
          γc j (p + t • (x - p)) • EuclideanSpace.proj j := by
      ext v
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
      ring
    exact heq ▸ hmul
  obtain ⟨hfd, -, hF'_int_all⟩ := hasFDerivAt_and_contDiffOn_intervalIntegral hU hF_cont hF'_cont hdiff
  have hf_eq : ∀ x ∈ U, fderiv ℝ (fun y ↦ ∫ t in (0 : ℝ)..1, F y t) x = gamma x := by
    intro x hx
    rw [(hfd x hx).fderiv]
    ext v
    have hF'_int : IntervalIntegrable (F' x) volume 0 1 := hF'_int_all x hx
    have hcomm := (ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm hF'_int
    simp only [ContinuousLinearMap.apply_apply] at hcomm
    rw [← hcomm]
    let g : ℝ → ℝ := fun t ↦ t * gamma (p + t • (x - p)) v
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (F' x t v) t := by
      intro t ht
      have hpt : p + t • (x - p) ∈ U := hstar x hx t ht
      have hline : HasDerivAt (fun s : ℝ ↦ p + s • (x - p)) (x - p) t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (x - p)).const_add p
      have hγt : HasDerivAt (fun s : ℝ ↦ gamma (p + s • (x - p)))
          (fderiv ℝ gamma (p + t • (x - p)) (x - p)) t :=
        (hγ_diff _ hpt).hasFDerivAt.comp_hasDerivAt t hline
      have hγtv : HasDerivAt (fun s : ℝ ↦ gamma (p + s • (x - p)) v)
          (fderiv ℝ gamma (p + t • (x - p)) (x - p) v) t :=
        (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t hγt
      have hmul := (hasDerivAt_id' t).mul hγtv
      have heq : 1 * gamma (p + t • (x - p)) v + t * fderiv ℝ gamma (p + t • (x - p)) (x - p) v =
          F' x t v := by
        have hsum1 : fderiv ℝ gamma (p + t • (x - p)) v (x - p) =
            ∑ j : Fin n, (x j - p j) * fderiv ℝ (γc j) (p + t • (x - p)) v := by
          rw [clm_er_apply_eq_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hγc_fderiv j _ hpt v]; rfl
        have hsum2 : gamma (p + t • (x - p)) v =
            ∑ j : Fin n, v j * γc j (p + t • (x - p)) :=
          clm_er_apply_eq_sum _ v
        rw [hclosed _ hpt (x - p) v, hsum1, hsum2, one_mul, Finset.mul_sum]
        simp only [F', sum_apply, add_apply, smul_apply, smul_eq_mul, er_proj_apply]
        rw [Finset.sum_add_distrib, add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ by ring
        · refine Finset.sum_congr rfl fun j _ ↦ by ring
      exact heq ▸ hmul
    have hF'v_int : IntervalIntegrable (fun t ↦ F' x t v) volume 0 1 :=
      clm_intervalIntegrable_comp (ContinuousLinearMap.apply ℝ ℝ v) hF'_int
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hg_deriv t (by simpa [Set.uIcc_of_le zero_le_one] using ht)) hF'v_int
    simpa [g] using hftc
  refine ⟨fun x ↦ ∫ t in (0 : ℝ)..1, F x t, fun x hx ↦ ?_, hf_eq⟩
  have hc2 : ContDiffAt ℝ 2 (fun y ↦ ∫ t in (0 : ℝ)..1, F y t) x := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨gamma, ⟨U, hU.mem_nhds hx, fun y hy ↦ ?_⟩, hgamma_c1.contDiffAt (hU.mem_nhds hx)⟩
    rw [← hf_eq y hy]
    exact (hfd y hy).differentiableAt.hasFDerivAt
  exact hc2.contDiffWithinAt

/-- Evaluation of a 2-form at a fixed pair `![v, w]` as a continuous linear map. -/
noncomputable def evalTwoForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v w : E) : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun α ↦ α ![v, w]
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (E [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℝ)
    (‖v‖ * ‖w‖)
    (fun α ↦ by
      have h := α.le_opNorm ![v, w]
      simpa [Fin.prod_univ_two, mul_comm, mul_left_comm, mul_assoc] using h)

lemma extDeriv_twoForm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {omega : E → E [⋀^Fin 2]→L[ℝ] ℝ} {x : E} (hdiff : DifferentiableAt ℝ omega x)
    (v₀ v₁ v₂ : E) :
    extDeriv omega x ![v₀, v₁, v₂] =
      fderiv ℝ omega x v₀ ![v₁, v₂] - fderiv ℝ omega x v₁ ![v₀, v₂] +
        fderiv ℝ omega x v₂ ![v₀, v₁] := by
  rw [extDeriv_apply hdiff ![v₀, v₁, v₂], Fin.sum_univ_three]
  have hderiv_eval : ∀ (a b c : E),
      fderiv ℝ (fun y ↦ omega y ![b, c]) x a = fderiv ℝ omega x a ![b, c] := by
    intro a b c
    have hc : HasFDerivAt (fun y ↦ omega y ![b, c])
        ((evalTwoForm b c).comp (fderiv ℝ omega x)) x :=
      (evalTwoForm b c).hasFDerivAt.comp x hdiff.hasFDerivAt
    have := congrArg (fun L : E →L[ℝ] ℝ ↦ L a) hc.fderiv
    simpa [evalTwoForm] using this
  have hr0 : (0 : Fin 3).removeNth ![v₀, v₁, v₂] = ![v₁, v₂] := by
    ext i; fin_cases i <;> rfl
  have hr1 : (1 : Fin 3).removeNth ![v₀, v₁, v₂] = ![v₀, v₂] := by
    ext i; fin_cases i <;> rfl
  have hr2 : (2 : Fin 3).removeNth ![v₀, v₁, v₂] = ![v₀, v₁] := by
    ext i; fin_cases i <;> rfl
  have hv0 : (![v₀, v₁, v₂] : Fin 3 → E) 0 = v₀ := rfl
  have hv1 : (![v₀, v₁, v₂] : Fin 3 → E) 1 = v₁ := rfl
  have hv2 : (![v₀, v₁, v₂] : Fin 3 → E) 2 = v₂ := rfl
  simp only [Fin.val_zero, pow_zero, one_smul, hv0, hr0, hderiv_eval,
    Fin.val_one, pow_one, neg_smul, hv1, hr1,
    Fin.val_two, even_two, Even.neg_pow, one_pow, hv2, hr2]
  ring

lemma twoForm_apply_eq_sum_left {n : ℕ} (A : ER n [⋀^Fin 2]→L[ℝ] ℝ) (u w : ER n) :
    A ![u, w] = ∑ j : Fin n, u j * A ![EuclideanSpace.single j (1 : ℝ), w] := by
  let L : ER n →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ A ![x, w]
      map_add' := fun x₁ x₂ ↦ by
        have h := A.map_update_add ![x₁, w] 0 x₁ x₂
        have h1 : Function.update ![x₁, w] 0 (x₁ + x₂) = ![x₁ + x₂, w] := by ext i; fin_cases i <;> rfl
        have h2 : Function.update ![x₁, w] 0 x₁ = ![x₁, w] := by ext i; fin_cases i <;> rfl
        have h3 : Function.update ![x₁, w] 0 x₂ = ![x₂, w] := by ext i; fin_cases i <;> rfl
        rwa [h1, h2, h3] at h
      map_smul' := fun c x ↦ by
        have h := A.map_update_smul ![x, w] 0 c x
        have h1 : Function.update ![x, w] 0 (c • x) = ![c • x, w] := by ext i; fin_cases i <;> rfl
        have h2 : Function.update ![x, w] 0 x = ![x, w] := by ext i; fin_cases i <;> rfl
        rwa [h1, h2] at h }
  change L u = ∑ j : Fin n, u j * L (EuclideanSpace.single j (1 : ℝ))
  conv_lhs => rw [er_eq_sum_single u]
  simp [map_sum, map_smul]

lemma twoForm_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E [⋀^Fin 2]→L[ℝ] ℝ) (x y : E) : A ![y, x] = -A ![x, y] := by
  have h := A.map_swap ![x, y] (by decide : (0 : Fin 2) ≠ 1)
  have hv : (![x, y] ∘ Equiv.swap (0 : Fin 2) 1) = ![y, x] := by ext i; fin_cases i <;> rfl
  rwa [hv] at h

lemma twoForm_apply_eq_sum_right {n : ℕ} (A : ER n [⋀^Fin 2]→L[ℝ] ℝ) (u w : ER n) :
    A ![u, w] = ∑ k : Fin n, w k * A ![u, EuclideanSpace.single k (1 : ℝ)] := by
  rw [show A ![u, w] = -A ![w, u] by linarith [twoForm_swap A u w],
    twoForm_apply_eq_sum_left A w u, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [twoForm_swap A u (EuclideanSpace.single k (1 : ℝ))]; ring

lemma poincare_two_form {n : ℕ}
    {U : Set (ER n)} (hU : IsOpen U) {p : ER n} (hstar : IsStarShaped U p)
    {omega : ER n → ER n [⋀^Fin 2]→L[ℝ] ℝ} (hω_c1 : ContDiffOn ℝ 1 omega U)
    (hclosed : ∀ x ∈ U, extDeriv omega x = 0) :
    ∃ beta : ER n → ER n →L[ℝ] ℝ, ContDiffOn ℝ 1 beta U ∧
      ∀ x ∈ U, ∀ v w : ER n, fderiv ℝ beta x v w - fderiv ℝ beta x w v = omega x ![v, w] := by
  let e : Fin n → ER n := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  let ωc : Fin n → Fin n → ER n → ℝ := fun j k y ↦ omega y ![e j, e k]
  have hω_diff : ∀ y ∈ U, DifferentiableAt ℝ omega y := fun y hy ↦
    (hω_c1.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hωc_c1 : ∀ j k, ContDiffOn ℝ 1 (ωc j k) U := fun j k ↦
    ((evalTwoForm (e j) (e k)).contDiff.contDiffOn).comp hω_c1 (mapsTo_univ _ _)
  have hωc_diff : ∀ j k, ∀ y ∈ U, DifferentiableAt ℝ (ωc j k) y := fun j k y hy ↦
    ((hωc_c1 j k).contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hωc_fderiv : ∀ j k, ∀ y ∈ U, ∀ v : ER n,
      fderiv ℝ (ωc j k) y v = fderiv ℝ omega y v ![e j, e k] := by
    intro j k y hy v
    have h1 : HasFDerivAt (ωc j k)
        ((evalTwoForm (e j) (e k)).comp (fderiv ℝ omega y)) y :=
      (evalTwoForm (e j) (e k)).hasFDerivAt.comp y (hω_diff y hy).hasFDerivAt
    have h2 := congrArg (fun L : ER n →L[ℝ] ℝ ↦ L v) h1.fderiv
    simpa [evalTwoForm] using h2
  have hωc_fderiv_cont : ∀ j k, ContinuousOn (fderiv ℝ (ωc j k)) U := fun j k y hy ↦
    (((hωc_c1 j k).contDiffAt (hU.mem_nhds hy)).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  let Fk : Fin n → ER n → ℝ → ℝ := fun k x t ↦
    ∑ j : Fin n, (t * (x j - p j)) * ωc j k (p + t • (x - p))
  let Fk' : Fin n → ER n → ℝ → (ER n →L[ℝ] ℝ) := fun k x t ↦
    ∑ j : Fin n,
      ((t ^ 2 * (x j - p j)) • fderiv ℝ (ωc j k) (p + t • (x - p)) +
        (t * ωc j k (p + t • (x - p))) • EuclideanSpace.proj j)
  have hcoord_step : ∀ k : Fin n,
      (∀ x ∈ U, HasFDerivAt (fun y ↦ ∫ t in (0 : ℝ)..1, Fk k y t)
          (∫ t in (0 : ℝ)..1, Fk' k x t) x) ∧
      ContDiffOn ℝ 1 (fun y ↦ ∫ t in (0 : ℝ)..1, Fk k y t) U ∧
      ∀ x ∈ U, IntervalIntegrable (Fk' k x) volume 0 1 := by
    intro k
    have hmap : ContinuousOn (fun q : ER n × ℝ ↦ p + q.2 • (q.1 - p)) (U ×ˢ Icc (0 : ℝ) 1) :=
      continuousOn_const.add (continuousOn_snd.smul (continuousOn_fst.sub continuousOn_const))
    have hF_cont : ContinuousOn (fun q : ER n × ℝ ↦ Fk k q.1 q.2) (U ×ˢ Icc (0 : ℝ) 1) := by
      refine continuousOn_finsetSum _ fun j _ ↦ ?_
      have hc1 : ContinuousOn (fun q : ER n × ℝ ↦ q.2 * (q.1 j - p j)) (U ×ˢ Icc (0 : ℝ) 1) :=
        continuousOn_snd.mul
          (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp continuous_fst).continuousOn.sub
            continuousOn_const)
      have hc2 : ContinuousOn (fun q : ER n × ℝ ↦ ωc j k (p + q.2 • (q.1 - p)))
          (U ×ˢ Icc (0 : ℝ) 1) :=
        (hωc_c1 j k).continuousOn.comp hmap (fun q hq ↦ hstar q.1 hq.1 q.2 hq.2)
      exact hc1.mul hc2
    have hF'_cont : ContinuousOn (fun q : ER n × ℝ ↦ Fk' k q.1 q.2) (U ×ˢ Icc (0 : ℝ) 1) := by
      refine continuousOn_finsetSum _ fun j _ ↦ ?_
      have hc1 : ContinuousOn (fun q : ER n × ℝ ↦ q.2 ^ 2 * (q.1 j - p j)) (U ×ˢ Icc (0 : ℝ) 1) :=
        (continuousOn_snd.pow 2).mul
          (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp continuous_fst).continuousOn.sub
            continuousOn_const)
      have hd1 : ContinuousOn (fun q : ER n × ℝ ↦ fderiv ℝ (ωc j k) (p + q.2 • (q.1 - p)))
          (U ×ˢ Icc (0 : ℝ) 1) :=
        (hωc_fderiv_cont j k).comp hmap (fun q hq ↦ hstar q.1 hq.1 q.2 hq.2)
      have hc2 : ContinuousOn (fun q : ER n × ℝ ↦ q.2 * ωc j k (p + q.2 • (q.1 - p)))
          (U ×ˢ Icc (0 : ℝ) 1) :=
        continuousOn_snd.mul ((hωc_c1 j k).continuousOn.comp hmap (fun q hq ↦ hstar q.1 hq.1 q.2 hq.2))
      exact (hc1.smul hd1).add (hc2.smul continuousOn_const)
    have hdiff : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun y ↦ Fk k y t) (Fk' k x t) x := by
      intro x hx t ht
      have hpt : p + t • (x - p) ∈ U := hstar x hx t ht
      have hlin : HasFDerivAt (fun y : ER n ↦ p + t • (y - p)) (t • ContinuousLinearMap.id ℝ (ER n)) x :=
        (((hasFDerivAt_id x).sub_const p).const_smul t).const_add p
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have hcoord : HasFDerivAt (fun y : ER n ↦ t * (y j - p j))
          (t • (EuclideanSpace.proj j : ER n →L[ℝ] ℝ)) x := by
        have h1 : HasFDerivAt (fun y : ER n ↦ t * ((EuclideanSpace.proj j : ER n →L[ℝ] ℝ) y - p j))
            (t • (EuclideanSpace.proj j : ER n →L[ℝ] ℝ)) x :=
          ((EuclideanSpace.proj j : ER n →L[ℝ] ℝ).hasFDerivAt.sub_const (p j)).const_mul t
        simpa using h1
      have hcomp0 := (hωc_diff j k (p + t • (x - p)) hpt).hasFDerivAt.comp x hlin
      have hcomp : HasFDerivAt (fun y : ER n ↦ ωc j k (p + t • (y - p)))
          ((fderiv ℝ (ωc j k) (p + t • (x - p))).comp (t • ContinuousLinearMap.id ℝ (ER n))) x :=
        hcomp0
      have hmul := hcoord.mul hcomp
      have heq : (t * (x j - p j)) •
            ((fderiv ℝ (ωc j k) (p + t • (x - p))).comp (t • ContinuousLinearMap.id ℝ (ER n))) +
          ωc j k (p + t • (x - p)) • (t • EuclideanSpace.proj j) =
          (t ^ 2 * (x j - p j)) • fderiv ℝ (ωc j k) (p + t • (x - p)) +
            (t * ωc j k (p + t • (x - p))) • EuclideanSpace.proj j := by
        ext v
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
        ring
      exact heq ▸ hmul
    exact hasFDerivAt_and_contDiffOn_intervalIntegral hU hF_cont hF'_cont hdiff
  let betaCoord : Fin n → ER n → ℝ := fun k x ↦ ∫ t in (0 : ℝ)..1, Fk k x t
  let beta : ER n → ER n →L[ℝ] ℝ := fun x ↦ ∑ k : Fin n, betaCoord k x • EuclideanSpace.proj k
  have hbeta_c1 : ContDiffOn ℝ 1 beta U :=
    ContDiffOn.sum fun k _ ↦ (hcoord_step k).2.1.smul contDiffOn_const
  refine ⟨beta, hbeta_c1, fun x hx v w ↦ ?_⟩
  have hbeta_fderiv : ∀ a b : ER n,
      fderiv ℝ beta x a b =
        ∫ t in (0 : ℝ)..1,
          (t ^ 2 * fderiv ℝ omega (p + t • (x - p)) a ![x - p, b] +
            t * omega (p + t • (x - p)) ![a, b]) := by
    intro a b
    have hfd_beta : HasFDerivAt beta
        (∑ k : Fin n,
          (∫ t in (0 : ℝ)..1, Fk' k x t).smulRight (EuclideanSpace.proj k : ER n →L[ℝ] ℝ)) x :=
      HasFDerivAt.fun_sum fun k _ ↦
        ((hcoord_step k).1 x hx).smul_const (EuclideanSpace.proj k : ER n →L[ℝ] ℝ)
    have happly : fderiv ℝ beta x a b =
        ∑ k : Fin n, b k * ((∫ t in (0 : ℝ)..1, Fk' k x t) a) := by
      rw [hfd_beta.fderiv]
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
        er_proj_apply]
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [happly]
    have hcomm_k : ∀ k : Fin n,
        b k * ((∫ t in (0 : ℝ)..1, Fk' k x t) a) =
          ∫ t in (0 : ℝ)..1, b k * (Fk' k x t a) := fun k ↦ by
      have h1 := (ContinuousLinearMap.apply ℝ ℝ a).intervalIntegral_comp_comm ((hcoord_step k).2.2 x hx)
      simp only [ContinuousLinearMap.apply_apply] at h1
      rw [← h1, ← intervalIntegral.integral_const_mul]
    simp_rw [hcomm_k]
    have hint_k : ∀ k : Fin n, IntervalIntegrable (fun t ↦ b k * Fk' k x t a) volume 0 1 := fun k ↦
      (clm_intervalIntegrable_comp (ContinuousLinearMap.apply ℝ ℝ a) ((hcoord_step k).2.2 x hx)).const_mul _
    rw [← intervalIntegral.integral_finsetSum (fun k _ ↦ hint_k k)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpt : p + t • (x - p) ∈ U := hstar x hx t ht
    have h1 : fderiv ℝ omega (p + t • (x - p)) a ![x - p, b] =
        ∑ k : Fin n, b k * ∑ j : Fin n, (x j - p j) * fderiv ℝ (ωc j k) (p + t • (x - p)) a := by
      rw [twoForm_apply_eq_sum_right]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [twoForm_apply_eq_sum_left]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hωc_fderiv j k _ hpt a]; rfl
    have h2 : omega (p + t • (x - p)) ![a, b] =
        ∑ k : Fin n, b k * ∑ j : Fin n, a j * ωc j k (p + t • (x - p)) := by
      rw [twoForm_apply_eq_sum_right]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      exact twoForm_apply_eq_sum_left _ a (e k)
    rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fk', sum_apply, add_apply, smul_apply, smul_eq_mul, er_proj_apply]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hbeta_fderiv v w, hbeta_fderiv w v]
  let hfun : ER n → ER n → ℝ → ℝ := fun a b t ↦
    t ^ 2 * fderiv ℝ omega (p + t • (x - p)) a ![x - p, b] + t * omega (p + t • (x - p)) ![a, b]
  have hh_int : ∀ a b : ER n, IntervalIntegrable (hfun a b) volume 0 1 := fun a b ↦ by
    have hcont : ContinuousOn (hfun a b) (Icc 0 1) := by
      have hline_c : ContinuousOn (fun t : ℝ ↦ p + t • (x - p)) (Icc 0 1) :=
        continuousOn_const.add (continuousOn_id.smul continuousOn_const)
      have h1 : ContinuousOn (fun t : ℝ ↦ fderiv ℝ omega (p + t • (x - p)) a ![x - p, b]) (Icc 0 1) := by
        have hfd_c : ContinuousOn (fderiv ℝ omega) U := fun y hy ↦
          ((hω_c1.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
        have hcomp := hfd_c.comp hline_c (fun t ht ↦ hstar x hx t ht)
        exact (evalTwoForm (x - p) b).continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ _ a).continuous.comp_continuousOn hcomp)
      have h2 : ContinuousOn (fun t : ℝ ↦ omega (p + t • (x - p)) ![a, b]) (Icc 0 1) :=
        (evalTwoForm a b).continuous.comp_continuousOn
          (hω_c1.continuousOn.comp hline_c (fun t ht ↦ hstar x hx t ht))
      exact ((continuousOn_id.pow 2).mul h1).add (continuousOn_id.mul h2)
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  rw [← intervalIntegral.integral_sub (hh_int v w) (hh_int w v)]
  let g : ℝ → ℝ := fun t ↦ t ^ 2 * omega (p + t • (x - p)) ![v, w]
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (hfun v w t - hfun w v t) t := by
    intro t ht
    have hpt : p + t • (x - p) ∈ U := hstar x hx t ht
    have hline : HasDerivAt (fun s : ℝ ↦ p + s • (x - p)) (x - p) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (x - p)).const_add p
    have hωt0 : HasDerivAt (fun s : ℝ ↦ omega (p + s • (x - p)))
        (fderiv ℝ omega (p + t • (x - p)) (x - p)) t :=
      (hω_diff (p + t • (x - p)) hpt).hasFDerivAt.comp_hasDerivAt t hline
    have hωt : HasDerivAt (fun s : ℝ ↦ omega (p + s • (x - p)) ![v, w])
        (fderiv ℝ omega (p + t • (x - p)) (x - p) ![v, w]) t :=
      (evalTwoForm v w).hasFDerivAt.comp_hasDerivAt t hωt0
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hmul := hsq.mul hωt
    have heq : 2 * t * omega (p + t • (x - p)) ![v, w] +
        t ^ 2 * fderiv ℝ omega (p + t • (x - p)) (x - p) ![v, w] = hfun v w t - hfun w v t := by
      have hcl := congrArg (fun α : ER n [⋀^Fin 3]→L[ℝ] ℝ ↦ α ![x - p, v, w]) (hclosed _ hpt)
      rw [extDeriv_twoForm_apply (hω_diff _ hpt) (x - p) v w] at hcl
      change _ = (0 : ℝ) at hcl
      have hswap : omega (p + t • (x - p)) ![w, v] = - omega (p + t • (x - p)) ![v, w] :=
        twoForm_swap (omega (p + t • (x - p))) v w
      dsimp only [hfun]
      rw [hswap, show fderiv ℝ omega (p + t • (x - p)) (x - p) ![v, w] =
        fderiv ℝ omega (p + t • (x - p)) v ![x - p, w] -
          fderiv ℝ omega (p + t • (x - p)) w ![x - p, v] by linarith]
      ring
    exact heq ▸ hmul
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hg_deriv t (by simpa [Set.uIcc_of_le zero_le_one] using ht))
    ((hh_int v w).sub (hh_int w v))
  simpa [g] using hftc

/-! ### 3.4 Gluing closed 1-forms on two star-shaped open sets with connected intersection -/

open Classical in
lemma exact_one_form_of_two_starShaped {n : ℕ}
    {U₁ U₂ : Set (ER n)} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {p₁ p₂ : ER n} (hs₁ : IsStarShaped U₁ p₁) (hs₂ : IsStarShaped U₂ p₂)
    (hconn : IsPreconnected (U₁ ∩ U₂))
    {gamma : ER n → ER n →L[ℝ] ℝ} (hgamma_c1 : ContDiffOn ℝ 1 gamma (U₁ ∪ U₂))
    (hclosed : ∀ x ∈ U₁ ∪ U₂, ∀ v w : ER n, fderiv ℝ gamma x v w = fderiv ℝ gamma x w v) :
    ∃ f : ER n → ℝ, ContDiffOn ℝ 2 f (U₁ ∪ U₂) ∧ ∀ x ∈ U₁ ∪ U₂, fderiv ℝ f x = gamma x := by
  obtain ⟨f₁, hf₁_c2, hf₁_eq⟩ :=
    poincare_one_form hU₁ hs₁ (hgamma_c1.mono subset_union_left)
      (fun x hx ↦ hclosed x (Or.inl hx))
  obtain ⟨f₂, hf₂_c2, hf₂_eq⟩ :=
    poincare_one_form hU₂ hs₂ (hgamma_c1.mono subset_union_right)
      (fun x hx ↦ hclosed x (Or.inr hx))
  have hdiff_zero : ∀ x ∈ U₁ ∩ U₂, fderiv ℝ (fun y ↦ f₁ y - f₂ y) x = 0 := by
    intro x ⟨hx₁, hx₂⟩
    have hd₁ := (hf₁_c2.contDiffAt (hU₁.mem_nhds hx₁)).differentiableAt (by simp)
    have hd₂ := (hf₂_c2.contDiffAt (hU₂.mem_nhds hx₂)).differentiableAt (by simp)
    rw [fderiv_fun_sub hd₁ hd₂, hf₁_eq x hx₁, hf₂_eq x hx₂, sub_self]
  have hconst : ∃ c : ℝ, ∀ x ∈ U₁ ∩ U₂, f₁ x - f₂ x = c := by
    refine (hU₁.inter hU₂).exists_is_const_of_fderiv_eq_zero hconn ?_ hdiff_zero
    intro x ⟨hx₁, hx₂⟩
    exact ((hf₁_c2.contDiffAt (hU₁.mem_nhds hx₁)).differentiableAt (by simp)).sub
      ((hf₂_c2.contDiffAt (hU₂.mem_nhds hx₂)).differentiableAt (by simp))
        |>.differentiableWithinAt
  obtain ⟨c, hc⟩ := hconst
  let f : ER n → ℝ := fun x ↦ if x ∈ U₁ then f₁ x else f₂ x + c
  have hf_eq1 : ∀ x ∈ U₁, f =ᶠ[𝓝 x] f₁ := by
    intro x hx
    filter_upwards [hU₁.mem_nhds hx] with y hy
    simp [f, hy]
  have hf_eq2 : ∀ x ∈ U₂, f =ᶠ[𝓝 x] fun y ↦ f₂ y + c := by
    intro x hx
    filter_upwards [hU₂.mem_nhds hx] with y hy
    by_cases hy1 : y ∈ U₁
    · simp only [f, if_pos hy1]
      linarith [hc y ⟨hy1, hy⟩]
    · simp [f, hy1]
  refine ⟨f, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases hx with hx₁ | hx₂
    · exact ((hf₁_c2.contDiffAt (hU₁.mem_nhds hx₁)).congr_of_eventuallyEq (hf_eq1 x hx₁)).contDiffWithinAt
    · exact (((hf₂_c2.contDiffAt (hU₂.mem_nhds hx₂)).add contDiffAt_const).congr_of_eventuallyEq
        (hf_eq2 x hx₂)).contDiffWithinAt
  · rcases hx with hx₁ | hx₂
    · rw [(hf_eq1 x hx₁).fderiv_eq, hf₁_eq x hx₁]
    · rw [(hf_eq2 x hx₂).fderiv_eq, fderiv_add_const, hf₂_eq x hx₂]

/-! ### 3.5 Exactness of closed 2-forms on `ℝⁿ \ {0}` for `n ≥ 4`, and scaling-invariant primitive -/

lemma exact_two_form_punctured {n : ℕ} (hn : 4 ≤ n)
    {omega : ER n → ER n [⋀^Fin 2]→L[ℝ] ℝ}
    (hω_c1 : ContDiffOn ℝ 1 omega {(0 : ER n)}ᶜ)
    (hclosed : ∀ x : ER n, x ≠ 0 → extDeriv omega x = 0) :
    ∃ eta : ER n → ER n →L[ℝ] ℝ, ContDiffOn ℝ 1 eta {(0 : ER n)}ᶜ ∧
      ∀ x : ER n, x ≠ 0 → ∀ v w : ER n,
        fderiv ℝ eta x v w - fderiv ℝ eta x w v = omega x ![v, w] := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let Uplus : Set (ER n) := {x | 0 < x i0 ∨ ∃ j : Fin n, 1 ≤ j.val ∧ x j ≠ 0}
  let Uminus : Set (ER n) := {x | x i0 < 0 ∨ ∃ j : Fin n, 1 ≤ j.val ∧ x j ≠ 0}
  let W : Set (ER n) := {x | ∃ j : Fin n, 1 ≤ j.val ∧ x j ≠ 0}
  let Vplus : Set (ER n) := {x | 0 < x i1 ∨ ∃ j : Fin n, 2 ≤ j.val ∧ x j ≠ 0}
  let Vminus : Set (ER n) := {x | x i1 < 0 ∨ ∃ j : Fin n, 2 ≤ j.val ∧ x j ≠ 0}
  let Z : Set (ER n) := {x | ∃ j : Fin n, 2 ≤ j.val ∧ x j ≠ 0}
  have hcoord : ∀ j : Fin n, Continuous (fun x : ER n ↦ x j) :=
    fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j
  have hW_open : IsOpen W := by
    have : W = ⋃ (j : Fin n) (_ : 1 ≤ j.val), (fun x : ER n ↦ x j) ⁻¹' {0}ᶜ := by
      ext x; simp [W]
    rw [this]; exact isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ isOpen_ne.preimage (hcoord j)
  have hZ_open : IsOpen Z := by
    have : Z = ⋃ (j : Fin n) (_ : 2 ≤ j.val), (fun x : ER n ↦ x j) ⁻¹' {0}ᶜ := by
      ext x; simp [Z]
    rw [this]; exact isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ isOpen_ne.preimage (hcoord j)
  have hUp_open : IsOpen Uplus :=
    (isOpen_lt continuous_const (hcoord i0)).union hW_open
  have hUm_open : IsOpen Uminus :=
    (isOpen_lt (hcoord i0) continuous_const).union hW_open
  have hVp_open : IsOpen Vplus :=
    (isOpen_lt continuous_const (hcoord i1)).union hZ_open
  have hVm_open : IsOpen Vminus :=
    (isOpen_lt (hcoord i1) continuous_const).union hZ_open
  have hU_union : Uplus ∪ Uminus = {(0 : ER n)}ᶜ := by
    ext x
    simp only [mem_union, mem_compl_iff, mem_singleton_iff, Uplus, Uminus, mem_ofPred_eq]
    constructor
    · rintro (h | h) h0
      · subst h0; rcases h with h | ⟨j, _, hj⟩
        · simp at h
        · exact hj rfl
      · subst h0; rcases h with h | ⟨j, _, hj⟩
        · simp at h
        · exact hj rfl
    · intro hx
      by_cases h0 : x i0 = 0
      · have hex : ∃ j : Fin n, 1 ≤ j.val ∧ x j ≠ 0 := by
          by_contra hall; push Not at hall
          apply hx; ext j
          by_cases hj0 : j.val = 0
          · have : j = i0 := Fin.ext hj0; rw [this, h0]; rfl
          · exact hall j (by omega)
        exact Or.inl (Or.inr hex)
      · rcases lt_or_gt_of_ne h0 with hlt | hgt
        · exact Or.inr (Or.inl hlt)
        · exact Or.inl (Or.inl hgt)
  have hU_inter : Uplus ∩ Uminus = W := by
    ext x
    simp only [mem_inter_iff, Uplus, Uminus, W, mem_ofPred_eq]
    constructor
    · rintro ⟨h1 | hW, h2 | hW⟩
      · linarith
      · exact hW
      · exact hW
      · exact hW
    · intro hW; exact ⟨Or.inr hW, Or.inr hW⟩
  have hV_union : Vplus ∪ Vminus = W := by
    ext x
    simp only [mem_union, Vplus, Vminus, W, mem_ofPred_eq]
    constructor
    · rintro (h | h)
      · rcases h with h | ⟨j, hj, hxj⟩
        · exact ⟨i1, by simp [i1], h.ne'⟩
        · exact ⟨j, by omega, hxj⟩
      · rcases h with h | ⟨j, hj, hxj⟩
        · exact ⟨i1, by simp [i1], h.ne⟩
        · exact ⟨j, by omega, hxj⟩
    · rintro ⟨j, hj, hxj⟩
      by_cases hj1 : j.val = 1
      · have : j = i1 := Fin.ext hj1; subst this
        rcases lt_or_gt_of_ne hxj with hlt | hgt
        · exact Or.inr (Or.inl hlt)
        · exact Or.inl (Or.inl hgt)
      · exact Or.inl (Or.inr ⟨j, by omega, hxj⟩)
  have hV_inter : Vplus ∩ Vminus = Z := by
    ext x
    simp only [mem_inter_iff, Vplus, Vminus, Z, mem_ofPred_eq]
    constructor
    · rintro ⟨h1 | hZ, h2 | hZ⟩
      · linarith
      · exact hZ
      · exact hZ
      · exact hZ
    · intro hZ; exact ⟨Or.inr hZ, Or.inr hZ⟩
  -- Star-shapedness of Uplus, Uminus, Vplus, Vminus
  have hUp_star : IsStarShaped Uplus (EuclideanSpace.single i0 1) := by
    intro x hx t ht
    by_cases ht0 : t = 0
    · subst ht0; left; simp
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      rcases hx with h0 | ⟨j, hj, hxj⟩
      · left
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          PiLp.single_apply, ↓reduceIte]
        nlinarith [ht.1, ht.2]
      · right
        have hji0 : j ≠ i0 := by intro h; subst h; simp [i0] at hj
        refine ⟨j, hj, ?_⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          PiLp.single_apply, hji0, ↓reduceIte, zero_add, sub_zero]
        exact mul_ne_zero htpos.ne' hxj
  have hUm_star : IsStarShaped Uminus (-EuclideanSpace.single i0 1) := by
    intro x hx t ht
    by_cases ht0 : t = 0
    · subst ht0; left; simp
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      rcases hx with h0 | ⟨j, hj, hxj⟩
      · left
        simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          PiLp.single_apply, ↓reduceIte]
        nlinarith [ht.1, ht.2]
      · right
        have hji0 : j ≠ i0 := by intro h; subst h; simp [i0] at hj
        refine ⟨j, hj, ?_⟩
        simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          PiLp.single_apply, hji0, ↓reduceIte, neg_zero, zero_add, sub_zero]
        exact mul_ne_zero htpos.ne' hxj
  have hVp_star : IsStarShaped Vplus (EuclideanSpace.single i1 1) := by
    intro x hx t ht
    by_cases ht0 : t = 0
    · subst ht0; left; simp
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      rcases hx with h1 | ⟨j, hj, hxj⟩
      · left
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          PiLp.single_apply, ↓reduceIte]
        nlinarith [ht.1, ht.2]
      · right
        have hji1 : j ≠ i1 := by intro h; subst h; simp [i1] at hj
        refine ⟨j, hj, ?_⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          PiLp.single_apply, hji1, ↓reduceIte, zero_add, sub_zero]
        exact mul_ne_zero htpos.ne' hxj
  have hVm_star : IsStarShaped Vminus (-EuclideanSpace.single i1 1) := by
    intro x hx t ht
    by_cases ht0 : t = 0
    · subst ht0; left; simp
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      rcases hx with h1 | ⟨j, hj, hxj⟩
      · left
        simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          PiLp.single_apply, ↓reduceIte]
        nlinarith [ht.1, ht.2]
      · right
        have hji1 : j ≠ i1 := by intro h; subst h; simp [i1] at hj
        refine ⟨j, hj, ?_⟩
        simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          PiLp.single_apply, hji1, ↓reduceIte, neg_zero, zero_add, sub_zero]
        exact mul_ne_zero htpos.ne' hxj
  have hUp_sub : Uplus ⊆ {(0 : ER n)}ᶜ := by rw [← hU_union]; exact subset_union_left
  have hUm_sub : Uminus ⊆ {(0 : ER n)}ᶜ := by rw [← hU_union]; exact subset_union_right
  -- Poincaré 2-form on Uplus and Uminus
  obtain ⟨bp, hbp_c1, hbp_eq⟩ :=
    poincare_two_form hUp_open hUp_star (hω_c1.mono hUp_sub) (fun x hx ↦ hclosed x (hUp_sub hx))
  obtain ⟨bm, hbm_c1, hbm_eq⟩ :=
    poincare_two_form hUm_open hUm_star (hω_c1.mono hUm_sub) (fun x hx ↦ hclosed x (hUm_sub hx))
  -- On W = Uplus ∩ Uminus = Vplus ∪ Vminus, bp - bm is closed, hence = df
  have hW_sub_p : W ⊆ Uplus := by rw [← hU_inter]; exact inter_subset_left
  have hW_sub_m : W ⊆ Uminus := by rw [← hU_inter]; exact inter_subset_right
  have hdiff_c1 : ContDiffOn ℝ 1 (fun x ↦ bp x - bm x) (Vplus ∪ Vminus) := by
    rw [hV_union]
    exact (hbp_c1.mono hW_sub_p).sub (hbm_c1.mono hW_sub_m)
  have hdiff_closed : ∀ x ∈ Vplus ∪ Vminus, ∀ v w : ER n,
      fderiv ℝ (fun y ↦ bp y - bm y) x v w = fderiv ℝ (fun y ↦ bp y - bm y) x w v := by
    intro x hx v w
    rw [hV_union] at hx
    have hdp := (hbp_c1.contDiffAt (hUp_open.mem_nhds (hW_sub_p hx))).differentiableAt one_ne_zero
    have hdm := (hbm_c1.contDiffAt (hUm_open.mem_nhds (hW_sub_m hx))).differentiableAt one_ne_zero
    have hsub := fderiv_fun_sub hdp hdm
    have heqp := hbp_eq x (hW_sub_p hx) v w
    have heqm := hbm_eq x (hW_sub_m hx) v w
    rw [hsub]
    simp only [sub_apply]
    linarith
  have hZ_conn : IsPreconnected (Vplus ∩ Vminus) := by
    rw [hV_inter]
    exact isPreconnected_tail_ne_zero (by omega)
  obtain ⟨f, hf_c2, hf_eq⟩ :=
    exact_one_form_of_two_starShaped hVp_open hVm_open hVp_star hVm_star hZ_conn
      hdiff_c1 hdiff_closed
  rw [hV_union] at hf_c2 hf_eq
  -- Smooth partition of unity on {0}ᶜ subordinate to {Uplus, Uminus}
  let ψ : ER n → ℝ := fun x ↦ Real.smoothTransition (x i0 / ‖x‖ + 1 / 2)
  have hψ_c2 : ContDiffOn ℝ 2 ψ {(0 : ER n)}ᶜ := by
    intro x hx
    have hxne : x ≠ 0 := hx
    have hnorm : ContDiffAt ℝ 2 (fun y : ER n ↦ ‖y‖) x := contDiffAt_id.norm ℝ hxne
    have hcoord0 : ContDiffAt ℝ 2 (fun y : ER n ↦ y i0) x :=
      ((EuclideanSpace.proj i0 : ER n →L[ℝ] ℝ).contDiff (n := 2)).contDiffAt
    have hdiv : ContDiffAt ℝ 2 (fun y : ER n ↦ y i0 / ‖y‖ + 1 / 2) x :=
      (hcoord0.div hnorm (norm_ne_zero_iff.2 hxne)).add contDiffAt_const
    exact ((Real.smoothTransition.contDiff (n := 2)).contDiffAt.comp x hdiv).contDiffWithinAt
  open Classical in
  let fp : ER n → ℝ := fun x ↦ if x ∈ W then (1 - ψ x) * f x else 0
  open Classical in
  let fm : ER n → ℝ := fun x ↦ if x ∈ W then -(ψ x * f x) else 0
  have hfp_c2 : ContDiffOn ℝ 2 fp Uplus := by
    intro x hx
    by_cases hxW : x ∈ W
    · have hev : fp =ᶠ[𝓝 x] fun y ↦ (1 - ψ y) * f y := by
        filter_upwards [hW_open.mem_nhds hxW] with y hy
        simp [fp, hy]
      have h1 : ContDiffAt ℝ 2 (fun y ↦ (1 - ψ y) * f y) x :=
        (contDiffAt_const.sub (hψ_c2.contDiffAt (isOpen_ne.mem_nhds (hUp_sub hx)))).mul
          (hf_c2.contDiffAt (hW_open.mem_nhds hxW))
      exact (h1.congr_of_eventuallyEq hev).contDiffWithinAt
    · -- x ∈ Uplus \ W implies x i0 > 0 and all other coords 0, so x i0 / ‖x‖ = 1 > 1/2
      have hx0_pos : 0 < x i0 := hx.resolve_right hxW
      have hnorm_eq : ‖x‖ = x i0 := by
        have hsq : ‖x‖ ^ 2 = x i0 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i0]
          · simp [Real.norm_eq_abs, sq_abs]
          · intro j _ hji0
            have hj1 : 1 ≤ j.val := by
              by_contra hlt; exact hji0 (Fin.ext (by simp [i0]; omega))
            have hxj0 : x j = 0 := by
              by_contra hne; exact hxW ⟨j, hj1, hne⟩
            simp [hxj0]
          · intro habs; exact (habs (Finset.mem_univ i0)).elim
        nlinarith [norm_nonneg x]
      have hratio : (1 / 2 : ℝ) < x i0 / ‖x‖ := by
        rw [hnorm_eq, div_self hx0_pos.ne']; norm_num
      have hopen : IsOpen {y : ER n | y ≠ 0 ∧ (1 / 2 : ℝ) < y i0 / ‖y‖} := by
        have h1 : ContinuousOn (fun y : ER n ↦ y i0 / ‖y‖) {y | y ≠ 0} :=
          (hcoord i0).continuousOn.div continuous_norm.continuousOn
            (fun y hy ↦ norm_ne_zero_iff.2 hy)
        exact h1.isOpen_inter_preimage isOpen_ne isOpen_Ioi
      have hev : fp =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds ⟨hUp_sub hx, hratio⟩] with y hy
        have hψ1 : ψ y = 1 := Real.smoothTransition.one_of_one_le (by linarith [hy.2])
        simp [fp, hψ1]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hfm_c2 : ContDiffOn ℝ 2 fm Uminus := by
    intro x hx
    by_cases hxW : x ∈ W
    · have hev : fm =ᶠ[𝓝 x] fun y ↦ -(ψ y * f y) := by
        filter_upwards [hW_open.mem_nhds hxW] with y hy
        simp [fm, hy]
      have h1 : ContDiffAt ℝ 2 (fun y ↦ -(ψ y * f y)) x :=
        ((hψ_c2.contDiffAt (isOpen_ne.mem_nhds (hUm_sub hx))).mul
          (hf_c2.contDiffAt (hW_open.mem_nhds hxW))).neg
      exact (h1.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hx0_neg : x i0 < 0 := hx.resolve_right hxW
      have hnorm_eq : ‖x‖ = -x i0 := by
        have hsq : ‖x‖ ^ 2 = (-x i0) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i0]
          · simp [Real.norm_eq_abs, sq_abs]
          · intro j _ hji0
            have hj1 : 1 ≤ j.val := by
              by_contra hlt; exact hji0 (Fin.ext (by simp [i0]; omega))
            have hxj0 : x j = 0 := by
              by_contra hne; exact hxW ⟨j, hj1, hne⟩
            simp [hxj0]
          · intro habs; exact (habs (Finset.mem_univ i0)).elim
        nlinarith [norm_nonneg x]
      have hratio : x i0 / ‖x‖ < -(1 / 2 : ℝ) := by
        rw [hnorm_eq, div_neg, div_self hx0_neg.ne]; norm_num
      have hopen : IsOpen {y : ER n | y ≠ 0 ∧ y i0 / ‖y‖ < -(1 / 2 : ℝ)} := by
        have h1 : ContinuousOn (fun y : ER n ↦ y i0 / ‖y‖) {y | y ≠ 0} :=
          (hcoord i0).continuousOn.div continuous_norm.continuousOn
            (fun y hy ↦ norm_ne_zero_iff.2 hy)
        exact h1.isOpen_inter_preimage isOpen_ne isOpen_Iio
      have hev : fm =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds ⟨hUm_sub hx, hratio⟩] with y hy
        have hψ0 : ψ y = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [hy.2])
        simp [fm, hψ0]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  -- Glue η = bp - d(fp) on Uplus, bm - d(fm) on Uminus
  open Classical in
  let eta : ER n → ER n →L[ℝ] ℝ := fun x ↦
    if x ∈ Uplus then bp x - fderiv ℝ fp x else bm x - fderiv ℝ fm x
  have heta_eq_p : ∀ x ∈ Uplus, eta =ᶠ[𝓝 x] fun y ↦ bp y - fderiv ℝ fp y := by
    intro x hx
    filter_upwards [hUp_open.mem_nhds hx] with y hy
    simp [eta, hy]
  have heta_eq_m : ∀ x ∈ Uminus, eta =ᶠ[𝓝 x] fun y ↦ bm y - fderiv ℝ fm y := by
    intro x hx
    filter_upwards [hUm_open.mem_nhds hx] with y hy
    by_cases hyp : y ∈ Uplus
    · have hyW : y ∈ W := by rw [← hU_inter]; exact ⟨hyp, hy⟩
      have hsub_ev : (fun z ↦ fp z - fm z) =ᶠ[𝓝 y] f := by
        filter_upwards [hW_open.mem_nhds hyW] with z hz
        simp only [fp, fm, if_pos hz]
        ring
      have hdp := (hfp_c2.contDiffAt (hUp_open.mem_nhds hyp)).differentiableAt (by simp)
      have hdm := (hfm_c2.contDiffAt (hUm_open.mem_nhds hy)).differentiableAt (by simp)
      have hfd_sub : fderiv ℝ fp y - fderiv ℝ fm y = fderiv ℝ f y := by
        rw [← fderiv_fun_sub hdp hdm, hsub_ev.fderiv_eq]
      simp only [eta, if_pos hyp]
      rw [hf_eq y hyW] at hfd_sub
      ext v
      have := congrArg (fun L : ER n →L[ℝ] ℝ ↦ L v) hfd_sub
      simp only [sub_apply] at this ⊢
      linarith
    · simp [eta, hyp]
  refine ⟨eta, fun x hx ↦ ?_, fun x hx v w ↦ ?_⟩
  · have hxU : x ∈ Uplus ∪ Uminus := by rwa [hU_union]
    rcases hxU with hxp | hxm
    · have h1 : ContDiffAt ℝ 1 (fun y ↦ bp y - fderiv ℝ fp y) x :=
        (hbp_c1.contDiffAt (hUp_open.mem_nhds hxp)).sub
          ((hfp_c2.contDiffAt (hUp_open.mem_nhds hxp)).fderiv_right (m := 1) (by decide))
      exact (h1.congr_of_eventuallyEq (heta_eq_p x hxp)).contDiffWithinAt
    · have h1 : ContDiffAt ℝ 1 (fun y ↦ bm y - fderiv ℝ fm y) x :=
        (hbm_c1.contDiffAt (hUm_open.mem_nhds hxm)).sub
          ((hfm_c2.contDiffAt (hUm_open.mem_nhds hxm)).fderiv_right (m := 1) (by decide))
      exact (h1.congr_of_eventuallyEq (heta_eq_m x hxm)).contDiffWithinAt
  · have hxU : x ∈ Uplus ∪ Uminus := by rw [hU_union]; exact hx
    rcases hxU with hxp | hxm
    · rw [(heta_eq_p x hxp).fderiv_eq]
      have hdb := (hbp_c1.contDiffAt (hUp_open.mem_nhds hxp)).differentiableAt one_ne_zero
      have hfp2 := hfp_c2.contDiffAt (hUp_open.mem_nhds hxp)
      have hdf : DifferentiableAt ℝ (fderiv ℝ fp) x :=
        (hfp2.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
      have hsymm : fderiv ℝ (fderiv ℝ fp) x v w = fderiv ℝ (fderiv ℝ fp) x w v :=
        (hfp2.isSymmSndFDerivAt (by simp)).eq v w
      rw [fderiv_fun_sub hdb hdf]
      simp only [sub_apply]
      linarith [hbp_eq x hxp v w]
    · rw [(heta_eq_m x hxm).fderiv_eq]
      have hdb := (hbm_c1.contDiffAt (hUm_open.mem_nhds hxm)).differentiableAt one_ne_zero
      have hfm2 := hfm_c2.contDiffAt (hUm_open.mem_nhds hxm)
      have hdf : DifferentiableAt ℝ (fderiv ℝ fm) x :=
        (hfm2.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
      have hsymm : fderiv ℝ (fderiv ℝ fm) x v w = fderiv ℝ (fderiv ℝ fm) x w v :=
        (hfm2.isSymmSndFDerivAt (by simp)).eq v w
      rw [fderiv_fun_sub hdb hdf]
      simp only [sub_apply]
      linarith [hbm_eq x hxm v w]

/-! ### 3.6 Scaling-invariant primitive `α` with `dα = ω` and `2 • α (2 • x) = α x` -/

lemma fderiv_smul_comp_smul_oneForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eta : E → E →L[ℝ] ℝ} {c a : ℝ} {x : E} (hd : DifferentiableAt ℝ eta (a • x)) :
    fderiv ℝ (fun y ↦ c • eta (a • y)) x = (c * a) • fderiv ℝ eta (a • x) := by
  have h1 : HasFDerivAt (fun y ↦ c • eta (a • y))
      (c • ((fderiv ℝ eta (a • x)).comp (a • ContinuousLinearMap.id ℝ E))) x :=
    (hd.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul a)).const_smul c
  rw [h1.fderiv]
  ext v w
  simp [mul_smul, smul_eq_mul]

/-- Auxiliary step for Part 3: build a `C^1` primitive `alpha0` of `omega` on `ℝ^n \ {0}` that
satisfies `2 • alpha0 (2 • x) = alpha0 x` on the overlap annulus `7/8 < ‖x‖ < 5/4`. -/
lemma exists_matched_primitive_punctured {n : ℕ} (hn : 4 ≤ n)
    {omega : ER n → ER n [⋀^Fin 2]→L[ℝ] ℝ}
    (hω_c1 : ContDiffOn ℝ 1 omega {(0 : ER n)}ᶜ)
    (hclosed : ∀ x : ER n, x ≠ 0 → extDeriv omega x = 0)
    (hinv : ∀ x : ER n, x ≠ 0 → (4 : ℝ) • omega ((2 : ℝ) • x) = omega x) :
    ∃ alpha0 : ER n → ER n →L[ℝ] ℝ, ContDiffOn ℝ 1 alpha0 {(0 : ER n)}ᶜ ∧
      (∀ x : ER n, x ≠ 0 → ∀ v w : ER n,
        fderiv ℝ alpha0 x v w - fderiv ℝ alpha0 x w v = omega x ![v, w]) ∧
      (∀ x : ER n, 7 / 8 < ‖x‖ → ‖x‖ < 5 / 4 → (2 : ℝ) • alpha0 ((2 : ℝ) • x) = alpha0 x) := by
  obtain ⟨eta, heta_c1, heta_eq⟩ := exact_two_form_punctured hn hω_c1 hclosed
  -- First, 2 • eta (2 • x) - eta x is closed on {0}ᶜ, hence = dg for C^2 function g
  let i0 : Fin n := ⟨0, by omega⟩
  let Uplus : Set (ER n) := {x | 0 < x i0 ∨ ∃ j : Fin n, 1 ≤ j.val ∧ x j ≠ 0}
  let Uminus : Set (ER n) := {x | x i0 < 0 ∨ ∃ j : Fin n, 1 ≤ j.val ∧ x j ≠ 0}
  let W : Set (ER n) := {x | ∃ j : Fin n, 1 ≤ j.val ∧ x j ≠ 0}
  have hcoord : ∀ j : Fin n, Continuous (fun x : ER n ↦ x j) :=
    fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j
  have hW_open : IsOpen W := by
    have : W = ⋃ (j : Fin n) (_ : 1 ≤ j.val), (fun x : ER n ↦ x j) ⁻¹' {0}ᶜ := by
      ext x; simp [W]
    rw [this]; exact isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ isOpen_ne.preimage (hcoord j)
  have hUp_open : IsOpen Uplus := (isOpen_lt continuous_const (hcoord i0)).union hW_open
  have hUm_open : IsOpen Uminus := (isOpen_lt (hcoord i0) continuous_const).union hW_open
  have hU_union : Uplus ∪ Uminus = {(0 : ER n)}ᶜ := by
    ext x
    simp only [mem_union, mem_compl_iff, mem_singleton_iff, Uplus, Uminus, mem_ofPred_eq]
    constructor
    · rintro (h | h) h0
      · subst h0; rcases h with h | ⟨j, _, hj⟩
        · simp at h
        · exact hj rfl
      · subst h0; rcases h with h | ⟨j, _, hj⟩
        · simp at h
        · exact hj rfl
    · intro hx
      by_cases h0 : x i0 = 0
      · have hex : ∃ j : Fin n, 1 ≤ j.val ∧ x j ≠ 0 := by
          by_contra hall; push Not at hall
          apply hx; ext j
          by_cases hj0 : j.val = 0
          · have : j = i0 := Fin.ext hj0; rw [this, h0]; rfl
          · exact hall j (by omega)
        exact Or.inl (Or.inr hex)
      · rcases lt_or_gt_of_ne h0 with hlt | hgt
        · exact Or.inr (Or.inl hlt)
        · exact Or.inl (Or.inl hgt)
  have hU_inter : Uplus ∩ Uminus = W := by
    ext x; simp only [mem_inter_iff, Uplus, Uminus, W, mem_ofPred_eq]
    constructor
    · rintro ⟨h1 | hW, h2 | hW⟩
      · linarith
      · exact hW
      · exact hW
      · exact hW
    · intro hW; exact ⟨Or.inr hW, Or.inr hW⟩
  have hUp_star : IsStarShaped Uplus (EuclideanSpace.single i0 1) := by
    intro x hx t ht
    by_cases ht0 : t = 0
    · subst ht0; left; simp
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      rcases hx with h0 | ⟨j, hj, hxj⟩
      · left; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          PiLp.single_apply, ↓reduceIte]; nlinarith [ht.1, ht.2]
      · right; have hji0 : j ≠ i0 := by intro h; subst h; simp [i0] at hj
        refine ⟨j, hj, ?_⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          PiLp.single_apply, hji0, ↓reduceIte, zero_add, sub_zero]
        exact mul_ne_zero htpos.ne' hxj
  have hUm_star : IsStarShaped Uminus (-EuclideanSpace.single i0 1) := by
    intro x hx t ht
    by_cases ht0 : t = 0
    · subst ht0; left; simp
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      rcases hx with h0 | ⟨j, hj, hxj⟩
      · left; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          PiLp.single_apply, ↓reduceIte]; nlinarith [ht.1, ht.2]
      · right; have hji0 : j ≠ i0 := by intro h; subst h; simp [i0] at hj
        refine ⟨j, hj, ?_⟩
        simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          PiLp.single_apply, hji0, ↓reduceIte, neg_zero, zero_add, sub_zero]
        exact mul_ne_zero htpos.ne' hxj
  let gamma : ER n → ER n →L[ℝ] ℝ := fun x ↦ (2 : ℝ) • eta ((2 : ℝ) • x) - eta x
  have hgamma_c1 : ContDiffOn ℝ 1 gamma (Uplus ∪ Uminus) := by
    rw [hU_union]
    intro x hx
    have hxne : x ≠ 0 := hx
    have h2x : (2 : ℝ) • x ≠ 0 := smul_ne_zero two_ne_zero hxne
    have h1 : ContDiffAt ℝ 1 (fun y ↦ (2 : ℝ) • eta ((2 : ℝ) • y)) x :=
      ((heta_c1.contDiffAt (isOpen_ne.mem_nhds h2x)).comp x
        (contDiffAt_id.const_smul (2 : ℝ))).const_smul (2 : ℝ)
    exact (h1.sub (heta_c1.contDiffAt (isOpen_ne.mem_nhds hxne))).contDiffWithinAt
  have hgamma_closed : ∀ x ∈ Uplus ∪ Uminus, ∀ v w : ER n,
      fderiv ℝ gamma x v w = fderiv ℝ gamma x w v := by
    intro x hx v w
    rw [hU_union] at hx
    have hxne : x ≠ 0 := hx
    have h2x : (2 : ℝ) • x ≠ 0 := smul_ne_zero two_ne_zero hxne
    have hd1 : DifferentiableAt ℝ eta ((2 : ℝ) • x) :=
      (heta_c1.contDiffAt (isOpen_ne.mem_nhds h2x)).differentiableAt one_ne_zero
    have hd1' : DifferentiableAt ℝ (fun y ↦ (2 : ℝ) • eta ((2 : ℝ) • y)) x :=
      (hd1.comp x (differentiableAt_id.const_smul (2 : ℝ))).const_smul (2 : ℝ)
    have hd2 : DifferentiableAt ℝ eta x :=
      (heta_c1.contDiffAt (isOpen_ne.mem_nhds hxne)).differentiableAt one_ne_zero
    have hfd : fderiv ℝ gamma x = (4 : ℝ) • fderiv ℝ eta ((2 : ℝ) • x) - fderiv ℝ eta x := by
      rw [fderiv_fun_sub hd1' hd2,
        fderiv_smul_comp_smul_oneForm hd1]
      norm_num
    rw [hfd]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    have h1 := heta_eq ((2 : ℝ) • x) h2x v w
    have h2 := heta_eq x hxne v w
    have h3 := congrArg (fun α : ER n [⋀^Fin 2]→L[ℝ] ℝ ↦ α ![v, w]) (hinv x hxne)
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h3
    linarith
  have hW_conn : IsPreconnected (Uplus ∩ Uminus) := by
    rw [hU_inter]
    exact isPreconnected_tail_ne_zero (by omega)
  obtain ⟨g, hg_c2, hg_eq⟩ :=
    exact_one_form_of_two_starShaped hUp_open hUm_open hUp_star hUm_star hW_conn
      hgamma_c1 hgamma_closed
  rw [hU_union] at hg_c2 hg_eq
  -- Modify eta on the fundamental annulus using cutoff χ(‖x‖) = smoothTransition(2‖x‖ - 5/2)
  let h : ER n → ℝ := fun x ↦ Real.smoothTransition (2 * ‖x‖ - 5 / 2) * g ((1 / 2 : ℝ) • x)
  have hh_c2 : ContDiffOn ℝ 2 h {(0 : ER n)}ᶜ := by
    intro x hx
    have hxne : x ≠ 0 := hx
    have hhalf : (1 / 2 : ℝ) • x ≠ 0 := smul_ne_zero (by norm_num) hxne
    have hnorm : ContDiffAt ℝ 2 (fun y : ER n ↦ ‖y‖) x := contDiffAt_id.norm ℝ hxne
    have h1 : ContDiffAt ℝ 2 (fun y : ER n ↦ Real.smoothTransition (2 * ‖y‖ - 5 / 2)) x :=
      (Real.smoothTransition.contDiff (n := 2)).contDiffAt.comp x
        ((contDiffAt_const.mul hnorm).sub contDiffAt_const)
    have h2 : ContDiffAt ℝ 2 (fun y : ER n ↦ g ((1 / 2 : ℝ) • y)) x :=
      (hg_c2.contDiffAt (isOpen_ne.mem_nhds hhalf)).comp x (contDiffAt_id.const_smul (1 / 2 : ℝ))
    exact (h1.mul h2).contDiffWithinAt
  let alpha0 : ER n → ER n →L[ℝ] ℝ := fun x ↦ eta x - fderiv ℝ h x
  have hα0_c1 : ContDiffOn ℝ 1 alpha0 {(0 : ER n)}ᶜ := by
    intro x hx
    exact ((heta_c1.contDiffAt (isOpen_ne.mem_nhds hx)).sub
      ((hh_c2.contDiffAt (isOpen_ne.mem_nhds hx)).fderiv_right (m := 1) (by decide))).contDiffWithinAt
  have hα0_d : ∀ x : ER n, x ≠ 0 → ∀ v w : ER n,
      fderiv ℝ alpha0 x v w - fderiv ℝ alpha0 x w v = omega x ![v, w] := by
    intro x hx v w
    have hde := (heta_c1.contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt one_ne_zero
    have hh2 := hh_c2.contDiffAt (isOpen_ne.mem_nhds hx)
    have hdh : DifferentiableAt ℝ (fderiv ℝ h) x :=
      (hh2.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    have hsymm := (hh2.isSymmSndFDerivAt (by simp)).eq v w
    rw [fderiv_fun_sub hde hdh]
    simp only [sub_apply]
    linarith [heta_eq x hx v w]
  -- Check alpha0 on ‖x‖ < 5/4 and on ‖x‖ > 7/4
  have hα0_small : ∀ x : ER n, x ≠ 0 → ‖x‖ < 5 / 4 → alpha0 x = eta x := by
    intro x hx hlt
    have hopen : IsOpen {y : ER n | ‖y‖ < 5 / 4} := isOpen_lt continuous_norm continuous_const
    have hev : h =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hlt] with y hy
      have h0 : Real.smoothTransition (2 * ‖y‖ - 5 / 2) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith [hy])
      simp [h, h0]
    simp only [alpha0, hev.fderiv_eq, fderiv_const_apply, sub_zero]
  have hα0_large : ∀ x : ER n, 7 / 4 < ‖x‖ → alpha0 x = (1 / 2 : ℝ) • eta ((1 / 2 : ℝ) • x) := by
    intro x hgt
    have hxne : x ≠ 0 := norm_pos_iff.1 (by linarith)
    have hhalf : (1 / 2 : ℝ) • x ≠ 0 := smul_ne_zero (by norm_num) hxne
    have hopen : IsOpen {y : ER n | 7 / 4 < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hev : h =ᶠ[𝓝 x] fun y ↦ g ((1 / 2 : ℝ) • y) := by
      filter_upwards [hopen.mem_nhds hgt] with y hy
      have h1 : Real.smoothTransition (2 * ‖y‖ - 5 / 2) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith [hy])
      simp [h, h1]
    have hdg : DifferentiableAt ℝ g ((1 / 2 : ℝ) • x) :=
      (hg_c2.contDiffAt (isOpen_ne.mem_nhds hhalf)).differentiableAt (by simp)
    have hfd_h : fderiv ℝ h x = (1 / 2 : ℝ) • fderiv ℝ g ((1 / 2 : ℝ) • x) := by
      rw [hev.fderiv_eq]
      have hc : HasFDerivAt (fun y : ER n ↦ g ((1 / 2 : ℝ) • y))
          ((fderiv ℝ g ((1 / 2 : ℝ) • x)).comp ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (ER n))) x :=
        hdg.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul (1 / 2 : ℝ))
      rw [hc.fderiv]
      ext v
      simp
    have hg_at := hg_eq ((1 / 2 : ℝ) • x) hhalf
    have h2half : (2 : ℝ) • ((1 / 2 : ℝ) • x) = x := by rw [smul_smul]; norm_num
    dsimp only [gamma] at hg_at
    rw [h2half] at hg_at
    simp only [alpha0, hfd_h, hg_at]
    ext v
    simp only [sub_apply, smul_apply, smul_eq_mul]
    ring
  have hα0_match : ∀ x : ER n, 7 / 8 < ‖x‖ → ‖x‖ < 5 / 4 →
      (2 : ℝ) • alpha0 ((2 : ℝ) • x) = alpha0 x := by
    intro x hlo hhi
    have hxne : x ≠ 0 := norm_pos_iff.1 (by linarith)
    have h2norm : 7 / 4 < ‖(2 : ℝ) • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    rw [hα0_small x hxne hhi, hα0_large ((2 : ℝ) • x) h2norm]
    have hhalf2 : (1 / 2 : ℝ) • ((2 : ℝ) • x) = x := by rw [smul_smul]; norm_num
    rw [hhalf2, smul_smul]
    norm_num
  exact ⟨alpha0, hα0_c1, hα0_d, hα0_match⟩

/-- Main Part 3 theorem: a `C^1`, closed, scaling-invariant 2-form on `ℝ^n \ {0}` (`n ≥ 4`) admits
a `C^1` scaling-invariant primitive 1-form `alpha` with `d(alpha) = omega` and
`2 • alpha (2 • x) = alpha x`. -/
lemma invariant_primitive_punctured {n : ℕ} (hn : 4 ≤ n)
    {omega : ER n → ER n [⋀^Fin 2]→L[ℝ] ℝ} (hω_c1 : ContDiffOn ℝ 1 omega {(0 : ER n)}ᶜ)
    (hclosed : ∀ x : ER n, x ≠ 0 → extDeriv omega x = 0)
    (hinv : ∀ x : ER n, x ≠ 0 → (4 : ℝ) • omega ((2 : ℝ) • x) = omega x) :
    ∃ alpha : ER n → ER n →L[ℝ] ℝ, ContDiffOn ℝ 1 alpha {(0 : ER n)}ᶜ ∧
      (∀ x : ER n, x ≠ 0 → ∀ v w : ER n, fderiv ℝ alpha x v w - fderiv ℝ alpha x w v = omega x ![v, w]) ∧
      (∀ x : ER n, x ≠ 0 → (2 : ℝ) • alpha ((2 : ℝ) • x) = alpha x) := by
  obtain ⟨alpha0, hα0_c1, hα0_d, hα0_match⟩ :=
    exists_matched_primitive_punctured hn hω_c1 hclosed hinv
  -- Extend alpha0 by scaling from [1, 2) to all of {0}ᶜ
  let floorLog : ER n → ℤ := fun x ↦ Int.floor (Real.logb 2 ‖x‖)
  let alpha : ER n → ER n →L[ℝ] ℝ := fun x ↦
    (2 : ℝ) ^ (-floorLog x) • alpha0 ((2 : ℝ) ^ (-floorLog x) • x)
  have hfloor_double : ∀ x : ER n, x ≠ 0 → floorLog ((2 : ℝ) • x) = floorLog x + 1 := by
    intro x hx
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hlog : Real.logb 2 ‖(2 : ℝ) • x‖ = Real.logb 2 ‖x‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        Real.logb_mul (by norm_num) hpos.ne', Real.logb_self_eq_one (by norm_num)]
      ring
    simp only [floorLog, hlog, Int.floor_add_one]
  have halpha_inv : ∀ x : ER n, x ≠ 0 → (2 : ℝ) • alpha ((2 : ℝ) • x) = alpha x := by
    intro x hx
    simp only [alpha, hfloor_double x hx]
    have hneg : -(floorLog x + 1) = -floorLog x + (-1 : ℤ) := by ring
    rw [hneg, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_neg_one]
    have hmul : ((2 : ℝ) ^ (-floorLog x) * (2 : ℝ)⁻¹) • ((2 : ℝ) • x) = (2 : ℝ) ^ (-floorLog x) • x := by
      rw [smul_smul]; congr 1; ring
    rw [hmul, smul_smul]
    congr 1; ring
  have halpha_zpow : ∀ (k : ℤ) (x : ER n), x ≠ 0 →
      (2 : ℝ) ^ k • alpha ((2 : ℝ) ^ k • x) = alpha x := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x _; simp
    | succ m ih =>
      intro x hx
      have h1 : (2 : ℝ) ^ ((m : ℤ) + 1) = 2 * (2 : ℝ) ^ (m : ℤ) := by
        rw [zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
      rw [h1, mul_smul, mul_smul,
        show (2 : ℝ) • ((2 : ℝ) ^ (m : ℤ) • x) = (2 : ℝ) ^ (m : ℤ) • ((2 : ℝ) • x) by
          rw [smul_smul, smul_smul, mul_comm],
        ih ((2 : ℝ) • x) (smul_ne_zero two_ne_zero hx), halpha_inv x hx]
    | pred m ih =>
      intro x hx
      have h2x : (2 : ℝ) ^ (-(m : ℤ) - 1) • x ≠ 0 := smul_ne_zero (zpow_ne_zero _ two_ne_zero) hx
      have h1 := halpha_inv _ h2x
      have h2 : (2 : ℝ) • ((2 : ℝ) ^ (-(m : ℤ) - 1) • x) = (2 : ℝ) ^ (-(m : ℤ)) • x := by
        rw [smul_smul, show (2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ) - 1) = (2 : ℝ) ^ (-(m : ℤ)) by
          rw [sub_eq_add_neg, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_neg_one]; ring]
      rw [h2] at h1
      have h3 := congrArg (fun L : ER n →L[ℝ] ℝ ↦ (2 : ℝ) ^ (-(m : ℤ) - 1) • L) h1
      have h4 : (2 : ℝ) ^ (-(m : ℤ) - 1) • ((2 : ℝ) • alpha ((2 : ℝ) ^ (-(m : ℤ)) • x)) =
          (2 : ℝ) ^ (-(m : ℤ)) • alpha ((2 : ℝ) ^ (-(m : ℤ)) • x) := by
        rw [smul_smul, show (2 : ℝ) ^ (-(m : ℤ) - 1) * 2 = (2 : ℝ) ^ (-(m : ℤ)) by
          rw [sub_eq_add_neg, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_neg_one]; ring]
      rw [h4, ih x hx] at h3
      exact h3.symm
  -- Locally near any x₀ ≠ 0, alpha y = 2^(-k) • alpha0 (2^(-k) • y) for constant k = floorLog x₀!
  have halpha_local : ∀ x₀ : ER n, x₀ ≠ 0 →
      ∃ k : ℤ, alpha =ᶠ[𝓝 x₀] fun y ↦ (2 : ℝ) ^ (-k) • alpha0 ((2 : ℝ) ^ (-k) • y) := by
    intro x₀ hx₀
    let k := floorLog x₀
    refine ⟨k, ?_⟩
    have hnorm_pos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
    have hlog_ge : (k : ℝ) ≤ Real.logb 2 ‖x₀‖ := Int.floor_le _
    have hlog_lt : Real.logb 2 ‖x₀‖ < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h2k_le : (2 : ℝ) ^ k ≤ ‖x₀‖ := by
      rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le (by norm_num) hnorm_pos]
      exact hlog_ge
    have hlt_2k1 : ‖x₀‖ < (2 : ℝ) ^ (k + 1) := by
      rw [← Real.rpow_intCast, ← Real.logb_lt_iff_lt_rpow (by norm_num) hnorm_pos]
      simpa using hlog_lt
    -- Normalized vector u₀ = 2^(-k) • x₀ has 1 ≤ ‖u₀‖ < 2
    have h2neg_pos : (0 : ℝ) < (2 : ℝ) ^ (-k) := by positivity
    have hu0_ge : 1 ≤ ‖(2 : ℝ) ^ (-k) • x₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg h2neg_pos.le, zpow_neg]
      rw [inv_mul_eq_div, one_le_div (by positivity)]
      exact h2k_le
    have hu0_lt : ‖(2 : ℝ) ^ (-k) • x₀‖ < 2 := by
      rw [norm_smul, Real.norm_of_nonneg h2neg_pos.le, zpow_neg, inv_mul_eq_div,
        div_lt_iff₀ (by positivity)]
      have h1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
        rw [zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_one]; ring
      linarith
    -- Open neighborhood: 7/8 < ‖2^(-k) • y‖ < 2
    have hcont_norm : Continuous (fun y : ER n ↦ ‖(2 : ℝ) ^ (-k) • y‖) :=
      continuous_norm.comp (continuous_const_smul ((2 : ℝ) ^ (-k)))
    have hopen : IsOpen {y : ER n | (7 / 8 : ℝ) < ‖(2 : ℝ) ^ (-k) • y‖ ∧
        ‖(2 : ℝ) ^ (-k) • y‖ < 2} :=
      (isOpen_lt continuous_const hcont_norm).inter (isOpen_lt hcont_norm continuous_const)
    have hx₀_mem : x₀ ∈ {y : ER n | (7 / 8 : ℝ) < ‖(2 : ℝ) ^ (-k) • y‖ ∧
        ‖(2 : ℝ) ^ (-k) • y‖ < 2} := ⟨by linarith, hu0_lt⟩
    filter_upwards [hopen.mem_nhds hx₀_mem] with y ⟨hylo, hyhi⟩
    set u := (2 : ℝ) ^ (-k) • y
    have hu_ne : u ≠ 0 := norm_pos_iff.1 (by linarith)
    have hy_ne : y ≠ 0 := by intro h0; subst h0; simp [u] at hu_ne
    have hstep : alpha y = (2 : ℝ) ^ (-k) • alpha u := (halpha_zpow (-k) y hy_ne).symm
    rw [hstep]
    congr 1
    by_cases hu1 : 1 ≤ ‖u‖
    · -- floorLog u = 0, so alpha u = alpha0 u
      have hf0 : floorLog u = 0 := by
        rw [Int.floor_eq_iff]
        constructor
        · simp only [Int.cast_zero]
          exact Real.logb_nonneg (by norm_num) hu1
        · simp only [Int.cast_zero, zero_add]
          rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)]
          simpa using hyhi
      simp [alpha, hf0]
    · -- 7/8 < ‖u‖ < 1, so floorLog u = -1, hence alpha u = 2 • alpha0 (2 • u) = alpha0 u!
      push Not at hu1
      have hfneg : floorLog u = -1 := by
        rw [Int.floor_eq_iff]
        constructor
        · simp only [Int.cast_neg, Int.cast_one]
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
          norm_num; linarith
        · simp only [Int.cast_neg, Int.cast_one, neg_add_cancel]
          rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)]
          simpa using hu1
      simp only [alpha, hfneg, neg_neg, zpow_one]
      exact hα0_match u hylo (by linarith)
  -- Deduce C^1 and d(alpha) = omega everywhere on {0}ᶜ!
  have hω_zpow : ∀ (k : ℤ) (x : ER n), x ≠ 0 →
      ((2 : ℝ) ^ k) ^ 2 • omega ((2 : ℝ) ^ k • x) = omega x := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x _; simp
    | succ m ih =>
      intro x hx
      have h1 : ((2 : ℝ) ^ ((m : ℤ) + 1)) ^ 2 = ((2 : ℝ) ^ (m : ℤ)) ^ 2 * 4 := by
        rw [zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_one]; ring
      have h2 : (2 : ℝ) ^ ((m : ℤ) + 1) • x = (2 : ℝ) • ((2 : ℝ) ^ (m : ℤ) • x) := by
        rw [zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_one, mul_comm, mul_smul]
      rw [h1, h2, mul_smul, hinv _ (smul_ne_zero (zpow_ne_zero _ two_ne_zero) hx), ih x hx]
    | pred m ih =>
      intro x hx
      have hxm : (2 : ℝ) ^ (-(m : ℤ) - 1) • x ≠ 0 := smul_ne_zero (zpow_ne_zero _ two_ne_zero) hx
      have h1 := hinv _ hxm
      have h2 : (2 : ℝ) • ((2 : ℝ) ^ (-(m : ℤ) - 1) • x) = (2 : ℝ) ^ (-(m : ℤ)) • x := by
        rw [smul_smul, show (2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ) - 1) = (2 : ℝ) ^ (-(m : ℤ)) by
          rw [sub_eq_add_neg, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_neg_one]; ring]
      rw [h2] at h1
      have h3 := congrArg (fun α : ER n [⋀^Fin 2]→L[ℝ] ℝ ↦ ((2 : ℝ) ^ (-(m : ℤ) - 1)) ^ 2 • α) h1
      have h4 : ((2 : ℝ) ^ (-(m : ℤ) - 1)) ^ 2 * 4 = ((2 : ℝ) ^ (-(m : ℤ))) ^ 2 := by
        rw [sub_eq_add_neg, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_neg_one]; ring
      rw [smul_smul, h4, ih x hx] at h3
      exact h3.symm
  refine ⟨alpha, fun x hx ↦ ?_, fun x hx v w ↦ ?_, halpha_inv⟩
  · obtain ⟨k, hev⟩ := halpha_local x hx
    have hkx : (2 : ℝ) ^ (-k) • x ≠ 0 := smul_ne_zero (zpow_ne_zero _ two_ne_zero) hx
    have h1 : ContDiffAt ℝ 1 (fun y ↦ (2 : ℝ) ^ (-k) • alpha0 ((2 : ℝ) ^ (-k) • y)) x :=
      ((hα0_c1.contDiffAt (isOpen_ne.mem_nhds hkx)).comp x
        (contDiffAt_id.const_smul ((2 : ℝ) ^ (-k)))).const_smul _
    exact (h1.congr_of_eventuallyEq hev).contDiffWithinAt
  · obtain ⟨k, hev⟩ := halpha_local x hx
    have hkx : (2 : ℝ) ^ (-k) • x ≠ 0 := smul_ne_zero (zpow_ne_zero _ two_ne_zero) hx
    have hd : DifferentiableAt ℝ alpha0 ((2 : ℝ) ^ (-k) • x) :=
      (hα0_c1.contDiffAt (isOpen_ne.mem_nhds hkx)).differentiableAt one_ne_zero
    rw [hev.fderiv_eq, fderiv_smul_comp_smul_oneForm hd]
    simp only [smul_apply, smul_eq_mul]
    have h1 := hα0_d ((2 : ℝ) ^ (-k) • x) hkx v w
    have h2 := congrArg (fun α : ER n [⋀^Fin 2]→L[ℝ] ℝ ↦ α ![v, w]) (hω_zpow (-k) x hx)
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, sq] at h2
    nlinarith

end Part3

section Part45
open scoped ContDiff Topology BigOperators
open Set Filter Metric MeasureTheory intervalIntegral
lemma update_vec2_zero {α : Type*} (a b c : α) :
    Function.update ![a, b] 0 c = ![c, b] := by
  ext i; fin_cases i <;> rfl

lemma update_vec2_one {α : Type*} (a b c : α) :
    Function.update ![a, b] 1 c = ![a, c] := by
  ext i; fin_cases i <;> rfl


/-! ### Part 4.1: Symplectic basis and nonvanishing of the Pfaffian sum -/

/-- Existence of a symplectic tuple for a nondegenerate alternating bilinear form on a
`2k`-dimensional real vector space. -/
lemma exists_symplectic_tuple : ∀ (k : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (_ : Module.finrank ℝ V = 2 * k)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (_ : ∀ x : V, B x x = 0)
    (_ : ∀ x : V, (∀ y : V, B x y = 0) → x = 0),
    ∃ v : Fin (2 * k) → V,
      (∀ j : Fin k, B (v ⟨2 * j.val, by omega⟩) (v ⟨2 * j.val + 1, by omega⟩) = 1) ∧
      (∀ j : Fin k, B (v ⟨2 * j.val + 1, by omega⟩) (v ⟨2 * j.val, by omega⟩) = -1) ∧
      (∀ a b : Fin (2 * k), a.val / 2 ≠ b.val / 2 → B (v a) (v b) = 0) := by
  intro k
  induction k with
  | zero =>
    intro V _ _ _ _ B _ _
    refine ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun a ↦ Fin.elim0 a⟩
  | succ k ih =>
    intro V _ _ _ hdim B hskew hnd
    have hanti : ∀ x y : V, B x y = -B y x := by
      intro x y
      have h0 : B (x + y) (x + y) = 0 := hskew (x + y)
      simp only [map_add, LinearMap.add_apply, hskew x, hskew y, zero_add, add_zero] at h0
      linarith
    have hdim_pos : 0 < Module.finrank ℝ V := by omega
    have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hdim_pos
    obtain ⟨u, hu⟩ := exists_ne (0 : V)
    have hex_w : ∃ w : V, B u w ≠ 0 := by
      by_contra h; push Not at h; exact hu (hnd u h)
    obtain ⟨w₀, hw₀⟩ := hex_w
    let w : V := (B u w₀)⁻¹ • w₀
    have hBuw : B u w = 1 := by
      simp [w, map_smul, inv_mul_cancel₀ hw₀]
    have hBwu : B w u = -1 := by rw [hanti w u, hBuw]
    let W : Submodule ℝ V := LinearMap.ker (B u) ⊓ LinearMap.ker (B w)
    -- Explicit linear equivalence V ≃ₗ[ℝ] (ℝ × ℝ) × W
    let P : V → V := fun z ↦ z - (B z w) • u - (B u z) • w
    have hPW : ∀ z : V, P z ∈ W := by
      intro z
      refine ⟨?_, ?_⟩
      · change B u (z - (B z w) • u - (B u z) • w) = 0
        simp [map_sub, map_smul, hskew u, hBuw]
      · change B w (z - (B z w) • u - (B u z) • w) = 0
        simp only [map_sub, map_smul, hBwu, hskew w, smul_eq_mul, mul_neg, mul_one, mul_zero,
          sub_zero, sub_neg_eq_add]
        linarith [hanti w z]
    let e : V ≃ₗ[ℝ] (ℝ × ℝ) × W :=
      { toFun := fun z ↦ ((B z w, B u z), ⟨P z, hPW z⟩)
        invFun := fun p ↦ p.1.1 • u + p.1.2 • w + p.2.1
        left_inv := fun z ↦ by dsimp [P]; abel
        right_inv := fun ⟨⟨a, b⟩, ⟨z, hz1, hz2⟩⟩ ↦ by
          have hz1' : B u z = 0 := hz1
          have hz2' : B w z = 0 := hz2
          have hzw : B z w = 0 := by rw [hanti z w, hz2', neg_zero]
          have h1 : B (a • u + b • w + z) w = a := by
            simp [map_add, map_smul, hBuw, hskew w, hzw]
          have h2 : B u (a • u + b • w + z) = b := by
            simp [map_add, map_smul, hskew u, hBuw, hz1']
          refine Prod.ext (Prod.ext h1 h2) (Subtype.ext ?_)
          dsimp [P]
          rw [h1, h2]
          abel
        map_add' := fun z₁ z₂ ↦ by
          refine Prod.ext (Prod.ext (by simp) (by simp)) (Subtype.ext ?_)
          dsimp [P]; simp only [map_add, LinearMap.add_apply, add_smul]; abel
        map_smul' := fun c z ↦ by
          refine Prod.ext (Prod.ext (by simp) (by simp)) (Subtype.ext ?_)
          dsimp [P]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, smul_sub] }
    have hdimW : Module.finrank ℝ W = 2 * k := by
      have h1 := e.finrank_eq
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h1
      omega
    let BW : W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦
          { toFun := fun y ↦ B x.1 y.1
            map_add' := fun y₁ y₂ ↦ map_add (B x.1) y₁.1 y₂.1
            map_smul' := fun c y ↦ map_smul (B x.1) c y.1 }
        map_add' := fun x₁ x₂ ↦ by ext y; simp
        map_smul' := fun c x ↦ by ext y; simp }
    have hBW_nd : ∀ x : W, (∀ y : W, BW x y = 0) → x = 0 := by
      intro x hx
      apply Subtype.ext
      apply hnd x.1
      intro y
      have hy_decomp : y = (B y w) • u + (B u y) • w + P y := by dsimp [P]; abel
      rw [hy_decomp]
      have hxu : B x.1 u = 0 := by rw [hanti, x.2.1, neg_zero]
      have hxw : B x.1 w = 0 := by rw [hanti, x.2.2, neg_zero]
      have hxP : B x.1 (P y) = 0 := hx ⟨P y, hPW y⟩
      simp [map_add, map_smul, hxu, hxw, hxP]
    obtain ⟨vW, hvW1, hvW2, hvW0⟩ := ih hdimW BW (fun x ↦ hskew x.1) hBW_nd
    let v : Fin (2 * (k + 1)) → V := fun i ↦
      if hi : i.val = 0 then u
      else if hi1 : i.val = 1 then w
      else (vW ⟨i.val - 2, by omega⟩).1
    refine ⟨v, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j.val = 0
      · simp only [v, hj, mul_zero, zero_add, ↓reduceDIte, one_ne_zero]; exact hBuw
      · have h0 : 2 * j.val ≠ 0 := by omega
        have h1 : 2 * j.val ≠ 1 := by omega
        have h2 : 2 * j.val + 1 ≠ 0 := by omega
        have h3 : 2 * j.val + 1 ≠ 1 := by omega
        simp only [v, h0, h1, h2, h3, ↓reduceDIte]
        have hidx1 : (⟨2 * j.val - 2, by omega⟩ : Fin (2 * k)) = ⟨2 * (j.val - 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hidx2 : (⟨2 * j.val + 1 - 2, by omega⟩ : Fin (2 * k)) = ⟨2 * (j.val - 1) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx1, hidx2]
        exact hvW1 ⟨j.val - 1, by omega⟩
    · intro j
      by_cases hj : j.val = 0
      · simp only [v, hj, mul_zero, zero_add, ↓reduceDIte, one_ne_zero]; exact hBwu
      · have h0 : 2 * j.val ≠ 0 := by omega
        have h1 : 2 * j.val ≠ 1 := by omega
        have h2 : 2 * j.val + 1 ≠ 0 := by omega
        have h3 : 2 * j.val + 1 ≠ 1 := by omega
        simp only [v, h0, h1, h2, h3, ↓reduceDIte]
        have hidx1 : (⟨2 * j.val - 2, by omega⟩ : Fin (2 * k)) = ⟨2 * (j.val - 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hidx2 : (⟨2 * j.val + 1 - 2, by omega⟩ : Fin (2 * k)) = ⟨2 * (j.val - 1) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx1, hidx2]
        exact hvW2 ⟨j.val - 1, by omega⟩
    · intro a b hab
      by_cases ha0 : a.val = 0
      · have hb2 : 2 ≤ b.val := by omega
        simp only [v, ha0, ↓reduceDIte, show b.val ≠ 0 by omega, show b.val ≠ 1 by omega]
        exact (vW ⟨b.val - 2, by omega⟩).2.1
      · by_cases ha1 : a.val = 1
        · have hb2 : 2 ≤ b.val := by omega
          simp only [v, ha1, ↓reduceDIte, show b.val ≠ 0 by omega, show b.val ≠ 1 by omega]
          exact (vW ⟨b.val - 2, by omega⟩).2.2
        · by_cases hb0 : b.val = 0
          · simp only [v, ha0, ha1, hb0, ↓reduceDIte]
            rw [hanti, (vW ⟨a.val - 2, by omega⟩).2.1, neg_zero]
          · by_cases hb1 : b.val = 1
            · simp only [v, ha0, ha1, hb1, ↓reduceDIte, one_ne_zero]
              rw [hanti, (vW ⟨a.val - 2, by omega⟩).2.2, neg_zero]
            · simp only [v, ha0, ha1, hb0, hb1, ↓reduceDIte]
              exact hvW0 ⟨a.val - 2, by omega⟩ ⟨b.val - 2, by omega⟩ (by dsimp; omega)

/-- Permutation of `Fin (2 * m)` induced by permuting pairs via `τ : Equiv.Perm (Fin m)`. -/
def permPairs {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (2 * m)) where
  toFun x := ⟨2 * (τ ⟨x.val / 2, by omega⟩).val + x.val % 2, by omega⟩
  invFun x := ⟨2 * (τ.symm ⟨x.val / 2, by omega⟩).val + x.val % 2, by omega⟩
  left_inv x := by
    apply Fin.ext; dsimp
    have hdiv : (2 * (τ ⟨x.val / 2, by omega⟩).val + x.val % 2) / 2 =
        (τ ⟨x.val / 2, by omega⟩).val := by omega
    have hmod : (2 * (τ ⟨x.val / 2, by omega⟩).val + x.val % 2) % 2 = x.val % 2 := by omega
    have hfin : (⟨(2 * (τ ⟨x.val / 2, by omega⟩).val + x.val % 2) / 2, by omega⟩ : Fin m) =
        τ ⟨x.val / 2, by omega⟩ := Fin.ext hdiv
    rw [hfin, τ.symm_apply_apply, hmod]
    dsimp; omega
  right_inv x := by
    apply Fin.ext; dsimp
    have hdiv : (2 * (τ.symm ⟨x.val / 2, by omega⟩).val + x.val % 2) / 2 =
        (τ.symm ⟨x.val / 2, by omega⟩).val := by omega
    have hmod : (2 * (τ.symm ⟨x.val / 2, by omega⟩).val + x.val % 2) % 2 = x.val % 2 := by omega
    have hfin : (⟨(2 * (τ.symm ⟨x.val / 2, by omega⟩).val + x.val % 2) / 2, by omega⟩ : Fin m) =
        τ.symm ⟨x.val / 2, by omega⟩ := Fin.ext hdiv
    rw [hfin, τ.apply_symm_apply, hmod]
    dsimp; omega

lemma permPairs_mul {m : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    permPairs (τ₁ * τ₂) = permPairs τ₁ * permPairs τ₂ := by
  ext x
  simp only [permPairs, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk]
  have hdiv : (2 * (τ₂ ⟨x.val / 2, by omega⟩).val + x.val % 2) / 2 =
      (τ₂ ⟨x.val / 2, by omega⟩).val := by omega
  have hmod : (2 * (τ₂ ⟨x.val / 2, by omega⟩).val + x.val % 2) % 2 = x.val % 2 := by omega
  have hfin : (⟨(2 * (τ₂ ⟨x.val / 2, by omega⟩).val + x.val % 2) / 2, by omega⟩ : Fin m) =
      τ₂ ⟨x.val / 2, by omega⟩ := Fin.ext hdiv
  rw [hfin, hmod]

lemma permPairs_one {m : ℕ} : permPairs (1 : Equiv.Perm (Fin m)) = 1 := by
  ext x; simp [permPairs]; omega

lemma sign_permPairs {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (permPairs τ) = 1 := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one => rw [permPairs_one, map_one]
  | swap_mul f a b hab ih =>
    rw [permPairs_mul, map_mul, ih, mul_one]
    let e0 : Fin (2 * m) := ⟨2 * a.val, by omega⟩
    let e1 : Fin (2 * m) := ⟨2 * b.val, by omega⟩
    let o0 : Fin (2 * m) := ⟨2 * a.val + 1, by omega⟩
    let o1 : Fin (2 * m) := ⟨2 * b.val + 1, by omega⟩
    have heq : permPairs (Equiv.swap a b) = Equiv.swap e0 e1 * Equiv.swap o0 o1 := by
      ext x
      simp only [permPairs, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk]
      have hne_e : e0 ≠ e1 := fun h ↦ hab (Fin.ext (by have := congrArg Fin.val h; dsimp [e0, e1] at this; omega))
      have hne_o : o0 ≠ o1 := fun h ↦ hab (Fin.ext (by have := congrArg Fin.val h; dsimp [o0, o1] at this; omega))
      by_cases hxa : (⟨x.val / 2, by omega⟩ : Fin m) = a
      · rw [hxa, Equiv.swap_apply_left]
        by_cases hmod : x.val % 2 = 0
        · have hx0 : x = e0 := Fin.ext (by have := congrArg Fin.val hxa; dsimp [e0] at this ⊢; omega)
          have hxo0 : x ≠ o0 := fun h ↦ by have := congrArg Fin.val h; dsimp [o0] at this; omega
          have hxo1 : x ≠ o1 := fun h ↦ by have := congrArg Fin.val h; dsimp [o1] at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hxo0 hxo1, hx0, Equiv.swap_apply_left]
          dsimp [e1]; omega
        · have hx1 : x = o0 := Fin.ext (by have := congrArg Fin.val hxa; dsimp [o0] at this ⊢; omega)
          have ho1e0 : o1 ≠ e0 := fun h ↦ by have := congrArg Fin.val h; dsimp [o1, e0] at this; omega
          have ho1e1 : o1 ≠ e1 := fun h ↦ by have := congrArg Fin.val h; dsimp [o1, e1] at this; omega
          rw [hx1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ho1e0 ho1e1]
          dsimp [o1]; omega
      · by_cases hxb : (⟨x.val / 2, by omega⟩ : Fin m) = b
        · rw [hxb, Equiv.swap_apply_right]
          by_cases hmod : x.val % 2 = 0
          · have hx0 : x = e1 := Fin.ext (by have := congrArg Fin.val hxb; dsimp [e1] at this ⊢; omega)
            have hxo0 : x ≠ o0 := fun h ↦ by have := congrArg Fin.val h; dsimp [o0] at this; omega
            have hxo1 : x ≠ o1 := fun h ↦ by have := congrArg Fin.val h; dsimp [o1] at this; omega
            rw [Equiv.swap_apply_of_ne_of_ne hxo0 hxo1, hx0, Equiv.swap_apply_right]
            dsimp [e0]; omega
          · have hx1 : x = o1 := Fin.ext (by have := congrArg Fin.val hxb; dsimp [o1] at this ⊢; omega)
            have ho0e0 : o0 ≠ e0 := fun h ↦ by have := congrArg Fin.val h; dsimp [o0, e0] at this; omega
            have ho0e1 : o0 ≠ e1 := fun h ↦ by have := congrArg Fin.val h; dsimp [o0, e1] at this; omega
            rw [hx1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ho0e0 ho0e1]
            dsimp [o0]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
          have hxe0 : x ≠ e0 := fun h ↦ hxa (Fin.ext (by have := congrArg Fin.val h; dsimp [e0] at this ⊢; omega))
          have hxe1 : x ≠ e1 := fun h ↦ hxb (Fin.ext (by have := congrArg Fin.val h; dsimp [e1] at this ⊢; omega))
          have hxo0 : x ≠ o0 := fun h ↦ hxa (Fin.ext (by have := congrArg Fin.val h; dsimp [o0] at this ⊢; omega))
          have hxo1 : x ≠ o1 := fun h ↦ hxb (Fin.ext (by have := congrArg Fin.val h; dsimp [o1] at this ⊢; omega))
          rw [Equiv.swap_apply_of_ne_of_ne hxo0 hxo1, Equiv.swap_apply_of_ne_of_ne hxe0 hxe1]
          dsimp; omega
    have hne_e : e0 ≠ e1 := fun h ↦ hab (Fin.ext (by have := congrArg Fin.val h; dsimp [e0, e1] at this; omega))
    have hne_o : o0 ≠ o1 := fun h ↦ hab (Fin.ext (by have := congrArg Fin.val h; dsimp [o0, o1] at this; omega))
    rw [heq, map_mul, Equiv.Perm.sign_swap hne_e, Equiv.Perm.sign_swap hne_o]
    simp

/-- Involution flipping `(2j, 2j+1)` for every `j ∈ s`. -/
def flipSet {m : ℕ} (s : Finset (Fin m)) : Equiv.Perm (Fin (2 * m)) where
  toFun x := if (⟨x.val / 2, by omega⟩ : Fin m) ∈ s then
    ⟨2 * (x.val / 2) + (1 - x.val % 2), by omega⟩ else x
  invFun x := if (⟨x.val / 2, by omega⟩ : Fin m) ∈ s then
    ⟨2 * (x.val / 2) + (1 - x.val % 2), by omega⟩ else x
  left_inv x := by
    by_cases h : (⟨x.val / 2, by omega⟩ : Fin m) ∈ s
    · simp only [h, ↓reduceIte]
      have hdiv : (2 * (x.val / 2) + (1 - x.val % 2)) / 2 = x.val / 2 := by omega
      have hfin : (⟨(2 * (x.val / 2) + (1 - x.val % 2)) / 2, by omega⟩ : Fin m) =
          ⟨x.val / 2, by omega⟩ := Fin.ext hdiv
      rw [hfin, if_pos h]
      apply Fin.ext; dsimp; omega
    · simp [h]
  right_inv x := by
    by_cases h : (⟨x.val / 2, by omega⟩ : Fin m) ∈ s
    · simp only [h, ↓reduceIte]
      have hdiv : (2 * (x.val / 2) + (1 - x.val % 2)) / 2 = x.val / 2 := by omega
      have hfin : (⟨(2 * (x.val / 2) + (1 - x.val % 2)) / 2, by omega⟩ : Fin m) =
          ⟨x.val / 2, by omega⟩ := Fin.ext hdiv
      rw [hfin, if_pos h]
      apply Fin.ext; dsimp; omega
    · simp [h]

lemma sign_flipSet {m : ℕ} (s : Finset (Fin m)) :
    Equiv.Perm.sign (flipSet s) = (-1 : ℤˣ) ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    have h1 : flipSet (∅ : Finset (Fin m)) = 1 := by ext x; simp [flipSet]
    rw [h1, map_one, Finset.card_empty, pow_zero]
  | insert a s ha ih =>
    let e0 : Fin (2 * m) := ⟨2 * a.val, by omega⟩
    let o0 : Fin (2 * m) := ⟨2 * a.val + 1, by omega⟩
    have hne : e0 ≠ o0 := fun h ↦ by have := congrArg Fin.val h; dsimp [e0, o0] at this; omega
    have hmul : flipSet (insert a s) = Equiv.swap e0 o0 * flipSet s := by
      ext x
      simp only [flipSet, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk,
        Finset.mem_insert]
      by_cases hxa : (⟨x.val / 2, by omega⟩ : Fin m) = a
      · simp only [hxa, true_or, ↓reduceIte, ha]
        by_cases hmod : x.val % 2 = 0
        · have hx0 : x = e0 := Fin.ext (by have := congrArg Fin.val hxa; dsimp [e0] at this ⊢; omega)
          rw [hx0, Equiv.swap_apply_left]; dsimp [e0, o0]; omega
        · have hx1 : x = o0 := Fin.ext (by have := congrArg Fin.val hxa; dsimp [o0] at this ⊢; omega)
          rw [hx1, Equiv.swap_apply_right]; dsimp [e0, o0]; omega
      · simp only [hxa, false_or]
        by_cases hxs : (⟨x.val / 2, by omega⟩ : Fin m) ∈ s
        · simp only [hxs, ↓reduceIte]
          have h1 : (⟨2 * (x.val / 2) + (1 - x.val % 2), by omega⟩ : Fin (2 * m)) ≠ e0 := fun h ↦
            hxa (Fin.ext (by have := congrArg Fin.val h; dsimp [e0] at this ⊢; omega))
          have h2 : (⟨2 * (x.val / 2) + (1 - x.val % 2), by omega⟩ : Fin (2 * m)) ≠ o0 := fun h ↦
            hxa (Fin.ext (by have := congrArg Fin.val h; dsimp [o0] at this ⊢; omega))
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        · simp only [hxs, ↓reduceIte]
          have h1 : x ≠ e0 := fun h ↦
            hxa (Fin.ext (by have := congrArg Fin.val h; dsimp [e0] at this ⊢; omega))
          have h2 : x ≠ o0 := fun h ↦
            hxa (Fin.ext (by have := congrArg Fin.val h; dsimp [o0] at this ⊢; omega))
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hmul, map_mul, Equiv.Perm.sign_swap hne, ih, Finset.card_insert_of_notMem ha, pow_succ']

/-- The Pfaffian / top-form sum `∑ σ, sign σ * ∏ j, B ![v (σ (2j)), v (σ (2j+1))]`. -/
def pfaffSum {m : ℕ} (B : ER (2 * m) [⋀^Fin 2]→L[ℝ] ℝ)
    (v : Fin (2 * m) → ER (2 * m)) : ℝ :=
  ∑ σ : Equiv.Perm (Fin (2 * m)),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ j : Fin m, B ![v (σ ⟨2 * j.val, by omega⟩), v (σ ⟨2 * j.val + 1, by omega⟩)]

/-- `pfaffSum B` is an alternating `2m`-linear map. -/
noncomputable def pfaffAlt {m : ℕ} (B : ER (2 * m) [⋀^Fin 2]→L[ℝ] ℝ) :
    AlternatingMap ℝ (ER (2 * m)) ℝ (Fin (2 * m)) where
  toFun := pfaffSum B
  map_update_add' := by
    intro _ v i x y
    unfold pfaffSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← mul_add]
    congr 1
    let a : Fin (2 * m) := σ.symm i
    let k : Fin m := ⟨a.val / 2, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hrest : ∀ (z : ER (2 * m)),
        ∏ j ∈ Finset.univ.erase k,
          B ![Function.update v i z (σ ⟨2 * j.val, by omega⟩),
              Function.update v i z (σ ⟨2 * j.val + 1, by omega⟩)] =
        ∏ j ∈ Finset.univ.erase k,
          B ![v (σ ⟨2 * j.val, by omega⟩), v (σ ⟨2 * j.val + 1, by omega⟩)] := by
      intro z
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj
      have hne0 : σ ⟨2 * j.val, by omega⟩ ≠ i := fun h ↦ by
        have h1 : (⟨2 * j.val, by omega⟩ : Fin (2 * m)) = a := by
          simp [a, ← h]
        exact hjk (Fin.ext (by have := congrArg Fin.val h1; dsimp [k] at this ⊢; omega))
      have hne1 : σ ⟨2 * j.val + 1, by omega⟩ ≠ i := fun h ↦ by
        have h1 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) = a := by
          simp [a, ← h]
        exact hjk (Fin.ext (by have := congrArg Fin.val h1; dsimp [k] at this ⊢; omega))
      simp [Function.update_of_ne hne0, Function.update_of_ne hne1]
    rw [hrest (x + y), hrest x, hrest y, ← add_mul]
    congr 1
    by_cases hmod : a.val % 2 = 0
    · have heq0 : σ ⟨2 * k.val, by omega⟩ = i := by
        have h1 : (⟨2 * k.val, by omega⟩ : Fin (2 * m)) = a := Fin.ext (by dsimp [k]; omega)
        rw [h1]; exact σ.apply_symm_apply i
      have hne1 : σ ⟨2 * k.val + 1, by omega⟩ ≠ i := fun h ↦ by
        have h1 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) = a := by simp [a, ← h]
        have := congrArg Fin.val h1; dsimp [k] at this; omega
      simp only [heq0, Function.update_self, Function.update_of_ne hne1]
      have h := B.map_update_add ![x, v (σ ⟨2 * k.val + 1, by omega⟩)] 0 x y
      simpa [update_vec2_zero] using h
    · have hne0 : σ ⟨2 * k.val, by omega⟩ ≠ i := fun h ↦ by
        have h1 : (⟨2 * k.val, by omega⟩ : Fin (2 * m)) = a := by simp [a, ← h]
        have := congrArg Fin.val h1; dsimp [k] at this; omega
      have heq1 : σ ⟨2 * k.val + 1, by omega⟩ = i := by
        have h1 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) = a := Fin.ext (by dsimp [k]; omega)
        rw [h1]; exact σ.apply_symm_apply i
      simp only [heq1, Function.update_self, Function.update_of_ne hne0]
      have h := B.map_update_add ![v (σ ⟨2 * k.val, by omega⟩), x] 1 x y
      simpa [update_vec2_one] using h
  map_update_smul' := by
    intro _ v i c x
    unfold pfaffSum
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    let a : Fin (2 * m) := σ.symm i
    let k : Fin m := ⟨a.val / 2, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hrest : ∀ (z : ER (2 * m)),
        ∏ j ∈ Finset.univ.erase k,
          B ![Function.update v i z (σ ⟨2 * j.val, by omega⟩),
              Function.update v i z (σ ⟨2 * j.val + 1, by omega⟩)] =
        ∏ j ∈ Finset.univ.erase k,
          B ![v (σ ⟨2 * j.val, by omega⟩), v (σ ⟨2 * j.val + 1, by omega⟩)] := by
      intro z
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj
      have hne0 : σ ⟨2 * j.val, by omega⟩ ≠ i := fun h ↦ by
        have h1 : (⟨2 * j.val, by omega⟩ : Fin (2 * m)) = a := by simp [a, ← h]
        exact hjk (Fin.ext (by have := congrArg Fin.val h1; dsimp [k] at this ⊢; omega))
      have hne1 : σ ⟨2 * j.val + 1, by omega⟩ ≠ i := fun h ↦ by
        have h1 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)) = a := by simp [a, ← h]
        exact hjk (Fin.ext (by have := congrArg Fin.val h1; dsimp [k] at this ⊢; omega))
      simp [Function.update_of_ne hne0, Function.update_of_ne hne1]
    rw [hrest (c • x), hrest x]
    by_cases hmod : a.val % 2 = 0
    · have heq0 : σ ⟨2 * k.val, by omega⟩ = i := by
        have h1 : (⟨2 * k.val, by omega⟩ : Fin (2 * m)) = a := Fin.ext (by dsimp [k]; omega)
        rw [h1]; exact σ.apply_symm_apply i
      have hne1 : σ ⟨2 * k.val + 1, by omega⟩ ≠ i := fun h ↦ by
        have h1 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) = a := by simp [a, ← h]
        have := congrArg Fin.val h1; dsimp [k] at this; omega
      simp only [heq0, Function.update_self, Function.update_of_ne hne1]
      have h := B.map_update_smul ![x, v (σ ⟨2 * k.val + 1, by omega⟩)] 0 c x
      simp only [update_vec2_zero, smul_eq_mul] at h
      rw [h]; ring
    · have hne0 : σ ⟨2 * k.val, by omega⟩ ≠ i := fun h ↦ by
        have h1 : (⟨2 * k.val, by omega⟩ : Fin (2 * m)) = a := by simp [a, ← h]
        have := congrArg Fin.val h1; dsimp [k] at this; omega
      have heq1 : σ ⟨2 * k.val + 1, by omega⟩ = i := by
        have h1 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) = a := Fin.ext (by dsimp [k]; omega)
        rw [h1]; exact σ.apply_symm_apply i
      simp only [heq1, Function.update_self, Function.update_of_ne hne0]
      have h := B.map_update_smul ![v (σ ⟨2 * k.val, by omega⟩), x] 1 c x
      simp only [update_vec2_one, smul_eq_mul] at h
      rw [h]; ring
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    unfold pfaffSum
    have hreidx : ∑ σ : Equiv.Perm (Fin (2 * m)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ k : Fin m, B ![v (σ ⟨2 * k.val, by omega⟩), v (σ ⟨2 * k.val + 1, by omega⟩)] =
        ∑ σ : Equiv.Perm (Fin (2 * m)),
        ((Equiv.Perm.sign (Equiv.swap i j * σ) : ℤ) : ℝ) *
          ∏ k : Fin m, B ![v ((Equiv.swap i j * σ) ⟨2 * k.val, by omega⟩),
                           v ((Equiv.swap i j * σ) ⟨2 * k.val + 1, by omega⟩)] :=
      (Equiv.sum_comp (Equiv.mulLeft (Equiv.swap i j)) _).symm
    have hneg : ∑ σ : Equiv.Perm (Fin (2 * m)),
        ((Equiv.Perm.sign (Equiv.swap i j * σ) : ℤ) : ℝ) *
          ∏ k : Fin m, B ![v ((Equiv.swap i j * σ) ⟨2 * k.val, by omega⟩),
                           v ((Equiv.swap i j * σ) ⟨2 * k.val + 1, by omega⟩)] =
        - ∑ σ : Equiv.Perm (Fin (2 * m)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ k : Fin m, B ![v (σ ⟨2 * k.val, by omega⟩), v (σ ⟨2 * k.val + 1, by omega⟩)] := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hvswap : ∀ a : Fin (2 * m), v (Equiv.swap i j a) = v a := fun a ↦ by
        by_cases ha1 : a = i
        · subst ha1; rw [Equiv.swap_apply_left]; exact hv.symm
        · by_cases ha2 : a = j
          · subst ha2; rw [Equiv.swap_apply_right]; exact hv
          · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hvswap, map_mul,
        Equiv.Perm.sign_swap hij, Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul,
        Int.cast_neg, Int.cast_one]
      ring
    linarith

lemma pfaffSum_std_ne_zero {m : ℕ} (B : ER (2 * m) [⋀^Fin 2]→L[ℝ] ℝ)
    (hnd : ∀ v : ER (2 * m), (∀ w : ER (2 * m), B ![v, w] = 0) → v = 0) :
    pfaffSum B (fun i ↦ EuclideanSpace.single i 1) ≠ 0 := by
  let Blin : ER (2 * m) →ₗ[ℝ] ER (2 * m) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun w ↦ B ![u, w]
          map_add' := fun w₁ w₂ ↦ by
            simpa [update_vec2_one] using B.map_update_add ![u, w₁] 1 w₁ w₂
          map_smul' := fun c w ↦ by
            simpa [update_vec2_one] using B.map_update_smul ![u, w] 1 c w }
      map_add' := fun u₁ u₂ ↦ by
        ext w; simpa [update_vec2_zero] using B.map_update_add ![u₁, w] 0 u₁ u₂
      map_smul' := fun c u ↦ by
        ext w; simpa [update_vec2_zero] using B.map_update_smul ![u, w] 0 c u }
  have hdim : Module.finrank ℝ (ER (2 * m)) = 2 * m := by
    simp [ER]
  have hskew : ∀ x : ER (2 * m), Blin x x = 0 := fun x ↦
    B.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)
  obtain ⟨v, hv1, hv2, hv0⟩ := exists_symplectic_tuple m hdim Blin hskew hnd
  -- Every term in pfaffSum B v is ≥ 0, and the identity term equals 1!
  have hterm_nonneg : ∀ σ : Equiv.Perm (Fin (2 * m)),
      0 ≤ ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ j : Fin m, B ![v (σ ⟨2 * j.val, by omega⟩), v (σ ⟨2 * j.val + 1, by omega⟩)] := by
    intro σ
    by_cases hzero : ∏ j : Fin m,
        B ![v (σ ⟨2 * j.val, by omega⟩), v (σ ⟨2 * j.val + 1, by omega⟩)] = 0
    · rw [hzero, mul_zero]
    · have hall : ∀ j : Fin m,
          B ![v (σ ⟨2 * j.val, by omega⟩), v (σ ⟨2 * j.val + 1, by omega⟩)] ≠ 0 := by
        intro j hj
        exact hzero (Finset.prod_eq_zero (Finset.mem_univ j) hj)
      have hpair : ∀ j : Fin m,
          (σ ⟨2 * j.val, by omega⟩).val / 2 = (σ ⟨2 * j.val + 1, by omega⟩).val / 2 := by
        intro j
        by_contra hne
        exact hall j (hv0 _ _ hne)
      let τFun : Fin m → Fin m := fun j ↦ ⟨(σ ⟨2 * j.val, by omega⟩).val / 2, by omega⟩
      have hτ_inj : Function.Injective τFun := by
        intro j₁ j₂ hEq
        have hd : (σ ⟨2 * j₁.val, by omega⟩).val / 2 = (σ ⟨2 * j₂.val, by omega⟩).val / 2 :=
          congrArg Fin.val hEq
        have hd1 := hpair j₁
        have hd2 := hpair j₂
        have hne1 : σ ⟨2 * j₁.val, by omega⟩ ≠ σ ⟨2 * j₁.val + 1, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val (σ.injective h); dsimp at this; omega
        -- The 3 values σ(2j₁), σ(2j₁+1), σ(2j₂) all lie in {2q, 2q+1}, so σ(2j₂) equals one of them
        have hcases : σ ⟨2 * j₂.val, by omega⟩ = σ ⟨2 * j₁.val, by omega⟩ ∨
            σ ⟨2 * j₂.val, by omega⟩ = σ ⟨2 * j₁.val + 1, by omega⟩ := by
          have hne_val : (σ ⟨2 * j₁.val, by omega⟩).val ≠ (σ ⟨2 * j₁.val + 1, by omega⟩).val :=
            fun h ↦ hne1 (Fin.ext h)
          have hdisj : (σ ⟨2 * j₂.val, by omega⟩).val = (σ ⟨2 * j₁.val, by omega⟩).val ∨
              (σ ⟨2 * j₂.val, by omega⟩).val = (σ ⟨2 * j₁.val + 1, by omega⟩).val := by omega
          rcases hdisj with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rcases hcases with h | h
        · have := congrArg Fin.val (σ.injective h); exact Fin.ext (by dsimp at this; omega)
        · have := congrArg Fin.val (σ.injective h); dsimp at this; omega
      let τ : Equiv.Perm (Fin m) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.1 hτ_inj)
      let s : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦
        (σ ⟨2 * j.val, by omega⟩).val % 2 = 1
      have hσ_eq : σ = permPairs τ * flipSet s := by
        ext x
        let j : Fin m := ⟨x.val / 2, by omega⟩
        have hne1 : (σ ⟨2 * j.val, by omega⟩).val ≠ (σ ⟨2 * j.val + 1, by omega⟩).val :=
          fun h ↦ by have := congrArg Fin.val (σ.injective (Fin.ext h)); dsimp at this; omega
        have hpj := hpair j
        have hflip_even : flipSet s ⟨2 * j.val, by omega⟩ =
            if j ∈ s then ⟨2 * j.val + 1, by omega⟩ else ⟨2 * j.val, by omega⟩ := by
          apply Fin.ext
          have hd : (2 * j.val) / 2 = j.val := by omega
          have hm : (2 * j.val) % 2 = 0 := by omega
          have hj_eq : (⟨(2 * j.val) / 2, by omega⟩ : Fin m) = j := Fin.ext hd
          simp only [flipSet, Equiv.coe_fn_mk, hj_eq]
          split_ifs <;> simp [hd, hm]
        have hflip_odd : flipSet s ⟨2 * j.val + 1, by omega⟩ =
            if j ∈ s then ⟨2 * j.val, by omega⟩ else ⟨2 * j.val + 1, by omega⟩ := by
          apply Fin.ext
          have hd : (2 * j.val + 1) / 2 = j.val := by omega
          have hm : (2 * j.val + 1) % 2 = 1 := by omega
          have hj_eq : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin m) = j := Fin.ext hd
          simp only [flipSet, Equiv.coe_fn_mk, hj_eq]
          split_ifs <;> simp [hd, hm]
        have hperm_even : permPairs τ ⟨2 * j.val, by omega⟩ = ⟨2 * (τ j).val, by omega⟩ := by
          apply Fin.ext
          have hd : (2 * j.val) / 2 = j.val := by omega
          have hm : (2 * j.val) % 2 = 0 := by omega
          have hj_eq : (⟨(2 * j.val) / 2, by omega⟩ : Fin m) = j := Fin.ext hd
          simp only [permPairs, Equiv.coe_fn_mk, hj_eq, hm, add_zero]
        have hperm_odd : permPairs τ ⟨2 * j.val + 1, by omega⟩ = ⟨2 * (τ j).val + 1, by omega⟩ := by
          apply Fin.ext
          have hd : (2 * j.val + 1) / 2 = j.val := by omega
          have hm : (2 * j.val + 1) % 2 = 1 := by omega
          have hj_eq : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin m) = j := Fin.ext hd
          simp only [permPairs, Equiv.coe_fn_mk, hj_eq, hm]
        have hτj : (τ j).val = (σ ⟨2 * j.val, by omega⟩).val / 2 := rfl
        by_cases hxmod : x.val % 2 = 0
        · have hx0 : x = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hx0, Equiv.Perm.coe_mul, Function.comp_apply, hflip_even]
          by_cases hjs : j ∈ s
          · rw [if_pos hjs, hperm_odd]
            have hmod : (σ ⟨2 * j.val, by omega⟩).val % 2 = 1 := (Finset.mem_filter.1 hjs).2
            dsimp only; rw [hτj]; omega
          · rw [if_neg hjs, hperm_even]
            have hmod : (σ ⟨2 * j.val, by omega⟩).val % 2 ≠ 1 := fun h ↦
              hjs (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)
            dsimp only; rw [hτj]; omega
        · have hx1 : x = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hx1, Equiv.Perm.coe_mul, Function.comp_apply, hflip_odd]
          by_cases hjs : j ∈ s
          · rw [if_pos hjs, hperm_even]
            have hmod : (σ ⟨2 * j.val, by omega⟩).val % 2 = 1 := (Finset.mem_filter.1 hjs).2
            dsimp only; rw [hτj]; omega
          · rw [if_neg hjs, hperm_odd]
            have hmod : (σ ⟨2 * j.val, by omega⟩).val % 2 ≠ 1 := fun h ↦
              hjs (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)
            dsimp only; rw [hτj]; omega
      have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) = (-1 : ℝ) ^ s.card := by
        rw [hσ_eq, map_mul, sign_permPairs, one_mul, sign_flipSet]
        simp
      have hprod : ∏ j : Fin m,
          B ![v (σ ⟨2 * j.val, by omega⟩), v (σ ⟨2 * j.val + 1, by omega⟩)] = (-1 : ℝ) ^ s.card := by
        have hfac : ∀ j : Fin m,
            B ![v (σ ⟨2 * j.val, by omega⟩), v (σ ⟨2 * j.val + 1, by omega⟩)] =
              if j ∈ s then (-1 : ℝ) else 1 := by
          intro j
          have hpj := hpair j
          have hne1 : (σ ⟨2 * j.val, by omega⟩).val ≠ (σ ⟨2 * j.val + 1, by omega⟩).val :=
            fun h ↦ by have := congrArg Fin.val (σ.injective (Fin.ext h)); dsimp at this; omega
          by_cases hjs : j ∈ s
          · rw [if_pos hjs]
            have hmod : (σ ⟨2 * j.val, by omega⟩).val % 2 = 1 := (Finset.mem_filter.1 hjs).2
            have h1 : σ ⟨2 * j.val, by omega⟩ = ⟨2 * (τFun j).val + 1, by omega⟩ :=
              Fin.ext (by dsimp [τFun]; omega)
            have h2 : σ ⟨2 * j.val + 1, by omega⟩ = ⟨2 * (τFun j).val, by omega⟩ :=
              Fin.ext (by dsimp [τFun]; omega)
            rw [h1, h2]
            exact hv2 (τFun j)
          · rw [if_neg hjs]
            have hmod : (σ ⟨2 * j.val, by omega⟩).val % 2 ≠ 1 := fun h ↦
              hjs (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)
            have h1 : σ ⟨2 * j.val, by omega⟩ = ⟨2 * (τFun j).val, by omega⟩ :=
              Fin.ext (by dsimp [τFun]; omega)
            have h2 : σ ⟨2 * j.val + 1, by omega⟩ = ⟨2 * (τFun j).val + 1, by omega⟩ :=
              Fin.ext (by dsimp [τFun]; omega)
            rw [h1, h2]
            exact hv1 (τFun j)
        simp_rw [hfac]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 2
        ext j; simp
      rw [hsign, hprod, ← mul_pow]
      norm_num
  have hid_term : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin (2 * m))) : ℤ) : ℝ) *
      ∏ j : Fin m, B ![v ((1 : Equiv.Perm (Fin (2 * m))) ⟨2 * j.val, by omega⟩),
                       v ((1 : Equiv.Perm (Fin (2 * m))) ⟨2 * j.val + 1, by omega⟩)] = 1 := by
    simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
    exact Finset.prod_eq_one fun j _ ↦ hv1 j
  have hpos : (0 : ℝ) < pfaffSum B v := by
    have hle : (1 : ℝ) ≤ pfaffSum B v := by
      rw [← hid_term]
      exact Finset.single_le_sum (fun σ _ ↦ hterm_nonneg σ) (Finset.mem_univ 1)
    linarith
  intro hzero
  have hzero_alt : pfaffAlt B = 0 := by
    let b := (EuclideanSpace.basisFun (Fin (2 * m)) ℝ).toBasis
    apply b.ext_alternating
    intro f hinj
    let π : Equiv.Perm (Fin (2 * m)) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
    have hsign := (pfaffAlt B).map_perm (fun i ↦ b i) π
    have hb_eq : (fun i : Fin (2 * m) ↦ b i) = fun i ↦ EuclideanSpace.single i 1 := by
      ext i j; simp [b, EuclideanSpace.basisFun_apply]
    change (pfaffAlt B) ((fun i ↦ b i) ∘ π) = 0
    rw [hsign, hb_eq]
    change Equiv.Perm.sign π • pfaffSum B (fun i ↦ EuclideanSpace.single i 1) = 0
    rw [hzero, smul_zero]
  have : pfaffSum B v = 0 := congrArg (fun A : AlternatingMap ℝ (ER (2 * m)) ℝ (Fin (2 * m)) ↦ A v) hzero_alt
  linarith

/-! ### Part 4.2: Vector field `V` with `div V = (1/2) * F` and scaling `V (2 • x) = 2^(-(2m-1)) * V x` -/

lemma vectorField_of_invariant_primitive {m : ℕ} (hm : 2 ≤ m)
    {omega : ER (2 * m) → ER (2 * m) [⋀^Fin 2]→L[ℝ] ℝ}
    {alpha : ER (2 * m) → ER (2 * m) →L[ℝ] ℝ}
    (hω_c1 : ContDiffOn ℝ 1 omega {(0 : ER (2 * m))}ᶜ)
    (hω_cl : ∀ x : ER (2 * m), x ≠ 0 → extDeriv omega x = 0)
    (hω_nd : ∀ x : ER (2 * m), x ≠ 0 → ∀ v, (∀ w, omega x ![v, w] = 0) → v = 0)
    (hω_inv : ∀ x : ER (2 * m), x ≠ 0 → (4 : ℝ) • omega ((2 : ℝ) • x) = omega x)
    (hα_c1 : ContDiffOn ℝ 1 alpha {(0 : ER (2 * m))}ᶜ)
    (hα_d : ∀ x : ER (2 * m), x ≠ 0 → ∀ v w : ER (2 * m),
      fderiv ℝ alpha x v w - fderiv ℝ alpha x w v = omega x ![v, w])
    (hα_inv : ∀ x : ER (2 * m), x ≠ 0 → (2 : ℝ) • alpha ((2 : ℝ) • x) = alpha x) :
    let F : ER (2 * m) → ℝ := fun x ↦ pfaffSum (omega x) (fun i ↦ EuclideanSpace.single i 1)
    ∃ V : Fin (2 * m) → ER (2 * m) → ℝ,
      (∀ i, ContDiffOn ℝ 1 (V i) {(0 : ER (2 * m))}ᶜ) ∧
      ContinuousOn F {(0 : ER (2 * m))}ᶜ ∧
      (∀ x : ER (2 * m), x ≠ 0 → F x ≠ 0) ∧
      (∀ x : ER (2 * m), x ≠ 0 →
        ∑ i : Fin (2 * m), fderiv ℝ (V i) x (EuclideanSpace.single i 1) = (1 / 2 : ℝ) * F x) ∧
      (∀ i, ∀ x : ER (2 * m), x ≠ 0 →
        V i ((2 : ℝ) • x) = (2 : ℝ) ^ (-((2 * m - 1 : ℕ) : ℤ)) * V i x) := by
  intro F
  let e : Fin (2 * m) → ER (2 * m) := fun i ↦ EuclideanSpace.single i 1
  let j0 : Fin m := ⟨0, by omega⟩
  let S0 : Finset (Fin m) := Finset.univ.erase j0
  let i0 : Fin (2 * m) := ⟨0, by omega⟩
  let i1 : Fin (2 * m) := ⟨1, by omega⟩
  let term : Equiv.Perm (Fin (2 * m)) → ER (2 * m) → ℝ := fun σ x ↦
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * alpha x (e (σ i1)) *
      ∏ j ∈ S0, omega x ![e (σ ⟨2 * j.val, by omega⟩), e (σ ⟨2 * j.val + 1, by omega⟩)]
  let V : Fin (2 * m) → ER (2 * m) → ℝ := fun i x ↦
    ∑ σ : Equiv.Perm (Fin (2 * m)), if σ i0 = i then term σ x else 0
  have heval1 : ∀ v : ER (2 * m), ContDiffOn ℝ 1 (fun x ↦ alpha x v) {(0 : ER (2 * m))}ᶜ := by
    intro v
    exact ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffOn).comp hα_c1 (mapsTo_univ _ _)
  have heval2 : ∀ v w : ER (2 * m),
      ContDiffOn ℝ 1 (fun x ↦ omega x ![v, w]) {(0 : ER (2 * m))}ᶜ := fun v w ↦
    ((evalTwoForm v w).contDiff.contDiffOn).comp hω_c1 (mapsTo_univ _ _)
  have hterm_c1 : ∀ σ, ContDiffOn ℝ 1 (term σ) {(0 : ER (2 * m))}ᶜ := by
    intro σ
    refine (contDiffOn_const.mul (heval1 _)).mul ?_
    have hprod_c1 : ∀ (s : Finset (Fin m)),
        ContDiffOn ℝ 1
          (fun x ↦ ∏ j ∈ s, omega x ![e (σ ⟨2 * j.val, by omega⟩), e (σ ⟨2 * j.val + 1, by omega⟩)])
          {(0 : ER (2 * m))}ᶜ := fun s ↦ by
      induction s using Finset.induction_on with
      | empty =>
        simpa using (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ER (2 * m) ↦ (1 : ℝ)) {(0 : ER (2 * m))}ᶜ)
      | insert j s hj ih =>
        simp_rw [Finset.prod_insert hj]
        exact (heval2 _ _).mul ih
    exact hprod_c1 S0
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · -- V i is C^1 on {0}ᶜ
    intro i
    refine ContDiffOn.sum fun σ _ ↦ ?_
    split_ifs
    · exact hterm_c1 σ
    · exact contDiffOn_const
  · -- F is continuous on {0}ᶜ
    refine continuousOn_finsetSum _ fun σ _ ↦ continuousOn_const.mul ?_
    exact continuousOn_finsetProd _ fun j _ ↦ (heval2 _ _).continuousOn
  · -- F x ≠ 0 for x ≠ 0
    intro x hx
    exact pfaffSum_std_ne_zero (omega x) (hω_nd x hx)
  · -- div V = (1/2) * F
    intro x hx
    have hα_diff : DifferentiableAt ℝ alpha x :=
      (hα_c1.contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt one_ne_zero
    have hω_diff : DifferentiableAt ℝ omega x :=
      (hω_c1.contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt one_ne_zero
    have hderiv_α : ∀ v : ER (2 * m),
        HasFDerivAt (fun y ↦ alpha y v)
          ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ alpha x)) x := fun v ↦
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hα_diff.hasFDerivAt
    have hderiv_ω : ∀ v w : ER (2 * m),
        HasFDerivAt (fun y ↦ omega y ![v, w])
          ((evalTwoForm v w).comp (fderiv ℝ omega x)) x := fun v w ↦
      (evalTwoForm v w).hasFDerivAt.comp x hω_diff.hasFDerivAt
    -- Compute fderiv (term σ) x (e (σ i0))
    have hterm_deriv : ∀ σ : Equiv.Perm (Fin (2 * m)),
        fderiv ℝ (term σ) x (e (σ i0)) =
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (fderiv ℝ alpha x (e (σ i0)) (e (σ i1))) *
            (∏ j ∈ S0, omega x ![e (σ ⟨2 * j.val, by omega⟩), e (σ ⟨2 * j.val + 1, by omega⟩)]) +
          ∑ k ∈ S0, ((Equiv.Perm.sign σ : ℤ) : ℝ) * alpha x (e (σ i1)) *
            (fderiv ℝ omega x (e (σ i0)) ![e (σ ⟨2 * k.val, by omega⟩), e (σ ⟨2 * k.val + 1, by omega⟩)]) *
            (∏ j ∈ S0.erase k, omega x ![e (σ ⟨2 * j.val, by omega⟩), e (σ ⟨2 * j.val + 1, by omega⟩)]) := by
      intro σ
      let f1 : ER (2 * m) → ℝ := fun y ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * alpha y (e (σ i1))
      let g : Fin m → ER (2 * m) → ℝ := fun j y ↦
        omega y ![e (σ ⟨2 * j.val, by omega⟩), e (σ ⟨2 * j.val + 1, by omega⟩)]
      let f2 : ER (2 * m) → ℝ := fun y ↦ ∏ j ∈ S0, g j y
      have hf1 : HasFDerivAt f1
          (((Equiv.Perm.sign σ : ℤ) : ℝ) •
            ((ContinuousLinearMap.apply ℝ ℝ (e (σ i1))).comp (fderiv ℝ alpha x))) x :=
        (hderiv_α (e (σ i1))).const_mul _
      have hg : ∀ j ∈ S0, HasFDerivAt (g j) _ x := fun j _ ↦ hderiv_ω _ _
      have hf2 : HasFDerivAt f2
          (∑ k ∈ S0, (∏ j ∈ S0.erase k, g j x) •
            ((evalTwoForm (e (σ ⟨2 * k.val, by omega⟩)) (e (σ ⟨2 * k.val + 1, by omega⟩))).comp
              (fderiv ℝ omega x))) x :=
        HasFDerivAt.finsetProd hg
      have hmul := hf1.mul hf2
      have hfd := congrArg (fun L : ER (2 * m) →L[ℝ] ℝ ↦ L (e (σ i0))) hmul.fderiv
      have hterm_eq : term σ = f1 * f2 := rfl
      rw [hterm_eq, hfd]
      simp only [add_apply, smul_apply, sum_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul, f1, f2, g]
      rw [add_comm, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        change (((Equiv.Perm.sign σ : ℤ) : ℝ) * alpha x (e (σ i1))) *
            ((∏ j ∈ S0.erase k, omega x ![e (σ ⟨2 * j.val, by omega⟩), e (σ ⟨2 * j.val + 1, by omega⟩)]) *
              fderiv ℝ omega x (e (σ i0)) ![e (σ ⟨2 * k.val, by omega⟩), e (σ ⟨2 * k.val + 1, by omega⟩)]) = _
        ring
    -- Sum fderiv (V i) x (e i) over i = sum over all σ of fderiv (term σ) x (e (σ i0))
    have hsum_V : ∑ i : Fin (2 * m), fderiv ℝ (V i) x (e i) =
        ∑ σ : Equiv.Perm (Fin (2 * m)), fderiv ℝ (term σ) x (e (σ i0)) := by
      have hVi_fd : ∀ i : Fin (2 * m), fderiv ℝ (V i) x (e i) =
          ∑ σ : Equiv.Perm (Fin (2 * m)), if σ i0 = i then fderiv ℝ (term σ) x (e i) else 0 := by
        intro i
        have hhd : ∀ σ : Equiv.Perm (Fin (2 * m)),
            DifferentiableAt ℝ (fun y ↦ if σ i0 = i then term σ y else 0) x := fun σ ↦ by
          split_ifs
          · exact (hterm_c1 σ |>.contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt one_ne_zero
          · exact differentiableAt_const 0
        have hsum_fd := HasFDerivAt.fun_sum fun σ (_ : σ ∈ Finset.univ) ↦ (hhd σ).hasFDerivAt
        have h1 := congrArg (fun L : ER (2 * m) →L[ℝ] ℝ ↦ L (e i)) hsum_fd.fderiv
        change fderiv ℝ (V i) x (e i) = _
        rw [h1, sum_apply]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        split_ifs
        · rfl
        · simp
      simp_rw [hVi_fd]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp
    rw [hsum_V]
    simp_rw [hterm_deriv]
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := S0)]
    -- Part A: first sum equals (1/2) * F x
    have hPartA : ∑ σ : Equiv.Perm (Fin (2 * m)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (fderiv ℝ alpha x (e (σ i0)) (e (σ i1))) *
          (∏ j ∈ S0, omega x ![e (σ ⟨2 * j.val, by omega⟩), e (σ ⟨2 * j.val + 1, by omega⟩)]) =
        (1 / 2 : ℝ) * F x := by
      let sw : Equiv.Perm (Fin (2 * m)) := Equiv.swap i0 i1
      have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      have hreidx : ∑ σ : Equiv.Perm (Fin (2 * m)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (fderiv ℝ alpha x (e (σ i0)) (e (σ i1))) *
            (∏ j ∈ S0, omega x ![e (σ ⟨2 * j.val, by omega⟩), e (σ ⟨2 * j.val + 1, by omega⟩)]) =
          ∑ σ : Equiv.Perm (Fin (2 * m)),
          ((Equiv.Perm.sign (σ * sw) : ℤ) : ℝ) * (fderiv ℝ alpha x (e ((σ * sw) i0)) (e ((σ * sw) i1))) *
            (∏ j ∈ S0, omega x ![e ((σ * sw) ⟨2 * j.val, by omega⟩), e ((σ * sw) ⟨2 * j.val + 1, by omega⟩)]) :=
        (Equiv.sum_comp (Equiv.mulRight sw) _).symm
      have hdouble : 2 * (∑ σ : Equiv.Perm (Fin (2 * m)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (fderiv ℝ alpha x (e (σ i0)) (e (σ i1))) *
            (∏ j ∈ S0, omega x ![e (σ ⟨2 * j.val, by omega⟩), e (σ ⟨2 * j.val + 1, by omega⟩)])) = F x := by
        rw [two_mul]
        conv_lhs => rhs; rw [hreidx]
        rw [← Finset.sum_add_distrib]
        unfold F pfaffSum
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hprod_eq : ∏ j ∈ S0, omega x ![e ((σ * sw) ⟨2 * j.val, by omega⟩),
            e ((σ * sw) ⟨2 * j.val + 1, by omega⟩)] =
            ∏ j ∈ S0, omega x ![e (σ ⟨2 * j.val, by omega⟩), e (σ ⟨2 * j.val + 1, by omega⟩)] := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hj0 : j ≠ j0 := Finset.ne_of_mem_erase hj
          have hjpos : 1 ≤ j.val := by
            by_contra hlt; exact hj0 (Fin.ext (by dsimp [j0]; omega))
          have h1 : sw ⟨2 * j.val, by omega⟩ = ⟨2 * j.val, by omega⟩ :=
            Equiv.swap_apply_of_ne_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp [i0] at this; omega)
              (fun h ↦ by have := congrArg Fin.val h; dsimp [i1] at this; omega)
          have h2 : sw ⟨2 * j.val + 1, by omega⟩ = ⟨2 * j.val + 1, by omega⟩ :=
            Equiv.swap_apply_of_ne_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp [i0] at this; omega)
              (fun h ↦ by have := congrArg Fin.val h; dsimp [i1] at this; omega)
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1, h2]
        have hsw0 : (σ * sw) i0 = σ i1 := by simp [sw]
        have hsw1 : (σ * sw) i1 = σ i0 := by simp [sw]
        have hsign : ((Equiv.Perm.sign (σ * sw) : ℤ) : ℝ) = -((Equiv.Perm.sign σ : ℤ) : ℝ) := by
          simp [sw, map_mul, Equiv.Perm.sign_swap hne01]
        rw [hprod_eq, hsw0, hsw1, hsign]
        have hfull_prod : ∏ j : Fin m, omega x ![e (σ ⟨2 * j.val, by omega⟩), e (σ ⟨2 * j.val + 1, by omega⟩)] =
            omega x ![e (σ i0), e (σ i1)] *
              ∏ j ∈ S0, omega x ![e (σ ⟨2 * j.val, by omega⟩), e (σ ⟨2 * j.val + 1, by omega⟩)] := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
          rfl
        rw [hfull_prod, ← hα_d x hx (e (σ i0)) (e (σ i1))]
        ring
      linarith
    -- Part B: each k ∈ S0 sum vanishes by 3-cycle averaging and d(omega) = 0
    have hPartB : ∀ k ∈ S0, ∑ σ : Equiv.Perm (Fin (2 * m)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * alpha x (e (σ i1)) *
          (fderiv ℝ omega x (e (σ i0)) ![e (σ ⟨2 * k.val, by omega⟩), e (σ ⟨2 * k.val + 1, by omega⟩)]) *
          (∏ j ∈ S0.erase k, omega x ![e (σ ⟨2 * j.val, by omega⟩), e (σ ⟨2 * j.val + 1, by omega⟩)]) = 0 := by
      intro k hk
      have hk0 : k ≠ j0 := Finset.ne_of_mem_erase hk
      have hkpos : 1 ≤ k.val := by
        by_contra hlt; exact hk0 (Fin.ext (by dsimp [j0]; omega))
      let b : Fin (2 * m) := ⟨2 * k.val, by omega⟩
      let c : Fin (2 * m) := ⟨2 * k.val + 1, by omega⟩
      have hab : i0 ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, b] at this; omega
      have hbc : b ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp [b, c] at this; omega
      have hac : i0 ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, c] at this; omega
      let cyc : Equiv.Perm (Fin (2 * m)) := Equiv.swap i0 b * Equiv.swap b c
      have hcyc_sign : Equiv.Perm.sign cyc = 1 := by
        simp [cyc, map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc]
      have hcyc_a : cyc i0 = b := by
        simp [cyc, Equiv.swap_apply_of_ne_of_ne hab hac]
      have hcyc_b : cyc b = c := by
        simp [cyc, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
      have hcyc_c : cyc c = i0 := by
        simp [cyc]
      have hcyc_fix : ∀ r : Fin (2 * m), r ≠ i0 → r ≠ b → r ≠ c → cyc r = r := by
        intro r h1 h2 h3
        simp [cyc, Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h2]
      let gTerm : Equiv.Perm (Fin (2 * m)) → ℝ := fun σ ↦
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * alpha x (e (σ i1)) *
          (fderiv ℝ omega x (e (σ i0)) ![e (σ b), e (σ c)]) *
          (∏ j ∈ S0.erase k, omega x ![e (σ ⟨2 * j.val, by omega⟩), e (σ ⟨2 * j.val + 1, by omega⟩)])
      have hreidx1 : ∑ σ, gTerm σ = ∑ σ, gTerm (σ * cyc) :=
        (Equiv.sum_comp (Equiv.mulRight cyc) gTerm).symm
      have hreidx2 : ∑ σ, gTerm σ = ∑ σ, gTerm (σ * (cyc * cyc)) :=
        (Equiv.sum_comp (Equiv.mulRight (cyc * cyc)) gTerm).symm
      have htriple : 3 * ∑ σ, gTerm σ = 0 := by
        have h3 : 3 * ∑ σ, gTerm σ =
            ∑ σ, (gTerm σ + gTerm (σ * cyc) + gTerm (σ * (cyc * cyc))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hreidx1, ← hreidx2]; ring
        rw [h3]
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        have hi1_fix : cyc i1 = i1 := hcyc_fix i1
          (fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega)
          (fun h ↦ by have := congrArg Fin.val h; dsimp [i1, b] at this; omega)
          (fun h ↦ by have := congrArg Fin.val h; dsimp [i1, c] at this; omega)
        have hprod_fix : ∀ τ : Equiv.Perm (Fin (2 * m)),
            (∀ j ∈ S0.erase k, τ ⟨2 * j.val, by omega⟩ = ⟨2 * j.val, by omega⟩ ∧
              τ ⟨2 * j.val + 1, by omega⟩ = ⟨2 * j.val + 1, by omega⟩) →
            ∏ j ∈ S0.erase k, omega x ![e ((σ * τ) ⟨2 * j.val, by omega⟩),
                e ((σ * τ) ⟨2 * j.val + 1, by omega⟩)] =
            ∏ j ∈ S0.erase k, omega x ![e (σ ⟨2 * j.val, by omega⟩),
                e (σ ⟨2 * j.val + 1, by omega⟩)] := by
          intro τ hτ
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, (hτ j hj).1, (hτ j hj).2]
        have hcyc_j : ∀ j ∈ S0.erase k, cyc ⟨2 * j.val, by omega⟩ = ⟨2 * j.val, by omega⟩ ∧
            cyc ⟨2 * j.val + 1, by omega⟩ = ⟨2 * j.val + 1, by omega⟩ := by
          intro j hj
          have hjk : j ≠ k := Finset.ne_of_mem_erase hj
          have hj0 : j ≠ j0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          have hjk_val : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
          have hj0_val : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          constructor
          · exact hcyc_fix _
              (fun h ↦ by have := congrArg Fin.val h; dsimp [i0] at this; omega)
              (fun h ↦ by have := congrArg Fin.val h; dsimp [b] at this; omega)
              (fun h ↦ by have := congrArg Fin.val h; dsimp [c] at this; omega)
          · exact hcyc_fix _
              (fun h ↦ by have := congrArg Fin.val h; dsimp [i0] at this; omega)
              (fun h ↦ by have := congrArg Fin.val h; dsimp [b] at this; omega)
              (fun h ↦ by have := congrArg Fin.val h; dsimp [c] at this; omega)
        have hcyc2_j : ∀ j ∈ S0.erase k,
            (cyc * cyc) ⟨2 * j.val, by omega⟩ = ⟨2 * j.val, by omega⟩ ∧
            (cyc * cyc) ⟨2 * j.val + 1, by omega⟩ = ⟨2 * j.val + 1, by omega⟩ := fun j hj ↦
          ⟨by simp [(hcyc_j j hj).1], by simp [(hcyc_j j hj).2]⟩
        have hcl := congrArg (fun A : ER (2 * m) [⋀^Fin 3]→L[ℝ] ℝ ↦ A ![e (σ i0), e (σ b), e (σ c)])
          (hω_cl x hx)
        rw [extDeriv_apply hω_diff ![e (σ i0), e (σ b), e (σ c)], Fin.sum_univ_three] at hcl
        change _ = (0 : ℝ) at hcl
        have hderiv_ev : ∀ (u v w : ER (2 * m)),
            fderiv ℝ (fun y ↦ omega y ![v, w]) x u = fderiv ℝ omega x u ![v, w] := fun u v w ↦ by
          have := congrArg (fun L : ER (2 * m) →L[ℝ] ℝ ↦ L u) (hderiv_ω v w).fderiv
          simpa [evalTwoForm] using this
        have hr0 : (0 : Fin 3).removeNth ![e (σ i0), e (σ b), e (σ c)] = ![e (σ b), e (σ c)] := by
          ext i; fin_cases i <;> rfl
        have hr1 : (1 : Fin 3).removeNth ![e (σ i0), e (σ b), e (σ c)] = ![e (σ i0), e (σ c)] := by
          ext i; fin_cases i <;> rfl
        have hr2 : (2 : Fin 3).removeNth ![e (σ i0), e (σ b), e (σ c)] = ![e (σ i0), e (σ b)] := by
          ext i; fin_cases i <;> rfl
        have hv0 : (![e (σ i0), e (σ b), e (σ c)] : Fin 3 → ER (2 * m)) 0 = e (σ i0) := rfl
        have hv1 : (![e (σ i0), e (σ b), e (σ c)] : Fin 3 → ER (2 * m)) 1 = e (σ b) := rfl
        have hv2 : (![e (σ i0), e (σ b), e (σ c)] : Fin 3 → ER (2 * m)) 2 = e (σ c) := rfl
        simp only [Fin.val_zero, pow_zero, one_smul, hv0, hr0, hderiv_ev,
          Fin.val_one, pow_one, neg_smul, hv1, hr1,
          Fin.val_two, even_two, Even.neg_pow, one_pow, hv2, hr2] at hcl
        have hswap_ca : fderiv ℝ omega x (e (σ b)) ![e (σ c), e (σ i0)] =
            - fderiv ℝ omega x (e (σ b)) ![e (σ i0), e (σ c)] := by
          have h := (fderiv ℝ omega x (e (σ b))).map_swap ![e (σ i0), e (σ c)]
            (by decide : (0 : Fin 2) ≠ 1)
          have hv : (![e (σ i0), e (σ c)] ∘ Equiv.swap (0 : Fin 2) 1) = ![e (σ c), e (σ i0)] := by
            ext i; fin_cases i <;> rfl
          rw [hv] at h
          exact h
        dsimp only [gTerm]
        rw [hprod_fix cyc hcyc_j, hprod_fix (cyc * cyc) hcyc2_j]
        simp only [map_mul, hcyc_sign, mul_one, Equiv.Perm.coe_mul, Function.comp_apply,
          hi1_fix, hcyc_a, hcyc_b, hcyc_c, hswap_ca]
        have hfactor : fderiv ℝ omega x (e (σ i0)) ![e (σ b), e (σ c)] +
            -fderiv ℝ omega x (e (σ b)) ![e (σ i0), e (σ c)] +
            fderiv ℝ omega x (e (σ c)) ![e (σ i0), e (σ b)] = 0 := by linarith
        calc _ = ((Equiv.Perm.sign σ : ℤ) : ℝ) * alpha x (e (σ i1)) *
              (fderiv ℝ omega x (e (σ i0)) ![e (σ b), e (σ c)] +
               -fderiv ℝ omega x (e (σ b)) ![e (σ i0), e (σ c)] +
               fderiv ℝ omega x (e (σ c)) ![e (σ i0), e (σ b)]) *
              (∏ j ∈ S0.erase k, omega x ![e (σ ⟨2 * j.val, by omega⟩),
                e (σ ⟨2 * j.val + 1, by omega⟩)]) := by ring
          _ = 0 := by rw [hfactor, mul_zero, zero_mul]
      linarith
    rw [hPartA, Finset.sum_eq_zero hPartB, add_zero]
  · -- Scaling: V i (2 • x) = 2^(-(2m - 1)) * V i x
    intro i x hx
    simp only [V, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs
    · simp only [term]
      have hα_pt : ∀ v : ER (2 * m), alpha ((2 : ℝ) • x) v = (2 : ℝ)⁻¹ * alpha x v := fun v ↦ by
        have h1 := congrArg (fun L : ER (2 * m) →L[ℝ] ℝ ↦ L v) (hα_inv x hx)
        simp only [smul_apply, smul_eq_mul] at h1
        linarith
      have hω_pt : ∀ v w : ER (2 * m), omega ((2 : ℝ) • x) ![v, w] = (4 : ℝ)⁻¹ * omega x ![v, w] :=
        fun v w ↦ by
          have h1 := congrArg (fun A : ER (2 * m) [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![v, w]) (hω_inv x hx)
          simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h1
          linarith
      simp_rw [hα_pt, hω_pt]
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      have hcard : S0.card = m - 1 := by
        simp [S0, Finset.card_erase_of_mem]
      rw [hcard]
      have hpow : (2 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ (m - 1) = (2 : ℝ) ^ (-((2 * m - 1 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_natCast, show (4 : ℝ)⁻¹ = ((2 : ℝ)⁻¹) ^ 2 by norm_num, ← pow_mul,
          ← pow_succ', inv_pow]
        congr 2; omega
      calc ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((2 : ℝ)⁻¹ * alpha x (e (σ i1))) *
            (((4 : ℝ)⁻¹) ^ (m - 1) *
              ∏ j ∈ S0, omega x ![e (σ ⟨2 * j.val, by omega⟩), e (σ ⟨2 * j.val + 1, by omega⟩)])
          = ((2 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ (m - 1)) *
              (((Equiv.Perm.sign σ : ℤ) : ℝ) * alpha x (e (σ i1)) *
                ∏ j ∈ S0, omega x ![e (σ ⟨2 * j.val, by omega⟩), e (σ ⟨2 * j.val + 1, by omega⟩)]) := by ring
        _ = _ := by rw [hpow]
    · simp

/-! ### Part 5: Box divergence theorem on `[-2, 2]^(k+1) \ [-1, 1]^(k+1)` and contradiction -/

def segLow (c : Fin 3) : ℝ :=
  match c with
  | 0 => -2
  | 1 => -1
  | 2 => 1

def segHigh (c : Fin 3) : ℝ :=
  match c with
  | 0 => -1
  | 1 => 1
  | 2 => 2

lemma segLow_lt_segHigh (c : Fin 3) : segLow c < segHigh c := by
  fin_cases c <;> norm_num [segLow, segHigh]

def box {d : ℕ} (c : Fin d → Fin 3) : Set (Fin d → ℝ) :=
  Set.univ.pi fun j ↦ Icc (segLow (c j)) (segHigh (c j))

def cube {d : ℕ} (R : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ ↦ Icc (-R) R

lemma isCompact_box {d : ℕ} (c : Fin d → Fin 3) : IsCompact (box c) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

lemma measurableSet_box {d : ℕ} (c : Fin d → Fin 3) : MeasurableSet (box c) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

lemma isCompact_cube {d : ℕ} (R : ℝ) : IsCompact (cube (d := d) R) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

lemma measurableSet_cube {d : ℕ} (R : ℝ) : MeasurableSet (cube (d := d) R) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

lemma zero_notMem_box_of_ne {d : ℕ} {c : Fin d → Fin 3} (hc : c ≠ fun _ ↦ 1) :
    (0 : Fin d → ℝ) ∉ box c := by
  intro h0
  apply hc
  ext j
  have hj : (0 : ℝ) ∈ Icc (segLow (c j)) (segHigh (c j)) := h0 j (mem_univ j)
  generalize hcj : c j = a
  rw [hcj] at hj
  fin_cases a
  · norm_num [segLow, segHigh] at hj
  · rfl
  · norm_num [segLow, segHigh] at hj

lemma box_subset_cube_two {d : ℕ} (c : Fin d → Fin 3) : box c ⊆ cube 2 := by
  intro x hx j _
  have hj : x j ∈ Icc (segLow (c j)) (segHigh (c j)) := hx j (mem_univ j)
  generalize hcj : c j = a
  rw [hcj] at hj
  fin_cases a <;>
    simp only [segLow, segHigh, mem_Icc] at hj ⊢ <;> constructor <;> linarith

/-- Splitting a set integral over `Fin (k + 1) → ℝ` along coordinate `i` via `piFinSuccAbove`. -/
lemma setIntegral_pi_split {k : ℕ} (i : Fin (k + 1)) (a b : ℝ) (S : Set (Fin k → ℝ))
    (hS : MeasurableSet S) {f : (Fin (k + 1) → ℝ) → ℝ}
    (hf : IntegrableOn f ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i) ⁻¹' (Icc a b ×ˢ S))) :
    ∫ x in (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i) ⁻¹' (Icc a b ×ˢ S), f x =
      ∫ y in S, ∫ t in Icc a b, f (i.insertNth t y) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm
  have hpre : e ⁻¹' ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i) ⁻¹' (Icc a b ×ˢ S)) =
      Icc a b ×ˢ S := by
    ext p; simp [e]
  have heq : ∫ x in (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i) ⁻¹' (Icc a b ×ˢ S), f x =
      ∫ p in Icc a b ×ˢ S, f (e p) := by
    rw [← MeasureTheory.integral_indicator ((measurableSet_Icc.prod hS).preimage
        (MeasurableEquiv.measurable _)),
      ← hmp.integral_comp' (f := _), ← MeasureTheory.integral_indicator (measurableSet_Icc.prod hS)]
    congr 1
    ext p
    by_cases hp : p ∈ Icc a b ×ˢ S
    · have hp' : e p ∈ (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i) ⁻¹' (Icc a b ×ˢ S) := by
        simpa [e] using hp
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp']
    · have hp' : e p ∉ (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i) ⁻¹' (Icc a b ×ˢ S) := by
        simpa [e] using hp
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']
  rw [heq]
  have hf_prod : Integrable (fun p : ℝ × (Fin k → ℝ) ↦ f (e p))
      ((volume.restrict (Icc a b)).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict]
    change IntegrableOn (fun p : ℝ × (Fin k → ℝ) ↦ f (e p)) (Icc a b ×ˢ S) (volume.prod volume)
    rw [← hpre]
    exact hmp.integrableOn_comp_preimage e.measurableEmbedding |>.2 hf
  change ∫ p, f (e p) ∂((volume.prod volume).restrict (Icc a b ×ˢ S)) = _
  rw [← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hf_prod]
  rfl

lemma box_eq_preimage_piFinSuccAbove {k : ℕ} (i : Fin (k + 1)) (c : Fin (k + 1) → Fin 3) :
    box c = (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i) ⁻¹'
      (Icc (segLow (c i)) (segHigh (c i)) ×ˢ box (c ∘ i.succAbove)) := by
  ext x
  simp only [box, mem_preimage, mem_prod, mem_univ_pi, MeasurableEquiv.piFinSuccAbove_apply,
    Function.comp_apply]
  constructor
  · intro hx
    exact ⟨hx i, fun j ↦ hx (i.succAbove j)⟩
  · rintro ⟨hi, hrest⟩ j
    by_cases hji : j = i
    · subst hji; exact hi
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hji
      exact hrest j'

lemma cube_eq_preimage_piFinSuccAbove {k : ℕ} (i : Fin (k + 1)) (R : ℝ) :
    cube R = (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i) ⁻¹'
      (Icc (-R) R ×ˢ cube R) := by
  ext x
  simp only [cube, mem_preimage, mem_prod, mem_univ_pi, MeasurableEquiv.piFinSuccAbove_apply]
  constructor
  · intro hx; exact ⟨hx i, fun j ↦ hx (i.succAbove j)⟩
  · rintro ⟨hi, hrest⟩ j
    by_cases hji : j = i
    · subst hji; exact hi
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hji
      exact hrest j'

def piFinSplitEquiv {α : Type*} {k : ℕ} (i : Fin (k + 1)) :
    (α × (Fin k → α)) ≃ (Fin (k + 1) → α) where
  toFun p := i.insertNth (α := fun _ ↦ α) p.1 p.2
  invFun f := (f i, f ∘ i.succAbove)
  left_inv p := by
    ext
    · simp
    · simp
  right_inv f := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq h; simp

lemma continuous_insertNth_left {k : ℕ} (i : Fin (k + 1)) (y : Fin k → ℝ) :
    Continuous (fun t : ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) t y) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hj : j = i
  · subst hj; simpa using continuous_id'
  · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
    simpa using continuous_const

lemma continuous_insertNth_right {k : ℕ} (i : Fin (k + 1)) (t : ℝ) :
    Continuous (fun y : Fin k → ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) t y) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hj : j = i
  · subst hj; simpa using continuous_const
  · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
    simpa using continuous_apply j'

lemma continuousOn_integral_insertNth_cube {k : ℕ} {h : (Fin (k + 1) → ℝ) → ℝ}
    (hh : ContinuousOn h (cube 2)) :
    ContinuousOn
      (fun y : Fin k → ℝ ↦ ∫ t in Icc (-2 : ℝ) 2, h ((0 : Fin (k + 1)).insertNth t y)) (cube 2) := by
  obtain ⟨M, hM⟩ := (isCompact_cube (d := k + 1) 2).exists_bound_of_continuousOn hh
  intro y₀ hy₀
  have hrew : (fun y : Fin k → ℝ ↦ ∫ t in Icc (-2 : ℝ) 2, h ((0 : Fin (k + 1)).insertNth t y)) =
      fun y ↦ ∫ t in (-2 : ℝ)..2, h ((0 : Fin (k + 1)).insertNth t y) := by
    ext y
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num)]
  rw [hrew, continuousWithinAt_iff_continuousAt_domRestrict _ hy₀]
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ M) ?_ ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun y ↦ ?_
    have hct : ContinuousOn (fun t : ℝ ↦ h ((0 : Fin (k + 1)).insertNth t y.1)) (Icc (-2) 2) :=
      hh.comp (continuous_insertNth_left 0 y.1).continuousOn fun t ht j _ ↦ by
        by_cases hj : j = 0
        · subst hj; simpa using ht
        · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj; simpa using y.2 j' (mem_univ j')
    have hsub : Set.uIoc (-2 : ℝ) 2 ⊆ Icc (-2) 2 := by
      rw [Set.uIoc_of_le (by norm_num)]; exact Ioc_subset_Icc_self
    exact (hct.mono hsub).aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall fun y ↦ Eventually.of_forall fun t ht ↦ ?_
    have ht_icc : t ∈ Icc (-2 : ℝ) 2 := by
      rw [Set.uIoc_of_le (by norm_num)] at ht; exact Ioc_subset_Icc_self ht
    refine hM _ fun j _ ↦ ?_
    by_cases hj : j = 0
    · subst hj; simpa using ht_icc
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj; simpa using y.2 j' (mem_univ j')
  · refine Eventually.of_forall fun t ht ↦ ?_
    have ht_icc : t ∈ Icc (-2 : ℝ) 2 := by
      rw [Set.uIoc_of_le (by norm_num)] at ht; exact Ioc_subset_Icc_self ht
    have hc : ContinuousOn (fun y : Fin k → ℝ ↦ h ((0 : Fin (k + 1)).insertNth t y)) (cube 2) :=
      hh.comp (continuous_insertNth_right 0 t).continuousOn fun y hy j _ ↦ by
        by_cases hj : j = 0
        · subst hj; simpa using ht_icc
        · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj; simpa using hy j' (mem_univ j')
    exact (continuousWithinAt_iff_continuousAt_domRestrict _ hy₀).1 (hc y₀ hy₀)

/-- Summing integrals over all `3^d` subboxes recovers the integral over `[-2, 2]^d`. -/
lemma sum_box_integral : ∀ (d : ℕ) {h : (Fin d → ℝ) → ℝ},
    ContinuousOn h (cube 2) →
    ∑ c : Fin d → Fin 3, ∫ y in box c, h y = ∫ y in cube 2, h y := by
  intro d
  induction d with
  | zero =>
    intro h _
    have huniq : ∀ c : Fin 0 → Fin 3, box c = cube 2 := fun c ↦ by
      ext y; simp [box, cube]
    simp_rw [huniq]
    have hcard : Fintype.card (Fin 0 → Fin 3) = 1 := by simp
    rw [Finset.sum_const, Finset.card_univ, hcard, one_smul]
  | succ k ih =>
    intro h hh
    let eFin : (Fin 3 × (Fin k → Fin 3)) ≃ (Fin (k + 1) → Fin 3) :=
      piFinSplitEquiv (0 : Fin (k + 1))
    rw [← Equiv.sum_comp eFin, Fintype.sum_prod_type]
    have hsplit : ∀ (a : Fin 3) (c' : Fin k → Fin 3),
        ∫ x in box (eFin (a, c')), h x =
          ∫ y in box c', ∫ t in Icc (segLow a) (segHigh a), h ((0 : Fin (k + 1)).insertNth t y) := by
      intro a c'
      have hbox : box (eFin (a, c')) =
          (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0) ⁻¹'
            (Icc (segLow a) (segHigh a) ×ˢ box c') := by
        rw [box_eq_preimage_piFinSuccAbove 0]
        have h0 : eFin (a, c') 0 = a := by simp [eFin, piFinSplitEquiv]
        have h1 : eFin (a, c') ∘ (0 : Fin (k + 1)).succAbove = c' := by
          ext j; simp [eFin, piFinSplitEquiv]
        rw [h0, h1]
      rw [hbox]
      apply setIntegral_pi_split 0 (segLow a) (segHigh a) (box c') (measurableSet_box c')
      rw [← hbox]
      exact (hh.mono (box_subset_cube_two _)).integrableOn_compact (isCompact_box _)
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    have hsum_a : ∀ c' : Fin k → Fin 3,
        ∑ a : Fin 3, ∫ y in box c', ∫ t in Icc (segLow a) (segHigh a), h ((0 : Fin (k + 1)).insertNth t y) =
          ∫ y in box c', ∫ t in Icc (-2 : ℝ) 2, h ((0 : Fin (k + 1)).insertNth t y) := by
      intro c'
      have hint_a : ∀ a : Fin 3, IntegrableOn
          (fun y : Fin k → ℝ ↦ ∫ t in Icc (segLow a) (segHigh a), h ((0 : Fin (k + 1)).insertNth t y))
          (box c') := by
        intro a
        have hbox : box (eFin (a, c')) =
            (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0) ⁻¹'
              (Icc (segLow a) (segHigh a) ×ˢ box c') := by
          rw [box_eq_preimage_piFinSuccAbove 0]
          have h0 : eFin (a, c') 0 = a := by simp [eFin, piFinSplitEquiv]
          have h1 : eFin (a, c') ∘ (0 : Fin (k + 1)).succAbove = c' := by
            ext j; simp [eFin, piFinSplitEquiv]
          rw [h0, h1]
        have hint_all : IntegrableOn h (box (eFin (a, c'))) :=
          (hh.mono (box_subset_cube_two _)).integrableOn_compact (isCompact_box _)
        let em := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
        have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
        have hprod_int : IntegrableOn (fun p : ℝ × (Fin k → ℝ) ↦ h (em p))
            (Icc (segLow a) (segHigh a) ×ˢ box c') := by
          rw [hbox] at hint_all
          have hpre : em ⁻¹' ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0) ⁻¹'
              (Icc (segLow a) (segHigh a) ×ˢ box c')) = Icc (segLow a) (segHigh a) ×ˢ box c' := by
            ext p; simp [em]
          rw [← hpre]
          exact (hmp.integrableOn_comp_preimage em.measurableEmbedding).2 hint_all
        have hprod_int' : Integrable (fun p : ℝ × (Fin k → ℝ) ↦ h (em p))
            ((volume.restrict (Icc (segLow a) (segHigh a))).prod (volume.restrict (box c'))) := by
          rw [Measure.prod_restrict]
          exact hprod_int
        exact hprod_int'.integral_prod_right
      rw [← MeasureTheory.integral_finsetSum _ (fun a _ ↦ hint_a a)]
      refine setIntegral_congr_fun (measurableSet_box c') fun y hy ↦ ?_
      have hy2 : y ∈ cube 2 := box_subset_cube_two c' hy
      have hcont_t : ContinuousOn (fun t : ℝ ↦ h ((0 : Fin (k + 1)).insertNth t y)) (Icc (-2) 2) := by
        refine hh.comp (continuous_insertNth_left 0 y).continuousOn fun t ht j _ ↦ ?_
        by_cases hj : j = 0
        · subst hj; simpa using ht
        · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
          simpa using hy2 j' (mem_univ j')
      simp only [Fin.sum_univ_three, segLow, segHigh, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ -1),
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
        ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
      have hi1 : IntervalIntegrable (fun t ↦ h ((0 : Fin (k + 1)).insertNth t y)) volume (-2) (-1) :=
        (hcont_t.mono (Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
      have hi2 : IntervalIntegrable (fun t ↦ h ((0 : Fin (k + 1)).insertNth t y)) volume (-1) 1 :=
        (hcont_t.mono (Icc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
      have hi3 : IntervalIntegrable (fun t ↦ h ((0 : Fin (k + 1)).insertNth t y)) volume 1 2 :=
        (hcont_t.mono (Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc (by norm_num)
      rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
    simp_rw [hsum_a]
    rw [ih (continuousOn_integral_insertNth_cube hh)]
    symm
    rw [cube_eq_preimage_piFinSuccAbove 0 2]
    apply setIntegral_pi_split 0 (-2) 2 (cube 2) (measurableSet_cube 2)
    rw [← cube_eq_preimage_piFinSuccAbove 0 2]
    exact hh.integrableOn_compact (isCompact_cube 2)

/-- Scaling change of variables on `[-2, 2]^d`:
`∫ y in [-2, 2]^d, g y = 2^d * ∫ u in [-1, 1]^d, g (2 • u)`. -/
lemma scale_cube_integral : ∀ (d : ℕ) {g : (Fin d → ℝ) → ℝ},
    ContinuousOn g (cube 2) →
    ∫ y in cube 2, g y = (2 : ℝ) ^ d * ∫ u in cube 1, g ((2 : ℝ) • u) := by
  intro d
  induction d with
  | zero =>
    intro g _
    have hc : cube (d := 0) 2 = cube (d := 0) 1 := by ext x; simp [cube]
    have hsm : ∀ u : Fin 0 → ℝ, (2 : ℝ) • u = u := fun u ↦ by ext i; exact Fin.elim0 i
    simp_rw [hc, hsm, pow_zero, one_mul]
  | succ k ih =>
    intro g hg
    have hg1 : ContinuousOn (fun u : Fin (k + 1) → ℝ ↦ g ((2 : ℝ) • u)) (cube 1) := by
      refine hg.comp (continuous_id.const_smul (2 : ℝ)).continuousOn fun u hu j _ ↦ ?_
      have hj := hu j (mem_univ j)
      simp only [Pi.smul_apply, smul_eq_mul, mem_Icc] at hj ⊢
      constructor <;> linarith
    rw [cube_eq_preimage_piFinSuccAbove 0 2,
      setIntegral_pi_split 0 (-2) 2 (cube 2) (measurableSet_cube 2)
        (by rw [← cube_eq_preimage_piFinSuccAbove 0 2]; exact hg.integrableOn_compact (isCompact_cube 2))]
    rw [cube_eq_preimage_piFinSuccAbove 0 1,
      setIntegral_pi_split 0 (-1) 1 (cube 1) (measurableSet_cube 1)
        (by rw [← cube_eq_preimage_piFinSuccAbove 0 1]; exact hg1.integrableOn_compact (isCompact_cube 1))]
    rw [ih (continuousOn_integral_insertNth_cube hg)]
    have h1d : ∀ u : Fin k → ℝ,
        ∫ t in Icc (-2 : ℝ) 2, g ((0 : Fin (k + 1)).insertNth t ((2 : ℝ) • u)) =
          (2 : ℝ) * ∫ s in Icc (-1 : ℝ) 1, g ((2 : ℝ) • ((0 : Fin (k + 1)).insertNth s u)) := by
      intro u
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hcomp := intervalIntegral.integral_comp_mul_left
        (f := fun t : ℝ ↦ g ((0 : Fin (k + 1)).insertNth t ((2 : ℝ) • u)))
        (a := -1) (b := 1) (c := 2) (by norm_num : (2 : ℝ) ≠ 0)
      have hsm : ∀ s : ℝ, (0 : Fin (k + 1)).insertNth (2 * s) ((2 : ℝ) • u) =
          (2 : ℝ) • ((0 : Fin (k + 1)).insertNth s u) := fun s ↦ by
        ext j
        by_cases hj : j = 0
        · subst hj; simp
        · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj; simp
      simp_rw [hsm] at hcomp
      norm_num at hcomp
      simp only [Fin.insertNth_zero, cast_eq]
      linarith
    simp_rw [h1d, MeasureTheory.integral_const_mul]
    rw [pow_succ]
    ring

/-- Main Part 5 theorem: a scaling-invariant `C^1` vector field on `ℝ^(k+1) \ {0}` cannot have
nowhere-vanishing continuous divergence. -/
lemma no_nonzero_divergence_scaling_field {k : ℕ} (hk : 1 ≤ k)
    {V : Fin (k + 1) → (Fin (k + 1) → ℝ) → ℝ}
    {F : (Fin (k + 1) → ℝ) → ℝ}
    (hV_c1 : ∀ i, ContDiffOn ℝ 1 (V i) {(0 : Fin (k + 1) → ℝ)}ᶜ)
    (hF_cont : ContinuousOn F {(0 : Fin (k + 1) → ℝ)}ᶜ)
    (hF_ne : ∀ x : Fin (k + 1) → ℝ, x ≠ 0 → F x ≠ 0)
    (hdiv : ∀ x : Fin (k + 1) → ℝ, x ≠ 0 →
      ∑ i : Fin (k + 1), fderiv ℝ (V i) x (Pi.single i 1) = (1 / 2 : ℝ) * F x)
    (hV_scale : ∀ i, ∀ x : Fin (k + 1) → ℝ, x ≠ 0 →
      V i ((2 : ℝ) • x) = (2 : ℝ) ^ (-(k : ℤ)) * V i x) :
    False := by
  let mid : Fin (k + 1) → Fin 3 := fun _ ↦ 1
  let shell : Finset (Fin (k + 1) → Fin 3) := Finset.univ.erase mid
  -- For each coordinate i, ∑ c ∈ shell, ∫ x in box c, ∂_i V_i x = 0!
  have hcoord_zero : ∀ i : Fin (k + 1),
      ∑ c ∈ shell, ∫ x in box c, fderiv ℝ (V i) x (Pi.single i 1) = 0 := by
    intro i
    -- Evaluate each box integral via Fubini + 1D FTC
    have hbox_ftc : ∀ c ∈ shell,
        ∫ x in box c, fderiv ℝ (V i) x (Pi.single i 1) =
          ∫ y in box (c ∘ i.succAbove),
            (V i (i.insertNth (segHigh (c i)) y) - V i (i.insertNth (segLow (c i)) y)) := by
      intro c hc
      have hc_ne : c ≠ mid := Finset.ne_of_mem_erase hc
      have h0_not : (0 : Fin (k + 1) → ℝ) ∉ box c := zero_notMem_box_of_ne hc_ne
      have hsub : box c ⊆ {(0 : Fin (k + 1) → ℝ)}ᶜ := fun x hx h0 ↦ h0_not (h0 ▸ hx)
      have hderiv_cont : ContinuousOn (fun x ↦ fderiv ℝ (V i) x (Pi.single i 1)) (box c) := by
        intro x hx
        have h1 : ContDiffAt ℝ 1 (V i) x := (hV_c1 i).contDiffAt (isOpen_ne.mem_nhds (hsub hx))
        have h2 : ContinuousAt (fderiv ℝ (V i)) x := (h1.fderiv_right (m := 0) (by decide)).continuousAt
        exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.continuousAt.comp h2).continuousWithinAt
      rw [box_eq_preimage_piFinSuccAbove i c]
      rw [setIntegral_pi_split i (segLow (c i)) (segHigh (c i)) (box (c ∘ i.succAbove))
          (measurableSet_box _)
          (by rw [← box_eq_preimage_piFinSuccAbove i c]; exact hderiv_cont.integrableOn_compact (isCompact_box c))]
      refine setIntegral_congr_fun (measurableSet_box _) fun y hy ↦ ?_
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (segLow_lt_segHigh (c i)).le]
      have hmem_box : ∀ t ∈ Icc (segLow (c i)) (segHigh (c i)), i.insertNth t y ∈ box c := by
        intro t ht j _
        by_cases hji : j = i
        · subst hji; simpa using ht
        · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hji
          simpa using hy j' (mem_univ j')
      have hhas : ∀ t ∈ Set.uIcc (segLow (c i)) (segHigh (c i)),
          HasDerivAt (fun s : ℝ ↦ V i (i.insertNth s y))
            (fderiv ℝ (V i) (i.insertNth t y) (Pi.single i 1)) t := by
        intro t ht
        rw [Set.uIcc_of_le (segLow_lt_segHigh (c i)).le] at ht
        have hne : i.insertNth t y ≠ 0 := hsub (hmem_box t ht)
        have hVi_diff : DifferentiableAt ℝ (V i) (i.insertNth t y) :=
          ((hV_c1 i).contDiffAt (isOpen_ne.mem_nhds hne)).differentiableAt one_ne_zero
        have hins_deriv : HasDerivAt (fun s : ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) s y) (Pi.single i 1) t := by
          rw [hasDerivAt_pi]
          intro j
          by_cases hji : j = i
          · subst hji; simpa using hasDerivAt_id' t
          · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hji
            simpa [Pi.single_apply, Fin.succAbove_ne] using hasDerivAt_const t (y j')
        exact hVi_diff.hasFDerivAt.comp_hasDerivAt t hins_deriv
      have hint : IntervalIntegrable
          (fun t : ℝ ↦ fderiv ℝ (V i) (i.insertNth t y) (Pi.single i 1))
          volume (segLow (c i)) (segHigh (c i)) := by
        have hct : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (V i) (i.insertNth t y) (Pi.single i 1))
            (Icc (segLow (c i)) (segHigh (c i))) :=
          hderiv_cont.comp (continuous_insertNth_left i y).continuousOn fun t ht ↦ hmem_box t ht
        exact hct.intervalIntegrable_of_Icc (segLow_lt_segHigh (c i)).le
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hhas hint
    rw [Finset.sum_congr rfl hbox_ftc]
    -- Group sum over shell by c' = c ∘ i.succAbove and a = c i
    let eFin : (Fin 3 × (Fin k → Fin 3)) ≃ (Fin (k + 1) → Fin 3) :=
      piFinSplitEquiv i
    let mid' : Fin k → Fin 3 := fun _ ↦ 1
    have heFin_mid : eFin (1, mid') = mid := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [eFin, piFinSplitEquiv, mid]
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hji; simp [eFin, piFinSplitEquiv, mid, mid']
    let F_face : (Fin 3 × (Fin k → Fin 3)) → ℝ := fun p ↦
      if p = (1, mid') then 0 else
        ∫ y in box p.2, (V i (i.insertNth (segHigh p.1) y) - V i (i.insertNth (segLow p.1) y))
    have hsum_eq : ∑ c ∈ shell,
        ∫ y in box (c ∘ i.succAbove),
          (V i (i.insertNth (segHigh (c i)) y) - V i (i.insertNth (segLow (c i)) y)) =
        ∑ c' : Fin k → Fin 3, ∑ a : Fin 3, F_face (a, c') := by
      rw [← Fintype.sum_prod_type_right]
      have h1 : ∑ c ∈ shell,
          ∫ y in box (c ∘ i.succAbove),
            (V i (i.insertNth (segHigh (c i)) y) - V i (i.insertNth (segLow (c i)) y)) =
          ∑ c : Fin (k + 1) → Fin 3,
            if c = mid then 0 else
              ∫ y in box (c ∘ i.succAbove),
                (V i (i.insertNth (segHigh (c i)) y) - V i (i.insertNth (segLow (c i)) y)) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ mid), if_pos rfl, add_zero]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [if_neg (Finset.ne_of_mem_erase hc)]
      rw [h1, ← Equiv.sum_comp eFin]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have heq_iff : eFin p = mid ↔ p = (1, mid') := by
        rw [← heFin_mid]; exact eFin.injective.eq_iff
      have hp1 : eFin p i = p.1 := by simp [eFin, piFinSplitEquiv]
      have hp2 : eFin p ∘ i.succAbove = p.2 := by ext j; simp [eFin, piFinSplitEquiv]
      simp only [F_face, heq_iff, hp1, hp2]
    rw [hsum_eq]
    -- Helper: continuity of V i (i.insertNth r y) when r ≠ 0
    have hcont_face : ∀ (r : ℝ) (hr : r ≠ 0),
        ContinuousOn (fun y : Fin k → ℝ ↦ V i (i.insertNth r y)) (cube 2) := by
      intro r hr
      refine (hV_c1 i).continuousOn.comp (continuous_insertNth_right i r).continuousOn fun y _ h0 ↦ ?_
      have := congrFun h0 i
      simp at this
      exact hr this
    have hint_seg : ∀ (c' : Fin k → Fin 3) (a : Fin 3), (a, c') ≠ (1, mid') →
        IntegrableOn (fun y : Fin k → ℝ ↦
          V i (i.insertNth (segHigh a) y) - V i (i.insertNth (segLow a) y)) (box c') := by
      intro c' a _
      have h1 := (hcont_face (segHigh a) (by fin_cases a <;> norm_num [segHigh])).mono
        (box_subset_cube_two c')
      have h2 := (hcont_face (segLow a) (by fin_cases a <;> norm_num [segLow])).mono
        (box_subset_cube_two c')
      exact (h1.sub h2).integrableOn_compact (isCompact_box c')
    -- Evaluate inner sum over a : Fin 3 for each c'
    have hinner : ∀ c' : Fin k → Fin 3,
        ∑ a : Fin 3, F_face (a, c') =
          (∫ y in box c', (V i (i.insertNth 2 y) - V i (i.insertNth (-2) y))) -
            (if c' = mid' then
              ∫ y in box mid', (V i (i.insertNth 1 y) - V i (i.insertNth (-1) y)) else 0) := by
      intro c'
      by_cases hc' : c' = mid'
      · subst hc'
        have h0ne : ((0 : Fin 3), mid') ≠ (1, mid') := by simp
        have h2ne : ((2 : Fin 3), mid') ≠ (1, mid') := by simp
        simp only [Fin.sum_univ_three, F_face, ↓reduceIte, h0ne, h2ne, segLow, segHigh, add_zero]
        have hi0 := hint_seg mid' 0 h0ne
        have hi2 := hint_seg mid' 2 h2ne
        dsimp only [segLow, segHigh] at hi0 hi2
        have hi_out : IntegrableOn (fun y : Fin k → ℝ ↦
            V i (i.insertNth 2 y) - V i (i.insertNth (-2) y)) (box mid') :=
          (((hcont_face 2 (by norm_num)).sub (hcont_face (-2) (by norm_num))).mono
            (box_subset_cube_two mid')).integrableOn_compact (isCompact_box mid')
        have hi_in : IntegrableOn (fun y : Fin k → ℝ ↦
            V i (i.insertNth 1 y) - V i (i.insertNth (-1) y)) (box mid') :=
          (((hcont_face 1 (by norm_num)).sub (hcont_face (-1) (by norm_num))).mono
            (box_subset_cube_two mid')).integrableOn_compact (isCompact_box mid')
        rw [← integral_add hi0 hi2, ← integral_sub hi_out hi_in]
        refine setIntegral_congr_fun (measurableSet_box mid') fun y _ ↦ ?_
        ring
      · have h0ne : ((0 : Fin 3), c') ≠ (1, mid') := fun h ↦ hc' (congrArg Prod.snd h)
        have h1ne : ((1 : Fin 3), c') ≠ (1, mid') := fun h ↦ hc' (congrArg Prod.snd h)
        have h2ne : ((2 : Fin 3), c') ≠ (1, mid') := fun h ↦ hc' (congrArg Prod.snd h)
        simp only [Fin.sum_univ_three, F_face, if_neg hc', sub_zero, h0ne, h1ne, h2ne,
          ↓reduceIte, segLow, segHigh]
        have hi0 := hint_seg c' 0 h0ne
        have hi1 := hint_seg c' 1 h1ne
        have hi2 := hint_seg c' 2 h2ne
        dsimp only [segLow, segHigh] at hi0 hi1 hi2
        have hi01 : IntegrableOn (fun y : Fin k → ℝ ↦
            (V i (i.insertNth (-1) y) - V i (i.insertNth (-2) y)) +
              (V i (i.insertNth 1 y) - V i (i.insertNth (-1) y))) (box c') := hi0.add hi1
        rw [← integral_add hi0 hi1, ← integral_add hi01 hi2]
        refine setIntegral_congr_fun (measurableSet_box c') fun y _ ↦ ?_
        ring
    simp_rw [hinner]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ mid', if_pos (Finset.mem_univ mid')]
    have hcont_outer : ContinuousOn
        (fun y : Fin k → ℝ ↦ V i (i.insertNth 2 y) - V i (i.insertNth (-2) y)) (cube 2) :=
      (hcont_face 2 (by norm_num)).sub (hcont_face (-2) (by norm_num))
    rw [sum_box_integral k hcont_outer, scale_cube_integral k hcont_outer]
    have hbox_mid' : box mid' = cube 1 := by
      ext y; simp [box, cube, mid', segLow, segHigh]
    rw [hbox_mid']
    have hscale_eq : ∀ u : Fin k → ℝ,
        V i (i.insertNth 2 ((2 : ℝ) • u)) - V i (i.insertNth (-2) ((2 : ℝ) • u)) =
          (2 : ℝ) ^ (-(k : ℤ)) * (V i (i.insertNth 1 u) - V i (i.insertNth (-1) u)) := by
      intro u
      have h1 : i.insertNth (α := fun _ ↦ ℝ) (2 : ℝ) ((2 : ℝ) • u) =
          (2 : ℝ) • i.insertNth (α := fun _ ↦ ℝ) (1 : ℝ) u := by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hji; simp
      have h2 : i.insertNth (α := fun _ ↦ ℝ) (-2 : ℝ) ((2 : ℝ) • u) =
          (2 : ℝ) • i.insertNth (α := fun _ ↦ ℝ) (-1 : ℝ) u := by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hji; simp
      have hne1 : i.insertNth (α := fun _ ↦ ℝ) (1 : ℝ) u ≠ 0 := fun h ↦ by
        have := congrFun h i; simp at this
      have hne2 : i.insertNth (α := fun _ ↦ ℝ) (-1 : ℝ) u ≠ 0 := fun h ↦ by
        have := congrFun h i; simp at this
      rw [h1, h2, hV_scale i _ hne1, hV_scale i _ hne2]
      ring
    simp_rw [hscale_eq, MeasureTheory.integral_const_mul]
    rw [← mul_assoc, ← zpow_natCast (2 : ℝ) k, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0),
      add_neg_cancel, zpow_zero, one_mul, sub_self]
  -- Sum over all coordinates i: ∑ c ∈ shell, ∫ x in box c, (1/2) * F x = 0!
  have htotal_zero : ∑ c ∈ shell, ∫ x in box c, (1 / 2 : ℝ) * F x = 0 := by
    have hbox_sum : ∀ c ∈ shell,
        ∫ x in box c, (1 / 2 : ℝ) * F x =
          ∑ i : Fin (k + 1), ∫ x in box c, fderiv ℝ (V i) x (Pi.single i 1) := by
      intro c hc
      have h0_not : (0 : Fin (k + 1) → ℝ) ∉ box c :=
        zero_notMem_box_of_ne (Finset.ne_of_mem_erase hc)
      have hsub : box c ⊆ {(0 : Fin (k + 1) → ℝ)}ᶜ := fun x hx h0 ↦ h0_not (h0 ▸ hx)
      have hint_i : ∀ i : Fin (k + 1),
          IntegrableOn (fun x ↦ fderiv ℝ (V i) x (Pi.single i 1)) (box c) := fun i ↦ by
        refine ContinuousOn.integrableOn_compact (isCompact_box c) fun x hx ↦ ?_
        have h1 := (hV_c1 i).contDiffAt (isOpen_ne.mem_nhds (hsub hx))
        have h2 := (h1.fderiv_right (m := 0) (by decide)).continuousAt
        exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.continuousAt.comp h2).continuousWithinAt
      rw [← MeasureTheory.integral_finsetSum _ (fun i _ ↦ hint_i i)]
      refine setIntegral_congr_fun (measurableSet_box c) fun x hx ↦ ?_
      exact (hdiv x (hsub hx)).symm
    rw [Finset.sum_congr rfl hbox_sum, Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ ↦ hcoord_zero i
  -- Now F has constant nonzero sign on {0}ᶜ (which is connected since k + 1 ≥ 2)!
  have hconn : IsPreconnected {(0 : Fin (k + 1) → ℝ)}ᶜ := by
    let S : Set (Fin (k + 1) → ℝ) := {(0 : Fin (k + 1) → ℝ)}ᶜ
    let a : Fin (k + 1) := ⟨0, by omega⟩
    let b : Fin (k + 1) := ⟨1, by omega⟩
    have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; simp [a, b] at this
    let ea : Fin (k + 1) → ℝ := Pi.single a 1
    let eb : Fin (k + 1) → ℝ := Pi.single b 1
    have hea : ea ∈ S := fun h ↦ by have := congrFun h a; simp [ea] at this
    have hseg : ∀ x y : Fin (k + 1) → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ S) →
        JoinedIn S x y := fun x y hxy ↦
      ⟨⟨⟨fun t ↦ (1 - (t : ℝ)) • x + (t : ℝ) • y,
        ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)⟩, by simp, by simp⟩,
        fun t ↦ hxy t.1 t.2⟩
    have hjoin : ∀ x ∈ S, JoinedIn S x ea := by
      intro x hx
      by_cases hgood : 0 ≤ x a ∨ ∃ j : Fin (k + 1), j ≠ a ∧ x j ≠ 0
      · apply hseg x ea
        intro t ht h0
        by_cases ht1 : t = 1
        · subst ht1; apply hea; simpa using h0
        · have h1mt : 0 < 1 - t := by linarith [ht.2, lt_of_le_of_ne ht.2 ht1]
          rcases hgood with hxa | ⟨j, hja, hxj⟩
          · by_cases hother : ∃ j : Fin (k + 1), j ≠ a ∧ x j ≠ 0
            · obtain ⟨j, hja, hxj⟩ := hother
              have := congrFun h0 j
              simp [ea, hja] at this
              rcases this with h | h
              · linarith
              · exact hxj h
            · push Not at hother
              have hxane : x a ≠ 0 := fun ha0 ↦ hx (by
                ext j
                by_cases hj : j = a
                · subst hj; exact ha0
                · exact hother j hj)
              have hpos : 0 < x a := lt_of_le_of_ne hxa (Ne.symm hxane)
              have := congrFun h0 a
              simp [ea] at this
              nlinarith [ht.1]
          · have := congrFun h0 j
            simp [ea, hja] at this
            rcases this with h | h
            · linarith
            · exact hxj h
      · push Not at hgood
        have h1 : JoinedIn S x eb := by
          apply hseg x eb
          intro t ht h0
          by_cases ht0 : t = 0
          · subst ht0; exact hx (by simpa using h0)
          · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
            have hxb : x b = 0 := hgood.2 b hab.symm
            have := congrFun h0 b
            simp [eb, hxb] at this
            linarith
        have h2 : JoinedIn S eb ea := by
          apply hseg eb ea
          intro t ht h0
          by_cases ht1 : t = 1
          · subst ht1; exact hea (by simpa using h0)
          · have := congrFun h0 b
            simp [ea, eb, hab.symm] at this
            linarith [ht.2, lt_of_le_of_ne ht.2 ht1]
        exact h1.trans h2
    have hpc : IsPathConnected S := ⟨ea, hea, fun x hx ↦ (hjoin x hx).symm⟩
    exact hpc.isConnected.isPreconnected
  -- Deduce either ∀ x ≠ 0, 0 < F x or ∀ x ≠ 0, F x < 0
  have hsign_const : (∀ x : Fin (k + 1) → ℝ, x ≠ 0 → 0 < F x) ∨
      (∀ x : Fin (k + 1) → ℝ, x ≠ 0 → F x < 0) := by
    let x₀ : Fin (k + 1) → ℝ := fun _ ↦ 1
    have hx₀ : x₀ ≠ 0 := fun h ↦ by have := congrFun h ⟨0, by omega⟩; simp [x₀] at this
    rcases lt_or_gt_of_ne (hF_ne x₀ hx₀) with hneg | hpos
    · right
      intro x hx
      by_contra hge; push Not at hge
      have h0_mem : (0 : ℝ) ∈ F '' {(0 : Fin (k + 1) → ℝ)}ᶜ :=
        hconn.image F hF_cont |>.ordConnected.out ⟨x₀, hx₀, rfl⟩ ⟨x, hx, rfl⟩ ⟨hneg.le, hge⟩
      obtain ⟨z, hz, hz0⟩ := h0_mem
      exact hF_ne z hz hz0
    · left
      intro x hx
      by_contra hle; push Not at hle
      have h0_mem : (0 : ℝ) ∈ F '' {(0 : Fin (k + 1) → ℝ)}ᶜ :=
        hconn.image F hF_cont |>.ordConnected.out ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩ ⟨hle, hpos.le⟩
      obtain ⟨z, hz, hz0⟩ := h0_mem
      exact hF_ne z hz hz0
  have hbox_pos_vol : ∀ c : Fin (k + 1) → Fin 3, 0 < (volume (box c)).toReal := by
    intro c
    have hvol : volume (box c) = ∏ j : Fin (k + 1), ENNReal.ofReal (segHigh (c j) - segLow (c j)) := by
      change Measure.pi (fun _ : Fin (k + 1) ↦ (volume : Measure ℝ))
        (Set.univ.pi fun j ↦ Icc (segLow (c j)) (segHigh (c j))) = _
      rw [Measure.pi_pi]
      simp [Real.volume_Icc]
    rw [hvol, ENNReal.toReal_prod]
    exact Finset.prod_pos fun j _ ↦
      ENNReal.toReal_pos (ENNReal.ofReal_pos.2 (sub_pos.2 (segLow_lt_segHigh (c j)))).ne'
        ENNReal.ofReal_ne_top
  have hshell_ne : shell.Nonempty := by
    refine ⟨fun _ ↦ 2, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp [mid] at this
  rcases hsign_const with hpos | hneg
  · have hbox_pos : ∀ c ∈ shell, 0 < ∫ x in box c, (1 / 2 : ℝ) * F x := by
      intro c hc
      have h0_not : (0 : Fin (k + 1) → ℝ) ∉ box c :=
        zero_notMem_box_of_ne (Finset.ne_of_mem_erase hc)
      have hsub : box c ⊆ {(0 : Fin (k + 1) → ℝ)}ᶜ := fun x hx h0 ↦ h0_not (h0 ▸ hx)
      have hne_box : (box c).Nonempty := ⟨fun j ↦ segLow (c j), fun j _ ↦ ⟨le_rfl, (segLow_lt_segHigh (c j)).le⟩⟩
      obtain ⟨x_min, hx_min, hmin⟩ := (isCompact_box c).exists_isMinOn hne_box
        ((continuousOn_const.mul hF_cont).mono hsub)
      have hm_pos : 0 < (1 / 2 : ℝ) * F x_min := by linarith [hpos x_min (hsub hx_min)]
      have hle : ∫ _ in box c, ((1 / 2 : ℝ) * F x_min) ≤ ∫ x in box c, (1 / 2 : ℝ) * F x := by
        refine setIntegral_mono_on (integrableOn_const (by
            have : volume (box c) ≠ ⊤ := (isCompact_box c).measure_lt_top.ne
            exact this))
          (((continuousOn_const.mul hF_cont).mono hsub).integrableOn_compact (isCompact_box c))
          (measurableSet_box c) fun x hx ↦ hmin hx
      rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hle
      have hprod_pos : 0 < (volume (box c)).toReal * ((1 / 2 : ℝ) * F x_min) :=
        mul_pos (hbox_pos_vol c) hm_pos
      linarith
    have hsum_pos : 0 < ∑ c ∈ shell, ∫ x in box c, (1 / 2 : ℝ) * F x :=
      Finset.sum_pos hbox_pos hshell_ne
    linarith
  · have hbox_neg : ∀ c ∈ shell, 0 < -(∫ x in box c, (1 / 2 : ℝ) * F x) := by
      intro c hc
      have h0_not : (0 : Fin (k + 1) → ℝ) ∉ box c :=
        zero_notMem_box_of_ne (Finset.ne_of_mem_erase hc)
      have hsub : box c ⊆ {(0 : Fin (k + 1) → ℝ)}ᶜ := fun x hx h0 ↦ h0_not (h0 ▸ hx)
      have hne_box : (box c).Nonempty := ⟨fun j ↦ segLow (c j), fun j _ ↦ ⟨le_rfl, (segLow_lt_segHigh (c j)).le⟩⟩
      obtain ⟨x_max, hx_max, hmax⟩ := (isCompact_box c).exists_isMaxOn hne_box
        ((continuousOn_const.mul hF_cont).mono hsub)
      have hm_neg : (1 / 2 : ℝ) * F x_max < 0 := by linarith [hneg x_max (hsub hx_max)]
      have hle : ∫ x in box c, (1 / 2 : ℝ) * F x ≤ ∫ _ in box c, ((1 / 2 : ℝ) * F x_max) := by
        refine setIntegral_mono_on
          (((continuousOn_const.mul hF_cont).mono hsub).integrableOn_compact (isCompact_box c))
          (integrableOn_const (by
            have : volume (box c) ≠ ⊤ := (isCompact_box c).measure_lt_top.ne
            exact this))
          (measurableSet_box c) fun x hx ↦ hmax hx
      rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hle
      have hprod_neg : (volume (box c)).toReal * ((1 / 2 : ℝ) * F x_max) < 0 :=
        mul_neg_of_pos_of_neg (hbox_pos_vol c) hm_neg
      linarith
    have hsum_pos : 0 < ∑ c ∈ shell, -(∫ x in box c, (1 / 2 : ℝ) * F x) :=
      Finset.sum_pos hbox_neg hshell_ne
    rw [Finset.sum_neg_distrib] at hsum_pos
    linarith


lemma no_symplectic_form_hopf {m : ℕ} (hm : 2 ≤ m)
    (symp : OMA.S_mo_196195.SymplecticForm (2 * m) (Hopf (2 * m))) : False := by
  have hpos : 0 < 2 * m := by omega
  have hge4 : 4 ≤ 2 * m := by omega
  obtain ⟨hω_smooth, hω_cl, hω_nd, hω_inv⟩ := pullback_symplectic_properties hpos symp
  let omega : ER (2 * m) → ER (2 * m) [⋀^Fin 2]→L[ℝ] ℝ :=
    OMA.S_mo_196195.pullbackTwoForm (hopfProj (2 * m) hpos) symp.toFun
  have hω_c1 : ContDiffOn ℝ 1 omega {(0 : ER (2 * m))}ᶜ :=
    hω_smooth.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨alpha, hα_c1, hα_d, hα_inv⟩ :=
    invariant_primitive_punctured hge4 hω_c1 hω_cl hω_inv
  obtain ⟨V, hV_c1, hF_cont, hF_ne, hdiv, hV_scale⟩ :=
    vectorField_of_invariant_primitive hm hω_c1 hω_cl hω_nd hω_inv hα_c1 hα_d hα_inv
  let k : ℕ := 2 * m - 1
  have hk : 1 ≤ k := by omega
  have hkm : k + 1 = 2 * m := by omega
  let eIdx : Fin (k + 1) ≃ Fin (2 * m) := finCongr hkm
  let L : (Fin (k + 1) → ℝ) →L[ℝ] ER (2 * m) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 (x ∘ eIdx.symm)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hL_ne : ∀ x : Fin (k + 1) → ℝ, x ≠ 0 → L x ≠ 0 := by
    intro x hx h0
    apply hx
    ext i
    have h1 := congrFun (congrArg WithLp.ofLp h0) (eIdx i)
    change x (eIdx.symm (eIdx i)) = 0 at h1
    simpa using h1
  have hL_single : ∀ i : Fin (k + 1), L (Pi.single i 1) = EuclideanSpace.single (eIdx i) 1 := by
    intro i
    ext j
    change (Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ) (eIdx.symm j) =
      (EuclideanSpace.single (eIdx i) (1 : ℝ)) j
    simp [Pi.single_apply, eIdx.symm_apply_eq]
  let V' : Fin (k + 1) → (Fin (k + 1) → ℝ) → ℝ := fun i x ↦ V (eIdx i) (L x)
  let F' : (Fin (k + 1) → ℝ) → ℝ := fun x ↦
    pfaffSum (omega (L x)) (fun i ↦ EuclideanSpace.single i 1)
  refine no_nonzero_divergence_scaling_field (k := k) hk (V := V') (F := F') ?_ ?_ ?_ ?_ ?_
  · intro i
    exact (hV_c1 (eIdx i)).comp L.contDiff.contDiffOn (fun x hx ↦ hL_ne x hx)
  · exact hF_cont.comp L.continuous.continuousOn (fun x hx ↦ hL_ne x hx)
  · intro x hx
    exact hF_ne (L x) (hL_ne x hx)
  · intro x hx
    have hLx : L x ≠ 0 := hL_ne x hx
    have hfd_i : ∀ i : Fin (k + 1),
        fderiv ℝ (V' i) x (Pi.single i 1) =
          fderiv ℝ (V (eIdx i)) (L x) (EuclideanSpace.single (eIdx i) 1) := by
      intro i
      have hdV : DifferentiableAt ℝ (V (eIdx i)) (L x) :=
        ((hV_c1 (eIdx i)).contDiffAt (isOpen_ne.mem_nhds hLx)).differentiableAt one_ne_zero
      have hcomp : HasFDerivAt (V' i) ((fderiv ℝ (V (eIdx i)) (L x)).comp L) x :=
        hdV.hasFDerivAt.comp x L.hasFDerivAt
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hL_single i]
    simp_rw [hfd_i]
    rw [Equiv.sum_comp eIdx (fun j ↦ fderiv ℝ (V j) (L x) (EuclideanSpace.single j 1))]
    exact hdiv (L x) hLx
  · intro i x hx
    have hLx : L x ≠ 0 := hL_ne x hx
    change V (eIdx i) (L ((2 : ℝ) • x)) = (2 : ℝ) ^ (-(k : ℤ)) * V (eIdx i) (L x)
    rw [map_smul]
    exact hV_scale (eIdx i) (L x) hLx

end Part45

end OMA.S_mo_196195.Proof

open scoped Manifold ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_196195.main := by
  intro n hn_even hn_gt
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := by
    obtain ⟨k, rfl⟩ := hn_even
    exact ⟨k, by ring⟩
  have hm : 2 ≤ m := by omega
  exact ⟨OMA.S_mo_196195.Proof.Hopf (2 * m), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨OMA.S_mo_196195.Proof.hopfComplexStructure rfl⟩,
    ⟨OMA.S_mo_196195.Proof.no_symplectic_form_hopf hm⟩⟩
