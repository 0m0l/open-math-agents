import OMAStatements.S_mo_391013

open MeasureTheory Topology OMA.S_mo_391013

namespace Mo391013Disproof

/-- The non-unimodular locally profinite group `ℤ ⋉ ℚ_[2]`. -/
structure Aff2 : Type where
  n : ℤ
  x : ℚ_[2]

private def aff2Equiv : Aff2 ≃ ℤ × ℚ_[2] where
  toFun g := (g.n, g.x)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance : TopologicalSpace Aff2 := TopologicalSpace.induced aff2Equiv inferInstance

private def aff2Homeo : Aff2 ≃ₜ ℤ × ℚ_[2] where
  toEquiv := aff2Equiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private instance : T2Space Aff2 := aff2Homeo.isEmbedding.t2Space
private instance : LocallyCompactSpace Aff2 := aff2Homeo.isClosedEmbedding.locallyCompactSpace
private instance : TotallyDisconnectedSpace Aff2 :=
  ⟨fun s _ hs => by
    have h1 : (aff2Homeo '' s).Subsingleton :=
      TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (Set.subset_univ _)
        (hs.image _ aff2Homeo.continuous.continuousOn)
    intro x hx y hy
    exact aff2Homeo.injective (h1 (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy))⟩
private noncomputable instance : MeasurableSpace Aff2 := borel Aff2
private instance : BorelSpace Aff2 := ⟨rfl⟩

private noncomputable instance : Group Aff2 where
  one := ⟨0, 0⟩
  mul a b := ⟨a.n + b.n, a.x + (2 : ℚ_[2]) ^ a.n * b.x⟩
  inv a := ⟨-a.n, -((2 : ℚ_[2]) ^ (-a.n) * a.x)⟩
  mul_assoc a b c := by
    cases a with | mk n1 x1 =>
    cases b with | mk n2 x2 =>
    cases c with | mk n3 x3 =>
    have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
    change Aff2.mk ((n1 + n2) + n3) ((x1 + (2 : ℚ_[2]) ^ n1 * x2) + (2 : ℚ_[2]) ^ (n1 + n2) * x3) =
      Aff2.mk (n1 + (n2 + n3)) (x1 + (2 : ℚ_[2]) ^ n1 * (x2 + (2 : ℚ_[2]) ^ n2 * x3))
    congr 1
    · exact add_assoc n1 n2 n3
    · rw [mul_add, ← mul_assoc, ← zpow_add₀ h2, add_assoc]
  one_mul a := by
    cases a with | mk n x =>
    change Aff2.mk (0 + n) (0 + (2 : ℚ_[2]) ^ (0 : ℤ) * x) = Aff2.mk n x
    congr 1 <;> simp
  mul_one a := by
    cases a with | mk n x =>
    change Aff2.mk (n + 0) (x + (2 : ℚ_[2]) ^ n * 0) = Aff2.mk n x
    congr 1 <;> simp
  inv_mul_cancel a := by
    cases a with | mk n x =>
    have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
    change Aff2.mk (-n + n) (-((2 : ℚ_[2]) ^ (-n) * x) + (2 : ℚ_[2]) ^ (-n) * x) = Aff2.mk 0 0
    congr 1
    · exact neg_add_cancel n
    · exact neg_add_cancel _

private lemma aff2_continuous_n : Continuous (fun a : Aff2 => a.n) :=
  continuous_fst.comp aff2Homeo.continuous

private lemma aff2_continuous_x : Continuous (fun a : Aff2 => a.x) :=
  continuous_snd.comp aff2Homeo.continuous

private instance : IsTopologicalGroup Aff2 where
  continuous_mul := by
    rw [aff2Homeo.isInducing.continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_of_discreteTopology (f := fun p : ℤ × ℤ => p.1 + p.2)).comp
        ((aff2_continuous_n.comp continuous_fst).prodMk (aff2_continuous_n.comp continuous_snd))
    · have hpow : Continuous (fun p : Aff2 × Aff2 => (2 : ℚ_[2]) ^ p.1.n) :=
        (continuous_of_discreteTopology (f := fun n : ℤ => (2 : ℚ_[2]) ^ n)).comp
          (aff2_continuous_n.comp continuous_fst)
      exact (aff2_continuous_x.comp continuous_fst).add
        (hpow.mul (aff2_continuous_x.comp continuous_snd))
  continuous_inv := by
    rw [aff2Homeo.isInducing.continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_of_discreteTopology (f := fun n : ℤ => -n)).comp aff2_continuous_n
    · have hpow : Continuous (fun a : Aff2 => (2 : ℚ_[2]) ^ (-a.n)) :=
        (continuous_of_discreteTopology (f := fun n : ℤ => (2 : ℚ_[2]) ^ (-n))).comp aff2_continuous_n
      exact (hpow.mul aff2_continuous_x).neg

/-- Norm of `2` in `ℚ_[2]`. -/
private lemma norm_two_padic : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : ‖((2 : ℕ) : ℚ_[2])‖ = ((2 : ℕ) : ℝ)⁻¹ := Padic.norm_p
  simpa using h

/-- Norm of `2^k` in `ℚ_[2]`. -/
private lemma norm_two_zpow (k : ℤ) : ‖(2 : ℚ_[2]) ^ k‖ = (2 : ℝ) ^ (-k) := by
  rw [norm_zpow, norm_two_padic]
  simp [zpow_neg]

/-- Compact open subgroup `K m = {0} × 2^m ℤ_2` of `Aff2`. -/
private def Kset (m : ℤ) : Set Aff2 := {g | g.n = 0 ∧ ‖g.x‖ ≤ (2 : ℝ) ^ (-m)}

private lemma isOpen_Kset (m : ℤ) : IsOpen (Kset m) := by
  have h1 : IsOpen {g : Aff2 | g.n = 0} :=
    isOpen_discrete ({0} : Set ℤ) |>.preimage aff2_continuous_n
  have h2 : IsOpen (Metric.closedBall (0 : ℚ_[2]) ((2 : ℝ) ^ (-m))) :=
    IsUltrametricDist.isOpen_closedBall (0 : ℚ_[2]) (by positivity)
  have h3 : IsOpen {g : Aff2 | ‖g.x‖ ≤ (2 : ℝ) ^ (-m)} := by
    simpa [Metric.closedBall, dist_zero_right] using h2.preimage aff2_continuous_x
  exact h1.inter h3

private lemma isClosed_Kset (m : ℤ) : IsClosed (Kset m) := by
  have h1 : IsClosed {g : Aff2 | g.n = 0} :=
    isClosed_discrete ({0} : Set ℤ) |>.preimage aff2_continuous_n
  have h2 : IsClosed {g : Aff2 | ‖g.x‖ ≤ (2 : ℝ) ^ (-m)} :=
    isClosed_le aff2_continuous_x.norm continuous_const
  exact h1.inter h2

private lemma isCompact_Kset (m : ℤ) : IsCompact (Kset m) := by
  have hprod : IsCompact (({0} : Set ℤ) ×ˢ Metric.closedBall (0 : ℚ_[2]) ((2 : ℝ) ^ (-m))) :=
    isCompact_singleton.prod (isCompact_closedBall 0 _)
  have heq : Kset m = aff2Homeo ⁻¹' (({0} : Set ℤ) ×ˢ Metric.closedBall (0 : ℚ_[2]) ((2 : ℝ) ^ (-m))) := by
    ext g
    simp [Kset, aff2Homeo, aff2Equiv, Metric.mem_closedBall, dist_zero_right]
  rw [heq]
  exact aff2Homeo.isClosedEmbedding.isCompact_preimage hprod

private def Ksub (m : ℤ) : OpenSubgroup Aff2 where
  carrier := Kset m
  mul_mem' {a b} ha hb := by
    refine ⟨by simp [HMul.hMul, Mul.mul, ha.1, hb.1], ?_⟩
    change ‖a.x + (2 : ℚ_[2]) ^ a.n * b.x‖ ≤ (2 : ℝ) ^ (-m)
    rw [ha.1, zpow_zero, one_mul]
    exact (IsUltrametricDist.norm_add_le_max a.x b.x).trans (max_le ha.2 hb.2)
  one_mem' := ⟨rfl, by change ‖(0 : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-m); rw [norm_zero]; positivity⟩
  inv_mem' {a} ha := by
    refine ⟨by simp [Inv.inv, ha.1], ?_⟩
    change ‖-((2 : ℚ_[2]) ^ (-a.n) * a.x)‖ ≤ (2 : ℝ) ^ (-m)
    rw [ha.1, neg_zero, zpow_zero, one_mul, norm_neg]
    exact ha.2
  isOpen' := isOpen_Kset m

/-- Indicator of a compact clopen set as an element of `Hecke G`. -/
private noncomputable def heckeInd {G : Type} [TopologicalSpace G] [T2Space G]
    (S : Set G) (hopen : IsOpen S) (hclosed : IsClosed S) (hcomp : IsCompact S) : Hecke G := by
  classical
  refine ⟨S.indicator (fun _ => (1 : ℂ)), ?_, ?_⟩
  · rw [IsLocallyConstant.iff_isOpen_fiber]
    intro c
    by_cases hc1 : c = 1
    · subst hc1
      have : (S.indicator (fun _ => (1 : ℂ))) ⁻¹' {1} = S := by
        ext x; by_cases hx : x ∈ S <;> simp [hx]
      rw [this]; exact hopen
    · by_cases hc0 : c = 0
      · subst hc0
        have : (S.indicator (fun _ => (1 : ℂ))) ⁻¹' {0} = Sᶜ := by
          ext x; by_cases hx : x ∈ S <;> simp [hx]
        rw [this]; exact hclosed.isOpen_compl
      · have : (S.indicator (fun _ => (1 : ℂ))) ⁻¹' {c} = ∅ := by
          ext x; by_cases hx : x ∈ S <;> simp [hx, Ne.symm hc1, Ne.symm hc0]
        rw [this]; exact isOpen_empty
  · refine HasCompactSupport.of_support_subset_isCompact hcomp ?_
    intro x hx
    by_contra hnot
    simp [hnot] at hx

/-- Key ultrametric splitting in `ℚ_[2]`:
    `‖x‖ ≤ 2^(-m+1) ↔ ‖x‖ ≤ 2^(-m) ∨ ‖x - 2^(m-1)‖ ≤ 2^(-m)`. -/
private lemma padic_ball_split (m : ℤ) (x : ℚ_[2]) :
    ‖x‖ ≤ (2 : ℝ) ^ (-(m - 1)) ↔
      ‖x‖ ≤ (2 : ℝ) ^ (-m) ∨ ‖x - (2 : ℚ_[2]) ^ (m - 1)‖ ≤ (2 : ℝ) ^ (-m) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro hx
    by_cases h1 : ‖x‖ ≤ (2 : ℝ) ^ (-m)
    · exact Or.inl h1
    · right
      -- Scale `y = 2^(1-m) * x`, so `‖y‖ ≤ 1` and `‖y‖ > 1/2`, hence `‖y‖ = 1`!
      let y : ℚ_[2] := (2 : ℚ_[2]) ^ (1 - m) * x
      have hy_le : ‖y‖ ≤ 1 := by
        rw [norm_mul, norm_two_zpow]
        have : (2 : ℝ) ^ (-(1 - m)) * (2 : ℝ) ^ (-(m - 1)) = 1 := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          have : -(1 - m) + -(m - 1) = 0 := by ring
          rw [this, zpow_zero]
        calc (2 : ℝ) ^ (-(1 - m)) * ‖x‖ ≤ (2 : ℝ) ^ (-(1 - m)) * (2 : ℝ) ^ (-(m - 1)) :=
              mul_le_mul_of_nonneg_left hx (by positivity)
          _ = 1 := this
      have hy_gt : (2 : ℝ) ^ (-1 : ℤ) < ‖y‖ := by
        rw [norm_mul, norm_two_zpow]
        have hlt : (2 : ℝ) ^ (-m) < ‖x‖ := lt_of_not_ge h1
        have : (2 : ℝ) ^ (-(1 - m)) * (2 : ℝ) ^ (-m) = (2 : ℝ) ^ (-1 : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; ring
        rw [← this]
        exact mul_lt_mul_of_pos_left hlt (by positivity)
      -- In `ℤ_[2]`, `y` has `‖y‖ ≤ 1` and `‖y‖ > 1/2`, so `toZMod yZ ≠ 0`, hence `toZMod yZ = 1`, hence `‖y - 1‖ ≤ 1/2`!
      let yZ : ℤ_[2] := ⟨y, hy_le⟩
      have hne0 : PadicInt.toZMod yZ ≠ 0 := by
        intro h0
        have hmem : yZ ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
          rw [← PadicInt.ker_toZMod]
          exact h0
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff] at hmem
        have hlt : ‖y‖ < 1 := lt_of_le_of_ne hy_le hmem
        -- In `ℚ_[2]`, `‖y‖ < 1` implies `‖y‖ ≤ 2⁻¹`!
        have hnorm : ‖y‖ ≤ (2 : ℝ) ^ (-1 : ℤ) := by
          by_cases hy0 : y = 0
          · rw [hy0, norm_zero]; positivity
          · have hval : ‖y‖ = (2 : ℝ) ^ (-y.valuation) := Padic.norm_eq_zpow_neg_valuation hy0
            rw [hval] at hlt ⊢
            have h1 : (0 : ℤ) < y.valuation := by
              by_contra hle
              push Not at hle
              have : (1 : ℝ) ≤ (2 : ℝ) ^ (-y.valuation) := by
                have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (0 : ℤ) ≤ -y.valuation by omega)
                simpa using this
              linarith
            exact zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith
      have heq1 : PadicInt.toZMod yZ = 1 := by
        generalize hz : PadicInt.toZMod yZ = z
        fin_cases z
        · exact (hne0 hz).elim
        · rfl
      have hmem_sub : yZ - 1 ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
        rw [← PadicInt.ker_toZMod]
        change PadicInt.toZMod (yZ - 1) = 0
        rw [map_sub, heq1, map_one, sub_self]
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff] at hmem_sub
      have hy_sub : ‖y - 1‖ ≤ (2 : ℝ) ^ (-1 : ℤ) := by
        have hlt : ‖y - 1‖ < 1 := lt_of_le_of_ne (yZ - 1).2 hmem_sub
        by_cases hy0 : y - 1 = 0
        · rw [hy0, norm_zero]; positivity
        · have hval : ‖y - 1‖ = (2 : ℝ) ^ (-(y - 1).valuation) := Padic.norm_eq_zpow_neg_valuation hy0
          rw [hval] at hlt ⊢
          have h1 : (0 : ℤ) < (y - 1).valuation := by
            by_contra hle
            push Not at hle
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (-(y - 1).valuation) := by
              have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (0 : ℤ) ≤ -(y - 1).valuation by omega)
              simpa using this
            linarith
          exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hscale : x - (2 : ℚ_[2]) ^ (m - 1) = (2 : ℚ_[2]) ^ (m - 1) * (y - 1) := by
        dsimp only [y]
        rw [mul_sub, mul_one, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
        have : m - 1 + (1 - m) = 0 := by ring
        rw [this, zpow_zero, one_mul]
      rw [hscale, norm_mul, norm_two_zpow]
      have : (2 : ℝ) ^ (-(m - 1)) * (2 : ℝ) ^ (-1 : ℤ) = (2 : ℝ) ^ (-m) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; ring
      rw [← this]
      exact mul_le_mul_of_nonneg_left hy_sub (by positivity)
  · rintro (h1 | h2)
    · exact h1.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    · have : x = (x - (2 : ℚ_[2]) ^ (m - 1)) + (2 : ℚ_[2]) ^ (m - 1) := by ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact h2.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
      · rw [norm_two_zpow]

private lemma padic_ball_disjoint (m : ℤ) (x : ℚ_[2])
    (h1 : ‖x‖ ≤ (2 : ℝ) ^ (-m)) (h2 : ‖x - (2 : ℚ_[2]) ^ (m - 1)‖ ≤ (2 : ℝ) ^ (-m)) : False := by
  have h3 : ‖(2 : ℚ_[2]) ^ (m - 1)‖ ≤ (2 : ℝ) ^ (-m) := by
    have : (2 : ℚ_[2]) ^ (m - 1) = x + -(x - (2 : ℚ_[2]) ^ (m - 1)) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by rw [norm_neg]; exact h2))
  rw [norm_two_zpow] at h3
  have hlt : (2 : ℝ) ^ (-m) < (2 : ℝ) ^ (-(m - 1)) :=
    zpow_lt_zpow_right₀ (by norm_num) (by omega)
  linarith

end Mo391013Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391013.main) := by
  intro hmain
  let G := Mo391013Disproof.Aff2
  let H : Subgroup G := ⊤
  haveI : LocallyCompactSpace H := (IsClosed.isClosedEmbedding_subtypeVal isClosed_univ).locallyCompactSpace
  let μG : Measure G := Measure.haar
  let μH : Measure H := Measure.haar
  obtain ⟨C, _hnat⟩ := hmain G H isClosed_univ μG μH
  -- Smoothness of the trivial representation `1 : H →* (ℂ →ₗ[ℂ] ℂ)`:
  have hSmooth : Smooth H (1 : H →* (ℂ →ₗ[ℂ] ℂ)) := by
    intro w
    let K0 : OpenSubgroup H :=
      { carrier := {h : H | h.1 ∈ Mo391013Disproof.Kset 0}
        mul_mem' := fun ha hb => (Mo391013Disproof.Ksub 0).mul_mem' ha hb
        one_mem' := (Mo391013Disproof.Ksub 0).one_mem'
        inv_mem' := fun ha => (Mo391013Disproof.Ksub 0).inv_mem' ha
        isOpen' := (Mo391013Disproof.isOpen_Kset 0).preimage continuous_subtype_val }
    refine ⟨K0, ?_, fun _ => rfl⟩
    have hcomp : IsCompact (Mo391013Disproof.Kset 0) := Mo391013Disproof.isCompact_Kset 0
    exact (IsClosed.isClosedEmbedding_subtypeVal isClosed_univ).isCompact_preimage hcomp
  let comp : Comparison μH (1 : H →* (ℂ →ₗ[ℂ] ℂ)) := C ℂ 1 hSmooth
  let B := comp.generate
  let c : Hecke G →ₗ[ℂ] ℂ :=
    { toFun := fun f => B f 1 1
      map_add' := fun f₁ f₂ => by simp [B]
      map_smul' := fun α f => by simp [B] }
  -- Every `B f 1` is constant, equal to `c f`:
  have hconst : ∀ (f : Hecke G) (g : G), B f 1 g = c f := by
    intro f g
    have hmem : B f 1 ∈ (pureSpan B : Set (G → ℂ)) :=
      Submodule.subset_span ⟨f, 1, rfl⟩
    rw [comp.range_eq] at hmem
    have h1 := hmem.1 ⟨g, trivial⟩ 1
    simpa [c, mul_one] using h1
  -- `c` is right-translation-invariant:
  have hright_inv : ∀ (t : G) (f r : Hecke G), (∀ g, r g = f (g * t)) → c r = c f := by
    intro t f r hr
    have h1 := comp.equivariant t f r 1 hr 1
    rw [hconst f (1 * t)] at h1
    exact h1
  -- Step 1: For every `m : ℤ`, `c (f_m) = 0` where `f_m = 1_{Kset m}`!
  have hc_K : ∀ m : ℤ,
      c (Mo391013Disproof.heckeInd (Mo391013Disproof.Kset m)
        (Mo391013Disproof.isOpen_Kset m) (Mo391013Disproof.isClosed_Kset m)
        (Mo391013Disproof.isCompact_Kset m)) = 0 := by
    intro m
    let fm : Hecke G := Mo391013Disproof.heckeInd (Mo391013Disproof.Kset m)
      (Mo391013Disproof.isOpen_Kset m) (Mo391013Disproof.isClosed_Kset m)
      (Mo391013Disproof.isCompact_Kset m)
    -- `a₁ = ⟨1, 0⟩ : G`, `S_H = {h : H | a₁⁻¹ * h.1 ∈ Kset m}`:
    let a₁ : G := ⟨1, 0⟩
    let S_H : Set H := {h : H | a₁⁻¹ * h.1 ∈ Mo391013Disproof.Kset m}
    have hS_open : IsOpen S_H :=
      (Mo391013Disproof.isOpen_Kset m).preimage ((continuous_const.mul continuous_id).comp continuous_subtype_val)
    have hS_closed : IsClosed S_H :=
      (Mo391013Disproof.isClosed_Kset m).preimage ((continuous_const.mul continuous_id).comp continuous_subtype_val)
    have hS_comp : IsCompact S_H := by
      have h1 : IsCompact ((fun g : G => a₁ * g) '' Mo391013Disproof.Kset m) :=
        (Mo391013Disproof.isCompact_Kset m).image (continuous_const.mul continuous_id)
      have h2 : S_H = Subtype.val ⁻¹' ((fun g : G => a₁ * g) '' Mo391013Disproof.Kset m) := by
        ext ⟨g, _⟩
        simp only [S_H, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_image]
        constructor
        · intro hg; exact ⟨a₁⁻¹ * g, hg, by simp⟩
        · rintro ⟨y, hy, rfl⟩; simpa using hy
      rw [h2]
      exact (IsClosed.isClosedEmbedding_subtypeVal isClosed_univ).isCompact_preimage h1
    let φm : Hecke H := Mo391013Disproof.heckeInd S_H hS_open hS_closed hS_comp
    -- `μH.real S_H > 0`:
    have hμ_pos : 0 < μH.real S_H := by
      have hne : S_H.Nonempty := ⟨⟨a₁, trivial⟩, by
        change a₁⁻¹ * a₁ ∈ Mo391013Disproof.Kset m
        rw [inv_mul_cancel]
        exact (Mo391013Disproof.Ksub m).one_mem'⟩
      have hpos : 0 < μH S_H := hS_open.measure_pos μH hne
      have hfin : μH S_H ≠ ⊤ := hS_comp.measure_lt_top.ne
      exact ENNReal.toReal_pos hpos.ne' hfin
    -- `integrated μH 1 φm 1 = (μH.real S_H : ℂ)`:
    have hint : integrated μH (1 : H →* (ℂ →ₗ[ℂ] ℂ)) φm (1 : ℂ) = (μH.real S_H : ℂ) := by
      classical
      simp only [integrated, MonoidHom.one_apply, Module.End.one_apply]
      rw [finsum_eq_single (f := fun v : ℂ => (∫ h : H, if (1 : ℂ) = v then (φm h) else 0 ∂μH) • v) (1 : ℂ) (fun v hv => by
        have : ∀ h : H, (if (1 : ℂ) = v then (φm h) else 0) = 0 := fun h => if_neg (Ne.symm hv)
        simp [this])]
      simp only [↓reduceIte, smul_eq_mul, mul_one]
      change ∫ h : H, S_H.indicator (fun _ => (1 : ℂ)) h ∂μH = (μH.real S_H : ℂ)
      rw [integral_indicator hS_closed.measurableSet, setIntegral_const]
      simp [Complex.real_smul]
    -- Construct the two right translates of `fm` whose sum is `1_{{-1} × B(0, 2^(-m+1))}`:
    let t₀ : G := ⟨1, 0⟩
    let t₁ : G := ⟨1, -(2 : ℚ_[2]) ^ m⟩
    let f₀ : Hecke G := Mo391013Disproof.heckeInd ((fun g => g * t₀) ⁻¹' Mo391013Disproof.Kset m)
      ((Mo391013Disproof.isOpen_Kset m).preimage (continuous_id.mul continuous_const))
      ((Mo391013Disproof.isClosed_Kset m).preimage (continuous_id.mul continuous_const))
      (by
        have heq : (fun g => g * t₀) ⁻¹' Mo391013Disproof.Kset m =
            (fun g => g * t₀⁻¹) '' Mo391013Disproof.Kset m := by
          ext g; simp only [Set.mem_preimage, Set.mem_image]
          exact ⟨fun h => ⟨g * t₀, h, by simp⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
        rw [heq]; exact (Mo391013Disproof.isCompact_Kset m).image (continuous_id.mul continuous_const))
    let f₁ : Hecke G := Mo391013Disproof.heckeInd ((fun g => g * t₁) ⁻¹' Mo391013Disproof.Kset m)
      ((Mo391013Disproof.isOpen_Kset m).preimage (continuous_id.mul continuous_const))
      ((Mo391013Disproof.isClosed_Kset m).preimage (continuous_id.mul continuous_const))
      (by
        have heq : (fun g => g * t₁) ⁻¹' Mo391013Disproof.Kset m =
            (fun g => g * t₁⁻¹) '' Mo391013Disproof.Kset m := by
          ext g; simp only [Set.mem_preimage, Set.mem_image]
          exact ⟨fun h => ⟨g * t₁, h, by simp⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
        rw [heq]; exact (Mo391013Disproof.isCompact_Kset m).image (continuous_id.mul continuous_const))
    let rm : Hecke G := (μH.real S_H : ℂ) • (f₀ + f₁)
    -- Verify `∀ g, rm g = rightAction μH φm fm g`:
    have hrm : ∀ g : G, rm g = rightAction μH φm fm g := by
      intro g
      -- First characterize `h ∈ S_H ∧ h * g ∈ Kset m`:
      have hchar : ∀ h : H, h ∈ S_H →
          (h.1 * g ∈ Mo391013Disproof.Kset m ↔
            g.n = -1 ∧ ‖g.x‖ ≤ (2 : ℝ) ^ (-(m - 1))) := by
        intro ⟨h, _⟩ hh
        have hh1 : h.n = 1 ∧ ‖h.x‖ ≤ (2 : ℝ) ^ (-(m + 1)) := by
          simp only [S_H, Mo391013Disproof.Kset, Set.mem_setOf_eq] at hh
          have hn : h.n = 1 := by
            have : -1 + h.n = 0 := hh.1
            omega
          have hx : ‖(2 : ℚ_[2]) ^ (-1 : ℤ) * h.x‖ ≤ (2 : ℝ) ^ (-m) := by
            have hh2 := hh.2
            change ‖-((2 : ℚ_[2]) ^ (-1 : ℤ) * 0) + (2 : ℚ_[2]) ^ (-1 : ℤ) * h.x‖ ≤ (2 : ℝ) ^ (-m) at hh2
            simpa using hh2
          rw [norm_mul, Mo391013Disproof.norm_two_zpow] at hx
          have hx' : ‖h.x‖ ≤ (2 : ℝ) ^ (-(m + 1)) := by
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 : ℤ) := by positivity
            have : (2 : ℝ) ^ (-(-1 : ℤ)) = (2 : ℝ) ^ (1 : ℤ) := by norm_num
            rw [this] at hx
            have hmul := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-1 : ℤ))
            rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at hmul
            have h0 : (-1 : ℤ) + 1 = 0 := by ring
            rw [h0, zpow_zero, one_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at hmul
            have hm1 : (-1 : ℤ) + -m = -(m + 1) := by ring
            rwa [hm1] at hmul
          exact ⟨hn, hx'⟩
        simp only [Mo391013Disproof.Kset, Set.mem_setOf_eq]
        constructor
        · rintro ⟨hn, hx⟩
          have hgn : g.n = -1 := by
            have : h.n + g.n = 0 := hn
            omega
          have hx' : ‖h.x + (2 : ℚ_[2]) ^ (1 : ℤ) * g.x‖ ≤ (2 : ℝ) ^ (-m) := by
            simpa [HMul.hMul, Mul.mul, hh1.1] using hx
          have h2gx : ‖(2 : ℚ_[2]) ^ (1 : ℤ) * g.x‖ ≤ (2 : ℝ) ^ (-m) := by
            have : (2 : ℚ_[2]) ^ (1 : ℤ) * g.x = (h.x + (2 : ℚ_[2]) ^ (1 : ℤ) * g.x) + -h.x := by ring
            rw [this]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans
              (max_le hx' (by rw [norm_neg]; exact hh1.2.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))))
          rw [norm_mul, Mo391013Disproof.norm_two_zpow] at h2gx
          have hgx : ‖g.x‖ ≤ (2 : ℝ) ^ (-(m - 1)) := by
            have hmul := mul_le_mul_of_nonneg_left h2gx (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1 : ℤ))
            rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at hmul
            have h0 : (1 : ℤ) + -1 = 0 := by ring
            rw [h0, zpow_zero, one_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at hmul
            have hm1 : (1 : ℤ) + -m = -(m - 1) := by ring
            rwa [hm1] at hmul
          exact ⟨hgn, hgx⟩
        · rintro ⟨hgn, hgx⟩
          refine ⟨by change h.n + g.n = 0; omega, ?_⟩
          change ‖h.x + (2 : ℚ_[2]) ^ h.n * g.x‖ ≤ (2 : ℝ) ^ (-m)
          rw [hh1.1]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · exact hh1.2.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
          · rw [norm_mul, Mo391013Disproof.norm_two_zpow]
            have : (2 : ℝ) ^ (-1 : ℤ) * (2 : ℝ) ^ (-(m - 1)) = (2 : ℝ) ^ (-m) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1; ring
            rw [← this]
            exact mul_le_mul_of_nonneg_left hgx (by positivity)
      -- Now evaluate `rightAction μH φm fm g`:
      have hRA : rightAction μH φm fm g =
          if g.n = -1 ∧ ‖g.x‖ ≤ (2 : ℝ) ^ (-(m - 1)) then (μH.real S_H : ℂ) else 0 := by
        classical
        dsimp only [rightAction]
        by_cases hg : g.n = -1 ∧ ‖g.x‖ ≤ (2 : ℝ) ^ (-(m - 1))
        · rw [if_pos hg]
          have heq : (fun h : H => φm h * fm (h.1 * g)) = S_H.indicator (fun _ => (1 : ℂ)) := by
            ext h
            by_cases hh : h ∈ S_H
            · have hmem : h.1 * g ∈ Mo391013Disproof.Kset m := (hchar h hh).mpr hg
              simp [φm, fm, Mo391013Disproof.heckeInd, hh, hmem]
            · simp [φm, Mo391013Disproof.heckeInd, hh]
          rw [heq, integral_indicator hS_closed.measurableSet, setIntegral_const]
          simp [Complex.real_smul]
        · rw [if_neg hg]
          have heq : (fun h : H => φm h * fm (h.1 * g)) = fun _ => 0 := by
            ext h
            by_cases hh : h ∈ S_H
            · have hnot : h.1 * g ∉ Mo391013Disproof.Kset m := fun hmem => hg ((hchar h hh).mp hmem)
              simp [φm, fm, Mo391013Disproof.heckeInd, hh, hnot]
            · simp [φm, Mo391013Disproof.heckeInd, hh]
          rw [heq, integral_zero]
      rw [hRA]
      -- Now evaluate `rm g = (μH.real S_H : ℂ) * (f₀ g + f₁ g)`:
      have hgt0 : g * t₀ ∈ Mo391013Disproof.Kset m ↔ g.n = -1 ∧ ‖g.x‖ ≤ (2 : ℝ) ^ (-m) := by
        simp only [Mo391013Disproof.Kset]
        constructor
        · rintro ⟨hn, hx⟩
          refine ⟨by change g.n + 1 = 0 at hn; omega, ?_⟩
          change ‖g.x + (2 : ℚ_[2]) ^ g.n * 0‖ ≤ (2 : ℝ) ^ (-m) at hx
          simpa using hx
        · rintro ⟨hn, hx⟩
          refine ⟨by change g.n + 1 = 0; omega, ?_⟩
          change ‖g.x + (2 : ℚ_[2]) ^ g.n * 0‖ ≤ (2 : ℝ) ^ (-m)
          simpa using hx
      have hgt1 : g * t₁ ∈ Mo391013Disproof.Kset m ↔
          g.n = -1 ∧ ‖g.x - (2 : ℚ_[2]) ^ (m - 1)‖ ≤ (2 : ℝ) ^ (-m) := by
        simp only [Mo391013Disproof.Kset, Set.mem_setOf_eq]
        constructor
        · rintro ⟨hn, hx⟩
          have hgn : g.n = -1 := by change g.n + 1 = 0 at hn; omega
          refine ⟨hgn, ?_⟩
          have hx' : ‖g.x + (2 : ℚ_[2]) ^ (-1 : ℤ) * (-(2 : ℚ_[2]) ^ m)‖ ≤ (2 : ℝ) ^ (-m) := by
            simpa [t₁, HMul.hMul, Mul.mul, hgn] using hx
          have heq : g.x + (2 : ℚ_[2]) ^ (-1 : ℤ) * (-(2 : ℚ_[2]) ^ m) = g.x - (2 : ℚ_[2]) ^ (m - 1) := by
            rw [mul_neg, ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0), ← sub_eq_add_neg]
            congr 2; ring
          rwa [heq] at hx'
        · rintro ⟨hgn, hx⟩
          refine ⟨by change g.n + 1 = 0; omega, ?_⟩
          change ‖g.x + (2 : ℚ_[2]) ^ g.n * (-(2 : ℚ_[2]) ^ m)‖ ≤ (2 : ℝ) ^ (-m)
          rw [hgn]
          have heq : g.x + (2 : ℚ_[2]) ^ (-1 : ℤ) * (-(2 : ℚ_[2]) ^ m) = g.x - (2 : ℚ_[2]) ^ (m - 1) := by
            rw [mul_neg, ← zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0), ← sub_eq_add_neg]
            congr 2; ring
          rwa [heq]
      change (μH.real S_H : ℂ) * (f₀ g + f₁ g) = _
      by_cases hg : g.n = -1 ∧ ‖g.x‖ ≤ (2 : ℝ) ^ (-(m - 1))
      · rw [if_pos hg]
        rcases (Mo391013Disproof.padic_ball_split m g.x).mp hg.2 with h1 | h2
        · have h0' : g * t₀ ∈ Mo391013Disproof.Kset m := hgt0.mpr ⟨hg.1, h1⟩
          have h1' : g * t₁ ∉ Mo391013Disproof.Kset m := fun hm =>
            Mo391013Disproof.padic_ball_disjoint m g.x h1 (hgt1.mp hm).2
          simp [f₀, f₁, Mo391013Disproof.heckeInd, h0', h1']
        · have h0' : g * t₀ ∉ Mo391013Disproof.Kset m := fun hm =>
            Mo391013Disproof.padic_ball_disjoint m g.x (hgt0.mp hm).2 h2
          have h1' : g * t₁ ∈ Mo391013Disproof.Kset m := hgt1.mpr ⟨hg.1, h2⟩
          simp [f₀, f₁, Mo391013Disproof.heckeInd, h0', h1']
      · rw [if_neg hg]
        have h0' : g * t₀ ∉ Mo391013Disproof.Kset m := fun hm => by
          rcases hgt0.mp hm with ⟨hn, hx⟩
          exact hg ⟨hn, (Mo391013Disproof.padic_ball_split m g.x).mpr (Or.inl hx)⟩
        have h1' : g * t₁ ∉ Mo391013Disproof.Kset m := fun hm => by
          rcases hgt1.mp hm with ⟨hn, hx⟩
          exact hg ⟨hn, (Mo391013Disproof.padic_ball_split m g.x).mpr (Or.inr hx)⟩
        simp [f₀, f₁, Mo391013Disproof.heckeInd, h0', h1']
    -- Now compare `c rm` via `balanced` and via `equivariant`!
    have hbal : c rm = (μH.real S_H : ℂ) * c fm := by
      have h1 := comp.balanced φm fm rm 1 hrm
      rw [hint] at h1
      have h3 : B fm (μH.real S_H : ℂ) = (μH.real S_H : ℂ) • B fm 1 := by
        simpa using map_smul (B fm) (μH.real S_H : ℂ) (1 : ℂ)
      change B rm 1 = B fm (μH.real S_H : ℂ) at h1
      rw [h3] at h1
      exact congrFun h1 1
    have heqv : c rm = (μH.real S_H : ℂ) * (c fm + c fm) := by
      have hf0 : c f₀ = c fm := hright_inv t₀ fm f₀ (fun g => by
        classical
        simp only [f₀, fm, Mo391013Disproof.heckeInd, Set.mem_preimage]
        by_cases h : g * t₀ ∈ Mo391013Disproof.Kset m <;> simp [h])
      have hf1 : c f₁ = c fm := hright_inv t₁ fm f₁ (fun g => by
        classical
        simp only [f₁, fm, Mo391013Disproof.heckeInd, Set.mem_preimage]
        by_cases h : g * t₁ ∈ Mo391013Disproof.Kset m <;> simp [h])
      simp only [rm, map_smul, map_add, hf0, hf1, smul_eq_mul]
    have hμ_ne : (μH.real S_H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ_pos.ne'
    have heq : (μH.real S_H : ℂ) * c fm = 0 := by
      have := hbal.symm.trans heqv
      linear_combination -this
    exact (mul_eq_zero.mp heq).resolve_left hμ_ne
  -- Step 2: Every `f ∈ Hecke G` has `c f = 0`!
  have hc_all : ∀ f : Hecke G, c f = 0 := by
    intro f
    -- Every `g ∈ G` has an `m : ℤ` such that `f` is constant on `Kset m * g`!
    have hloc : ∀ g : G, ∃ m : ℤ, ∀ y ∈ Mo391013Disproof.Kset m, f (y * g) = f g := by
      intro g
      have hopen : IsOpen {x : G | f x = f g} :=
        (f.2.1.isOpen_fiber (f g))
      have hmem : g ∈ {x : G | f x = f g} := rfl
      -- In `ℤ × ℚ_[2]`, `{g.n} × Metric.ball g.x ε` is a neighborhood basis of `g`!
      have hnhds : {x : G | f x = f g} ∈ 𝓝 g := hopen.mem_nhds hmem
      have hnhds' : Mo391013Disproof.aff2Homeo.symm ⁻¹' {x : G | f x = f g} ∈ 𝓝 (g.n, g.x) :=
        Mo391013Disproof.aff2Homeo.symm.continuous.continuousAt.preimage_mem_nhds hnhds
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds'
      rcases hnhds' with ⟨U, hU, V, hV, hUV⟩
      rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hball⟩
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨(k : ℤ), fun y hy => ?_⟩
      have hyn : (y * g).n = g.n := by change y.n + g.n = g.n; rw [hy.1, zero_add]
      have hyx : (y * g).x ∈ Metric.ball g.x ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        change ‖y.x + (2 : ℚ_[2]) ^ y.n * g.x - g.x‖ < ε
        rw [hy.1, zpow_zero, one_mul, add_sub_cancel_right]
        calc ‖y.x‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) := hy.2
          _ = (1 / 2 : ℝ) ^ k := by simp [zpow_neg, one_div, inv_pow]
          _ < ε := hk
      have hpair : ((y * g).n, (y * g).x) ∈ U ×ˢ V :=
        ⟨hyn.symm ▸ mem_of_mem_nhds hU, hball hyx⟩
      exact hUV hpair
    -- Cover the compact support `tsupport f` by finitely many open sets `(Kset (m g)) * g`:
    choose m_of hm_of using hloc
    let U_of (g : G) : Set G := (fun x => x * g⁻¹) ⁻¹' Mo391013Disproof.Kset (m_of g)
    have hU_open : ∀ g, IsOpen (U_of g) := fun g =>
      (Mo391013Disproof.isOpen_Kset (m_of g)).preimage (continuous_id.mul continuous_const)
    have hcover : tsupport (f : G → ℂ) ⊆ ⋃ g : G, U_of g := fun g _ =>
      Set.mem_iUnion.mpr ⟨g, by
        change g * g⁻¹ ∈ Mo391013Disproof.Kset (m_of g)
        rw [mul_inv_cancel]
        exact (Mo391013Disproof.Ksub (m_of g)).one_mem'⟩
    obtain ⟨F, hF⟩ := f.2.2.elim_finite_subcover U_of hU_open hcover
    by_cases hne : F.Nonempty
    · let M : ℤ := F.sup' hne m_of
      -- `f` is left-`Kset M`-invariant!
      have hK_le : ∀ g₀ ∈ F, Mo391013Disproof.Kset M ⊆ Mo391013Disproof.Kset (m_of g₀) := by
        intro g₀ hg₀ y hy
        refine ⟨hy.1, hy.2.trans (zpow_le_zpow_right₀ (by norm_num) ?_)⟩
        have hle : m_of g₀ ≤ M := Finset.le_sup' m_of hg₀
        omega
      have hf_inv : ∀ (g : G) (y : G), y ∈ Mo391013Disproof.Kset M → f (y * g) = f g := by
        have hmem_case : ∀ (g y : G), y ∈ Mo391013Disproof.Kset M → g ∈ tsupport (f : G → ℂ) → f (y * g) = f g := by
          intro g y hy hg
          have hcov := hF hg
          simp only [Set.mem_iUnion, exists_prop] at hcov
          rcases hcov with ⟨g₀, hg₀, hgg₀⟩
          have hy' : y ∈ Mo391013Disproof.Kset (m_of g₀) := hK_le g₀ hg₀ hy
          have hprod : y * (g * g₀⁻¹) ∈ Mo391013Disproof.Kset (m_of g₀) :=
            (Mo391013Disproof.Ksub (m_of g₀)).mul_mem' hy' hgg₀
          have h1 := hm_of g₀ (y * (g * g₀⁻¹)) hprod
          have h2 := hm_of g₀ (g * g₀⁻¹) hgg₀
          have heq1 : y * (g * g₀⁻¹) * g₀ = y * g := by group
          have heq2 : g * g₀⁻¹ * g₀ = g := by group
          rw [heq1] at h1; rw [heq2] at h2
          exact h1.trans h2.symm
        intro g y hy
        by_cases hg : g ∈ tsupport (f : G → ℂ)
        · exact hmem_case g y hy hg
        · by_cases hyg : y * g ∈ tsupport (f : G → ℂ)
          · have hyinv : y⁻¹ ∈ Mo391013Disproof.Kset M := (Mo391013Disproof.Ksub M).inv_mem' hy
            have := hmem_case (y * g) y⁻¹ hyinv hyg
            simpa [← mul_assoc] using this.symm
          · have h1 : f (y * g) = 0 := image_eq_zero_of_notMem_tsupport hyg
            have h2 : f g = 0 := image_eq_zero_of_notMem_tsupport hg
            exact h1.trans h2.symm
      -- Cover `tsupport f` by finitely many right cosets `V_of g := (· * g⁻¹) ⁻¹' Kset M`:
      let V_of (g : G) : Set G := (fun x => x * g⁻¹) ⁻¹' Mo391013Disproof.Kset M
      have hV_open : ∀ g, IsOpen (V_of g) := fun g =>
        (Mo391013Disproof.isOpen_Kset M).preimage (continuous_id.mul continuous_const)
      have hV_cover : tsupport (f : G → ℂ) ⊆ ⋃ g : G, V_of g := fun g _ =>
        Set.mem_iUnion.mpr ⟨g, by
          change g * g⁻¹ ∈ Mo391013Disproof.Kset M
          rw [mul_inv_cancel]
          exact (Mo391013Disproof.Ksub M).one_mem'⟩
      obtain ⟨F', hF'⟩ := f.2.2.elim_finite_subcover V_of hV_open hV_cover
      -- Induct on `F' : Finset G` to show `c f = 0` for any `Kset M`-invariant `f` supported in `⋃ g ∈ F', V_of g`:
      have hind : ∀ (S : Finset G) (h : Hecke G),
          (∀ (g y : G), y ∈ Mo391013Disproof.Kset M → h (y * g) = h g) →
          (∀ x : G, h x ≠ 0 → ∃ g ∈ S, x ∈ V_of g) → c h = 0 := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty =>
          intro h _ hsupp
          have h0 : h = 0 := by
            ext x
            by_contra hx
            rcases hsupp x hx with ⟨g, hg, _⟩
            exact Finset.notMem_empty g hg
          rw [h0, map_zero]
        | @insert g₀ S' _ ih =>
          intro h hinv hsupp
          let ind₀ : Hecke G := Mo391013Disproof.heckeInd (V_of g₀)
            (hV_open g₀)
            ((Mo391013Disproof.isClosed_Kset M).preimage (continuous_id.mul continuous_const))
            (by
              have heq : V_of g₀ = (fun x => x * g₀) '' Mo391013Disproof.Kset M := by
                ext x; simp only [V_of, Set.mem_preimage, Set.mem_image]
                exact ⟨fun hx => ⟨x * g₀⁻¹, hx, by simp⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
              rw [heq]; exact (Mo391013Disproof.isCompact_Kset M).image (continuous_id.mul continuous_const))
          have hind₀_c : c ind₀ = 0 := by
            rw [← hc_K M]
            exact hright_inv g₀⁻¹ _ ind₀ (fun x => by
              classical
              simp only [ind₀, V_of, Mo391013Disproof.heckeInd, Set.mem_preimage]
              by_cases hx : x * g₀⁻¹ ∈ Mo391013Disproof.Kset M <;> simp [hx])
          let h' : Hecke G := h - h g₀ • ind₀
          have hh'_inv : ∀ (g y : G), y ∈ Mo391013Disproof.Kset M → h' (y * g) = h' g := by
            intro g y hy
            change h (y * g) - h g₀ * ind₀ (y * g) = h g - h g₀ * ind₀ g
            rw [hinv g y hy]
            have hind_eq : ind₀ (y * g) = ind₀ g := by
              classical
              have hiff : y * g * g₀⁻¹ ∈ Mo391013Disproof.Kset M ↔ g * g₀⁻¹ ∈ Mo391013Disproof.Kset M := by
                constructor
                · intro h1
                  have h2 : y⁻¹ * (y * g * g₀⁻¹) ∈ Mo391013Disproof.Kset M :=
                    (Mo391013Disproof.Ksub M).mul_mem' ((Mo391013Disproof.Ksub M).inv_mem' hy) h1
                  have heq : y⁻¹ * (y * g * g₀⁻¹) = g * g₀⁻¹ := by group
                  rwa [heq] at h2
                · intro h1
                  have h2 : y * (g * g₀⁻¹) ∈ Mo391013Disproof.Kset M :=
                    (Mo391013Disproof.Ksub M).mul_mem' hy h1
                  have heq : y * (g * g₀⁻¹) = y * g * g₀⁻¹ := by group
                  rwa [heq] at h2
              simp only [ind₀, V_of, Mo391013Disproof.heckeInd, Set.mem_preimage]
              by_cases hg : g * g₀⁻¹ ∈ Mo391013Disproof.Kset M
              · simp [hg, hiff.mpr hg]
              · simp [hg, mt hiff.mp hg]
            rw [hind_eq]
          have hh'_supp : ∀ x : G, h' x ≠ 0 → ∃ g ∈ S', x ∈ V_of g := by
            intro x hx
            have hnot0 : x ∉ V_of g₀ := by
              intro hx0
              apply hx
              change h x - h g₀ * ind₀ x = 0
              have hval : h x = h g₀ := by
                have := hinv g₀ (x * g₀⁻¹) hx0
                simpa using this
              have hind1 : ind₀ x = 1 := by
                classical
                simp [ind₀, Mo391013Disproof.heckeInd, hx0]
              rw [hval, hind1, mul_one, sub_self]
            have hhx : h x ≠ 0 := by
              intro h0
              apply hx
              change h x - h g₀ * ind₀ x = 0
              have hind0 : ind₀ x = 0 := by
                classical
                simp [ind₀, Mo391013Disproof.heckeInd, hnot0]
              rw [h0, hind0, mul_zero, sub_zero]
            rcases hsupp x hhx with ⟨g, hg, hxg⟩
            rcases Finset.mem_insert.mp hg with rfl | hg'
            · exact (hnot0 hxg).elim
            · exact ⟨g, hg', hxg⟩
          have hc' : c h' = 0 := ih h' hh'_inv hh'_supp
          have : h = h' + h g₀ • ind₀ := by ext x; simp [h']
          rw [this, map_add, map_smul, hc', hind₀_c, smul_zero, add_zero]
      exact hind F' f hf_inv (fun x hx => by
        have hmem := hF' (subset_tsupport (f : G → ℂ) hx)
        simpa [Set.mem_iUnion] using hmem)
    · -- `F = ∅`, so `tsupport f = ∅`, so `f = 0`!
      have hf0 : f = 0 := by
        ext x
        by_contra hx
        have hmem := hF (subset_tsupport (f : G → ℂ) hx)
        simp only [Set.mem_iUnion, exists_prop] at hmem
        rcases hmem with ⟨g, hg, _⟩
        exact hne ⟨g, hg⟩
      rw [hf0, map_zero]
  -- Step 3: `B = 0`, contradicting `comp.range_eq` since `const 1 ∈ CompactInduced H 1`!
  have hB0 : ∀ (f : Hecke G) (w : ℂ) (g : G), B f w g = 0 := by
    intro f w g
    have : B f w = w • B f 1 := by
      have := map_smul (B f) w (1 : ℂ)
      simpa using this
    rw [this, Pi.smul_apply, hconst f g, hc_all f, smul_zero]
  have hconst1 : CompactInduced H (1 : H →* (ℂ →ₗ[ℂ] ℂ)) (fun _ => (1 : ℂ)) := by
    refine ⟨fun _ _ => rfl, ⟨Mo391013Disproof.Ksub 0, Mo391013Disproof.isCompact_Kset 0, fun _ _ => rfl⟩, ?_⟩
    have hsub : (Quotient.mk (QuotientGroup.rightRel H) '' Function.support (fun _ : G => (1 : ℂ))) ⊆
        {Quotient.mk (QuotientGroup.rightRel H) (1 : G)} := by
      rintro _ ⟨g, _, rfl⟩
      simp only [Set.mem_singleton_iff]
      apply Quotient.sound
      exact (QuotientGroup.rightRel_apply).mpr trivial
    exact ((Set.finite_singleton _).subset hsub).isCompact
  have hmem : (fun _ : G => (1 : ℂ)) ∈ (pureSpan B : Set (G → ℂ)) := by
    rw [comp.range_eq]
    exact hconst1
  have hzero : ∀ u ∈ pureSpan B, u (1 : G) = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨f, w, rfl⟩
      exact hB0 f w 1
    | zero => rfl
    | add x y _ _ ihx ihy => simp [ihx, ihy]
    | smul a x _ ih => simp [ih]
  have h10 : (1 : ℂ) = 0 := hzero _ hmem
  exact one_ne_zero h10
