import OMAStatements.S_mo_337847

open OMA.S_mo_337847 MeasureTheory Filter

namespace MO337847Proof

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### Part 1: Right-invariant means on amenable groups and `E2 ≃ᵢ E2` -/

/-- The real vector space of bounded real-valued functions on a type `H`. -/
private def BddFun (H : Type*) : Submodule ℝ (H → ℝ) where
  carrier := { f | ∃ C : ℝ, ∀ x, |f x| ≤ C }
  add_mem' := by
    rintro f g ⟨Cf, hCf⟩ ⟨Cg, hCg⟩
    exact ⟨Cf + Cg, fun x => (abs_add_le (f x) (g x)).trans (add_le_add (hCf x) (hCg x))⟩
  zero_mem' := ⟨0, fun _ => by simp⟩
  smul_mem' := by
    rintro c f ⟨C, hC⟩
    refine ⟨|c| * C, fun x => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)

private def bddConst (H : Type*) (c : ℝ) : BddFun H :=
  ⟨fun _ => c, ⟨|c|, fun _ => le_rfl⟩⟩

private def bddRightShift {H : Type*} [Group H] (f : BddFun H) (h : H) : BddFun H :=
  ⟨fun x => f.1 (x * h), by rcases f.2 with ⟨C, hC⟩; exact ⟨C, fun x => hC _⟩⟩

private structure RightMean (H : Type*) [Group H] where
  val : BddFun H →ₗ[ℝ] ℝ
  nonneg : ∀ f : BddFun H, (∀ x, 0 ≤ f.1 x) → 0 ≤ val f
  one_eq : val (bddConst H 1) = 1
  right_inv : ∀ (f : BddFun H) (h : H), val (bddRightShift f h) = val f

private lemma RightMean.const_eq {H : Type*} [Group H] (m : RightMean H) (c : ℝ) :
    m.val (bddConst H c) = c := by
  have h : bddConst H c = c • bddConst H 1 := by
    ext x
    simp [bddConst]
  rw [h, m.val.map_smul, smul_eq_mul, m.one_eq, mul_one]

private lemma RightMean.mono {H : Type*} [Group H] (m : RightMean H)
    {f g : BddFun H} (h : ∀ x, f.1 x ≤ g.1 x) : m.val f ≤ m.val g := by
  have hsub : 0 ≤ m.val (g - f) := m.nonneg (g - f) fun x => sub_nonneg.mpr (h x)
  rw [map_sub, sub_nonneg] at hsub
  exact hsub

private lemma RightMean.abs_le {H : Type*} [Group H] (m : RightMean H)
    {f : BddFun H} {C : ℝ} (hC : ∀ x, |f.1 x| ≤ C) : |m.val f| ≤ C := by
  rw [_root_.abs_le]
  constructor
  · have h1 := m.mono (f := bddConst H (-C)) (g := f) fun x => (_root_.abs_le.mp (hC x)).1
    rwa [m.const_eq] at h1
  · have h2 := m.mono (f := f) (g := bddConst H C) fun x => (_root_.abs_le.mp (hC x)).2
    rwa [m.const_eq] at h2

private noncomputable def commGroupRightMean (H : Type*) [CommGroup H] : RightMean H := by
  classical
  let U : Ultrafilter (Finset H × ℕ) := Ultrafilter.of Filter.atTop
  have hU_le : (U : Filter (Finset H × ℕ)) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
  let avg : (Finset H × ℕ) → (H → ℝ) → ℝ := fun p f =>
    ((p.2 + 1 : ℝ) ^ p.1.card)⁻¹ *
      ∑ a : p.1 → Fin (p.2 + 1), f (∏ g : p.1, (g : H) ^ (a g).val)
  have havg_abs : ∀ (p : Finset H × ℕ) (f : H → ℝ) (C : ℝ), (0 ≤ C) →
      (∀ x, |f x| ≤ C) → |avg p f| ≤ C := by
    intro p f C hC0 hC
    dsimp only [avg]
    have hpos : 0 < (p.2 + 1 : ℝ) ^ p.1.card := by positivity
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    have hsum :
        |∑ a : p.1 → Fin (p.2 + 1), f (∏ g : p.1, (g : H) ^ (a g).val)| ≤
          ((p.2 + 1 : ℝ) ^ p.1.card) * C := by
      calc
        |∑ a : p.1 → Fin (p.2 + 1), f (∏ g : p.1, (g : H) ^ (a g).val)|
            ≤ ∑ a : p.1 → Fin (p.2 + 1), |f (∏ g : p.1, (g : H) ^ (a g).val)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : p.1 → Fin (p.2 + 1), C := Finset.sum_le_sum fun _ _ => hC _
        _ = (Fintype.card (p.1 → Fin (p.2 + 1)) : ℝ) * C := by simp
        _ = ((p.2 + 1 : ℝ) ^ p.1.card) * C := by
              rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
              push_cast
              rfl
    calc
      ((p.2 + 1 : ℝ) ^ p.1.card)⁻¹ *
          |∑ a : p.1 → Fin (p.2 + 1), f (∏ g : p.1, (g : H) ^ (a g).val)|
          ≤ ((p.2 + 1 : ℝ) ^ p.1.card)⁻¹ * (((p.2 + 1 : ℝ) ^ p.1.card) * C) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = C := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]
  have htend : ∀ f : BddFun H,
      Filter.Tendsto (fun p => avg p f.1) U (nhds (limUnder U (fun p => avg p f.1))) := by
    intro f
    rcases f.2 with ⟨C, hC⟩
    let C' := max C 0
    have hC' : ∀ x, |f.1 x| ≤ C' := fun x => le_trans (hC x) (le_max_left _ _)
    have hmem : ∀ p, avg p f.1 ∈ Set.Icc (-C') C' := fun p =>
      abs_le.mp (havg_abs p f.1 C' (le_max_right _ _) hC')
    have hle : Filter.map (fun p => avg p f.1) U ≤ Filter.principal (Set.Icc (-C') C') :=
      Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hmem))
    obtain ⟨L, _, hL⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map (fun p => avg p f.1)) hle
    exact tendsto_nhds_limUnder ⟨L, hL⟩
  refine
    { val :=
        { toFun := fun f => limUnder U (fun p => avg p f.1)
          map_add' := fun f g => by
            have h1 := (htend f).add (htend g)
            have h2 := htend (f + g)
            have heq : (fun p => avg p (f + g).1) = fun p => avg p f.1 + avg p g.1 := by
              funext p
              dsimp only [avg]
              simp only [Submodule.coe_add, Pi.add_apply, Finset.sum_add_distrib, mul_add]
            rw [← heq] at h1
            exact tendsto_nhds_unique h2 h1
          map_smul' := fun c f => by
            have h1 := (htend f).const_mul c
            have h2 := htend (c • f)
            have heq : (fun p => avg p (c • f).1) = fun p => c * avg p f.1 := by
              funext p
              dsimp only [avg]
              simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
              ring
            rw [← heq] at h1
            simpa [smul_eq_mul] using tendsto_nhds_unique h2 h1 }
      nonneg := fun f hf => by
        refine ge_of_tendsto (htend f) (Filter.Eventually.of_forall fun p => ?_)
        dsimp only [avg]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hf _)
      one_eq := by
        have hconst : (fun p => avg p (bddConst H 1).1) = fun _ => (1 : ℝ) := by
          funext p
          dsimp only [avg, bddConst]
          have hpos : (p.2 + 1 : ℝ) ^ p.1.card ≠ 0 := by positivity
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
          push_cast
          exact inv_mul_cancel₀ hpos
        have h1 := htend (bddConst H 1)
        have h2 : Filter.Tendsto (fun p => avg p (bddConst H 1).1) U (nhds 1) := by
          rw [hconst]
          exact tendsto_const_nhds
        exact tendsto_nhds_unique h1 h2
      right_inv := fun f h => by
        rcases f.2 with ⟨C, hC⟩
        let C' := max C 0
        have hC'0 : 0 ≤ C' := le_max_right _ _
        have hC' : ∀ x, |f.1 x| ≤ C' := fun x => le_trans (hC x) (le_max_left _ _)
        have hdiff_bound : ∀ (F : Finset H) (N : ℕ), h ∈ F →
            |avg (F, N) (bddRightShift f h).1 - avg (F, N) f.1| ≤ 2 * C' / (N + 1 : ℝ) := by
          intro F N hhF
          let h₀ : F := ⟨h, hhF⟩
          let e : (F → Fin (N + 1)) ≃ Fin (N + 1) × ({ g : F // g ≠ h₀ } → Fin (N + 1)) :=
            { toFun := fun a => (a h₀, fun g => a g.1)
              invFun := fun tb g => if hg : g = h₀ then tb.1 else tb.2 ⟨g, hg⟩
              left_inv := fun a => by
                funext g
                by_cases hg : g = h₀
                · subst hg; simp
                · simp [hg]
              right_inv := fun ⟨t, b⟩ => by
                ext
                · simp
                · rename_i g
                  simp [g.2] }
          have hprod_split : ∀ (t : Fin (N + 1)) (b : { g : F // g ≠ h₀ } → Fin (N + 1)),
              ∏ g : F, (g : H) ^ (e.symm (t, b) g).val =
                (∏ g : { g : F // g ≠ h₀ }, (g.1 : H) ^ (b g).val) * h ^ t.val := by
            intro t b
            rw [Fintype.prod_eq_mul_prod_subtype_ne _ h₀, mul_comm]
            congr 1
            · refine Fintype.prod_congr _ _ fun g => ?_
              simp [e, g.2]
            · simp [e, h₀]
          have hsum_eq :
              (∑ a : F → Fin (N + 1),
                (f.1 ((∏ g : F, (g : H) ^ (a g).val) * h) -
                 f.1 (∏ g : F, (g : H) ^ (a g).val))) =
              ∑ b : { g : F // g ≠ h₀ } → Fin (N + 1),
                (f.1 ((∏ g : { g : F // g ≠ h₀ }, (g.1 : H) ^ (b g).val) * h ^ (N + 1)) -
                 f.1 ((∏ g : { g : F // g ≠ h₀ }, (g.1 : H) ^ (b g).val) * h ^ 0)) := by
            rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
            refine Finset.sum_congr rfl fun b _ => ?_
            set base : H := ∏ g : { g : F // g ≠ h₀ }, (g.1 : H) ^ (b g).val
            have hinner :
                ∑ t : Fin (N + 1),
                  (f.1 ((∏ g : F, (g : H) ^ (e.symm (t, b) g).val) * h) -
                   f.1 (∏ g : F, (g : H) ^ (e.symm (t, b) g).val)) =
                ∑ t ∈ Finset.range (N + 1),
                  (f.1 (base * h ^ (t + 1)) - f.1 (base * h ^ t)) := by
              trans (∑ t : Fin (N + 1),
                (f.1 (base * h ^ (t.val + 1)) - f.1 (base * h ^ t.val)))
              · refine Finset.sum_congr rfl fun t _ => ?_
                rw [hprod_split t b, mul_assoc, ← pow_succ]
              · exact Fin.sum_univ_eq_sum_range (fun t =>
                  f.1 (base * h ^ (t + 1)) - f.1 (base * h ^ t)) (N + 1)
            rw [hinner, Finset.sum_range_sub (fun t => f.1 (base * h ^ t)) (N + 1)]
          have hcard_pos : 1 ≤ F.card := Finset.one_le_card.mpr ⟨h, hhF⟩
          have hcard_sub : Fintype.card { g : F // g ≠ h₀ } = F.card - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_unique]
          have hpow_split :
              (N + 1 : ℝ) ^ F.card = (N + 1 : ℝ) * (N + 1 : ℝ) ^ (F.card - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hcard_pos, pow_add, pow_one, mul_comm]
          dsimp only [avg, bddRightShift]
          rw [← mul_sub, ← Finset.sum_sub_distrib, hsum_eq]
          have hpos : 0 < (N + 1 : ℝ) ^ F.card := by positivity
          rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
          have habs_sum :
              |∑ b : { g : F // g ≠ h₀ } → Fin (N + 1),
                (f.1 ((∏ g : { g : F // g ≠ h₀ }, (g.1 : H) ^ (b g).val) * h ^ (N + 1)) -
                 f.1 ((∏ g : { g : F // g ≠ h₀ }, (g.1 : H) ^ (b g).val) * h ^ 0))| ≤
              ((N + 1 : ℝ) ^ (F.card - 1)) * (2 * C') := by
            calc
              |∑ b : { g : F // g ≠ h₀ } → Fin (N + 1),
                (f.1 ((∏ g : { g : F // g ≠ h₀ }, (g.1 : H) ^ (b g).val) * h ^ (N + 1)) -
                 f.1 ((∏ g : { g : F // g ≠ h₀ }, (g.1 : H) ^ (b g).val) * h ^ 0))|
                  ≤ ∑ b : { g : F // g ≠ h₀ } → Fin (N + 1),
                      |f.1 ((∏ g : { g : F // g ≠ h₀ }, (g.1 : H) ^ (b g).val) * h ^ (N + 1)) -
                       f.1 ((∏ g : { g : F // g ≠ h₀ }, (g.1 : H) ^ (b g).val) * h ^ 0)| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _b : { g : F // g ≠ h₀ } → Fin (N + 1), (2 * C') := by
                    refine Finset.sum_le_sum fun b _ => ?_
                    calc
                      |f.1 _ - f.1 _| ≤ |f.1 _| + |f.1 _| := abs_sub _ _
                      _ ≤ C' + C' := add_le_add (hC' _) (hC' _)
                      _ = 2 * C' := by ring
              _ = ((N + 1 : ℝ) ^ (F.card - 1)) * (2 * C') := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                        Fintype.card_fun, Fintype.card_fin, hcard_sub]
                    push_cast
                    rfl
          calc
            ((N + 1 : ℝ) ^ F.card)⁻¹ *
                |∑ b : { g : F // g ≠ h₀ } → Fin (N + 1),
                  (f.1 ((∏ g : { g : F // g ≠ h₀ }, (g.1 : H) ^ (b g).val) * h ^ (N + 1)) -
                   f.1 ((∏ g : { g : F // g ≠ h₀ }, (g.1 : H) ^ (b g).val) * h ^ 0))|
                ≤ ((N + 1 : ℝ) ^ F.card)⁻¹ * (((N + 1 : ℝ) ^ (F.card - 1)) * (2 * C')) :=
                  mul_le_mul_of_nonneg_left habs_sum (by positivity)
            _ = 2 * C' / (N + 1 : ℝ) := by
                  rw [hpow_split]
                  have hne1 : (N + 1 : ℝ) ≠ 0 := by positivity
                  have hne2 : (N + 1 : ℝ) ^ (F.card - 1) ≠ 0 := by positivity
                  field_simp
        have hdiff_tend :
            Filter.Tendsto
              (fun p => |avg p (bddRightShift f h).1 - avg p f.1|)
              U
              (nhds |limUnder U (fun p => avg p (bddRightShift f h).1) -
                limUnder U (fun p => avg p f.1)|) :=
          ((htend (bddRightShift f h)).sub (htend f)).abs
        have hle_zero :
            |limUnder U (fun p => avg p (bddRightShift f h).1) -
              limUnder U (fun p => avg p f.1)| ≤ 0 := by
          by_contra hpos
          push_neg at hpos
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * C' /
            |limUnder U (fun p => avg p (bddRightShift f h).1) -
              limUnder U (fun p => avg p f.1)|)
          have hev : ∀ᶠ p : Finset H × ℕ in U,
              |avg p (bddRightShift f h).1 - avg p f.1| ≤ 2 * C' / (N₀ + 1 : ℝ) := by
            refine hU_le ?_
            change ∀ᶠ p : Finset H × ℕ in Filter.atTop,
              |avg p (bddRightShift f h).1 - avg p f.1| ≤ 2 * C' / (N₀ + 1 : ℝ)
            rw [Filter.eventually_atTop]
            refine ⟨({h}, N₀), fun ⟨F, N⟩ ⟨hF, hN⟩ => ?_⟩
            have hhF : h ∈ F := hF (Finset.mem_singleton_self h)
            refine le_trans (hdiff_bound F N hhF) ?_
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (by exact_mod_cast Nat.succ_le_succ hN)
          have hlim_le := le_of_tendsto hdiff_tend hev
          have hlt : 2 * C' / (N₀ + 1 : ℝ) <
              |limUnder U (fun p => avg p (bddRightShift f h).1) -
                limUnder U (fun p => avg p f.1)| := by
            rw [div_lt_iff₀ (by positivity)]
            have h1 : 2 * C' < (N₀ : ℝ) *
                |limUnder U (fun p => avg p (bddRightShift f h).1) -
                  limUnder U (fun p => avg p f.1)| := (div_lt_iff₀ hpos).mp hN₀
            linarith
          linarith
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hle_zero) }

private noncomputable def rightMeanOfMulEquiv {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    (e : H₁ ≃* H₂) (m : RightMean H₂) : RightMean H₁ :=
  let pull : BddFun H₁ → BddFun H₂ := fun f =>
    ⟨fun y => f.1 (e.symm y), by rcases f.2 with ⟨C, hC⟩; exact ⟨C, fun y => hC _⟩⟩
  { val :=
      { toFun := fun f => m.val (pull f)
        map_add' := fun f g => by
          have h : pull (f + g) = pull f + pull g := by ext y; rfl
          rw [h, m.val.map_add]
        map_smul' := fun c f => by
          have h : pull (c • f) = c • pull f := by ext y; rfl
          rw [h, m.val.map_smul]; rfl }
    nonneg := fun f hf => m.nonneg _ fun y => hf (e.symm y)
    one_eq := m.one_eq
    right_inv := fun f h => by
      have hEq : pull (bddRightShift f h) = bddRightShift (pull f) (e h) := by
        ext y
        simp [pull, bddRightShift, map_mul]
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, hEq] using m.right_inv (pull f) (e h) }

private noncomputable def rightMeanOfInjectiveToComm {H K : Type*} [Group H] [CommGroup K]
    (φ : H →* K) (hφ : Function.Injective φ) : RightMean H := by
  letI : CommGroup H :=
    { ‹Group H› with
      mul_comm := fun a b => hφ (by rw [map_mul, map_mul, mul_comm]) }
  exact commGroupRightMean H

private noncomputable def rightMeanOfNormal {H : Type*} [Group H] (N : Subgroup H) [N.Normal]
    (mN : RightMean N) (mQ : RightMean (H ⧸ N)) : RightMean H := by
  let slice : BddFun H → H → BddFun N := fun f g =>
    ⟨fun n => f.1 ((n : H) * g), by rcases f.2 with ⟨C, hC⟩; exact ⟨C, fun n => hC _⟩⟩
  have hslice_eq : ∀ (f : BddFun H) (g₁ g₂ : H),
      (QuotientGroup.leftRel N) g₁ g₂ → mN.val (slice f g₁) = mN.val (slice f g₂) := by
    intro f g₁ g₂ hrel
    have hmem : g₁⁻¹ * g₂ ∈ N := QuotientGroup.leftRel_apply.mp hrel
    have hconj : g₂ * g₁⁻¹ ∈ N := by
      have h1 := Subgroup.Normal.conj_mem ‹N.Normal› (g₁⁻¹ * g₂) hmem g₁
      simpa [mul_assoc] using h1
    let n₁ : N := ⟨g₂ * g₁⁻¹, hconj⟩
    have hshift : slice f g₂ = bddRightShift (slice f g₁) n₁ := by
      ext n
      change f.1 ((n : H) * g₂) = f.1 (((n : H) * (g₂ * g₁⁻¹)) * g₁)
      simp [mul_assoc]
    rw [hshift, mN.right_inv]
  let avgQ : BddFun H → BddFun (H ⧸ N) := fun f =>
    ⟨Quotient.lift (fun g => mN.val (slice f g)) (hslice_eq f), by
      rcases f.2 with ⟨C, hC⟩
      refine ⟨C, fun q => Quotient.inductionOn' q fun g => ?_⟩
      exact mN.abs_le fun n => hC _⟩
  refine
    { val :=
        { toFun := fun f => mQ.val (avgQ f)
          map_add' := fun f g => by
            have h : avgQ (f + g) = avgQ f + avgQ g := by
              ext q
              refine Quotient.inductionOn' q fun x => ?_
              change mN.val (slice (f + g) x) = mN.val (slice f x) + mN.val (slice g x)
              have hs : slice (f + g) x = slice f x + slice g x := by ext n; rfl
              rw [hs, map_add]
            rw [h, map_add]
          map_smul' := fun c f => by
            have h : avgQ (c • f) = c • avgQ f := by
              ext q
              refine Quotient.inductionOn' q fun x => ?_
              change mN.val (slice (c • f) x) = c * mN.val (slice f x)
              have hs : slice (c • f) x = c • slice f x := by ext n; rfl
              rw [hs, map_smul, smul_eq_mul]
            rw [h, map_smul]; rfl }
      nonneg := fun f hf => by
        refine mQ.nonneg (avgQ f) fun q => Quotient.inductionOn' q fun g => ?_
        exact mN.nonneg (slice f g) fun n => hf _
      one_eq := by
        have h : avgQ (bddConst H 1) = bddConst (H ⧸ N) 1 := by
          ext q
          refine Quotient.inductionOn' q fun g => ?_
          exact mN.one_eq
        change mQ.val (avgQ (bddConst H 1)) = 1
        rw [h, mQ.one_eq]
      right_inv := fun f h => by
        have hEq : avgQ (bddRightShift f h) = bddRightShift (avgQ f) (QuotientGroup.mk h) := by
          ext q
          refine Quotient.inductionOn' q fun g => ?_
          change mN.val (slice (bddRightShift f h) g) = mN.val (slice f (g * h))
          have hs : slice (bddRightShift f h) g = slice f (g * h) := by
            ext n
            change f.1 (((n : H) * g) * h) = f.1 ((n : H) * (g * h))
            rw [mul_assoc]
          rw [hs]
        change mQ.val (avgQ (bddRightShift f h)) = mQ.val (avgQ f)
        rw [hEq, mQ.right_inv] }

/-! ### Part 2: Linear algebra of `O(2)` and amenability + volume preservation of `E2 ≃ᵢ E2` -/

private noncomputable def e0 : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
private noncomputable def e1 : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma e2_decomp (x : E2) : x = x 0 • e0 + x 1 • e1 := by
  ext i
  fin_cases i <;> simp [e0, e1, EuclideanSpace.single_apply]

private lemma e2_norm_sq (x : E2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma e2_inner (x y : E2) : @inner ℝ E2 _ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma linearIsom_det_formula (U : E2 ≃ₗᵢ[ℝ] E2) :
    LinearMap.det (U.toLinearMap) = U e0 0 * U e1 1 - U e0 1 * U e1 0 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = e0 := by
    ext i; fin_cases i <;> simp [b, e0, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]
  have hb1 : b 1 = e1 := by
    ext i; fin_cases i <;> simp [b, e1, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]
  have hM : ∀ i j : Fin 2, LinearMap.toMatrix b b U.toLinearMap i j = U (b j) i := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    simp [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  rw [hM 0 0, hM 1 1, hM 0 1, hM 1 0, hb0, hb1]
  ring

private lemma linearIsom_det_abs_eq_one (U : E2 ≃ₗᵢ[ℝ] E2) :
    |LinearMap.det (U.toLinearMap)| = 1 := by
  have h0 : (U e0 0) ^ 2 + (U e0 1) ^ 2 = 1 := by
    have := e2_norm_sq (U e0)
    rw [U.norm_map] at this
    have he0 : ‖e0‖ ^ 2 = 1 := by
      rw [e2_norm_sq]; simp [e0, EuclideanSpace.single_apply]
    linarith
  have h1 : (U e1 0) ^ 2 + (U e1 1) ^ 2 = 1 := by
    have := e2_norm_sq (U e1)
    rw [U.norm_map] at this
    have he1 : ‖e1‖ ^ 2 = 1 := by
      rw [e2_norm_sq]; simp [e1, EuclideanSpace.single_apply]
    linarith
  have horth : U e0 0 * U e1 0 + U e0 1 * U e1 1 = 0 := by
    have := e2_inner (U e0) (U e1)
    rw [U.inner_map_map] at this
    have h01 : @inner ℝ E2 _ e0 e1 = 0 := by
      rw [e2_inner]; simp [e0, e1, EuclideanSpace.single_apply]
    linarith
  rw [linearIsom_det_formula]
  have hsq : (U e0 0 * U e1 1 - U e0 1 * U e1 0) ^ 2 = 1 := by
    have hlag :
        (U e0 0 * U e1 1 - U e0 1 * U e1 0) ^ 2 +
          (U e0 0 * U e1 0 + U e0 1 * U e1 1) ^ 2 =
        ((U e0 0) ^ 2 + (U e0 1) ^ 2) * ((U e1 0) ^ 2 + (U e1 1) ^ 2) := by ring
    nlinarith
  have habs_sq : |U e0 0 * U e1 1 - U e0 1 * U e1 0| ^ 2 = 1 ^ 2 := by
    rw [sq_abs, hsq]; norm_num
  nlinarith [abs_nonneg (U e0 0 * U e1 1 - U e0 1 * U e1 0)]

private noncomputable def detHom : (E2 ≃ₗᵢ[ℝ] E2) →* ℝˣ where
  toFun U := Units.mk0 (LinearMap.det U.toLinearMap) (by
    intro h
    have := linearIsom_det_abs_eq_one U
    rw [h, abs_zero] at this
    norm_num at this)
  map_one' := by
    ext
    change LinearMap.det (LinearMap.id : E2 →ₗ[ℝ] E2) = 1
    exact LinearMap.det_id
  map_mul' U V := by
    ext
    change LinearMap.det (U.toLinearMap.comp V.toLinearMap) =
      LinearMap.det U.toLinearMap * LinearMap.det V.toLinearMap
    exact LinearMap.det_comp _ _

private lemma so2_mul_comm (U V : detHom.ker) : U * V = V * U := by
  have hform : ∀ W : detHom.ker, W.1 e1 1 = W.1 e0 0 ∧ W.1 e1 0 = -W.1 e0 1 := by
    intro W
    have h0 : (W.1 e0 0) ^ 2 + (W.1 e0 1) ^ 2 = 1 := by
      have := e2_norm_sq (W.1 e0)
      rw [W.1.norm_map] at this
      have he0 : ‖e0‖ ^ 2 = 1 := by rw [e2_norm_sq]; simp [e0, EuclideanSpace.single_apply]
      linarith
    have h1 : (W.1 e1 0) ^ 2 + (W.1 e1 1) ^ 2 = 1 := by
      have := e2_norm_sq (W.1 e1)
      rw [W.1.norm_map] at this
      have he1 : ‖e1‖ ^ 2 = 1 := by rw [e2_norm_sq]; simp [e1, EuclideanSpace.single_apply]
      linarith
    have hdet : W.1 e0 0 * W.1 e1 1 - W.1 e0 1 * W.1 e1 0 = 1 := by
      rw [← linearIsom_det_formula]
      exact congr_arg Units.val W.2
    have hsq : (W.1 e0 0 - W.1 e1 1) ^ 2 + (W.1 e0 1 + W.1 e1 0) ^ 2 = 0 := by nlinarith
    constructor <;> nlinarith [sq_nonneg (W.1 e0 0 - W.1 e1 1), sq_nonneg (W.1 e0 1 + W.1 e1 0)]
  rcases hform U with ⟨hUd, hUc⟩
  rcases hform V with ⟨hVd, hVc⟩
  have hbasis : ∀ (W : E2 ≃ₗᵢ[ℝ] E2) (x : E2),
      W x = (x 0 * W e0 0 + x 1 * W e1 0) • e0 + (x 0 * W e0 1 + x 1 * W e1 1) • e1 := by
    intro W x
    conv_lhs => rw [e2_decomp x]
    rw [map_add, map_smul, map_smul, e2_decomp (W e0), e2_decomp (W e1)]
    ext i
    fin_cases i <;> simp [e0, e1, EuclideanSpace.single_apply] <;> ring
  apply Subtype.ext
  ext x i
  change U.1 (V.1 x) i = V.1 (U.1 x) i
  rw [hbasis U.1 (V.1 x), hbasis V.1 (U.1 x), hbasis V.1 x, hbasis U.1 x]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hUd, hUc, hVd, hVc]
  fin_cases i <;>
    simp only [e0, e1, EuclideanSpace.single_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, one_ne_zero, zero_ne_one, mul_one, mul_zero, add_zero, zero_add] <;> ring

private noncomputable def linPartHom : (E2 ≃ᵢ E2) →* (E2 ≃ₗᵢ[ℝ] E2) where
  toFun g := g.toRealLinearIsometryEquiv
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro x
    change (g * h) x - (g * h) 0 =
      g.toRealLinearIsometryEquiv (h.toRealLinearIsometryEquiv x)
    have h1 : (g * h) x = g (h x) := rfl
    have h2 : (g * h) 0 = g (h 0) := rfl
    rw [h1, h2]
    have hg : ∀ y, g y = g.toRealLinearIsometryEquiv y + g 0 := fun y => by
      simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
    rw [hg (h x), hg (h 0), add_sub_add_right_eq_sub, ← map_sub]
    simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]

private lemma linPartHom_surjective : Function.Surjective linPartHom := by
  intro U
  refine ⟨U.toIsometryEquiv, ?_⟩
  apply LinearIsometryEquiv.ext
  intro x
  simp [linPartHom, IsometryEquiv.toRealLinearIsometryEquiv_apply]

private noncomputable def rightMeanOfComm {H : Type*} [Group H]
    (hcomm : ∀ a b : H, a * b = b * a) : RightMean H := by
  letI : CommGroup H := { ‹Group H› with mul_comm := hcomm }
  exact commGroupRightMean H

private noncomputable def isomRightMean : RightMean (E2 ≃ᵢ E2) := by
  -- 1. `detHom.ker` is abelian, hence has a `RightMean`.
  let mSO2 : RightMean detHom.ker := rightMeanOfComm so2_mul_comm
  -- 2. `(E2 ≃ₗᵢ[ℝ] E2) ⧸ detHom.ker` embeds into `ℝˣ`, hence has a `RightMean`.
  let mQdet : RightMean ((E2 ≃ₗᵢ[ℝ] E2) ⧸ detHom.ker) :=
    rightMeanOfInjectiveToComm (QuotientGroup.kerLift detHom) (QuotientGroup.kerLift_injective detHom)
  -- 3. `E2 ≃ₗᵢ[ℝ] E2` has a `RightMean`.
  let mO2 : RightMean (E2 ≃ₗᵢ[ℝ] E2) := rightMeanOfNormal detHom.ker mSO2 mQdet
  -- 4. `linPartHom.ker` is abelian (translations), hence has a `RightMean`.
  let mTrans : RightMean linPartHom.ker :=
    rightMeanOfComm fun a b => by
      apply Subtype.ext
      apply IsometryEquiv.ext
      intro x
      have ha : ∀ y, a.1 y = y + a.1 0 := fun y => by
        have h := congr_arg (fun U : E2 ≃ₗᵢ[ℝ] E2 => U y) a.2
        change a.1 y - a.1 0 = y at h
        exact eq_add_of_sub_eq h
      have hb : ∀ y, b.1 y = y + b.1 0 := fun y => by
        have h := congr_arg (fun U : E2 ≃ₗᵢ[ℝ] E2 => U y) b.2
        change b.1 y - b.1 0 = y at h
        exact eq_add_of_sub_eq h
      change a.1 (b.1 x) = b.1 (a.1 x)
      rw [ha (b.1 x), hb x, hb (a.1 x), ha x, add_right_comm]
  -- 5. `(E2 ≃ᵢ E2) ⧸ linPartHom.ker ≃* (E2 ≃ₗᵢ[ℝ] E2)` has a `RightMean`.
  let mQlin : RightMean ((E2 ≃ᵢ E2) ⧸ linPartHom.ker) :=
    rightMeanOfMulEquiv (QuotientGroup.quotientKerEquivOfSurjective linPartHom linPartHom_surjective) mO2
  exact rightMeanOfNormal linPartHom.ker mTrans mQlin

private lemma isometryEquiv_measurePreserving (g : E2 ≃ᵢ E2) :
    MeasurePreserving g volume volume := by
  let U := g.toRealLinearIsometryEquiv
  have hU_mp : MeasurePreserving U volume volume := by
    refine ⟨U.continuous.measurable, ?_⟩
    have hdet1 : |LinearMap.det U.toLinearMap| = 1 := linearIsom_det_abs_eq_one U
    have hdet0 : LinearMap.det U.toLinearMap ≠ 0 := by
      intro h; rw [h, abs_zero] at hdet1; norm_num at hdet1
    have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure E2)) hdet0
    rw [abs_inv, hdet1, inv_one, ENNReal.ofReal_one, one_smul] at hmap
    exact hmap
  have htr_mp : MeasurePreserving (fun x : E2 => x + g 0) volume volume :=
    measurePreserving_add_right volume (g 0)
  have hcomp : (g : E2 → E2) = (fun x : E2 => x + g 0) ∘ U := by
    funext x
    simp [U, IsometryEquiv.toRealLinearIsometryEquiv_apply]
  rw [hcomp]
  exact htr_mp.comp hU_mp

/-! ### Part 3: Existence of a Banach measure on `E2` -/

private noncomputable def BddSupp : Submodule ℝ (E2 → ℝ) where
  carrier := { f | ∃ M R : ℝ, (∀ x, |f x| ≤ M) ∧ (∀ x, R ≤ ‖x‖ → f x = 0) }
  add_mem' := by
    rintro f g ⟨Mf, Rf, hMf, hRf⟩ ⟨Mg, Rg, hMg, hRg⟩
    refine ⟨Mf + Mg, max Rf Rg, fun x => (abs_add_le _ _).trans (add_le_add (hMf x) (hMg x)),
      fun x hx => ?_⟩
    simp [hRf x (le_trans (le_max_left _ _) hx), hRg x (le_trans (le_max_right _ _) hx)]
  zero_mem' := ⟨0, 0, fun _ => by simp, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨M, R, hM, hR⟩
    refine ⟨|c| * M, R, fun x => ?_, fun x hx => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg c)
    · simp [hR x hx]

private lemma bddSupp_integrable (f : BddSupp) (hf : AEStronglyMeasurable f.1 volume) :
    Integrable f.1 volume := by
  rcases f.2 with ⟨M, R, hM, hR⟩
  let R' := max R 1
  let M' := max M 0
  have hball_int : Integrable ((Metric.ball (0 : E2) R').indicator (fun _ => M')) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  refine hball_int.mono' hf (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ Metric.ball (0 : E2) R'
  · rw [Set.indicator_of_mem hx]
    exact le_trans (hM x) (le_max_left _ _)
  · rw [Set.indicator_of_notMem hx]
    have hge : R ≤ ‖x‖ := by
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hx
      exact le_trans (le_max_left _ _) hx
    rw [hR x hge, abs_zero]

private noncomputable def compIsom (g : E2 ≃ᵢ E2) (f : BddSupp) : BddSupp :=
  ⟨fun x => f.1 (g.symm x), by
    rcases f.2 with ⟨M, R, hM, hR⟩
    refine ⟨M, max R 0 + ‖g 0‖, fun x => hM _, fun x hx => ?_⟩
    apply hR
    have hdist : ‖g.symm x‖ = dist x (g 0) := by
      have h1 : dist (g.symm x) 0 = dist (g (g.symm x)) (g 0) := (g.dist_eq _ _).symm
      simpa [dist_zero_right] using h1
    have htri : ‖x‖ - ‖g 0‖ ≤ dist x (g 0) := by
      have := norm_sub_norm_le x (g 0)
      rwa [← dist_eq_norm] at this
    rw [hdist]
    have : R ≤ max R 0 := le_max_left _ _
    linarith⟩

private lemma exists_banach_measure : ∃ μ : Set E2 → ENNReal, IsBanachMeasure μ := by
  -- Measurable subspace `L` of `BddSupp`
  let L : Submodule ℝ BddSupp :=
    { carrier := { f : BddSupp | AEStronglyMeasurable f.1 volume }
      add_mem' := fun hf hg => hf.add hg
      zero_mem' := aestronglyMeasurable_zero
      smul_mem' := fun c _ hf => hf.const_smul c }
  -- Positive cone in `BddSupp`
  let posCone : PointedCone ℝ BddSupp :=
    { carrier := { f : BddSupp | ∀ x, 0 ≤ f.1 x }
      zero_mem' := fun _ => le_rfl
      add_mem' := fun hf hg x => add_nonneg (hf x) (hg x)
      smul_mem' := fun ⟨_, hc⟩ _ hf x => mul_nonneg hc (hf x) }
  -- Lebesgue integral on `L` as a `LinearPMap`
  let I : BddSupp →ₗ.[ℝ] ℝ :=
    { domain := L
      toFun :=
        { toFun := fun f => ∫ x, f.1.1 x
          map_add' := fun f g =>
            integral_add (bddSupp_integrable f.1 f.2) (bddSupp_integrable g.1 g.2)
          map_smul' := fun c f => by
            simpa [smul_eq_mul] using integral_const_mul c f.1.1 } }
  have hI_nonneg : ∀ f : I.domain, (f : BddSupp) ∈ posCone → 0 ≤ I f := fun f hf =>
    integral_nonneg hf
  have hI_dense : ∀ y : BddSupp, ∃ x : I.domain, (x : BddSupp) + y ∈ posCone := by
    intro y
    rcases y.2 with ⟨M, R, hM, hR⟩
    let R' := max R 1
    let M' := max M 0
    let xb : BddSupp :=
      ⟨(Metric.ball (0 : E2) R').indicator (fun _ => M'),
        ⟨M', R', fun z => by
          by_cases hz : z ∈ Metric.ball (0 : E2) R'
          · rw [Set.indicator_of_mem hz, abs_of_nonneg (le_max_right M 0)]
          · rw [Set.indicator_of_notMem hz, abs_zero]
            exact le_max_right M 0,
        fun z hz => by
          have hnot : z ∉ Metric.ball (0 : E2) R' := by
            rw [Metric.mem_ball, dist_zero_right, not_lt]; exact hz
          simp [hnot]⟩⟩
    have hxb_L : xb ∈ L := (measurable_const.indicator measurableSet_ball).aestronglyMeasurable
    refine ⟨⟨xb, hxb_L⟩, fun z => ?_⟩
    change (Metric.ball (0 : E2) R').indicator (fun _ => M') z + y.1 z ≥ 0
    by_cases hz : z ∈ Metric.ball (0 : E2) R'
    · rw [Set.indicator_of_mem hz]
      have h1 := (abs_le.mp (hM z)).1
      have h2 : M ≤ M' := le_max_left _ _
      linarith
    · rw [Set.indicator_of_notMem hz, zero_add]
      have hge : R ≤ ‖z‖ := by
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hz
        exact le_trans (le_max_left _ _) hz
      rw [hR z hge]
  obtain ⟨φ₀, hφ₀_ext, hφ₀_pos⟩ := riesz_extension posCone I hI_nonneg hI_dense
  have hφ₀_mono : ∀ f g : BddSupp, (∀ x, f.1 x ≤ g.1 x) → φ₀ f ≤ φ₀ g := by
    intro f g hfg
    have h := hφ₀_pos (g - f) fun x => sub_nonneg.mpr (hfg x)
    rwa [map_sub, sub_nonneg] at h
  have hφ₀_bdd : ∀ f : BddSupp, ∃ C : ℝ, ∀ g : E2 ≃ᵢ E2, |φ₀ (compIsom g f)| ≤ C := by
    intro f
    rcases f.2 with ⟨M, R, hM, hR⟩
    let R' := max R 1
    let M' := max M 0
    refine ⟨M' * (volume (Metric.ball (0 : E2) R')).toReal, fun g => ?_⟩
    let domB : BddSupp :=
      ⟨(Metric.ball (g 0) R').indicator (fun _ => M'),
        ⟨M', R' + ‖g 0‖, fun z => by
          by_cases hz : z ∈ Metric.ball (g 0) R'
          · rw [Set.indicator_of_mem hz, abs_of_nonneg (le_max_right M 0)]
          · rw [Set.indicator_of_notMem hz, abs_zero]
            exact le_max_right M 0,
        fun z hz => by
          have hnot : z ∉ Metric.ball (g 0) R' := by
            rw [Metric.mem_ball, not_lt]
            have htri : ‖z‖ - ‖g 0‖ ≤ dist z (g 0) := by
              have := norm_sub_norm_le z (g 0)
              rwa [← dist_eq_norm] at this
            linarith
          simp [hnot]⟩⟩
    have hdomB_L : domB ∈ L :=
      (measurable_const.indicator measurableSet_ball).aestronglyMeasurable
    have hdomB_val : φ₀ domB = M' * (volume (Metric.ball (0 : E2) R')).toReal := by
      have h1 := hφ₀_ext ⟨domB, hdomB_L⟩
      change φ₀ domB = ∫ x, (Metric.ball (g 0) R').indicator (fun _ => M') x at h1
      rw [h1, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
          Measure.real, mul_comm, Measure.addHaar_ball_center]
    have hle : ∀ z, |(compIsom g f).1 z| ≤ domB.1 z := by
      intro z
      change |f.1 (g.symm z)| ≤ (Metric.ball (g 0) R').indicator (fun _ => M') z
      by_cases hz : z ∈ Metric.ball (g 0) R'
      · rw [Set.indicator_of_mem hz]
        exact le_trans (hM _) (le_max_left _ _)
      · rw [Set.indicator_of_notMem hz]
        have hge : R ≤ ‖g.symm z‖ := by
          rw [Metric.mem_ball, not_lt] at hz
          have hdist : ‖g.symm z‖ = dist z (g 0) := by
            have h1 : dist (g.symm z) 0 = dist (g (g.symm z)) (g 0) := (g.dist_eq _ _).symm
            simpa [dist_zero_right] using h1
          rw [hdist]
          exact le_trans (le_max_left _ _) hz
        rw [hR _ hge, abs_zero]
    rw [abs_le]
    constructor
    · have hneg := hφ₀_mono (-domB) (compIsom g f) fun z => (abs_le.mp (hle z)).1
      rw [map_neg, hdomB_val] at hneg
      exact hneg
    · have hpos := hφ₀_mono (compIsom g f) domB fun z => (abs_le.mp (hle z)).2
      rwa [hdomB_val] at hpos
  let rm := isomRightMean
  let orbit : BddSupp → BddFun (E2 ≃ᵢ E2) := fun f =>
    ⟨fun g => φ₀ (compIsom g f), hφ₀_bdd f⟩
  let φ : BddSupp → ℝ := fun f => rm.val (orbit f)
  have hφ_add : ∀ f₁ f₂ : BddSupp, φ (f₁ + f₂) = φ f₁ + φ f₂ := by
    intro f₁ f₂
    have h : orbit (f₁ + f₂) = orbit f₁ + orbit f₂ := by
      ext g
      change φ₀ (compIsom g (f₁ + f₂)) = φ₀ (compIsom g f₁) + φ₀ (compIsom g f₂)
      have hc : compIsom g (f₁ + f₂) = compIsom g f₁ + compIsom g f₂ := by ext x; rfl
      rw [hc, map_add]
    change rm.val (orbit (f₁ + f₂)) = rm.val (orbit f₁) + rm.val (orbit f₂)
    rw [h, map_add]
  have hφ_zero : φ 0 = 0 := by
    have h : orbit 0 = 0 := by
      ext g
      change φ₀ (compIsom g 0) = 0
      have hc : compIsom g 0 = 0 := by ext x; rfl
      rw [hc, map_zero]
    change rm.val (orbit 0) = 0
    rw [h, map_zero]
  have hφ_nonneg : ∀ f : BddSupp, (∀ x, 0 ≤ f.1 x) → 0 ≤ φ f := fun f hf =>
    rm.nonneg (orbit f) fun g => hφ₀_pos (compIsom g f) fun x => hf (g.symm x)
  have hφ_mono : ∀ f₁ f₂ : BddSupp, (∀ x, f₁.1 x ≤ f₂.1 x) → φ f₁ ≤ φ f₂ := by
    intro f₁ f₂ hle
    have h1 := hφ_nonneg (f₂ - f₁) fun x => sub_nonneg.mpr (hle x)
    have h2 : φ f₁ + φ (f₂ - f₁) = φ f₂ := by
      rw [← hφ_add, add_sub_cancel]
    linarith
  have hφ_inv : ∀ (g : E2 ≃ᵢ E2) (f : BddSupp), φ (compIsom g f) = φ f := by
    intro g f
    have h : orbit (compIsom g f) = bddRightShift (orbit f) g := by
      ext h'
      change φ₀ (compIsom h' (compIsom g f)) = φ₀ (compIsom (h' * g) f)
      have hc : compIsom h' (compIsom g f) = compIsom (h' * g) f := by
        ext x
        rfl
      rw [hc]
    change rm.val (orbit (compIsom g f)) = rm.val (orbit f)
    rw [h, rm.right_inv]
  have hφ_ext : ∀ f : BddSupp, f ∈ L → φ f = ∫ x, f.1 x := by
    intro f hfL
    have horb : orbit f = bddConst (E2 ≃ᵢ E2) (∫ x, f.1 x) := by
      ext g
      change φ₀ (compIsom g f) = ∫ x, f.1 x
      have hmp : MeasurePreserving g.symm.toHomeomorph.toMeasurableEquiv volume volume :=
        isometryEquiv_measurePreserving g.symm
      have hgL : compIsom g f ∈ L := hfL.comp_measurePreserving hmp
      have h1 := hφ₀_ext ⟨compIsom g f, hgL⟩
      change φ₀ (compIsom g f) = ∫ x, f.1 (g.symm.toHomeomorph.toMeasurableEquiv x) at h1
      rw [h1]
      exact hmp.integral_comp' f.1
    change rm.val (orbit f) = ∫ x, f.1 x
    rw [horb, rm.const_eq]
  -- Define `indBall A R` and `μ A := ⨆ R : ℕ, ENNReal.ofReal (φ (indBall A R))`
  let indBall : Set E2 → ℕ → BddSupp := fun A R =>
    ⟨(A ∩ Metric.ball (0 : E2) (R : ℝ)).indicator (fun _ => (1 : ℝ)),
      ⟨1, (R : ℝ), fun x => by
        by_cases hx : x ∈ A ∩ Metric.ball (0 : E2) (R : ℝ) <;> simp [hx],
      fun x hx => by
        have hnot : x ∉ A ∩ Metric.ball (0 : E2) (R : ℝ) := fun h => by
          have := h.2
          rw [Metric.mem_ball, dist_zero_right] at this
          linarith
        simp [hnot]⟩⟩
  let μ : Set E2 → ENNReal := fun A => ⨆ R : ℕ, ENNReal.ofReal (φ (indBall A R))
  have hind_nonneg : ∀ A R, 0 ≤ φ (indBall A R) := fun A R =>
    hφ_nonneg _ fun x => by
      by_cases hx : x ∈ A ∩ Metric.ball (0 : E2) (R : ℝ) <;> simp [indBall, hx]
  have hind_mono : ∀ A, Monotone (fun R : ℕ => ENNReal.ofReal (φ (indBall A R))) := by
    intro A R₁ R₂ hR
    refine ENNReal.ofReal_le_ofReal (hφ_mono _ _ fun x => ?_)
    by_cases hx1 : x ∈ A ∩ Metric.ball (0 : E2) (R₁ : ℝ)
    · have hx2 : x ∈ A ∩ Metric.ball (0 : E2) (R₂ : ℝ) :=
        ⟨hx1.1, Metric.ball_subset_ball (by exact_mod_cast hR) hx1.2⟩
      simp [indBall, hx1, hx2]
    · by_cases hx2 : x ∈ A ∩ Metric.ball (0 : E2) (R₂ : ℝ) <;> simp [indBall, hx1, hx2]
  refine ⟨μ, ?_, ?_, ?_, ?_⟩
  · -- `μ ∅ = 0`
    have h0 : ∀ R : ℕ, indBall ∅ R = 0 := fun R => by ext x; simp [indBall]
    simp [μ, h0, hφ_zero]
  · -- Finite additivity
    intro A B hdisj
    have hadd : ∀ R : ℕ,
        ENNReal.ofReal (φ (indBall (A ∪ B) R)) =
          ENNReal.ofReal (φ (indBall A R)) + ENNReal.ofReal (φ (indBall B R)) := by
      intro R
      rw [← ENNReal.ofReal_add (hind_nonneg A R) (hind_nonneg B R), ← hφ_add]
      congr 2
      ext x
      change ((A ∪ B) ∩ Metric.ball (0 : E2) (R : ℝ)).indicator (fun _ => (1 : ℝ)) x =
        (A ∩ Metric.ball (0 : E2) (R : ℝ)).indicator (fun _ => (1 : ℝ)) x +
        (B ∩ Metric.ball (0 : E2) (R : ℝ)).indicator (fun _ => (1 : ℝ)) x
      by_cases hball : x ∈ Metric.ball (0 : E2) (R : ℝ)
      · by_cases hA : x ∈ A
        · have hnotB : x ∉ B := Set.disjoint_left.mp hdisj hA
          simp [hball, hA, hnotB]
        · by_cases hB : x ∈ B <;> simp [hball, hA, hB]
      · simp [hball]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun R => ?_
      rw [hadd R]
      exact add_le_add (le_iSup (fun r => ENNReal.ofReal (φ (indBall A r))) R)
        (le_iSup (fun r => ENNReal.ofReal (φ (indBall B r))) R)
    · rw [ENNReal.iSup_add]
      refine iSup_le fun R₁ => ?_
      rw [ENNReal.add_iSup]
      refine iSup_le fun R₂ => ?_
      let R := max R₁ R₂
      calc
        ENNReal.ofReal (φ (indBall A R₁)) + ENNReal.ofReal (φ (indBall B R₂))
            ≤ ENNReal.ofReal (φ (indBall A R)) + ENNReal.ofReal (φ (indBall B R)) :=
              add_le_add (hind_mono A (le_max_left _ _)) (hind_mono B (le_max_right _ _))
        _ = ENNReal.ofReal (φ (indBall (A ∪ B) R)) := (hadd R).symm
        _ ≤ μ (A ∪ B) := le_iSup (fun r => ENNReal.ofReal (φ (indBall (A ∪ B) r))) R
  · -- Isometry invariance
    have hle : ∀ (g : E2 ≃ᵢ E2) (A : Set E2), μ A ≤ μ (g '' A) := by
      intro g A
      refine iSup_le fun R => ?_
      obtain ⟨R', hR'⟩ := exists_nat_ge ((R : ℝ) + ‖g 0‖)
      have hsub : ∀ x, (compIsom g (indBall A R)).1 x ≤ (indBall (g '' A) R').1 x := by
        intro x
        by_cases hx : g.symm x ∈ A ∩ Metric.ball (0 : E2) (R : ℝ)
        · have hxA : x ∈ g '' A := ⟨g.symm x, hx.1, g.apply_symm_apply x⟩
          have hxB : x ∈ Metric.ball (0 : E2) (R' : ℝ) := by
            rw [Metric.mem_ball, dist_zero_right]
            have h1 : dist (g.symm x) 0 < (R : ℝ) := by simpa [Metric.mem_ball] using hx.2
            have h2 : dist x (g 0) < (R : ℝ) := by
              rw [← g.apply_symm_apply x, g.dist_eq]
              exact h1
            have h3 : ‖x‖ ≤ dist x (g 0) + ‖g 0‖ := by
              have := dist_triangle x (g 0) 0
              simpa [dist_zero_right] using this
            linarith
          simp [compIsom, indBall, hx, hxA, hxB]
        · by_cases hx' : x ∈ (g '' A) ∩ Metric.ball (0 : E2) (R' : ℝ) <;>
            simp [compIsom, indBall, hx, hx']
      calc
        ENNReal.ofReal (φ (indBall A R))
            = ENNReal.ofReal (φ (compIsom g (indBall A R))) := by rw [hφ_inv]
        _ ≤ ENNReal.ofReal (φ (indBall (g '' A) R')) := ENNReal.ofReal_le_ofReal (hφ_mono _ _ hsub)
        _ ≤ μ (g '' A) := le_iSup (fun r => ENNReal.ofReal (φ (indBall (g '' A) r))) R'
    intro g A
    refine le_antisymm ?_ (hle g A)
    have h := hle g.symm (g '' A)
    have hinv : g.symm '' (g '' A) = A := by
      ext x
      simp [Set.mem_image]
    rwa [hinv] at h
  · -- Consistency with Lebesgue measure on all Lebesgue measurable (`NullMeasurableSet`) sets
    intro A hA
    have hterm : ∀ R : ℕ,
        ENNReal.ofReal (φ (indBall A R)) = volume (A ∩ Metric.ball (0 : E2) (R : ℝ)) := by
      intro R
      have hnm : NullMeasurableSet (A ∩ Metric.ball (0 : E2) (R : ℝ)) volume :=
        hA.inter measurableSet_ball.nullMeasurableSet
      have hindL : indBall A R ∈ L :=
        (aestronglyMeasurable_const (b := (1 : ℝ))).indicator₀ hnm
      rw [hφ_ext (indBall A R) hindL]
      change ENNReal.ofReal (∫ x, (A ∩ Metric.ball (0 : E2) (R : ℝ)).indicator (fun _ => (1 : ℝ)) x) =
        volume (A ∩ Metric.ball (0 : E2) (R : ℝ))
      have hfin : volume (A ∩ Metric.ball (0 : E2) (R : ℝ)) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_ball_lt_top)
      rw [integral_indicator₀ hnm, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
          ENNReal.ofReal_toReal hfin]
    simp_rw [μ, hterm]
    have hmono_set : Monotone (fun R : ℕ => A ∩ Metric.ball (0 : E2) (R : ℝ)) := fun R₁ R₂ hR =>
      Set.inter_subset_inter_right A (Metric.ball_subset_ball (by exact_mod_cast hR))
    rw [← hmono_set.measure_iUnion]
    congr 1
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨_, hxA, _⟩; exact hxA
    · intro hxA
      obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
      exact ⟨R, hxA, hR⟩

/-! ### Part 4: Disproof of Lebesgue's density theorem for every Banach measure on `E2` -/

private lemma banach_mono {μ : Set E2 → ENNReal} (hμ : IsBanachMeasure μ)
    {A B : Set E2} (hAB : A ⊆ B) : μ A ≤ μ B := by
  have hunion : B = A ∪ (B \ A) := (Set.union_sdiff_cancel hAB).symm
  rw [hunion, hμ.2.1 A (B \ A) disjoint_sdiff_self_right]
  exact le_self_add

private lemma banach_union_le {μ : Set E2 → ENNReal} (hμ : IsBanachMeasure μ)
    (A B : Set E2) : μ (A ∪ B) ≤ μ A + μ B := by
  have hunion : A ∪ B = A ∪ (B \ A) := (Set.union_sdiff_self).symm
  rw [hunion, hμ.2.1 A (B \ A) disjoint_sdiff_self_right]
  exact add_le_add le_rfl (banach_mono hμ Set.sdiff_subset)

private lemma exists_small_period_set :
    ∃ (A : Set E2) (v : ℕ → E2),
      (∀ n, ‖v n‖ < 1 / ((n : ℝ) + 1)) ∧
      (∀ n, (fun x => x + v n) '' A = Aᶜ) := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ E2
  let ι := Module.Basis.ofVectorSpaceIndex ℚ E2
  have hinf : Infinite ι := by
    by_contra hnot
    have : Finite ι := not_infinite_iff_finite.mp hnot
    have : Countable (ι → ℚ) := inferInstance
    have hcntE : Countable E2 := b.equivFun.toEquiv.countable_iff.mpr inferInstance
    have hinj : Function.Injective (fun r : ℝ => r • e0) := fun r₁ r₂ h => by
      have := congr_arg (fun x : E2 => x 0) h
      simpa [e0, EuclideanSpace.single_apply] using this
    have : Countable ℝ := hinj.countable
    exact not_countable (α := ℝ) inferInstance
  let k : ℕ ↪ ι := Infinite.natEmbedding ι
  let m : ℕ → ℕ := fun n => Nat.ceil (((n : ℝ) + 1) * ‖b (k n)‖) + 1
  let v : ℕ → E2 := fun n => ((m n : ℚ)⁻¹ : ℚ) • b (k n)
  let g : ι → ℚ := fun i => if h : ∃ n, k n = i then (m (Classical.choose h) : ℚ) else 0
  let f : E2 →ₗ[ℚ] ℚ := b.constr ℚ g
  have hfv : ∀ n : ℕ, f (v n) = 1 := by
    intro n
    have hgkn : g (k n) = (m n : ℚ) := by
      have hex : ∃ n', k n' = k n := ⟨n, rfl⟩
      simp only [g, hex, ↓reduceDIte]
      have heq : Classical.choose hex = n := k.injective (Classical.choose_spec hex)
      rw [heq]
    have hmpos : (m n : ℚ) ≠ 0 := by dsimp only [m]; positivity
    dsimp only [v]
    rw [map_smul, smul_eq_mul, Module.Basis.constr_basis, hgkn, inv_mul_cancel₀ hmpos]
  have hv_norm : ∀ n : ℕ, ‖v n‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hsmul : v n = (((m n : ℝ)⁻¹ : ℝ)) • b (k n) := by
      dsimp only [v]
      rw [← algebraMap_smul ℝ ((m n : ℚ)⁻¹) (b (k n))]
      simp
    rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (m n : ℝ)⁻¹)]
    rw [inv_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    have hceil : ((n : ℝ) + 1) * ‖b (k n)‖ ≤ (Nat.ceil (((n : ℝ) + 1) * ‖b (k n)‖) : ℝ) :=
      Nat.le_ceil _
    have hm : (m n : ℝ) = (Nat.ceil (((n : ℝ) + 1) * ‖b (k n)‖) : ℝ) + 1 := by
      dsimp only [m]; push_cast; rfl
    linarith
  refine ⟨{ x : E2 | Even ⌊f x⌋ }, v, hv_norm, fun n => ?_⟩
  ext y
  simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [map_add, hfv n, Int.floor_add_one, Int.even_add_one]
    exact not_not.mpr hx
  · intro hy
    refine ⟨y - v n, ?_, sub_add_cancel y (v n)⟩
    have h1 : f (y - v n) + 1 = f y := by rw [map_sub, hfv n, sub_add_cancel]
    have h2 : ⌊f y⌋ = ⌊f (y - v n)⌋ + 1 := by rw [← h1, Int.floor_add_one]
    rw [h2, Int.even_add_one] at hy
    exact not_not.mp hy

private lemma banach_ball_vol {μ : Set E2 → ENNReal} (hμ : IsBanachMeasure μ)
    (x : E2) (r : ℝ) (hr : 0 ≤ r) :
    μ (Metric.ball x r) = ENNReal.ofReal (r ^ 2) * volume (Metric.ball (0 : E2) 1) := by
  rw [hμ.2.2.2 _ measurableSet_ball.nullMeasurableSet, Measure.addHaar_ball volume x hr]
  simp

private lemma banach_ball_diff_vol {μ : Set E2 → ENNReal} (hμ : IsBanachMeasure μ)
    (x : E2) (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    μ (Metric.ball x r₂ \ Metric.ball x r₁) =
      (ENNReal.ofReal (r₂ ^ 2) - ENNReal.ofReal (r₁ ^ 2)) *
        volume (Metric.ball (0 : E2) 1) := by
  have hlt : volume (Metric.ball (0 : E2) 1) < ⊤ := measure_ball_lt_top
  rw [hμ.2.2.2 _ (measurableSet_ball.diff measurableSet_ball).nullMeasurableSet]
  rw [measure_sdiff (Metric.ball_subset_ball hle) measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne]
  rw [Measure.addHaar_ball volume x (le_trans hr₁ hle),
      Measure.addHaar_ball volume x hr₁]
  simp only [finrank_euclideanSpace_fin, ENNReal.sub_mul (fun _ _ => hlt.ne)]

private lemma banach_ball_step {μ : Set E2 → ENNReal} (hμ : IsBanachMeasure μ)
    {A : Set E2} {v : E2} (hAv : (fun y => y + v) '' A = Aᶜ)
    (x : E2) (ε : ℝ) (hvn : ‖v‖ < ε) :
    μ (Metric.ball x ε ∩ Aᶜ) ≤
      μ (Metric.ball x ε ∩ A) +
        (ENNReal.ofReal (ε ^ 2) - ENNReal.ofReal ((ε - ‖v‖) ^ 2)) *
          volume (Metric.ball (0 : E2) 1) ∧
    μ (Metric.ball x ε ∩ A) ≤
      μ (Metric.ball x ε ∩ Aᶜ) +
        (ENNReal.ofReal ((ε + ‖v‖) ^ 2) - ENNReal.ofReal (ε ^ 2)) *
          volume (Metric.ball (0 : E2) 1) := by
  set δ := ‖v‖
  have hδ0 : 0 ≤ δ := norm_nonneg v
  have htrans : ∀ S : Set E2, μ ((fun y => y + v) '' S) = μ S := fun S =>
    hμ.2.2.1 (IsometryEquiv.addRight v) S
  have hsub1 : Metric.ball x (ε - δ) ∩ Aᶜ ⊆ (fun y => y + v) '' (Metric.ball x ε ∩ A) := by
    rintro z ⟨hzB, hzA⟩
    rw [← hAv] at hzA
    rcases hzA with ⟨y, hyA, rfl⟩
    refine ⟨y, ⟨?_, hyA⟩, rfl⟩
    rw [Metric.mem_ball] at hzB ⊢
    have htri : dist y x ≤ dist y (y + v) + dist (y + v) x := dist_triangle y (y + v) x
    have hd : dist y (y + v) = δ := by simp [dist_eq_norm, δ]
    linarith
  have hsub2 : (fun y => y + v) '' (Metric.ball x ε ∩ A) ⊆ Metric.ball x (ε + δ) ∩ Aᶜ := by
    rintro z ⟨y, ⟨hyB, hyA⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball] at hyB ⊢
      have htri : dist (y + v) x ≤ dist (y + v) y + dist y x := dist_triangle (y + v) y x
      have hd : dist (y + v) y = δ := by simp [dist_eq_norm, δ]
      linarith
    · rw [← hAv]; exact ⟨y, hyA, rfl⟩
  constructor
  · have hcov :
        Metric.ball x ε ∩ Aᶜ ⊆
          (Metric.ball x (ε - δ) ∩ Aᶜ) ∪ (Metric.ball x ε \ Metric.ball x (ε - δ)) := by
      rintro z ⟨hzB, hzA⟩
      by_cases h : z ∈ Metric.ball x (ε - δ)
      · exact Or.inl ⟨h, hzA⟩
      · exact Or.inr ⟨hzB, h⟩
    calc
      μ (Metric.ball x ε ∩ Aᶜ)
          ≤ μ ((Metric.ball x (ε - δ) ∩ Aᶜ) ∪ (Metric.ball x ε \ Metric.ball x (ε - δ))) :=
            banach_mono hμ hcov
      _ ≤ μ (Metric.ball x (ε - δ) ∩ Aᶜ) + μ (Metric.ball x ε \ Metric.ball x (ε - δ)) :=
            banach_union_le hμ _ _
      _ ≤ μ ((fun y => y + v) '' (Metric.ball x ε ∩ A)) +
            μ (Metric.ball x ε \ Metric.ball x (ε - δ)) :=
            add_le_add (banach_mono hμ hsub1) le_rfl
      _ = μ (Metric.ball x ε ∩ A) +
            (ENNReal.ofReal (ε ^ 2) - ENNReal.ofReal ((ε - δ) ^ 2)) *
              volume (Metric.ball (0 : E2) 1) := by
            rw [htrans, banach_ball_diff_vol hμ x (ε - δ) ε (by linarith) (by linarith)]
  · have hcov :
        Metric.ball x (ε + δ) ∩ Aᶜ ⊆
          (Metric.ball x ε ∩ Aᶜ) ∪ (Metric.ball x (ε + δ) \ Metric.ball x ε) := by
      rintro z ⟨hzB, hzA⟩
      by_cases h : z ∈ Metric.ball x ε
      · exact Or.inl ⟨h, hzA⟩
      · exact Or.inr ⟨hzB, h⟩
    calc
      μ (Metric.ball x ε ∩ A)
          = μ ((fun y => y + v) '' (Metric.ball x ε ∩ A)) := (htrans _).symm
      _ ≤ μ (Metric.ball x (ε + δ) ∩ Aᶜ) := banach_mono hμ hsub2
      _ ≤ μ ((Metric.ball x ε ∩ Aᶜ) ∪ (Metric.ball x (ε + δ) \ Metric.ball x ε)) :=
            banach_mono hμ hcov
      _ ≤ μ (Metric.ball x ε ∩ Aᶜ) + μ (Metric.ball x (ε + δ) \ Metric.ball x ε) :=
            banach_union_le hμ _ _
      _ = μ (Metric.ball x ε ∩ Aᶜ) +
            (ENNReal.ofReal ((ε + δ) ^ 2) - ENNReal.ofReal (ε ^ 2)) *
              volume (Metric.ball (0 : E2) 1) := by
            rw [banach_ball_diff_vol hμ x ε (ε + δ) (by linarith) (by linarith)]

private lemma banach_ball_half {μ : Set E2 → ENNReal} (hμ : IsBanachMeasure μ)
    {A : Set E2} {v : ℕ → E2}
    (hv_norm : ∀ n, ‖v n‖ < 1 / ((n : ℝ) + 1))
    (hAv : ∀ n, (fun y => y + v n) '' A = Aᶜ)
    (x : E2) (ε : ℝ) (hε : 0 < ε) :
    μ (Metric.ball x ε ∩ A) / μ (Metric.ball x ε) = (2 : ENNReal)⁻¹ := by
  have hvol1_pos : 0 < volume (Metric.ball (0 : E2) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hvol1_lt_top : volume (Metric.ball (0 : E2) 1) < ⊤ := measure_ball_lt_top
  have hball_lt_top : μ (Metric.ball x ε) < ⊤ := by
    rw [banach_ball_vol hμ x ε (le_of_lt hε)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol1_lt_top
  have hv_tend : Filter.Tendsto (fun n : ℕ => ‖v n‖) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => le_of_lt (hv_norm n)) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have heq_ac : μ (Metric.ball x ε ∩ A) = μ (Metric.ball x ε ∩ Aᶜ) := by
    have h1 : μ (Metric.ball x ε ∩ Aᶜ) ≤ μ (Metric.ball x ε ∩ A) := by
      have hsub_tend : Filter.Tendsto
          (fun n : ℕ => ENNReal.ofReal (ε ^ 2) - ENNReal.ofReal ((ε - ‖v n‖) ^ 2))
          Filter.atTop (nhds 0) := by
        have hsq : Filter.Tendsto (fun n : ℕ => (ε - ‖v n‖) ^ 2) Filter.atTop (nhds (ε ^ 2)) := by
          simpa using (tendsto_const_nhds.sub hv_tend).pow 2
        have hof : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((ε - ‖v n‖) ^ 2))
            Filter.atTop (nhds (ENNReal.ofReal (ε ^ 2))) :=
          (ENNReal.continuous_ofReal.tendsto _).comp hsq
        have hsub := ENNReal.Tendsto.sub (tendsto_const_nhds (x := ENNReal.ofReal (ε ^ 2)))
          hof (Or.inl ENNReal.ofReal_ne_top)
        rwa [tsub_self] at hsub
      have ht1 : Filter.Tendsto
          (fun n : ℕ => μ (Metric.ball x ε ∩ A) +
            (ENNReal.ofReal (ε ^ 2) - ENNReal.ofReal ((ε - ‖v n‖) ^ 2)) *
              volume (Metric.ball (0 : E2) 1))
          Filter.atTop (nhds (μ (Metric.ball x ε ∩ A))) := by
        simpa using tendsto_const_nhds.add
          (ENNReal.Tendsto.mul_const hsub_tend (Or.inr hvol1_lt_top.ne))
      have hev : ∀ᶠ n : ℕ in Filter.atTop,
          μ (Metric.ball x ε ∩ Aᶜ) ≤ μ (Metric.ball x ε ∩ A) +
            (ENNReal.ofReal (ε ^ 2) - ENNReal.ofReal ((ε - ‖v n‖) ^ 2)) *
              volume (Metric.ball (0 : E2) 1) := by
        filter_upwards [(tendsto_order.mp hv_tend).2 ε hε] with n hn
        exact (banach_ball_step hμ (hAv n) x ε hn).1
      exact ge_of_tendsto ht1 hev
    have h2 : μ (Metric.ball x ε ∩ A) ≤ μ (Metric.ball x ε ∩ Aᶜ) := by
      have hsub_tend : Filter.Tendsto
          (fun n : ℕ => ENNReal.ofReal ((ε + ‖v n‖) ^ 2) - ENNReal.ofReal (ε ^ 2))
          Filter.atTop (nhds 0) := by
        have hsq : Filter.Tendsto (fun n : ℕ => (ε + ‖v n‖) ^ 2) Filter.atTop (nhds (ε ^ 2)) := by
          simpa using (tendsto_const_nhds.add hv_tend).pow 2
        have hof : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((ε + ‖v n‖) ^ 2))
            Filter.atTop (nhds (ENNReal.ofReal (ε ^ 2))) :=
          (ENNReal.continuous_ofReal.tendsto _).comp hsq
        have hsub := ENNReal.Tendsto.sub hof
          (tendsto_const_nhds (x := ENNReal.ofReal (ε ^ 2))) (Or.inr ENNReal.ofReal_ne_top)
        rwa [tsub_self] at hsub
      have ht2 : Filter.Tendsto
          (fun n : ℕ => μ (Metric.ball x ε ∩ Aᶜ) +
            (ENNReal.ofReal ((ε + ‖v n‖) ^ 2) - ENNReal.ofReal (ε ^ 2)) *
              volume (Metric.ball (0 : E2) 1))
          Filter.atTop (nhds (μ (Metric.ball x ε ∩ Aᶜ))) := by
        simpa using tendsto_const_nhds.add
          (ENNReal.Tendsto.mul_const hsub_tend (Or.inr hvol1_lt_top.ne))
      have hev : ∀ᶠ n : ℕ in Filter.atTop,
          μ (Metric.ball x ε ∩ A) ≤ μ (Metric.ball x ε ∩ Aᶜ) +
            (ENNReal.ofReal ((ε + ‖v n‖) ^ 2) - ENNReal.ofReal (ε ^ 2)) *
              volume (Metric.ball (0 : E2) 1) := by
        filter_upwards [(tendsto_order.mp hv_tend).2 ε hε] with n hn
        exact (banach_ball_step hμ (hAv n) x ε hn).2
      exact ge_of_tendsto ht2 hev
    exact le_antisymm h2 h1
  have hsum : μ (Metric.ball x ε ∩ A) + μ (Metric.ball x ε ∩ Aᶜ) = μ (Metric.ball x ε) := by
    rw [← hμ.2.1 _ _ (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
      disjoint_compl_right)]
    congr 1
    ext y
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  rw [← heq_ac, ← two_mul] at hsum
  have hball_ne0 : μ (Metric.ball x ε) ≠ 0 := by
    rw [banach_ball_vol hμ x ε (le_of_lt hε)]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne' hvol1_pos.ne'
  have hball_ne_top : μ (Metric.ball x ε) ≠ ⊤ := hball_lt_top.ne
  rw [ENNReal.div_eq_inv_mul]
  have h2 : (2 : ENNReal) * ((μ (Metric.ball x ε))⁻¹ * μ (Metric.ball x ε ∩ A)) = 1 := by
    rw [mul_left_comm, hsum, ENNReal.inv_mul_cancel hball_ne0 hball_ne_top]
  calc
    (μ (Metric.ball x ε))⁻¹ * μ (Metric.ball x ε ∩ A)
        = (2 : ENNReal)⁻¹ * ((2 : ENNReal) * ((μ (Metric.ball x ε))⁻¹ * μ (Metric.ball x ε ∩ A))) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = (2 : ENNReal)⁻¹ := by rw [h2, mul_one]

private lemma banach_density_fails (μ : Set E2 → ENNReal) (hμ : IsBanachMeasure μ) :
    ¬ ∀ A : Set E2, μ { x | ¬ (HasDensity μ A x 0 ∨ HasDensity μ A x 1) } = 0 := by
  intro hdens
  obtain ⟨A, v, hv_norm, hAv⟩ := exists_small_period_set
  have huniv : { x : E2 | ¬ (HasDensity μ A x 0 ∨ HasDensity μ A x 1) } = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, not_or]
    have ht : HasDensity μ A x (2 : ENNReal)⁻¹ := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (banach_ball_half hμ hv_norm hAv x ε hε).symm
    have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot :=
      nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))
    constructor
    · intro h0
      have heq := tendsto_nhds_unique ht h0
      have h1 : (2 : ENNReal)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by norm_num)
      exact h1 heq
    · intro h1
      have heq := tendsto_nhds_unique ht h1
      have h2 : (2 : ENNReal) * (2 : ENNReal)⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
      rw [heq, mul_one] at h2
      norm_num at h2
  have hzero := hdens A
  rw [huniv] at hzero
  have hpos : 0 < μ Set.univ := by
    calc
      (0 : ENNReal) < volume (Metric.ball (0 : E2) 1) :=
        Metric.measure_ball_pos volume 0 zero_lt_one
      _ = μ (Metric.ball (0 : E2) 1) := (hμ.2.2.2 _ measurableSet_ball.nullMeasurableSet).symm
      _ ≤ μ Set.univ := banach_mono hμ (Set.subset_univ _)
  exact hpos.ne' hzero

end MO337847Proof

open MO337847Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337847.main) := by
  intro hmain
  obtain ⟨μ, hμ⟩ := exists_banach_measure
  exact banach_density_fails μ hμ (hmain μ hμ)
