import OMAStatements.S_mo_206638

open OMA.S_mo_206638
open scoped Matrix ComplexOrder

namespace OMA.P206638

noncomputable section

/-! ## Milnor's construction: algebra -/

section Alg

variable {H : Type}

lemma weight_mk (p : MilnorRaw H) (i : ℕ) :
    milnorWeight i (Quotient.mk (milnorRawSetoid H) p) = p.weight i := rfl

lemma coordOpt_mk (p : MilnorRaw H) (i : ℕ) :
    milnorCoordOpt i (Quotient.mk (milnorRawSetoid H) p) =
      if p.weight i ≠ 0 then some (p.coord i) else none := rfl

lemma weight_nonneg (i : ℕ) (e : MilnorE H) : 0 ≤ milnorWeight i e := by
  induction e using Quotient.ind with
  | _ p => exact p.nonneg i

lemma exists_pos_weight (e : MilnorE H) : ∃ i, 0 < milnorWeight i e := by
  induction e using Quotient.ind with
  | _ p =>
    by_contra hcon
    push_neg at hcon
    have h0 : p.weight = 0 := by
      ext i
      exact le_antisymm (hcon i) (p.nonneg i)
    have h1 := p.sum_one
    rw [h0, Finsupp.sum_zero_index] at h1
    exact zero_ne_one h1

/-- The `k`-th coordinate, with junk value `1` where `t_k = 0`. -/
def coordD [One H] (k : ℕ) (e : MilnorE H) : H := (milnorCoordOpt k e).getD 1

/-- The open set `{t_k > 0}`. -/
def supp (k : ℕ) : Set (MilnorE H) := {e | 0 < milnorWeight k e}

lemma coordOpt_of_pos [One H] {k : ℕ} {e : MilnorE H} (he : 0 < milnorWeight k e) :
    milnorCoordOpt k e = some (coordD k e) := by
  induction e using Quotient.ind with
  | _ p =>
    have hp : p.weight k ≠ 0 := ne_of_gt he
    simp [coordD, coordOpt_mk, hp]

lemma coordOpt_of_not_pos {k : ℕ} {e : MilnorE H} (he : ¬ 0 < milnorWeight k e) :
    milnorCoordOpt k e = none := by
  induction e using Quotient.ind with
  | _ p =>
    have hp : p.weight k = 0 := le_antisymm (not_lt.mp he) (p.nonneg k)
    simp [coordOpt_mk, hp]

lemma of_coordOpt_eq_some [One H] {k : ℕ} {e : MilnorE H} {h : H}
    (hh : milnorCoordOpt k e = some h) : 0 < milnorWeight k e ∧ coordD k e = h := by
  by_cases he : 0 < milnorWeight k e
  · refine ⟨he, ?_⟩
    rw [coordOpt_of_pos he] at hh
    exact Option.some_injective _ hh
  · rw [coordOpt_of_not_pos he] at hh
    exact absurd hh (by simp)

lemma coordOpt_eq_some_iff [One H] {k : ℕ} {e : MilnorE H} {h : H} :
    milnorCoordOpt k e = some h ↔ 0 < milnorWeight k e ∧ coordD k e = h :=
  ⟨of_coordOpt_eq_some, fun ⟨he, hD⟩ => by rw [coordOpt_of_pos he, hD]⟩

variable [Group H]

lemma act_mk (h : H) (p : MilnorRaw H) :
    milnorAct h (Quotient.mk (milnorRawSetoid H) p) =
      Quotient.mk (milnorRawSetoid H) ⟨p.weight, p.nonneg, p.sum_one, fun i => h * p.coord i⟩ :=
  rfl

lemma weight_act (h : H) (e : MilnorE H) (i : ℕ) :
    milnorWeight i (milnorAct h e) = milnorWeight i e := by
  induction e using Quotient.ind with
  | _ p => rfl

lemma coordOpt_act (h : H) (e : MilnorE H) (i : ℕ) :
    milnorCoordOpt i (milnorAct h e) = (milnorCoordOpt i e).map (h * ·) := by
  induction e using Quotient.ind with
  | _ p =>
    rw [act_mk, coordOpt_mk, coordOpt_mk]
    split_ifs <;> rfl

lemma coordD_act {k : ℕ} {e : MilnorE H} (he : 0 < milnorWeight k e) (h : H) :
    coordD k (milnorAct h e) = h * coordD k e := by
  have he' : 0 < milnorWeight k (milnorAct h e) := by rwa [weight_act]
  have h1 := coordOpt_of_pos he'
  rw [coordOpt_act, coordOpt_of_pos he, Option.map_some] at h1
  exact (Option.some_injective _ h1).symm

lemma act_one (e : MilnorE H) : milnorAct 1 e = e := by
  induction e using Quotient.ind with
  | _ p => exact Quotient.sound ⟨rfl, fun i _ => one_mul _⟩

lemma act_mul (h k : H) (e : MilnorE H) : milnorAct (h * k) e = milnorAct h (milnorAct k e) := by
  induction e using Quotient.ind with
  | _ p => exact Quotient.sound ⟨rfl, fun i _ => mul_assoc _ _ _⟩

lemma act_inv_act (h : H) (e : MilnorE H) : milnorAct h⁻¹ (milnorAct h e) = e := by
  rw [← act_mul, inv_mul_cancel, act_one]

lemma act_act_inv (h : H) (e : MilnorE H) : milnorAct h (milnorAct h⁻¹ e) = e := by
  rw [← act_mul, mul_inv_cancel, act_one]

lemma act_free {h h' : H} {e : MilnorE H} (hh : milnorAct h e = milnorAct h' e) : h = h' := by
  obtain ⟨i, hi⟩ := exists_pos_weight e
  have h1 := congrArg (milnorCoordOpt i) hh
  rw [coordOpt_act, coordOpt_act, coordOpt_of_pos hi, Option.map_some, Option.map_some] at h1
  exact mul_right_cancel (Option.some_injective _ h1)

lemma qE_eq_iff {e₁ e₂ : MilnorE H} :
    Quotient.mk (milnorBaseSetoid H) e₁ = Quotient.mk (milnorBaseSetoid H) e₂ ↔
      ∃ h : H, milnorAct h e₁ = e₂ :=
  Quotient.eq

lemma qE_act (h : H) (e : MilnorE H) :
    Quotient.mk (milnorBaseSetoid H) (milnorAct h e) = Quotient.mk (milnorBaseSetoid H) e :=
  Quotient.sound ⟨h⁻¹, act_inv_act h e⟩

section EMap

variable {G : Type} [Group G]

lemma weight_EMap (ρ : G →* H) (e : MilnorE G) (i : ℕ) :
    milnorWeight i (milnorEMap ρ e) = milnorWeight i e := by
  induction e using Quotient.ind with
  | _ p => rfl

lemma coordOpt_EMap (ρ : G →* H) (e : MilnorE G) (i : ℕ) :
    milnorCoordOpt i (milnorEMap ρ e) = (milnorCoordOpt i e).map ρ := by
  induction e using Quotient.ind with
  | _ p =>
    change (if p.weight i ≠ 0 then some (ρ (p.coord i)) else none) =
      (if p.weight i ≠ 0 then some (p.coord i) else none).map ρ
    split_ifs <;> rfl

lemma coordD_EMap (ρ : G →* H) {k : ℕ} {e : MilnorE G} (he : 0 < milnorWeight k e) :
    coordD k (milnorEMap ρ e) = ρ (coordD k e) := by
  have he' : 0 < milnorWeight k (milnorEMap ρ e) := by rwa [weight_EMap]
  have h1 := coordOpt_of_pos he'
  rw [coordOpt_EMap, coordOpt_of_pos he, Option.map_some] at h1
  exact (Option.some_injective _ h1).symm

lemma EMap_act (ρ : G →* H) (g : G) (e : MilnorE G) :
    milnorEMap ρ (milnorAct g e) = milnorAct (ρ g) (milnorEMap ρ e) := by
  induction e using Quotient.ind with
  | _ p => exact Quotient.sound ⟨rfl, fun i _ => map_mul ρ _ _⟩

lemma BMap_mk (ρ : G →* H) (e : MilnorE G) :
    milnorBMap ρ (Quotient.mk (milnorBaseSetoid G) e) =
      Quotient.mk (milnorBaseSetoid H) (milnorEMap ρ e) := rfl

end EMap

/-- The weight `t_k` on `BH`. -/
def bWeight (k : ℕ) (b : MilnorB H) : ℝ :=
  Quotient.lift (s := milnorBaseSetoid H) (milnorWeight k)
    (fun _ _ ⟨h, hh⟩ => by rw [← hh, weight_act]) b

/-- The open set `U_k = {t_k > 0} ⊆ BH`. -/
def bSupp (k : ℕ) : Set (MilnorB H) := {b | 0 < bWeight k b}

lemma bWeight_mk (k : ℕ) (e : MilnorE H) :
    bWeight k (Quotient.mk (milnorBaseSetoid H) e) = milnorWeight k e := rfl

lemma bWeight_BMap {G : Type} [Group G] (ρ : G →* H) (k : ℕ) (b : MilnorB G) :
    bWeight k (milnorBMap ρ b) = bWeight k b := by
  induction b using Quotient.ind with
  | _ e => exact weight_EMap ρ e k

lemma exists_bSupp (b : MilnorB H) : ∃ k, b ∈ bSupp k := by
  induction b using Quotient.ind with
  | _ e => exact exists_pos_weight e

/-- Normalisation at `k`: `e ↦ x_k(e)⁻¹ · e`. -/
def normK (k : ℕ) (e : MilnorE H) : MilnorE H := milnorAct (coordD k e)⁻¹ e

lemma qE_normK (k : ℕ) (e : MilnorE H) :
    Quotient.mk (milnorBaseSetoid H) (normK k e) = Quotient.mk (milnorBaseSetoid H) e :=
  qE_act _ e

lemma weight_normK (k i : ℕ) (e : MilnorE H) : milnorWeight i (normK k e) = milnorWeight i e :=
  weight_act _ _ _

lemma coordD_normK {k : ℕ} {e : MilnorE H} (he : 0 < milnorWeight k e) :
    coordD k (normK k e) = 1 := by
  rw [normK, coordD_act he, inv_mul_cancel]

lemma normK_act {k : ℕ} {e : MilnorE H} (he : 0 < milnorWeight k e) (h : H) :
    normK k (milnorAct h e) = normK k e := by
  rw [normK, normK, coordD_act he, ← act_mul, mul_inv_rev, inv_mul_cancel_right]

lemma normK_eq_of_qE {k : ℕ} {e₁ e₂ : MilnorE H} (he : 0 < milnorWeight k e₁)
    (h : Quotient.mk (milnorBaseSetoid H) e₁ = Quotient.mk (milnorBaseSetoid H) e₂) :
    normK k e₁ = normK k e₂ := by
  obtain ⟨g, rfl⟩ := qE_eq_iff.mp h
  exact (normK_act he g).symm

lemma normK_normK {k : ℕ} {e : MilnorE H} (he : 0 < milnorWeight k e) :
    normK k (normK k e) = normK k e :=
  normK_act he _

lemma EMap_normK {G : Type} [Group G] (ρ : G →* H) {k : ℕ} {e : MilnorE G}
    (he : 0 < milnorWeight k e) : milnorEMap ρ (normK k e) = normK k (milnorEMap ρ e) := by
  rw [normK, normK, EMap_act, coordD_EMap ρ he, map_inv]

/-- A representative of a point of `BH`. -/
def outB (b : MilnorB H) : MilnorE H := @Quotient.out _ (milnorBaseSetoid H) b

lemma qE_outB (b : MilnorB H) : Quotient.mk (milnorBaseSetoid H) (outB b) = b :=
  @Quotient.out_eq _ (milnorBaseSetoid H) b

lemma weight_outB (k : ℕ) (b : MilnorB H) : milnorWeight k (outB b) = bWeight k b := by
  conv_rhs => rw [← qE_outB b]
  rfl

/-- The canonical section of `EH → BH` over `U_k`. -/
def secK (k : ℕ) (b : MilnorB H) : MilnorE H := normK k (outB b)

lemma qE_secK (k : ℕ) (b : MilnorB H) : Quotient.mk (milnorBaseSetoid H) (secK k b) = b := by
  rw [secK, qE_normK, qE_outB]

lemma weight_secK (k i : ℕ) (b : MilnorB H) : milnorWeight i (secK k b) = bWeight i b := by
  rw [secK, weight_normK, weight_outB]

lemma secK_mk {k : ℕ} {e : MilnorE H} (he : 0 < milnorWeight k e) :
    secK k (Quotient.mk (milnorBaseSetoid H) e) = normK k e := by
  unfold secK
  refine normK_eq_of_qE ?_ (qE_outB _)
  have hw := weight_outB k (Quotient.mk (milnorBaseSetoid H) e : MilnorB H)
  rw [hw]
  exact he

lemma coordD_secK {k : ℕ} {b : MilnorB H} (hb : b ∈ bSupp k) : coordD k (secK k b) = 1 := by
  unfold secK
  apply coordD_normK
  rw [weight_outB]
  exact hb

lemma normK_of_coordD_one {k : ℕ} {e : MilnorE H} (h : coordD k e = 1) : normK k e = e := by
  rw [normK, h, inv_one, act_one]

lemma secK_BMap {G : Type} [Group G] (ρ : G →* H) {k : ℕ} {b : MilnorB G} (hb : b ∈ bSupp k) :
    secK k (milnorBMap ρ b) = milnorEMap ρ (secK k b) := by
  have hpos : 0 < milnorWeight k (secK k b) := by rw [weight_secK]; exact hb
  conv_lhs => rw [← qE_secK k b]
  rw [BMap_mk, secK_mk (by rwa [weight_EMap]), ← EMap_normK ρ hpos,
    normK_of_coordD_one (coordD_secK hb)]

end Alg

end

end OMA.P206638

open OMA.S_mo_206638
open scoped Matrix ComplexOrder
open Topology

namespace OMA.P206638

noncomputable section

/-! ## General topology helper -/

lemma continuousOn_of_comp_quotient {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {q : X → Y} (hq : IsQuotientMap q) {V : Set Y} (hV : IsOpen V)
    {f : Y → Z} (h : ContinuousOn (f ∘ q) (q ⁻¹' V)) : ContinuousOn f V := by
  rw [continuousOn_open_iff hV]
  intro W hW
  rw [← hq.isOpen_preimage]
  have := (continuousOn_open_iff (hV.preimage hq.continuous)).mp h W hW
  simpa [Set.preimage_inter, Set.preimage_comp] using this

/-! ## Milnor's construction: topology -/

section Top

variable {H : Type} [TopologicalSpace H]

lemma continuous_weight (i : ℕ) : Continuous (milnorWeight (H := H) i) :=
  continuous_iff_le_induced.mpr (le_trans inf_le_left (iInf_le _ i))

lemma continuous_coordOpt (i : ℕ) : Continuous[_, optCoordTop H] (milnorCoordOpt (H := H) i) :=
  continuous_iff_le_induced.mpr (le_trans inf_le_right (iInf_le _ i))

lemma isOpen_coordSet (i : ℕ) {U : Set H} (hU : IsOpen U) :
    IsOpen {e : MilnorE H | ∃ h ∈ U, milnorCoordOpt i e = some h} := by
  letI := optCoordTop H
  have hs : IsOpen (some '' U) := Or.inr ⟨U, hU, rfl⟩
  have := (continuous_coordOpt (H := H) i).isOpen_preimage (some '' U) hs
  convert this using 1
  ext e
  simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨h, hh, he⟩; exact ⟨h, hh, he.symm⟩
  · rintro ⟨h, hh, he⟩; exact ⟨h, hh, he.symm⟩

lemma continuous_toE {Y : Type} [TopologicalSpace Y] {F : Y → MilnorE H}
    (hw : ∀ i, Continuous fun y => milnorWeight i (F y))
    (hc : ∀ i (U : Set H), IsOpen U → IsOpen {y | ∃ h ∈ U, milnorCoordOpt i (F y) = some h}) :
    Continuous F := by
  refine continuous_inf_rng.mpr ⟨continuous_iInf_rng.mpr fun i => ?_,
    continuous_iInf_rng.mpr fun i => ?_⟩
  · exact continuous_induced_rng.mpr (hw i)
  · refine continuous_induced_rng.mpr ?_
    rw [continuous_def]
    intro s hs
    rcases hs with rfl | ⟨U, hU, rfl⟩
    · exact isOpen_univ
    · convert hc i U hU using 1
      ext y
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h, hh, he⟩; exact ⟨h, hh, he.symm⟩
      · rintro ⟨h, hh, he⟩; exact ⟨h, hh, he.symm⟩

lemma isOpen_supp (k : ℕ) : IsOpen (supp (H := H) k) :=
  isOpen_lt continuous_const (continuous_weight k)

lemma continuousOn_coordD [One H] (k : ℕ) : ContinuousOn (coordD (H := H) k) (supp k) := by
  rw [continuousOn_open_iff (isOpen_supp k)]
  intro U hU
  convert isOpen_coordSet k hU using 1
  ext e
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, supp]
  constructor
  · rintro ⟨he, hU'⟩
    exact ⟨_, hU', coordOpt_of_pos he⟩
  · rintro ⟨h, hh, he⟩
    obtain ⟨hpos, hD⟩ := of_coordOpt_eq_some he
    exact ⟨hpos, hD ▸ hh⟩

lemma qE_isQuotientMap [Group H] :
    IsQuotientMap (Quotient.mk (milnorBaseSetoid H) : MilnorE H → MilnorB H) :=
  isQuotientMap_quotient_mk' (s := milnorBaseSetoid H)

variable [Group H]

lemma continuous_act [ContinuousMul H] (h : H) : Continuous (milnorAct (H := H) h) := by
  apply continuous_toE
  · intro i
    simp only [weight_act]
    exact continuous_weight i
  · intro i U hU
    convert isOpen_coordSet i (hU.preimage (continuous_const_mul h)) using 1
    ext e
    simp only [coordOpt_act, Set.mem_setOf_eq, Set.mem_preimage, Option.map_eq_some_iff]
    constructor
    · rintro ⟨x, hx, a, ha, rfl⟩; exact ⟨a, hx, ha⟩
    · rintro ⟨a, ha, he⟩; exact ⟨h * a, ha, a, he, rfl⟩

lemma isOpenQuotientMap_qE [ContinuousMul H] :
    IsOpenQuotientMap (Quotient.mk (milnorBaseSetoid H) : MilnorE H → MilnorB H) := by
  refine ⟨Quotient.mk_surjective, qE_isQuotientMap.continuous, ?_⟩
  intro V hV
  rw [← qE_isQuotientMap.isOpen_preimage]
  have : Quotient.mk (milnorBaseSetoid H) ⁻¹' (Quotient.mk (milnorBaseSetoid H) '' V) =
      ⋃ h : H, milnorAct h ⁻¹' V := by
    ext e
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨e', he', heq⟩
      obtain ⟨h, hh⟩ := qE_eq_iff.mp heq
      exact ⟨h⁻¹, by rw [← hh, act_inv_act]; exact he'⟩
    · rintro ⟨h, hh⟩
      exact ⟨_, hh, qE_act h e⟩
  rw [this]
  exact isOpen_iUnion fun h => hV.preimage (continuous_act h)

lemma continuous_bWeight [ContinuousMul H] (k : ℕ) : Continuous (bWeight (H := H) k) :=
  qE_isQuotientMap.continuous_iff.mpr (continuous_weight k)

lemma isOpen_bSupp [ContinuousMul H] (k : ℕ) : IsOpen (bSupp (H := H) k) :=
  isOpen_lt continuous_const (continuous_bWeight k)

lemma continuousOn_normK [IsTopologicalGroup H] (k : ℕ) :
    ContinuousOn (normK (H := H) k) (supp k) := by
  rw [continuousOn_iff_continuous_restrict]
  apply continuous_toE
  · intro i
    simp only [Set.restrict_apply, weight_normK]
    exact (continuous_weight i).comp continuous_subtype_val
  · intro i U hU
    have hf : ContinuousOn (fun e : MilnorE H => (coordD k e)⁻¹ * coordD i e)
        (supp k ∩ supp i) :=
      ((continuousOn_coordD k).mono Set.inter_subset_left).inv.mul
        ((continuousOn_coordD i).mono Set.inter_subset_right)
    have hW := hf.isOpen_inter_preimage ((isOpen_supp k).inter (isOpen_supp i)) hU
    convert hW.preimage continuous_subtype_val using 1
    ext ⟨e, he⟩
    simp only [Set.restrict_apply, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_inter_iff]
    rw [normK, coordOpt_act]
    constructor
    · rintro ⟨x, hx, hxe⟩
      rw [Option.map_eq_some_iff] at hxe
      obtain ⟨a, ha, rfl⟩ := hxe
      obtain ⟨hpos, hD⟩ := of_coordOpt_eq_some ha
      exact ⟨⟨he, hpos⟩, by rw [hD]; exact hx⟩
    · rintro ⟨⟨_, hpos⟩, hx⟩
      exact ⟨_, hx, by rw [coordOpt_of_pos hpos]; rfl⟩

lemma continuousOn_secK [IsTopologicalGroup H] (k : ℕ) :
    ContinuousOn (secK (H := H) k) (bSupp k) := by
  refine continuousOn_of_comp_quotient qE_isQuotientMap (isOpen_bSupp k) ?_
  refine (continuousOn_normK k).congr ?_
  intro e he
  exact secK_mk he

section Discrete

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]

lemma continuous_EMap (ρ : G →* H) : Continuous (milnorEMap ρ) := by
  apply continuous_toE
  · intro i
    simp only [weight_EMap]
    exact continuous_weight i
  · intro i U hU
    convert isOpen_coordSet i (isOpen_discrete (ρ ⁻¹' U)) using 1
    ext e
    simp only [coordOpt_EMap, Set.mem_setOf_eq, Set.mem_preimage, Option.map_eq_some_iff]
    constructor
    · rintro ⟨x, hx, a, ha, rfl⟩; exact ⟨a, hx, ha⟩
    · rintro ⟨a, ha, he⟩; exact ⟨ρ a, ha, a, he, rfl⟩

lemma continuous_BMap (ρ : G →* H) : Continuous (milnorBMap ρ) :=
  qE_isQuotientMap.continuous_iff.mpr (qE_isQuotientMap.continuous.comp (continuous_EMap ρ))

/-- A path of homomorphisms out of a discrete group gives a homotopy of classifying maps. -/
lemma homotopic_of_path (ρ : unitInterval → G →* H) (hρ : ∀ g, Continuous fun t => ρ t g) :
    Homotopic (milnorBMap (ρ 0)) (milnorBMap (ρ 1)) := by
  refine ⟨fun p => milnorBMap (ρ p.1) p.2, ?_, fun _ => rfl, fun _ => rfl⟩
  have hq : IsQuotientMap (Prod.map (id : unitInterval → unitInterval)
      (Quotient.mk (milnorBaseSetoid G) : MilnorE G → MilnorB G)) :=
    (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_qE).isQuotientMap
  refine hq.continuous_iff.mpr ?_
  have hE : Continuous fun p : unitInterval × MilnorE G => milnorEMap (ρ p.1) p.2 := by
    apply continuous_toE
    · intro i
      simp only [weight_EMap]
      exact (continuous_weight i).comp continuous_snd
    · intro i U hU
      have : {p : unitInterval × MilnorE G |
          ∃ h ∈ U, milnorCoordOpt i (milnorEMap (ρ p.1) p.2) = some h} =
          ⋃ g : G, ((fun t => ρ t g) ⁻¹' U) ×ˢ
            {e : MilnorE G | ∃ x ∈ ({g} : Set G), milnorCoordOpt i e = some x} := by
        ext ⟨t, e⟩
        simp only [Set.mem_setOf_eq, coordOpt_EMap, Option.map_eq_some_iff, Set.mem_iUnion,
          Set.mem_prod, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, hx, a, ha, rfl⟩; exact ⟨a, hx, a, rfl, ha⟩
        · rintro ⟨g, hg, _, rfl, he⟩; exact ⟨_, hg, _, he, rfl⟩
      rw [this]
      exact isOpen_iUnion fun g =>
        (hU.preimage (hρ g)).prod (isOpen_coordSet i (isOpen_discrete _))
  exact qE_isQuotientMap.continuous.comp hE

end Discrete

end Top

end

end OMA.P206638

open OMA.S_mo_206638
open scoped Matrix ComplexOrder
open Topology

namespace OMA.P206638

noncomputable section

/-! ## Associated bundles -/

section AssocAlg

variable {H : Type} [Group H] {n : ℕ} (ρ : H →* Matrix.GeneralLinearGroup (Fin n) ℂ)

/-- The matrix of `ρ h`. -/
abbrev mat (h : H) : Matrix (Fin n) (Fin n) ℂ := (ρ h : Matrix (Fin n) (Fin n) ℂ)

lemma mat_mul (h k : H) : mat ρ (h * k) = mat ρ h * mat ρ k := by
  simp [mat]

lemma mat_one : mat ρ 1 = 1 := by simp [mat]

lemma mat_inv_mulVec (h : H) (v : Fin n → ℂ) : mat ρ h⁻¹ *ᵥ (mat ρ h *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← mat_mul, inv_mul_cancel, mat_one, Matrix.one_mulVec]

lemma mat_mulVec_inv (h : H) (v : Fin n → ℂ) : mat ρ h *ᵥ (mat ρ h⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← mat_mul, mul_inv_cancel, mat_one, Matrix.one_mulVec]

lemma assocMk_eq_iff {e₁ e₂ : MilnorE H} {v₁ v₂ : Fin n → ℂ} :
    assocMk ρ e₁ v₁ = assocMk ρ e₂ v₂ ↔ ∃ h, milnorAct h e₁ = e₂ ∧ mat ρ h *ᵥ v₁ = v₂ :=
  Quotient.eq

lemma assocMk_act (h : H) (e : MilnorE H) (v : Fin n → ℂ) :
    assocMk ρ (milnorAct h e) (mat ρ h *ᵥ v) = assocMk ρ e v :=
  (Quotient.sound (s := assocSetoid ρ) ⟨h, rfl, rfl⟩).symm

lemma assocProj_mk (e : MilnorE H) (v : Fin n → ℂ) :
    assocProj ρ (assocMk ρ e v) = Quotient.mk (milnorBaseSetoid H) e := rfl

lemma assoc_ind {P : Assoc ρ → Prop} (h : ∀ e v, P (assocMk ρ e v)) (z : Assoc ρ) : P z := by
  induction z using Quotient.ind with
  | _ p => exact h p.1 p.2

/-- The chart over `U_k`: `[(e, v)] ↦ ([e], x_k(e)⁻¹ v)` (junk value `0` off `U_k`). -/
def trivFun (k : ℕ) : Assoc ρ → MilnorB H × (Fin n → ℂ) :=
  Quotient.lift (s := assocSetoid ρ)
    (fun p => (Quotient.mk (milnorBaseSetoid H) p.1,
      if 0 < milnorWeight k p.1 then mat ρ (coordD k p.1)⁻¹ *ᵥ p.2 else 0))
    (fun ⟨e₁, v₁⟩ ⟨e₂, v₂⟩ ⟨h, h1, h2⟩ => by
      simp only at h1 h2
      subst h1 h2
      refine Prod.ext (qE_act h e₁).symm ?_
      simp only [weight_act]
      split_ifs with hk
      · rw [coordD_act hk, Matrix.mulVec_mulVec, ← mat_mul, mul_inv_rev, inv_mul_cancel_right]
      · rfl)

lemma trivFun_mk (k : ℕ) (e : MilnorE H) (v : Fin n → ℂ) :
    trivFun ρ k (assocMk ρ e v) = (Quotient.mk (milnorBaseSetoid H) e,
      if 0 < milnorWeight k e then mat ρ (coordD k e)⁻¹ *ᵥ v else 0) := rfl

lemma trivFun_mk_pos {k : ℕ} {e : MilnorE H} (he : 0 < milnorWeight k e) (v : Fin n → ℂ) :
    trivFun ρ k (assocMk ρ e v) =
      (Quotient.mk (milnorBaseSetoid H) e, mat ρ (coordD k e)⁻¹ *ᵥ v) := by
  rw [trivFun_mk, if_pos he]

/-- The inverse chart `(b, w) ↦ [(s_k(b), w)]`. -/
def trivInv (k : ℕ) (p : MilnorB H × (Fin n → ℂ)) : Assoc ρ := assocMk ρ (secK k p.1) p.2

lemma trivInv_trivFun {k : ℕ} {e : MilnorE H} (he : 0 < milnorWeight k e) (v : Fin n → ℂ) :
    trivInv ρ k (trivFun ρ k (assocMk ρ e v)) = assocMk ρ e v := by
  rw [trivFun_mk_pos ρ he]
  show assocMk ρ (secK k (Quotient.mk (milnorBaseSetoid H) e)) (mat ρ (coordD k e)⁻¹ *ᵥ v) =
    assocMk ρ e v
  rw [secK_mk he, normK]
  exact assocMk_act ρ _ e v

lemma trivFun_trivInv {k : ℕ} {b : MilnorB H} (hb : b ∈ bSupp k) (w : Fin n → ℂ) :
    trivFun ρ k (trivInv ρ k (b, w)) = (b, w) := by
  have hpos : 0 < milnorWeight k (secK k b) := by rw [weight_secK]; exact hb
  show trivFun ρ k (assocMk ρ (secK k b) w) = (b, w)
  rw [trivFun_mk_pos ρ hpos, qE_secK, coordD_secK hb, inv_one, mat_one, Matrix.one_mulVec]
  rfl

end AssocAlg

section AssocTop

variable {H : Type} [Group H] [TopologicalSpace H] {n : ℕ}
  (ρ : H →* Matrix.GeneralLinearGroup (Fin n) ℂ)

lemma qA_isQuotientMap :
    IsQuotientMap (Quotient.mk (assocSetoid ρ) : MilnorE H × (Fin n → ℂ) → Assoc ρ) :=
  isQuotientMap_quotient_mk' (s := assocSetoid ρ)

lemma continuous_assocMk : Continuous fun p : MilnorE H × (Fin n → ℂ) => assocMk ρ p.1 p.2 :=
  (qA_isQuotientMap ρ).continuous

lemma continuous_assocProj : Continuous (assocProj ρ) :=
  (qA_isQuotientMap ρ).continuous_iff.mpr (qE_isQuotientMap.continuous.comp continuous_fst)

variable [IsTopologicalGroup H] (hρ : Continuous fun h => mat ρ h)
include hρ

lemma continuousOn_trivFun (k : ℕ) :
    ContinuousOn (trivFun ρ k) (assocProj ρ ⁻¹' bSupp k) := by
  refine continuousOn_of_comp_quotient (qA_isQuotientMap ρ)
    ((isOpen_bSupp k).preimage (continuous_assocProj ρ)) ?_
  have hc : ContinuousOn (fun p : MilnorE H × (Fin n → ℂ) => (coordD k p.1)⁻¹)
      {p | p.1 ∈ supp k} :=
    ((continuousOn_coordD k).comp continuous_fst.continuousOn (fun p hp => hp)).inv
  have hM : ContinuousOn (fun p : MilnorE H × (Fin n → ℂ) => mat ρ (coordD k p.1)⁻¹)
      {p | p.1 ∈ supp k} :=
    Continuous.comp_continuousOn (g := fun h => mat ρ h)
      (f := fun p : MilnorE H × (Fin n → ℂ) => (coordD k p.1)⁻¹) hρ hc
  have hV : ContinuousOn (fun p : MilnorE H × (Fin n → ℂ) => mat ρ (coordD k p.1)⁻¹ *ᵥ p.2)
      {p | p.1 ∈ supp k} :=
    Continuous.comp_continuousOn
      (g := fun q : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) => q.1 *ᵥ q.2)
      (f := fun p : MilnorE H × (Fin n → ℂ) => (mat ρ (coordD k p.1)⁻¹, p.2))
      (continuous_fst.matrix_mulVec continuous_snd) (hM.prodMk continuous_snd.continuousOn)
  have hF : ContinuousOn (fun p : MilnorE H × (Fin n → ℂ) =>
      (Quotient.mk (milnorBaseSetoid H) p.1, mat ρ (coordD k p.1)⁻¹ *ᵥ p.2))
      {p | p.1 ∈ supp k} :=
    ContinuousOn.prodMk (qE_isQuotientMap.continuous.comp continuous_fst).continuousOn hV
  have key : ContinuousOn (trivFun ρ k ∘ Quotient.mk (assocSetoid ρ)) {p | p.1 ∈ supp k} :=
    hF.congr (fun p hp => trivFun_mk_pos ρ hp p.2)
  exact key

omit hρ in
lemma continuousOn_trivInv (k : ℕ) : ContinuousOn (trivInv ρ k) (bSupp k ×ˢ Set.univ) := by
  have h1 : ContinuousOn (fun p : MilnorB H × (Fin n → ℂ) => (secK k p.1, p.2))
      (bSupp k ×ˢ Set.univ) :=
    ((continuousOn_secK k).comp continuous_fst.continuousOn (fun p hp => hp.1)).prodMk
      continuous_snd.continuousOn
  exact (continuous_assocMk ρ).comp_continuousOn h1

/-- The local trivialisation of `EH ×_H ℂⁿ` over `U_k`. -/
def triv (k : ℕ) : Bundle.Trivialization (Fin n → ℂ) (assocProj ρ) where
  toFun := trivFun ρ k
  invFun := trivInv ρ k
  source := assocProj ρ ⁻¹' bSupp k
  target := bSupp k ×ˢ Set.univ
  map_source' := by
    intro z hz
    induction z using Quotient.ind with
    | _ p => exact ⟨hz, trivial⟩
  map_target' := by
    rintro ⟨b, w⟩ ⟨hb, -⟩
    show Quotient.mk (milnorBaseSetoid H) (secK k b) ∈ bSupp k
    rw [qE_secK]
    exact hb
  left_inv' := by
    intro z hz
    induction z using Quotient.ind with
    | _ p => exact trivInv_trivFun ρ hz p.2
  right_inv' := by
    rintro ⟨b, w⟩ ⟨hb, -⟩
    exact trivFun_trivInv ρ hb w
  open_source := (isOpen_bSupp k).preimage (continuous_assocProj ρ)
  open_target := (isOpen_bSupp k).prod isOpen_univ
  continuousOn_toFun := continuousOn_trivFun ρ hρ k
  continuousOn_invFun := continuousOn_trivInv ρ k
  baseSet := bSupp k
  open_baseSet := isOpen_bSupp k
  source_eq := rfl
  target_eq := rfl
  proj_toFun := by
    intro z _
    induction z using Quotient.ind with
    | _ p => rfl

lemma triv_apply (k : ℕ) (z : Assoc ρ) : triv ρ hρ k z = trivFun ρ k z := rfl

theorem isComplexVectorBundle : IsComplexVectorBundle ρ := by
  intro b
  obtain ⟨k, hk⟩ := exists_bSupp b
  refine ⟨triv ρ hρ k, hk, fun e he => ?_⟩
  have : (fun v => (triv ρ hρ k (assocMk ρ e v)).2) = fun v => mat ρ (coordD k e)⁻¹ *ᵥ v := by
    funext v
    rw [triv_apply, trivFun_mk_pos ρ he]
  rw [this]
  exact (Matrix.mulVecLin (mat ρ (coordD k e)⁻¹)).isLinear

end AssocTop

theorem part_A (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] (n : ℕ)
    (ρ : Rep G n) : IsComplexVectorBundle ρ :=
  isComplexVectorBundle ρ continuous_of_discreteTopology

theorem part_B (n : ℕ) : IsComplexVectorBundle (unitaryStd n) :=
  isComplexVectorBundle (unitaryStd n) continuous_subtype_val

end

end OMA.P206638

open OMA.S_mo_206638
open scoped Matrix ComplexOrder
open Topology

namespace OMA.P206638

noncomputable section

/-! ## `U(n)` is path-connected -/

lemma circle_mem_unitary (c : Circle) : (c : ℂ) ∈ unitary ℂ := by
  rw [Unitary.mem_iff]
  have h : star (c : ℂ) * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]
    simp
  exact ⟨h, by rw [mul_comm]; exact h⟩

section L2

open scoped Matrix.Norms.L2Operator

lemma joined_one_aux {n : ℕ} [Nonempty (Fin n)] (u : unitary (Matrix (Fin n) (Fin n) ℂ)) :
    Joined 1 u := by
  have hS : (spectrum ℂ (u : Matrix (Fin n) (Fin n) ℂ)).Finite := Matrix.finite_spectrum _
  have hbad : {c : Circle | (c : ℂ) ∈ ({-1} ∪ (fun z : ℂ => -z) ⁻¹'
      spectrum ℂ (u : Matrix (Fin n) (Fin n) ℂ) : Set ℂ)}.Finite :=
    ((Set.finite_singleton _).union (hS.preimage neg_injective.injOn)).preimage
      Subtype.val_injective.injOn
  have hinf : (Circle.exp '' Set.Icc (0 : ℝ) 1).Infinite :=
    (Set.Icc_infinite zero_lt_one).image
      (Circle.exp_injOn_Icc (by linarith [Real.pi_gt_three]))
  obtain ⟨c, ⟨t, -, rfl⟩, hc⟩ := (hinf.diff hbad).nonempty
  set z : ℂ := (Circle.exp t : ℂ) with hzdef
  have hz1 : z ≠ -1 := fun h => hc (Or.inl h)
  have hz2 : -z ∉ spectrum ℂ (u : Matrix (Fin n) (Fin n) ℂ) := fun h => hc (Or.inr h)
  have hzu : z ∈ unitary ℂ := circle_mem_unitary _
  have hzz : star z * z = 1 := Unitary.star_mul_self_of_mem hzu
  let a : unitary (Matrix (Fin n) (Fin n) ℂ) :=
    ⟨z • 1, Unitary.smul_mem_of_mem hzu (Submonoid.one_mem _)⟩
  let w : unitary (Matrix (Fin n) (Fin n) ℂ) :=
    ⟨star z • (u : Matrix (Fin n) (Fin n) ℂ), Unitary.smul_mem_of_mem (Unitary.star_mem hzu) u.2⟩
  have hu : a * w = u := by
    apply Subtype.ext
    show (z • (1 : Matrix (Fin n) (Fin n) ℂ)) * (star z • (u : Matrix (Fin n) (Fin n) ℂ)) = u
    rw [smul_mul_smul_comm, one_mul, mul_comm, hzz, one_smul]
  have ha : Joined 1 a := by
    apply Unitary.joined
    refine (Unitary.norm_sub_one_lt_two_iff a.2).mpr ?_
    show -1 ∉ spectrum ℂ (z • (1 : Matrix (Fin n) (Fin n) ℂ))
    rw [← Algebra.algebraMap_eq_smul_one, spectrum.scalar_eq]
    exact fun h => hz1 (Set.mem_singleton_iff.mp h).symm
  have hw : Joined 1 w := by
    apply Unitary.joined
    refine (Unitary.norm_sub_one_lt_two_iff w.2).mpr ?_
    intro hmem
    have hz0 : star z ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hzz
      exact zero_ne_one hzz
    let r : ℂˣ := Units.mk0 (star z) hz0
    have : r • (-z) ∈ spectrum ℂ (r • (u : Matrix (Fin n) (Fin n) ℂ)) := by
      have e1 : r • (-z) = -1 := by
        rw [Units.smul_def, Units.val_mk0, smul_eq_mul, mul_neg, hzz]
      have e2 : r • (u : Matrix (Fin n) (Fin n) ℂ) = star z • (u : Matrix (Fin n) (Fin n) ℂ) := by
        rw [Units.smul_def, Units.val_mk0]
      rw [e1, e2]
      exact hmem
    exact hz2 (spectrum.smul_mem_smul_iff.mp this)
  have := ha.mul hw
  rw [one_mul, hu] at this
  exact this

end L2

lemma joined_one {n : ℕ} (u : Matrix.unitaryGroup (Fin n) ℂ) : Joined 1 u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : u = 1 := Subtype.ext (Subsingleton.elim _ _)
    rw [this]
  · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact joined_one_aux u

/-! ## Polar decomposition: unitary intertwiners -/

section CFC

open scoped Matrix.Norms.L2Operator MatrixOrder

lemma exists_unitary_intertwiner {G : Type} [Group G] {n : ℕ}
    (ρ₁ ρ₂ : G →* Matrix.unitaryGroup (Fin n) ℂ) (A : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hA : ∀ g, (A : Matrix (Fin n) (Fin n) ℂ) * (ρ₁ g : Matrix (Fin n) (Fin n) ℂ) =
      (ρ₂ g : Matrix (Fin n) (Fin n) ℂ) * A) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ, ∀ g,
      (U : Matrix (Fin n) (Fin n) ℂ) * (ρ₁ g : Matrix (Fin n) (Fin n) ℂ) =
        (ρ₂ g : Matrix (Fin n) (Fin n) ℂ) * U := by
  set Am : Matrix (Fin n) (Fin n) ℂ := (A : Matrix (Fin n) (Fin n) ℂ) with hAm
  set P : Matrix (Fin n) (Fin n) ℂ := star Am * Am with hPdef
  have hP : 0 ≤ P := star_mul_self_nonneg Am
  set S : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt P with hSdef
  have hS0 : 0 ≤ S := CFC.sqrt_nonneg P
  have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP
  have hSsa : star S = S := (IsSelfAdjoint.of_nonneg hS0).star_eq
  have hPu : IsUnit P := (A.isUnit.star).mul A.isUnit
  have hSu : IsUnit S := isUnit_of_mul_isUnit_left (hSS ▸ hPu)
  obtain ⟨Su, hSu'⟩ := hSu
  set Si : Matrix (Fin n) (Fin n) ℂ := ((Su⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Matrix (Fin n) (Fin n) ℂ) with hSidef
  have h1 : S * Si = 1 := by rw [← hSu']; exact Su.mul_inv
  have h2 : Si * S = 1 := by rw [← hSu']; exact Su.inv_mul
  have hSi : star Si = Si := by
    calc star Si = star Si * (S * Si) := by rw [h1, mul_one]
      _ = (star Si * star S) * Si := by rw [hSsa, mul_assoc]
      _ = star (S * Si) * Si := by rw [star_mul]
      _ = Si := by rw [h1, star_one, one_mul]
  have hcomm : ∀ g, (ρ₁ g : Matrix (Fin n) (Fin n) ℂ) * S = S * ρ₁ g := by
    intro g
    set R : Matrix (Fin n) (Fin n) ℂ := (ρ₁ g : Matrix (Fin n) (Fin n) ℂ) with hR
    have hR2 : R * star R = 1 := Unitary.mul_star_self_of_mem (ρ₁ g).2
    have hR' : star (ρ₂ g : Matrix (Fin n) (Fin n) ℂ) * ρ₂ g = 1 :=
      Unitary.star_mul_self_of_mem (ρ₂ g).2
    have hPR : star R * P * R = P := by
      calc star R * P * R = star (Am * R) * (Am * R) := by
            rw [hPdef, star_mul]; simp only [mul_assoc]
        _ = star ((ρ₂ g : Matrix (Fin n) (Fin n) ℂ) * Am) * ((ρ₂ g : Matrix (Fin n) (Fin n) ℂ) * Am) := by
            rw [hR, hAm, hA g]
        _ = star Am * (star (ρ₂ g : Matrix (Fin n) (Fin n) ℂ) * ρ₂ g) * Am := by
            rw [star_mul]; simp only [mul_assoc]
        _ = P := by rw [hR', mul_one]
    have hnn : 0 ≤ star R * S * R := star_left_conjugate_nonneg hS0 R
    have hsq : (star R * S * R) * (star R * S * R) = P := by
      calc (star R * S * R) * (star R * S * R) = star R * S * (R * star R) * S * R := by
            simp only [mul_assoc]
        _ = star R * (S * S) * R := by rw [hR2, mul_one]; simp only [mul_assoc]
        _ = P := by rw [hSS, hPR]
    have heq : S = star R * S * R := CFC.sqrt_unique hsq hnn
    calc R * S = R * (star R * S * R) := by rw [← heq]
      _ = (R * star R) * S * R := by simp only [mul_assoc]
      _ = S * R := by rw [hR2, one_mul]
  have hcommi : ∀ g, (ρ₁ g : Matrix (Fin n) (Fin n) ℂ) * Si = Si * ρ₁ g := by
    intro g
    set R : Matrix (Fin n) (Fin n) ℂ := (ρ₁ g : Matrix (Fin n) (Fin n) ℂ) with hR
    calc R * Si = Si * S * R * Si := by rw [h2, one_mul]
      _ = Si * (S * R) * Si := by simp only [mul_assoc]
      _ = Si * (R * S) * Si := by rw [hcomm g]
      _ = Si * R * (S * Si) := by simp only [mul_assoc]
      _ = Si * R := by rw [h1, mul_one]
  have hU : Am * Si ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    calc star (Am * Si) * (Am * Si) = star Si * (star Am * Am) * Si := by
          rw [star_mul]; simp only [mul_assoc]
      _ = Si * (S * S) * Si := by rw [hSi, hSS]
      _ = (Si * S) * (S * Si) := by simp only [mul_assoc]
      _ = 1 := by rw [h1, h2, one_mul]
  refine ⟨⟨Am * Si, hU⟩, fun g => ?_⟩
  show Am * Si * (ρ₁ g : Matrix (Fin n) (Fin n) ℂ) = (ρ₂ g : Matrix (Fin n) (Fin n) ℂ) * (Am * Si)
  rw [mul_assoc, ← hcommi g, ← mul_assoc, hAm, hA g, mul_assoc]

/-- Every invariant form has an orthonormal basis (`B = M^{-1/2}`). -/
lemma exists_orthonormalBasis {G : Type} [Group G] {n : ℕ} {ρ : Rep G n} (M : InvHermForm ρ) :
    Nonempty (OrthonormalBasis' M) := by
  have hM : 0 ≤ M.mat := Matrix.nonneg_iff_posSemidef.mpr M.posDef.posSemidef
  set S : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt M.mat with hSdef
  have hS0 : 0 ≤ S := CFC.sqrt_nonneg M.mat
  have hSS : S * S = M.mat := CFC.sqrt_mul_sqrt_self M.mat hM
  have hSsa : star S = S := (IsSelfAdjoint.of_nonneg hS0).star_eq
  have hMu : IsUnit M.mat := M.posDef.isUnit
  have hSu : IsUnit S := isUnit_of_mul_isUnit_left (hSS ▸ hMu)
  obtain ⟨Su, hSu'⟩ := hSu
  refine ⟨⟨Su⁻¹, ?_⟩⟩
  have h1 : S * ((Su⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← hSu']; exact Su.mul_inv
  rw [← hSS]
  calc ((Su⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)ᴴ * (S * S) *
        ((Su⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)
      = star (S * ((Su⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) *
          (S * ((Su⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) := by
        rw [star_mul, hSsa, ← Matrix.star_eq_conjTranspose]; simp only [mul_assoc]
    _ = 1 := by rw [h1, star_one, one_mul]

end CFC

/-! ## Invariant forms exist (averaging) -/

/-- The averaged form `Σ_g ρ(g)ᴴ ρ(g)`. -/
def avgForm {G : Type} [Group G] [Fintype G] {n : ℕ} (ρ : Rep G n) : InvHermForm ρ where
  mat := ∑ g, (mat ρ g)ᴴ * mat ρ g
  posDef := by
    classical
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))]
    refine Matrix.PosDef.add_posSemidef ?_
      (Matrix.posSemidef_sum _ fun g _ => Matrix.posSemidef_conjTranspose_mul_self _)
    rw [mat_one, Matrix.conjTranspose_one, Matrix.one_mul]
    exact Matrix.PosDef.one
  invariant := by
    intro h
    rw [Finset.mul_sum, Finset.sum_mul]
    have key : ∀ g, (mat ρ h)ᴴ * ((mat ρ g)ᴴ * mat ρ g) * mat ρ h =
        (mat ρ (g * h))ᴴ * mat ρ (g * h) := by
      intro g
      rw [mat_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    simp only [key]
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => rfl)

theorem part_C (G : Type) [Group G] [Fintype G] (n : ℕ) (ρ : Rep G n) :
    ∃ M : InvHermForm ρ, Nonempty (OrthonormalBasis' M) :=
  ⟨avgForm ρ, exists_orthonormalBasis _⟩

/-! ## Independence of choices -/

theorem part_D (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] (n : ℕ)
    (ρ σ : Rep G n) (hiso : RepIso ρ σ) (M : InvHermForm ρ) (B : OrthonormalBasis' M)
    (M' : InvHermForm σ) (B' : OrthonormalBasis' M') :
    Homotopic (milnorBMap (toUnitary B)) (milnorBMap (toUnitary B')) := by
  obtain ⟨A, hA⟩ := hiso
  set C : Matrix.GeneralLinearGroup (Fin n) ℂ := B'.basis⁻¹ * A * B.basis with hC
  have hCint : ∀ g, (C : Matrix (Fin n) (Fin n) ℂ) * (toUnitary B g : Matrix (Fin n) (Fin n) ℂ) =
      (toUnitary B' g : Matrix (Fin n) (Fin n) ℂ) * C := by
    intro g
    show ((B'.basis⁻¹ * A * B.basis : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) *
        (((B.basis⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
          (ρ g : Matrix (Fin n) (Fin n) ℂ) * (B.basis : Matrix (Fin n) (Fin n) ℂ)) =
      (((B'.basis⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
          (σ g : Matrix (Fin n) (Fin n) ℂ) * (B'.basis : Matrix (Fin n) (Fin n) ℂ)) *
        ((B'.basis⁻¹ * A * B.basis : Matrix.GeneralLinearGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ)
    simp only [Units.val_mul]
    have e1 : (B.basis : Matrix (Fin n) (Fin n) ℂ) *
        ((B.basis⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
      simp
    have e2 : (B'.basis : Matrix (Fin n) (Fin n) ℂ) *
        ((B'.basis⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
      simp
    calc _ = ((B'.basis⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
            ((A : Matrix (Fin n) (Fin n) ℂ) * (B.basis * ((B.basis⁻¹ :
              Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) *
              (ρ g : Matrix (Fin n) (Fin n) ℂ)) * (B.basis : Matrix (Fin n) (Fin n) ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = ((B'.basis⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
            ((σ g : Matrix (Fin n) (Fin n) ℂ) * (B'.basis * ((B'.basis⁻¹ :
              Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) *
              (A : Matrix (Fin n) (Fin n) ℂ)) * (B.basis : Matrix (Fin n) (Fin n) ℂ) := by
          rw [e1, e2, Matrix.mul_one, Matrix.mul_one, hA g]
      _ = _ := by simp only [Matrix.mul_assoc]
  obtain ⟨U, hU⟩ := exists_unitary_intertwiner (toUnitary B) (toUnitary B') C hCint
  let γ : Path (1 : Matrix.unitaryGroup (Fin n) ℂ) U := (joined_one U).somePath
  let fam : unitInterval → G →* Matrix.unitaryGroup (Fin n) ℂ :=
    fun t => (MulAut.conj (γ t)).toMonoidHom.comp (toUnitary B)
  have hfam : ∀ g, Continuous fun t => fam t g := by
    intro g
    show Continuous fun t => γ t * toUnitary B g * (γ t)⁻¹
    exact (γ.continuous.mul continuous_const).mul γ.continuous.inv
  have h0 : fam 0 = toUnitary B := by
    ext g : 1
    show γ 0 * toUnitary B g * (γ 0)⁻¹ = toUnitary B g
    rw [γ.source, one_mul, inv_one, mul_one]
  have h1 : fam 1 = toUnitary B' := by
    ext g : 1
    show γ 1 * toUnitary B g * (γ 1)⁻¹ = toUnitary B' g
    rw [γ.target]
    apply Subtype.ext
    have hUu : (U : Matrix (Fin n) (Fin n) ℂ) * star (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      Unitary.mul_star_self_of_mem U.2
    show (U : Matrix (Fin n) (Fin n) ℂ) * (toUnitary B g : Matrix (Fin n) (Fin n) ℂ) *
      star (U : Matrix (Fin n) (Fin n) ℂ) = (toUnitary B' g : Matrix (Fin n) (Fin n) ℂ)
    rw [hU g, Matrix.mul_assoc, hUu, Matrix.mul_one]
  have := homotopic_of_path fam hfam
  rwa [h0, h1] at this

end

end OMA.P206638

open OMA.S_mo_206638
open scoped Matrix ComplexOrder
open Topology

namespace OMA.P206638

noncomputable section

/-! ## The pullback of `γ_n` along `Bρ_u` is `EG ×_G ℂⁿ` -/

section Pullback

variable {H : Type} [Group H] {n : ℕ} (ρ : H →* Matrix.GeneralLinearGroup (Fin n) ℂ)

lemma trivFun_fst (k : ℕ) (z : Assoc ρ) : (trivFun ρ k z).1 = assocProj ρ z := by
  induction z using Quotient.ind with
  | _ p => rfl

lemma trivInv_trivFun' {k : ℕ} {z : Assoc ρ} (hz : assocProj ρ z ∈ bSupp k) :
    trivInv ρ k (trivFun ρ k z) = z := by
  induction z using Quotient.ind with
  | _ p => exact trivInv_trivFun ρ hz p.2

end Pullback

section Main

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] {n : ℕ}
  {ρ : Rep G n} {M : InvHermForm ρ} (B : OrthonormalBasis' M)

/-- `B⁻¹` as a matrix. -/
abbrev Bi : Matrix (Fin n) (Fin n) ℂ :=
  ((B.basis⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)

/-- `B` as a matrix. -/
abbrev Bm : Matrix (Fin n) (Fin n) ℂ := (B.basis : Matrix (Fin n) (Fin n) ℂ)

lemma Bm_mul_Bi : Bm B * Bi B = 1 := by simp [Bm, Bi]

lemma Bi_mul_Bm : Bi B * Bm B = 1 := by simp [Bm, Bi]

lemma toUnitary_mul_Bi (g : G) :
    ((toUnitary B g : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * Bi B =
      Bi B * mat ρ g := by
  show Bi B * mat ρ g * Bm B * Bi B = Bi B * mat ρ g
  rw [Matrix.mul_assoc _ (Bm B), Bm_mul_Bi, Matrix.mul_one]

lemma mat_unitaryStd (u : Matrix.unitaryGroup (Fin n) ℂ) :
    mat (unitaryStd n) u = (u : Matrix (Fin n) (Fin n) ℂ) := rfl

/-- `Λ : EG ×_G ℂⁿ → (Bρ_u)^* γ_n`, `[(e, v)] ↦ ([e], [(Eρ_u e, B⁻¹ v)])`. -/
def Lam : Assoc ρ → PullbackTotal (milnorBMap (toUnitary B)) (assocProj (unitaryStd n)) :=
  Quotient.lift (s := assocSetoid ρ)
    (fun p => ⟨(Quotient.mk (milnorBaseSetoid G) p.1,
      assocMk (unitaryStd n) (milnorEMap (toUnitary B) p.1) (Bi B *ᵥ p.2)), rfl⟩)
    (fun ⟨e₁, v₁⟩ ⟨e₂, v₂⟩ ⟨g, h1, h2⟩ => by
      simp only at h1 h2
      subst h1 h2
      apply Subtype.ext
      refine Prod.ext (qE_act g e₁).symm ?_
      show assocMk (unitaryStd n) (milnorEMap (toUnitary B) e₁) (Bi B *ᵥ v₁) =
        assocMk (unitaryStd n) (milnorEMap (toUnitary B) (milnorAct g e₁))
          (Bi B *ᵥ (mat ρ g *ᵥ v₁))
      rw [EMap_act, Matrix.mulVec_mulVec, ← toUnitary_mul_Bi, ← Matrix.mulVec_mulVec,
        ← mat_unitaryStd, assocMk_act])

lemma Lam_mk (e : MilnorE G) (v : Fin n → ℂ) :
    (Lam B (assocMk ρ e v)).1 = (Quotient.mk (milnorBaseSetoid G) e,
      assocMk (unitaryStd n) (milnorEMap (toUnitary B) e) (Bi B *ᵥ v)) := rfl

lemma Lam_fst (x : Assoc ρ) : (Lam B x).1.1 = assocProj ρ x := by
  induction x using Quotient.ind with
  | _ p => rfl

lemma continuous_Lam : Continuous (Lam B) := by
  refine (qA_isQuotientMap ρ).continuous_iff.mpr ?_
  refine Continuous.subtype_mk ?_ _
  refine Continuous.prodMk (qE_isQuotientMap.continuous.comp continuous_fst) ?_
  exact (continuous_assocMk (unitaryStd n)).comp
    (((continuous_EMap (toUnitary B)).comp continuous_fst).prodMk
      (continuous_const.matrix_mulVec continuous_snd))

lemma Lam_injective : Function.Injective (Lam B) := by
  intro x y hxy
  induction x using Quotient.ind with
  | _ p =>
  induction y using Quotient.ind with
  | _ q =>
  obtain ⟨e₁, v₁⟩ := p
  obtain ⟨e₂, v₂⟩ := q
  have h := congrArg Subtype.val hxy
  have hb : Quotient.mk (milnorBaseSetoid G) e₁ = Quotient.mk (milnorBaseSetoid G) e₂ :=
    congrArg Prod.fst h
  have hz : assocMk (unitaryStd n) (milnorEMap (toUnitary B) e₁) (Bi B *ᵥ v₁) =
      assocMk (unitaryStd n) (milnorEMap (toUnitary B) e₂) (Bi B *ᵥ v₂) :=
    congrArg Prod.snd h
  obtain ⟨g, rfl⟩ := qE_eq_iff.mp hb
  obtain ⟨u, hu1, hu2⟩ := (assocMk_eq_iff (unitaryStd n)).mp hz
  rw [EMap_act] at hu1
  have hug : u = toUnitary B g := act_free hu1
  subst hug
  rw [mat_unitaryStd, Matrix.mulVec_mulVec, toUnitary_mul_Bi, ← Matrix.mulVec_mulVec] at hu2
  have hv : mat ρ g *ᵥ v₁ = v₂ := by
    have := congrArg (fun w => Bm B *ᵥ w) hu2
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Bm_mul_Bi, Matrix.one_mul,
      Matrix.one_mulVec] at this
    exact this
  subst hv
  exact (assocMk_act ρ g e₁ v₁).symm

/-- The local inverse over `U_k`: `(b, z) ↦ [(s_k b, B (chart_k z))]`. -/
def Thk (k : ℕ) (p : PullbackTotal (milnorBMap (toUnitary B)) (assocProj (unitaryStd n))) :
    Assoc ρ :=
  assocMk ρ (secK k p.1.1) (Bm B *ᵥ (trivFun (unitaryStd n) k p.1.2).2)

lemma Lam_Thk {k : ℕ} (p : PullbackTotal (milnorBMap (toUnitary B)) (assocProj (unitaryStd n)))
    (hp : p.1.1 ∈ bSupp k) : Lam B (Thk B k p) = p := by
  obtain ⟨⟨b, z⟩, hbz⟩ := p
  simp only at hp hbz
  have hz : assocProj (unitaryStd n) z ∈ bSupp k := by
    rw [← hbz]
    show 0 < bWeight k (milnorBMap (toUnitary B) b)
    rw [bWeight_BMap]
    exact hp
  apply Subtype.ext
  show (Lam B (assocMk ρ (secK k b) (Bm B *ᵥ (trivFun (unitaryStd n) k z).2))).1 = (b, z)
  rw [Lam_mk, qE_secK, Matrix.mulVec_mulVec, Bi_mul_Bm, Matrix.one_mulVec, ← secK_BMap _ hp]
  refine Prod.ext rfl ?_
  show assocMk (unitaryStd n) (secK k (milnorBMap (toUnitary B) b))
    (trivFun (unitaryStd n) k z).2 = z
  conv_rhs => rw [← trivInv_trivFun' (unitaryStd n) hz]
  rw [trivInv, trivFun_fst, ← hbz]

lemma exists_bSupp' (p : PullbackTotal (milnorBMap (toUnitary B)) (assocProj (unitaryStd n))) :
    ∃ k, p.1.1 ∈ bSupp k :=
  exists_bSupp p.1.1

/-- The inverse of `Λ`. -/
def Th (p : PullbackTotal (milnorBMap (toUnitary B)) (assocProj (unitaryStd n))) : Assoc ρ :=
  Thk B (Classical.choose (exists_bSupp' B p)) p

lemma Lam_Th (p : PullbackTotal (milnorBMap (toUnitary B)) (assocProj (unitaryStd n))) :
    Lam B (Th B p) = p :=
  Lam_Thk B p (Classical.choose_spec (exists_bSupp' B p))

lemma Th_Lam (x : Assoc ρ) : Th B (Lam B x) = x :=
  Lam_injective B (Lam_Th B (Lam B x))

lemma Th_eq_Thk {k : ℕ} (p : PullbackTotal (milnorBMap (toUnitary B)) (assocProj (unitaryStd n)))
    (hp : p.1.1 ∈ bSupp k) : Th B p = Thk B k p :=
  Lam_injective B ((Lam_Th B p).trans (Lam_Thk B p hp).symm)

lemma continuousOn_Thk (k : ℕ) :
    ContinuousOn (Thk B k) {p : PullbackTotal (milnorBMap (toUnitary B))
      (assocProj (unitaryStd n)) | p.1.1 ∈ bSupp k} := by
  have h1 : ContinuousOn (fun p : PullbackTotal (milnorBMap (toUnitary B))
      (assocProj (unitaryStd n)) => secK k p.1.1) {p | p.1.1 ∈ bSupp k} :=
    (continuousOn_secK k).comp
      (continuous_fst.comp continuous_subtype_val).continuousOn (fun p hp => hp)
  have h2 : ContinuousOn (fun p : PullbackTotal (milnorBMap (toUnitary B))
      (assocProj (unitaryStd n)) => trivFun (unitaryStd n) k p.1.2) {p | p.1.1 ∈ bSupp k} := by
    refine (continuousOn_trivFun (unitaryStd n) continuous_subtype_val k).comp
      (continuous_snd.comp continuous_subtype_val).continuousOn ?_
    intro p hp
    show assocProj (unitaryStd n) p.1.2 ∈ bSupp k
    rw [← p.2]
    show 0 < bWeight k (milnorBMap (toUnitary B) p.1.1)
    rw [bWeight_BMap]
    exact hp
  have h3 : ContinuousOn (fun p : PullbackTotal (milnorBMap (toUnitary B))
      (assocProj (unitaryStd n)) => (secK k p.1.1, Bm B *ᵥ (trivFun (unitaryStd n) k p.1.2).2))
      {p | p.1.1 ∈ bSupp k} :=
    h1.prodMk (Continuous.comp_continuousOn
      (g := fun w : Fin n → ℂ => Bm B *ᵥ w) (continuous_const.matrix_mulVec continuous_id)
      (continuous_snd.comp_continuousOn h2))
  exact (continuous_assocMk ρ).comp_continuousOn h3

lemma continuous_Th : Continuous (Th B) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨k, hk⟩ := exists_bSupp' B p
  have hW : IsOpen {q : PullbackTotal (milnorBMap (toUnitary B))
      (assocProj (unitaryStd n)) | q.1.1 ∈ bSupp k} :=
    (isOpen_bSupp k).preimage (continuous_fst.comp continuous_subtype_val)
  have hon : ContinuousOn (Th B) {q : PullbackTotal (milnorBMap (toUnitary B))
      (assocProj (unitaryStd n)) | q.1.1 ∈ bSupp k} :=
    (continuousOn_Thk B k).congr fun q hq => Th_eq_Thk B q hq
  exact hon.continuousAt (hW.mem_nhds hk)

/-- The bundle isomorphism `(Bρ_u)^* γ_n ≃ₜ EG ×_G ℂⁿ`. -/
def Theta : PullbackTotal (milnorBMap (toUnitary B)) (assocProj (unitaryStd n)) ≃ₜ Assoc ρ where
  toFun := Th B
  invFun := Lam B
  left_inv := Lam_Th B
  right_inv := Th_Lam B
  continuous_toFun := continuous_Th B
  continuous_invFun := continuous_Lam B

theorem part_E :
    ∃ Θ : PullbackTotal (milnorBMap (toUnitary B)) (assocProj (unitaryStd n)) ≃ₜ Assoc ρ,
      (∀ p, assocProj ρ (Θ p) = p.1.1) ∧
      ∀ (e : MilnorE G) (e' : MilnorE (Matrix.unitaryGroup (Fin n) ℂ))
        (h : milnorBMap (toUnitary B) (Quotient.mk (milnorBaseSetoid G) e) =
          Quotient.mk (milnorBaseSetoid _) e'),
        ∃ L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ), ∀ v : Fin n → ℂ,
          Θ ⟨(Quotient.mk (milnorBaseSetoid G) e, assocMk (unitaryStd n) e' v), h⟩ =
            assocMk ρ e (L v) := by
  refine ⟨Theta B, fun p => ?_, fun e e' h => ?_⟩
  · show assocProj ρ (Th B p) = p.1.1
    rw [← Lam_fst B (Th B p), Lam_Th]
  · obtain ⟨u, hu⟩ := qE_eq_iff.mp h
    refine ⟨Matrix.mulVecLin (Bm B * mat (unitaryStd n) u⁻¹), fun v => ?_⟩
    show Th B _ = _
    rw [← Th_Lam B (assocMk ρ e _)]
    congr 1
    apply Subtype.ext
    rw [Lam_mk]
    refine Prod.ext rfl ?_
    show assocMk (unitaryStd n) e' v = assocMk (unitaryStd n) (milnorEMap (toUnitary B) e)
        (Bi B *ᵥ (Matrix.mulVecLin (Bm B * mat (unitaryStd n) u⁻¹) v))
    symm
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Bi_mul_Bm,
      Matrix.one_mul, ← hu, ← assocMk_act (unitaryStd n) u (milnorEMap (toUnitary B) e),
      mat_mulVec_inv]

end Main

end

end OMA.P206638

theorem OMA.solution : type_of% @OMA.S_mo_206638.main := by
  intro G _ _ _ _
  exact ⟨fun n ρ => OMA.P206638.part_A G n ρ, OMA.P206638.part_B, OMA.P206638.part_C G,
    fun n ρ σ h M B M' B' => OMA.P206638.part_D G n ρ σ h M B M' B',
    fun n ρ M B => OMA.P206638.part_E B⟩
