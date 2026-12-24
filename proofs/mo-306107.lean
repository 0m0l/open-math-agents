import OMAStatements.S_mo_306107
import Mathlib

open OMA.S_mo_306107

namespace OMAMo306107Proof

/-! ### Part 1: Euler-Ringel form and generalized Cartan matrix -/

private lemma eulerRingel_part (I : Type*) [Fintype I] [DecidableEq I] (a : I → I → ℕ) :
    (∀ d e : I → ℤ, 2 * eulerRingel a d e = symForm a d e + skewForm a d e) ∧
    (∀ d e : I → ℤ, symForm a d e = symForm a e d) ∧
    (∀ d : I → ℤ, skewForm a d d = 0) ∧
    (∀ d e : I → ℤ, skewForm a e d = -skewForm a d e) ∧
    ((∀ i : I, a i i = 0) →
      (∀ i : I, cartanOfQuiver a i i = 2) ∧
      (∀ i j : I, i ≠ j → cartanOfQuiver a i j ≤ 0) ∧
      (∀ i j : I, cartanOfQuiver a i j = cartanOfQuiver a j i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d e; unfold symForm skewForm; ring
  · intro d e; unfold symForm; ring
  · intro d; unfold skewForm; ring
  · intro d e; unfold skewForm; ring
  · intro hloop
    have heval : ∀ i j : I, eulerRingel a (Pi.single i (1 : ℤ)) (Pi.single j (1 : ℤ)) =
        (if i = j then (1 : ℤ) else 0) - (a i j : ℤ) := by
      intro i j
      unfold eulerRingel
      have hpa : ∀ (k x : I), (Pi.single k (1 : ℤ) : I → ℤ) x = if x = k then 1 else 0 :=
        fun k x => Pi.single_apply k (1 : ℤ) x
      simp only [hpa, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      unfold cartanOfQuiver symForm
      rw [heval i i, if_pos rfl, hloop i]; norm_num
    · intro i j hij
      unfold cartanOfQuiver symForm
      rw [heval i j, heval j i, if_neg hij, if_neg (Ne.symm hij)]
      omega
    · intro i j
      unfold cartanOfQuiver symForm; ring

/-! ### Part 2: Finite-field 1-dimensional subspace count -/

private lemma card_finrank_one {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] (hdim : Module.finrank K V = 2) :
    Nat.card { L : Submodule K V // Module.finrank K L = 1 } = Fintype.card K + 1 := by
  classical
  have : FiniteDimensional K V := Module.finite_of_finrank_eq_succ hdim
  have : Fintype V := Module.fintypeOfFintype (Module.Basis.ofVectorSpace K V)
  let : DecidableEq (Submodule K V) := Classical.decEq _
  let q := Fintype.card K
  have hq_ge : 2 ≤ q := Fintype.one_lt_card
  have hV_card : Fintype.card V = q ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := K) (V := V), hdim]
  let nz : Finset V := Finset.univ.filter (fun v => v ≠ 0)
  let lines : Finset (Submodule K V) := Finset.univ.filter (fun L => Module.finrank K L = 1)
  have hnz_card : nz.card = q ^ 2 - 1 := by
    have : nz = Finset.univ.erase (0 : V) := by
      ext v; simp [nz]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hV_card]
  have hspan_mem : ∀ v ∈ nz, Submodule.span K ({v} : Set V) ∈ lines := by
    intro v hv
    have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, finrank_span_singleton hv0⟩
  have hfiber : ∀ L ∈ lines, (nz.filter (fun v => Submodule.span K ({v} : Set V) = L)).card = q - 1 := by
    intro L hL
    have hL1 : Module.finrank K L = 1 := (Finset.mem_filter.mp hL).2
    have hL_card : Fintype.card L = q := by
      rw [Module.card_eq_pow_finrank (K := K) (V := L), hL1, pow_one]
    have hset : nz.filter (fun v => Submodule.span K ({v} : Set V) = L) =
        (Finset.univ.erase (0 : L)).image Subtype.val := by
      ext v
      simp only [Finset.mem_filter, nz, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨hv0, hsp⟩
        have hmem : v ∈ L := hsp ▸ Submodule.subset_span (Set.mem_singleton v)
        exact ⟨⟨v, hmem⟩, ⟨fun h => hv0 (congrArg Subtype.val h), trivial⟩, rfl⟩
      · rintro ⟨⟨w, hw⟩, ⟨hw0, _⟩, rfl⟩
        have hv0 : w ≠ 0 := fun h => hw0 (Subtype.ext h)
        refine ⟨hv0, ?_⟩
        apply Submodule.eq_of_le_of_finrank_eq
        · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)
        · rw [finrank_span_singleton hv0, hL1]
    rw [hset, Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hL_card]
  have hpart : nz.card = ∑ L ∈ lines, (nz.filter (fun v => Submodule.span K ({v} : Set V) = L)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hv; exact ⟨Submodule.span K {v}, hspan_mem v hv, hv, rfl⟩
      · rintro ⟨_, _, hv, _⟩; exact hv
    · intro L₁ _ L₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have h1 := (Finset.mem_filter.mp hv₁).2
      have h2 := (Finset.mem_filter.mp hv₂).2
      exact hne (h1.symm.trans h2)
  have hmul : lines.card * (q - 1) = (q + 1) * (q - 1) := by
    have hsum : ∑ L ∈ lines, (nz.filter (fun v => Submodule.span K ({v} : Set V) = L)).card =
        lines.card * (q - 1) := by
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
    rw [← hsum, ← hpart, hnz_card]
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
    ring
  have hlines_card : lines.card = q + 1 := Nat.eq_of_mul_eq_mul_right (by omega) hmul
  have hnat : Nat.card { L : Submodule K V // Module.finrank K L = 1 } = lines.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨L, hL⟩ => ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ L, hL⟩⟩
        invFun := fun ⟨L, hL⟩ => ⟨L, (Finset.mem_filter.mp hL).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hnat, hlines_card]

/-! ### Part 3: Basic facts about `repMap`, `isoClass`, and `hallNum` -/

private lemma finrank_repMap_range (K : Type*) [Field K] (w : A2Class) :
    Module.finrank K (LinearMap.range (repMap K w)) = w.2.1 := by
  classical
  let S : Submodule K (Fin (w.2.1 + w.2.2) → K) :=
    Submodule.span K ((Finset.univ : Finset (Fin w.2.1)).image
      (fun k : Fin w.2.1 => (Pi.single (⟨k.val, by omega⟩ : Fin (w.2.1 + w.2.2)) (1 : K) : Fin (w.2.1 + w.2.2) → K)))
  have hrange : LinearMap.range (repMap K w) = S := by
    apply le_antisymm
    · rintro y ⟨v, rfl⟩
      have heq : repMap K w v =
          ∑ k : Fin w.2.1, v ⟨w.1 + k.val, by omega⟩ •
            Pi.single (⟨k.val, by omega⟩ : Fin (w.2.1 + w.2.2)) (1 : K) := by
        ext j
        rw [Finset.sum_apply]
        by_cases hj : j.val < w.2.1
        · simp only [repMap, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hj]
          rw [Finset.sum_eq_single ⟨j.val, hj⟩]
          · simp
          · intro k _ hk
            have hne : (j : Fin (w.2.1 + w.2.2)) ≠ ⟨k.val, by omega⟩ := by
              intro heq; apply hk; ext; exact (congrArg Fin.val heq).symm
            simp [Pi.single_eq_of_ne hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [repMap, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hj]
          symm
          apply Finset.sum_eq_zero
          intro k _
          have hne : (j : Fin (w.2.1 + w.2.2)) ≠ ⟨k.val, by omega⟩ := by
            intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
          simp [Pi.single_eq_of_ne hne]
      rw [heq]
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    · refine Submodule.span_le.mpr ?_
      intro y hy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨k, _, rfl⟩
      refine ⟨(Pi.single (⟨w.1 + k.val, by omega⟩ : Fin (w.1 + w.2.1)) (1 : K) : Fin (w.1 + w.2.1) → K), ?_⟩
      ext j
      by_cases hj : j.val < w.2.1
      · simp only [repMap, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hj, Pi.single_apply, Fin.ext_iff]
        by_cases hjk : j.val = k.val <;> simp [hjk]
      · simp only [repMap, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hj]
        have h2 : j ≠ ⟨k.val, by omega⟩ := by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
        simp [Pi.single_eq_of_ne h2]
  rw [hrange]
  let f : Fin w.2.1 → (Fin (w.2.1 + w.2.2) → K) :=
    fun k => Pi.single (⟨k.val, by omega⟩ : Fin (w.2.1 + w.2.2)) (1 : K)
  have hli : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hk := congrFun hg ⟨k.val, by omega⟩
    rw [Finset.sum_apply, Finset.sum_eq_single k] at hk
    · simpa [f] using hk
    · intro k' _ hk'
      have hne : (⟨k.val, by omega⟩ : Fin (w.2.1 + w.2.2)) ≠ ⟨k'.val, by omega⟩ := by
        intro h; apply hk'; ext; exact (congrArg Fin.val h).symm
      simp [f, Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ k)).elim
  have hS_eq : S = Submodule.span K (Set.range f) := by
    change Submodule.span K _ = _; congr 1; ext y; simp [f]
  rw [hS_eq, finrank_span_eq_card hli, Fintype.card_fin]

private lemma finrank_quot_sub {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U : Submodule K V) :
    Module.finrank K (V ⧸ U) = Module.finrank K V - Module.finrank K U := by
  have h := Submodule.finrank_quotient_add_finrank U
  omega

private lemma isoClass_restrict_dims {K V₀ V₁ : Type*} [Field K]
    [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    (φ : V₀ →ₗ[K] V₁) (U : Submodule K V₀ × Submodule K V₁) (hU : IsSubrep φ U) :
    (isoClass (φ.restrict (fun x hx => hU x hx))).1 +
      (isoClass (φ.restrict (fun x hx => hU x hx))).2.1 = Module.finrank K U.1 ∧
    (isoClass (φ.restrict (fun x hx => hU x hx))).2.1 +
      (isoClass (φ.restrict (fun x hx => hU x hx))).2.2 = Module.finrank K U.2 := by
  have hr0 : Module.finrank K (LinearMap.range (φ.restrict (fun x hx => hU x hx))) ≤
      Module.finrank K U.1 := LinearMap.finrank_range_le _
  have hr1 : Module.finrank K (LinearMap.range (φ.restrict (fun x hx => hU x hx))) ≤
      Module.finrank K U.2 := Submodule.finrank_le _
  show (Module.finrank K U.1 - Module.finrank K (LinearMap.range (φ.restrict (fun x hx => hU x hx)))) +
      Module.finrank K (LinearMap.range (φ.restrict (fun x hx => hU x hx))) = Module.finrank K U.1 ∧
    Module.finrank K (LinearMap.range (φ.restrict (fun x hx => hU x hx))) +
      (Module.finrank K U.2 - Module.finrank K (LinearMap.range (φ.restrict (fun x hx => hU x hx)))) =
      Module.finrank K U.2
  exact ⟨Nat.sub_add_cancel hr0, Nat.add_sub_cancel' hr1⟩

private lemma isoClass_quot_dims {K V₀ V₁ : Type*} [Field K]
    [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    (φ : V₀ →ₗ[K] V₁) (U : Submodule K V₀ × Submodule K V₁) (hU : IsSubrep φ U) :
    (isoClass (quotMap φ U hU)).1 + (isoClass (quotMap φ U hU)).2.1 =
      Module.finrank K V₀ - Module.finrank K U.1 ∧
    (isoClass (quotMap φ U hU)).2.1 + (isoClass (quotMap φ U hU)).2.2 =
      Module.finrank K V₁ - Module.finrank K U.2 := by
  have hr0 : Module.finrank K (LinearMap.range (quotMap φ U hU)) ≤
      Module.finrank K (V₀ ⧸ U.1) := LinearMap.finrank_range_le _
  have hr1 : Module.finrank K (LinearMap.range (quotMap φ U hU)) ≤
      Module.finrank K (V₁ ⧸ U.2) := Submodule.finrank_le _
  have hq0 := finrank_quot_sub U.1
  have hq1 := finrank_quot_sub U.2
  show (Module.finrank K (V₀ ⧸ U.1) - Module.finrank K (LinearMap.range (quotMap φ U hU))) +
      Module.finrank K (LinearMap.range (quotMap φ U hU)) = Module.finrank K V₀ - Module.finrank K U.1 ∧
    Module.finrank K (LinearMap.range (quotMap φ U hU)) +
      (Module.finrank K (V₁ ⧸ U.2) - Module.finrank K (LinearMap.range (quotMap φ U hU))) =
      Module.finrank K V₁ - Module.finrank K U.2
  rw [hq0, hq1]
  exact ⟨Nat.sub_add_cancel (by omega), Nat.add_sub_cancel' (by omega)⟩

private lemma hallNum_eq_zero_of_dim_ne (K : Type*) [Field K] [Fintype K]
    (u v w : A2Class)
    (h : u.1 + u.2.1 + (v.1 + v.2.1) ≠ w.1 + w.2.1 ∨
         u.2.1 + u.2.2 + (v.2.1 + v.2.2) ≠ w.2.1 + w.2.2) :
    hallNum K u v w = 0 := by
  unfold hallNum
  apply Nat.card_eq_zero.mpr; left
  refine ⟨fun ⟨U, hU, hu, hv⟩ => ?_⟩
  have hdu := isoClass_restrict_dims (repMap K w) U hU
  have hdv := isoClass_quot_dims (repMap K w) U hU
  rw [hu] at hdu; rw [hv] at hdv
  have hl0 : Module.finrank K U.1 ≤ Module.finrank K (Fin (w.1 + w.2.1) → K) := Submodule.finrank_le _
  have hl1 : Module.finrank K U.2 ≤ Module.finrank K (Fin (w.2.1 + w.2.2) → K) := Submodule.finrank_le _
  simp only [Module.finrank_pi, Fintype.card_fin] at hdv hl0 hl1
  rcases h with h0 | h1 <;> omega

private lemma hallNum_unit_left (K : Type*) [Field K] [Fintype K] (v w : A2Class) :
    hallNum K (0, 0, 0) v w = if v = w then 1 else 0 := by
  unfold hallNum
  have hsub_iff : ∀ (U : Submodule K (Fin (w.1 + w.2.1) → K) × Submodule K (Fin (w.2.1 + w.2.2) → K)),
      (∃ hU : IsSubrep (repMap K w) U,
        isoClass ((repMap K w).restrict (fun x hx => hU x hx)) = (0, 0, 0) ∧
        isoClass (quotMap (repMap K w) U hU) = v) ↔
      (U = (⊥, ⊥) ∧ v = w) := by
    intro U
    constructor
    · rintro ⟨hU, hu, hv⟩
      have hdu := isoClass_restrict_dims (repMap K w) U hU
      rw [hu] at hdu; dsimp only at hdu; simp only [Nat.add_zero] at hdu
      have h0 : U.1 = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have h1 : U.2 = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have hUeq : U = (⊥, ⊥) := Prod.ext h0 h1
      subst hUeq
      refine ⟨rfl, ?_⟩
      rw [← hv]
      have hr : Module.finrank K (LinearMap.range (quotMap (repMap K w) (⊥, ⊥) hU)) = w.2.1 := by
        let e0 : (Fin (w.1 + w.2.1) → K) ≃ₗ[K] ((Fin (w.1 + w.2.1) → K) ⧸ (⊥ : Submodule K _)) :=
          (Submodule.quotEquivOfEqBot ⊥ rfl).symm
        let e1 : ((Fin (w.2.1 + w.2.2) → K) ⧸ (⊥ : Submodule K _)) ≃ₗ[K] (Fin (w.2.1 + w.2.2) → K) :=
          Submodule.quotEquivOfEqBot ⊥ rfl
        have hcomp : (e1.toLinearMap.comp (quotMap (repMap K w) (⊥, ⊥) hU)).comp e0.toLinearMap = repMap K w := by
          ext x; rfl
        have heq_range : Module.finrank K (LinearMap.range (quotMap (repMap K w) (⊥, ⊥) hU)) =
            Module.finrank K (LinearMap.range (repMap K w)) := by
          conv_rhs => rw [← hcomp]
          have h1 : LinearMap.range ((e1.toLinearMap.comp (quotMap (repMap K w) (⊥, ⊥) hU)).comp e0.toLinearMap) =
              LinearMap.range (e1.toLinearMap.comp (quotMap (repMap K w) (⊥, ⊥) hU)) :=
            LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e0.surjective)
          rw [h1, LinearMap.range_comp]
          exact (LinearEquiv.finrank_map_eq e1 _).symm
        rw [heq_range, finrank_repMap_range]
      dsimp only [isoClass]
      rw [hr, finrank_quot_sub, finrank_quot_sub, finrank_bot, finrank_bot]
      simp only [Module.finrank_pi, Fintype.card_fin, Nat.sub_zero, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
    · rintro ⟨hUeq, hvw⟩
      rw [hUeq, hvw]
      have hU : IsSubrep (repMap K w) (⊥, ⊥) := fun x hx => by
        rw [Submodule.mem_bot] at hx; rw [hx, map_zero]; exact Submodule.zero_mem _
      refine ⟨hU, ?_, ?_⟩
      · dsimp only [isoClass]
        have hr0 : Module.finrank K (LinearMap.range ((repMap K w).restrict (fun x hx => hU x hx))) = 0 := by
          have := LinearMap.finrank_range_le ((repMap K w).restrict (fun x hx => hU x hx))
          rw [finrank_bot] at this; omega
        simp [hr0, finrank_bot]
      · have hr : Module.finrank K (LinearMap.range (quotMap (repMap K w) (⊥, ⊥) hU)) = w.2.1 := by
          let e0 : (Fin (w.1 + w.2.1) → K) ≃ₗ[K] ((Fin (w.1 + w.2.1) → K) ⧸ (⊥ : Submodule K _)) :=
            (Submodule.quotEquivOfEqBot ⊥ rfl).symm
          let e1 : ((Fin (w.2.1 + w.2.2) → K) ⧸ (⊥ : Submodule K _)) ≃ₗ[K] (Fin (w.2.1 + w.2.2) → K) :=
            Submodule.quotEquivOfEqBot ⊥ rfl
          have hcomp : (e1.toLinearMap.comp (quotMap (repMap K w) (⊥, ⊥) hU)).comp e0.toLinearMap = repMap K w := by
            ext x; rfl
          have heq_range : Module.finrank K (LinearMap.range (quotMap (repMap K w) (⊥, ⊥) hU)) =
              Module.finrank K (LinearMap.range (repMap K w)) := by
            conv_rhs => rw [← hcomp]
            have h1 : LinearMap.range ((e1.toLinearMap.comp (quotMap (repMap K w) (⊥, ⊥) hU)).comp e0.toLinearMap) =
                LinearMap.range (e1.toLinearMap.comp (quotMap (repMap K w) (⊥, ⊥) hU)) :=
              LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e0.surjective)
            rw [h1, LinearMap.range_comp]
            exact (LinearEquiv.finrank_map_eq e1 _).symm
          rw [heq_range, finrank_repMap_range]
        dsimp only [isoClass]
        rw [hr, finrank_quot_sub, finrank_quot_sub, finrank_bot, finrank_bot]
        simp only [Module.finrank_pi, Fintype.card_fin, Nat.sub_zero, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  by_cases hvw : v = w
  · rw [if_pos hvw]
    have : Unique { U : Submodule K (Fin (w.1 + w.2.1) → K) × Submodule K (Fin (w.2.1 + w.2.2) → K) //
        ∃ hU : IsSubrep (repMap K w) U,
          isoClass ((repMap K w).restrict (fun x hx => hU x hx)) = (0, 0, 0) ∧
          isoClass (quotMap (repMap K w) U hU) = v } :=
      { default := ⟨(⊥, ⊥), (hsub_iff (⊥, ⊥)).mpr ⟨rfl, hvw⟩⟩
        uniq := fun ⟨U, h⟩ => Subtype.ext ((hsub_iff U).mp h).1 }
    exact Nat.card_unique
  · rw [if_neg hvw]
    apply Nat.card_eq_zero.mpr; left
    exact ⟨fun ⟨U, h⟩ => hvw ((hsub_iff U).mp h).2⟩

private lemma hallNum_unit_right (K : Type*) [Field K] [Fintype K] (u w : A2Class) :
    hallNum K u (0, 0, 0) w = if u = w then 1 else 0 := by
  unfold hallNum
  have hsub_iff : ∀ (U : Submodule K (Fin (w.1 + w.2.1) → K) × Submodule K (Fin (w.2.1 + w.2.2) → K)),
      (∃ hU : IsSubrep (repMap K w) U,
        isoClass ((repMap K w).restrict (fun x hx => hU x hx)) = u ∧
        isoClass (quotMap (repMap K w) U hU) = (0, 0, 0)) ↔
      (U = (⊤, ⊤) ∧ u = w) := by
    intro U
    constructor
    · rintro ⟨hU, hu, hv⟩
      have hdv := isoClass_quot_dims (repMap K w) U hU
      rw [hv] at hdv; simp only [Nat.add_zero] at hdv
      have hl0 : Module.finrank K U.1 ≤ Module.finrank K (Fin (w.1 + w.2.1) → K) := Submodule.finrank_le _
      have hl1 : Module.finrank K U.2 ≤ Module.finrank K (Fin (w.2.1 + w.2.2) → K) := Submodule.finrank_le _
      have h0 : U.1 = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
      have h1 : U.2 = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
      have hUeq : U = (⊤, ⊤) := Prod.ext h0 h1
      subst hUeq
      refine ⟨rfl, ?_⟩
      rw [← hu]
      have hr : Module.finrank K (LinearMap.range ((repMap K w).restrict (fun x hx => hU x hx))) = w.2.1 := by
        have hcomp : ((⊤ : Submodule K _).subtype.comp
            ((repMap K w).restrict (fun x hx => hU x hx))).comp (Submodule.topEquiv.symm.toLinearMap) =
            repMap K w := by ext x; rfl
        have h1 : LinearMap.range (((⊤ : Submodule K _).subtype.comp
            ((repMap K w).restrict (fun x hx => hU x hx))).comp Submodule.topEquiv.symm.toLinearMap) =
            Submodule.map (⊤ : Submodule K _).subtype
              (LinearMap.range ((repMap K w).restrict (fun x hx => hU x hx))) := by
          rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr Submodule.topEquiv.symm.surjective),
            LinearMap.range_comp]
        have h2 : Module.finrank K (Submodule.map (⊤ : Submodule K _).subtype
            (LinearMap.range ((repMap K w).restrict (fun x hx => hU x hx)))) =
            Module.finrank K (LinearMap.range ((repMap K w).restrict (fun x hx => hU x hx))) :=
          Submodule.finrank_map_subtype_eq _ _
        rw [← h2, ← h1, hcomp, finrank_repMap_range]
      dsimp only [isoClass]
      rw [hr, finrank_top, finrank_top]
      simp only [Module.finrank_pi, Fintype.card_fin, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
    · rintro ⟨hUeq, huw⟩
      rw [hUeq, huw]
      have hU : IsSubrep (repMap K w) (⊤, ⊤) := fun _ _ => Submodule.mem_top
      refine ⟨hU, ?_, ?_⟩
      · have hr : Module.finrank K (LinearMap.range ((repMap K w).restrict (fun x hx => hU x hx))) = w.2.1 := by
          have hcomp : ((⊤ : Submodule K _).subtype.comp
              ((repMap K w).restrict (fun x hx => hU x hx))).comp (Submodule.topEquiv.symm.toLinearMap) =
              repMap K w := by ext x; rfl
          have h1 : LinearMap.range (((⊤ : Submodule K _).subtype.comp
              ((repMap K w).restrict (fun x hx => hU x hx))).comp Submodule.topEquiv.symm.toLinearMap) =
              Submodule.map (⊤ : Submodule K _).subtype
                (LinearMap.range ((repMap K w).restrict (fun x hx => hU x hx))) := by
            rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr Submodule.topEquiv.symm.surjective),
              LinearMap.range_comp]
          have h2 : Module.finrank K (Submodule.map (⊤ : Submodule K _).subtype
              (LinearMap.range ((repMap K w).restrict (fun x hx => hU x hx)))) =
              Module.finrank K (LinearMap.range ((repMap K w).restrict (fun x hx => hU x hx))) :=
            Submodule.finrank_map_subtype_eq _ _
          rw [← h2, ← h1, hcomp, finrank_repMap_range]
        dsimp only [isoClass]
        rw [hr, finrank_top, finrank_top]
        simp only [Module.finrank_pi, Fintype.card_fin, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      · dsimp only [isoClass]
        have hr0 : Module.finrank K (LinearMap.range (quotMap (repMap K w) (⊤, ⊤) hU)) = 0 := by
          have := LinearMap.finrank_range_le (quotMap (repMap K w) (⊤, ⊤) hU)
          rw [finrank_quot_sub, finrank_top, Nat.sub_self] at this; omega
        simp [hr0, finrank_quot_sub, finrank_top]
  by_cases huw : u = w
  · rw [if_pos huw]
    have : Unique { U : Submodule K (Fin (w.1 + w.2.1) → K) × Submodule K (Fin (w.2.1 + w.2.2) → K) //
        ∃ hU : IsSubrep (repMap K w) U,
          isoClass ((repMap K w).restrict (fun x hx => hU x hx)) = u ∧
          isoClass (quotMap (repMap K w) U hU) = (0, 0, 0) } :=
      { default := ⟨(⊤, ⊤), (hsub_iff (⊤, ⊤)).mpr ⟨rfl, huw⟩⟩
        uniq := fun ⟨U, h⟩ => Subtype.ext ((hsub_iff U).mp h).1 }
    exact Nat.card_unique
  · rw [if_neg huw]
    apply Nat.card_eq_zero.mpr; left
    exact ⟨fun ⟨U, h⟩ => huw ((hsub_iff U).mp h).2⟩

private lemma hallMul_single_single (K : Type*) [Field K] [Fintype K]
    (u v : A2Class) (c₁ c₂ : ℤ) :
    hallMul K (Finsupp.single u c₁) (Finsupp.single v c₂) =
      let dim0 := u.1 + u.2.1 + v.1 + v.2.1
      let dim1 := u.2.1 + u.2.2 + v.2.1 + v.2.2
      ((Finset.range (min dim0 dim1 + 1)).image (fun r => (dim0 - r, r, dim1 - r))).sum
        (fun w => Finsupp.single w (c₁ * c₂ * (hallNum K u v w : ℤ))) := by
  unfold hallMul
  rw [Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_single_index (by simp)]

private lemma hallMul_add_left (K : Type*) [Field K] [Fintype K]
    (f₁ f₂ g : A2Class →₀ ℤ) :
    hallMul K (f₁ + f₂) g = hallMul K f₁ g + hallMul K f₂ g := by
  unfold hallMul
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun u c₁ c₂ => by
    ext w
    simp only [Finsupp.add_apply, Finsupp.sum, Finsupp.finsetSum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => ?_
    simp only [Finsupp.single_apply]; split_ifs <;> ring)]

private lemma hallMul_add_right (K : Type*) [Field K] [Fintype K]
    (f g₁ g₂ : A2Class →₀ ℤ) :
    hallMul K f (g₁ + g₂) = hallMul K f g₁ + hallMul K f g₂ := by
  unfold hallMul
  ext w
  rw [Finsupp.add_apply, Finsupp.sum_apply, Finsupp.sum_apply, Finsupp.sum_apply]
  have h1 : ∀ u fu, ((g₁ + g₂).sum fun v gv =>
      ((Finset.range (min (u.1 + u.2.1 + v.1 + v.2.1) (u.2.1 + u.2.2 + v.2.1 + v.2.2) + 1)).image
        (fun r => (u.1 + u.2.1 + v.1 + v.2.1 - r, r, u.2.1 + u.2.2 + v.2.1 + v.2.2 - r))).sum
        fun z => Finsupp.single z (fu * gv * (hallNum K u v z : ℤ))) w =
      (g₁.sum fun v gv =>
        ((Finset.range (min (u.1 + u.2.1 + v.1 + v.2.1) (u.2.1 + u.2.2 + v.2.1 + v.2.2) + 1)).image
          (fun r => (u.1 + u.2.1 + v.1 + v.2.1 - r, r, u.2.1 + u.2.2 + v.2.1 + v.2.2 - r))).sum
          fun z => Finsupp.single z (fu * gv * (hallNum K u v z : ℤ))) w +
      (g₂.sum fun v gv =>
        ((Finset.range (min (u.1 + u.2.1 + v.1 + v.2.1) (u.2.1 + u.2.2 + v.2.1 + v.2.2) + 1)).image
          (fun r => (u.1 + u.2.1 + v.1 + v.2.1 - r, r, u.2.1 + u.2.2 + v.2.1 + v.2.2 - r))).sum
          fun z => Finsupp.single z (fu * gv * (hallNum K u v z : ℤ))) w := by
    intro u fu
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun v c₁ c₂ => by
      ext z
      simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Finsupp.single_apply]; split_ifs <;> ring)]
    rfl
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun u _ => h1 u (f u)

private lemma hallMul_smul_left (K : Type*) [Field K] [Fintype K]
    (c : ℤ) (f g : A2Class →₀ ℤ) :
    hallMul K (c • f) g = c • hallMul K f g := by
  unfold hallMul
  ext w
  rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.sum_smul_index' (fun _ => by simp)]
  simp only [Finsupp.sum, Finsupp.finsetSum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => ?_
  simp only [Finsupp.single_apply]; split_ifs <;> ring

/-! ### Part 4: Exact Hall numbers for `A₂` -/

private lemma card_subrep_eq_of_unique {K : Type*} [Field K] [Fintype K]
    (u v w : A2Class)
    (U0 : Submodule K (Fin (w.1 + w.2.1) → K) × Submodule K (Fin (w.2.1 + w.2.2) → K))
    (hiff : ∀ U, (∃ hU : IsSubrep (repMap K w) U,
      isoClass ((repMap K w).restrict (fun x hx => hU x hx)) = u ∧
      isoClass (quotMap (repMap K w) U hU) = v) ↔ U = U0) :
    hallNum K u v w = 1 := by
  unfold hallNum
  have : Unique { U : Submodule K (Fin (w.1 + w.2.1) → K) × Submodule K (Fin (w.2.1 + w.2.2) → K) //
      ∃ hU : IsSubrep (repMap K w) U,
        isoClass ((repMap K w).restrict (fun x hx => hU x hx)) = u ∧
        isoClass (quotMap (repMap K w) U hU) = v } :=
    { default := ⟨U0, (hiff U0).mpr rfl⟩
      uniq := fun ⟨U, h⟩ => Subtype.ext ((hiff U).mp h) }
  exact Nat.card_unique

private lemma hallNum_eq_zero_of_none {K : Type*} [Field K] [Fintype K]
    (u v w : A2Class)
    (hno : ∀ U, ¬ ∃ hU : IsSubrep (repMap K w) U,
      isoClass ((repMap K w).restrict (fun x hx => hU x hx)) = u ∧
      isoClass (quotMap (repMap K w) U hU) = v) :
    hallNum K u v w = 0 := by
  unfold hallNum
  apply Nat.card_eq_zero.mpr; left
  exact ⟨fun ⟨U, h⟩ => hno U h⟩

private lemma finrank_range_zero_of_cod_bot {K V₀ V₁ : Type*} [Field K]
    [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    (φ : V₀ →ₗ[K] V₁) (U : Submodule K V₀ × Submodule K V₁) (hU : IsSubrep φ U)
    (h1 : U.2 = ⊥) :
    Module.finrank K (LinearMap.range (φ.restrict (fun x hx => hU x hx))) = 0 := by
  have hle : Module.finrank K (LinearMap.range (φ.restrict (fun x hx => hU x hx))) ≤
      Module.finrank K U.2 := Submodule.finrank_le _
  have hz : Module.finrank K U.2 = 0 := by rw [h1, finrank_bot]
  omega

private lemma finrank_range_zero_of_dom_bot {K V₀ V₁ : Type*} [Field K]
    [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    (φ : V₀ →ₗ[K] V₁) (U : Submodule K V₀ × Submodule K V₁) (hU : IsSubrep φ U)
    (h0 : U.1 = ⊥) :
    Module.finrank K (LinearMap.range (φ.restrict (fun x hx => hU x hx))) = 0 := by
  have hle := LinearMap.finrank_range_le (φ.restrict (fun x hx => hU x hx))
  have hz : Module.finrank K U.1 = 0 := by rw [h0, finrank_bot]
  omega

private lemma finrank_quot_range_zero_of_cod_top {K V₀ V₁ : Type*} [Field K]
    [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    (φ : V₀ →ₗ[K] V₁) (U : Submodule K V₀ × Submodule K V₁) (hU : IsSubrep φ U)
    (h1 : U.2 = ⊤) :
    Module.finrank K (LinearMap.range (quotMap φ U hU)) = 0 := by
  have hle : Module.finrank K (LinearMap.range (quotMap φ U hU)) ≤
      Module.finrank K (V₁ ⧸ U.2) := Submodule.finrank_le _
  have hz : Module.finrank K (V₁ ⧸ U.2) = 0 := by rw [finrank_quot_sub, h1, finrank_top, Nat.sub_self]
  omega

private lemma finrank_quot_range_zero_of_dom_top {K V₀ V₁ : Type*} [Field K]
    [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    (φ : V₀ →ₗ[K] V₁) (U : Submodule K V₀ × Submodule K V₁) (hU : IsSubrep φ U)
    (h0 : U.1 = ⊤) :
    Module.finrank K (LinearMap.range (quotMap φ U hU)) = 0 := by
  have hle := LinearMap.finrank_range_le (quotMap φ U hU)
  have hz : Module.finrank K (V₀ ⧸ U.1) = 0 := by rw [finrank_quot_sub, h0, finrank_top, Nat.sub_self]
  omega

private lemma finrank_range_eq_zero_iff {K V₀ V₁ : Type*} [Field K]
    [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    (ψ : V₀ →ₗ[K] V₁) :
    Module.finrank K (LinearMap.range ψ) = 0 ↔ ψ = 0 := by
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot]

private lemma repMap_zero_of_b0 (K : Type*) [Field K] (a c : ℕ) :
    repMap K (a, 0, c) = 0 := by
  ext v j; simp [repMap]

private lemma hallNum_bot_lines_S0_S0 (K : Type*) [Field K] [Fintype K] :
    hallNum K (1, 0, 0) (1, 0, 0) (2, 0, 0) = Fintype.card K + 1 := by
  unfold hallNum
  have heq : { U : Submodule K (Fin (2 + 0) → K) × Submodule K (Fin (0 + 0) → K) //
      ∃ hU : IsSubrep (repMap K (2, 0, 0)) U,
        isoClass ((repMap K (2, 0, 0)).restrict (fun x hx => hU x hx)) = (1, 0, 0) ∧
        isoClass (quotMap (repMap K (2, 0, 0)) U hU) = (1, 0, 0) } ≃
      { L : Submodule K (Fin (2 + 0) → K) // Module.finrank K L = 1 } :=
    { toFun := fun ⟨U, h⟩ => ⟨U.1, by
        rcases h with ⟨hU, hu, _⟩
        have hdu := isoClass_restrict_dims (repMap K (2, 0, 0)) U hU
        rw [hu] at hdu; dsimp only at hdu; omega⟩
      invFun := fun ⟨L, hL⟩ =>
        let hU : IsSubrep (repMap K (2, 0, 0)) (L, ⊥) := fun x _ => by
          rw [repMap_zero_of_b0]; simp
        ⟨(L, ⊥), hU, by
          have hr := finrank_range_zero_of_cod_bot (repMap K (2, 0, 0)) (L, ⊥) hU rfl
          dsimp only [isoClass]; rw [hr, hL, finrank_bot],
        by
          have hr := finrank_quot_range_zero_of_cod_top (repMap K (2, 0, 0)) (L, ⊥) hU
            (Submodule.eq_top_of_finrank_eq (by rw [finrank_bot]; simp))
          dsimp only [isoClass]; rw [hr, finrank_quot_sub, finrank_quot_sub, hL, finrank_bot]
          simp⟩
      left_inv := fun ⟨U, h⟩ => by
        rcases h with ⟨hU, hu, _⟩
        apply Subtype.ext; apply Prod.ext
        · rfl
        · dsimp only
          apply Eq.symm; apply Submodule.finrank_eq_zero.mp
          exact Nat.eq_zero_of_le_zero (by simpa using Submodule.finrank_le U.2)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr heq]
  exact card_finrank_one (by simp)

private lemma hallNum_bot_lines_S1_S1 (K : Type*) [Field K] [Fintype K] :
    hallNum K (0, 0, 1) (0, 0, 1) (0, 0, 2) = Fintype.card K + 1 := by
  unfold hallNum
  have heq : { U : Submodule K (Fin (0 + 0) → K) × Submodule K (Fin (0 + 2) → K) //
      ∃ hU : IsSubrep (repMap K (0, 0, 2)) U,
        isoClass ((repMap K (0, 0, 2)).restrict (fun x hx => hU x hx)) = (0, 0, 1) ∧
        isoClass (quotMap (repMap K (0, 0, 2)) U hU) = (0, 0, 1) } ≃
      { L : Submodule K (Fin (0 + 2) → K) // Module.finrank K L = 1 } :=
    { toFun := fun ⟨U, h⟩ => ⟨U.2, by
        rcases h with ⟨hU, hu, _⟩
        have hdu := isoClass_restrict_dims (repMap K (0, 0, 2)) U hU
        rw [hu] at hdu; dsimp only at hdu; omega⟩
      invFun := fun ⟨L, hL⟩ =>
        let hU : IsSubrep (repMap K (0, 0, 2)) (⊥, L) := fun x hx => by
          rw [Submodule.mem_bot] at hx; rw [hx, map_zero]; exact Submodule.zero_mem _
        ⟨(⊥, L), hU, by
          have hr := finrank_range_zero_of_dom_bot (repMap K (0, 0, 2)) (⊥, L) hU rfl
          dsimp only [isoClass]; rw [hr, hL, finrank_bot],
        by
          have hr := finrank_quot_range_zero_of_dom_top (repMap K (0, 0, 2)) (⊥, L) hU
            (Submodule.eq_top_of_finrank_eq (by rw [finrank_bot]; simp))
          dsimp only [isoClass]; rw [hr, finrank_quot_sub, finrank_quot_sub, hL, finrank_bot]
          simp⟩
      left_inv := fun ⟨U, h⟩ => by
        rcases h with ⟨hU, _, _⟩
        apply Subtype.ext; apply Prod.ext
        · dsimp only
          apply Eq.symm; apply Submodule.finrank_eq_zero.mp
          exact Nat.eq_zero_of_le_zero (by simpa using Submodule.finrank_le U.1)
        · rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr heq]
  exact card_finrank_one (by simp)

private lemma hallNum_S01_S0_201 (K : Type*) [Field K] [Fintype K] :
    hallNum K (1, 0, 1) (1, 0, 0) (2, 0, 1) = Fintype.card K + 1 := by
  unfold hallNum
  have heq : { U : Submodule K (Fin (2 + 0) → K) × Submodule K (Fin (0 + 1) → K) //
      ∃ hU : IsSubrep (repMap K (2, 0, 1)) U,
        isoClass ((repMap K (2, 0, 1)).restrict (fun x hx => hU x hx)) = (1, 0, 1) ∧
        isoClass (quotMap (repMap K (2, 0, 1)) U hU) = (1, 0, 0) } ≃
      { L : Submodule K (Fin (2 + 0) → K) // Module.finrank K L = 1 } :=
    { toFun := fun ⟨U, h⟩ => ⟨U.1, by
        rcases h with ⟨hU, hu, _⟩
        have hdu := isoClass_restrict_dims (repMap K (2, 0, 1)) U hU
        rw [hu] at hdu; dsimp only at hdu; omega⟩
      invFun := fun ⟨L, hL⟩ =>
        let hU : IsSubrep (repMap K (2, 0, 1)) (L, ⊤) := fun _ _ => Submodule.mem_top
        ⟨(L, ⊤), hU, by
          have hr : Module.finrank K (LinearMap.range ((repMap K (2, 0, 1)).restrict (fun x hx => hU x hx))) = 0 := by
            rw [finrank_range_eq_zero_iff]; ext x; simp [repMap_zero_of_b0]
          dsimp only [isoClass]; rw [hr, hL, finrank_top]; simp,
        by
          have hr := finrank_quot_range_zero_of_cod_top (repMap K (2, 0, 1)) (L, ⊤) hU rfl
          dsimp only [isoClass]; rw [hr, finrank_quot_sub, finrank_quot_sub, hL, finrank_top]
          simp⟩
      left_inv := fun ⟨U, h⟩ => by
        rcases h with ⟨hU, hu, _⟩
        apply Subtype.ext; apply Prod.ext
        · rfl
        · apply Eq.symm; apply Submodule.eq_top_of_finrank_eq
          have hdu := isoClass_restrict_dims (repMap K (2, 0, 1)) U hU
          rw [hu] at hdu; simp at hdu ⊢; omega
      right_inv := fun _ => rfl }
  rw [Nat.card_congr heq]
  exact card_finrank_one (by simp)

private lemma hallNum_S01_S1_102 (K : Type*) [Field K] [Fintype K] :
    hallNum K (1, 0, 1) (0, 0, 1) (1, 0, 2) = Fintype.card K + 1 := by
  unfold hallNum
  have heq : { U : Submodule K (Fin (1 + 0) → K) × Submodule K (Fin (0 + 2) → K) //
      ∃ hU : IsSubrep (repMap K (1, 0, 2)) U,
        isoClass ((repMap K (1, 0, 2)).restrict (fun x hx => hU x hx)) = (1, 0, 1) ∧
        isoClass (quotMap (repMap K (1, 0, 2)) U hU) = (0, 0, 1) } ≃
      { L : Submodule K (Fin (0 + 2) → K) // Module.finrank K L = 1 } :=
    { toFun := fun ⟨U, h⟩ => ⟨U.2, by
        rcases h with ⟨hU, hu, _⟩
        have hdu := isoClass_restrict_dims (repMap K (1, 0, 2)) U hU
        rw [hu] at hdu; dsimp only at hdu; omega⟩
      invFun := fun ⟨L, hL⟩ =>
        let hU : IsSubrep (repMap K (1, 0, 2)) (⊤, L) := fun x _ => by
          rw [repMap_zero_of_b0]; simp
        ⟨(⊤, L), hU, by
          have hr : Module.finrank K (LinearMap.range ((repMap K (1, 0, 2)).restrict (fun x hx => hU x hx))) = 0 := by
            rw [finrank_range_eq_zero_iff]; ext x; simp [repMap_zero_of_b0]
          dsimp only [isoClass]; rw [hr, hL, finrank_top]; simp,
        by
          have hr := finrank_quot_range_zero_of_dom_top (repMap K (1, 0, 2)) (⊤, L) hU rfl
          dsimp only [isoClass]; rw [hr, finrank_quot_sub, finrank_quot_sub, hL, finrank_top]
          simp⟩
      left_inv := fun ⟨U, h⟩ => by
        rcases h with ⟨hU, hu, _⟩
        apply Subtype.ext; apply Prod.ext
        · apply Eq.symm; apply Submodule.eq_top_of_finrank_eq
          have hdu := isoClass_restrict_dims (repMap K (1, 0, 2)) U hU
          rw [hu] at hdu; simp at hdu ⊢; omega
        · rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr heq]
  exact card_finrank_one (by simp)

private lemma hallNum_S01_S0_110 (K : Type*) [Field K] [Fintype K] :
    hallNum K (1, 0, 1) (1, 0, 0) (1, 1, 0) = 1 := by
  let kerφ : Submodule K (Fin (1 + 1) → K) := LinearMap.ker (repMap K (1, 1, 0))
  have hker_dim : Module.finrank K kerφ = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (repMap K (1, 1, 0))
    rw [finrank_repMap_range] at h
    have h' : 1 + Module.finrank K kerφ = 1 + 1 := by simpa [kerφ] using h
    exact Nat.add_left_cancel h'
  apply card_subrep_eq_of_unique (1, 0, 1) (1, 0, 0) (1, 1, 0) (kerφ, ⊤)
  intro U
  constructor
  · rintro ⟨hU, hu, _⟩
    have hdu := isoClass_restrict_dims (repMap K (1, 1, 0)) U hU
    rw [hu] at hdu; dsimp only at hdu; simp only [Nat.add_zero] at hdu
    have hU1 : U.2 = ⊤ := Submodule.eq_top_of_finrank_eq (by
      simp at hdu ⊢; omega)
    have hr : Module.finrank K (LinearMap.range ((repMap K (1, 1, 0)).restrict (fun x hx => hU x hx))) = 0 := by
      have := congrArg (fun t : A2Class => t.2.1) hu; exact this
    have hz : (repMap K (1, 1, 0)).restrict (fun x hx => hU x hx) = 0 :=
      (finrank_range_eq_zero_iff _).mp hr
    have hle : U.1 ≤ kerφ := fun x hx =>
      congrArg Subtype.val (LinearMap.congr_fun hz ⟨x, hx⟩)
    have hU0 : U.1 = kerφ := Submodule.eq_of_le_of_finrank_eq hle (hdu.1.symm.trans hker_dim.symm)
    exact Prod.ext hU0 hU1
  · rintro rfl
    have hU : IsSubrep (repMap K (1, 1, 0)) (kerφ, ⊤) := fun _ _ => Submodule.mem_top
    refine ⟨hU, ?_, ?_⟩
    · have hr : Module.finrank K (LinearMap.range ((repMap K (1, 1, 0)).restrict (fun x hx => hU x hx))) = 0 := by
        rw [finrank_range_eq_zero_iff]; ext ⟨x, hx⟩; exact congrFun hx _
      dsimp only [isoClass]; rw [hr, hker_dim, finrank_top]; simp [Module.finrank_pi]
    · have hr := finrank_quot_range_zero_of_cod_top (repMap K (1, 1, 0)) (kerφ, ⊤) hU rfl
      dsimp only [isoClass]; rw [hr, finrank_quot_sub, finrank_quot_sub, hker_dim, finrank_top]
      simp [Module.finrank_pi]

private lemma hallNum_P0_S0_110 (K : Type*) [Field K] [Fintype K] :
    hallNum K (0, 1, 0) (1, 0, 0) (1, 1, 0) = Fintype.card K := by
  classical
  let kerφ : Submodule K (Fin (1 + 1) → K) := LinearMap.ker (repMap K (1, 1, 0))
  have hker_dim : Module.finrank K kerφ = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (repMap K (1, 1, 0))
    rw [finrank_repMap_range] at h
    have h' : 1 + Module.finrank K kerφ = 1 + 1 := by simpa [kerφ] using h
    exact Nat.add_left_cancel h'
  unfold hallNum
  have heq : { U : Submodule K (Fin (1 + 1) → K) × Submodule K (Fin (1 + 0) → K) //
      ∃ hU : IsSubrep (repMap K (1, 1, 0)) U,
        isoClass ((repMap K (1, 1, 0)).restrict (fun x hx => hU x hx)) = (0, 1, 0) ∧
        isoClass (quotMap (repMap K (1, 1, 0)) U hU) = (1, 0, 0) } ≃
      { L : Submodule K (Fin (1 + 1) → K) // Module.finrank K L = 1 ∧ L ≠ kerφ } :=
    { toFun := fun ⟨U, h⟩ => ⟨U.1, by
        rcases h with ⟨hU, hu, _⟩
        refine ⟨?_, ?_⟩
        · have hdu := isoClass_restrict_dims (repMap K (1, 1, 0)) U hU
          rw [hu] at hdu; dsimp only at hdu; omega
        · intro hlk
          have hr : Module.finrank K (LinearMap.range ((repMap K (1, 1, 0)).restrict (fun x hx => hU x hx))) = 1 := by
            have := congrArg (fun t : A2Class => t.2.1) hu; exact this
          have hz : (repMap K (1, 1, 0)).restrict (fun x hx => hU x hx) = 0 := by
            ext ⟨x, hx⟩; rw [hlk] at hx; exact congrFun hx _
          rw [hz] at hr
          have : Module.finrank K (LinearMap.range (0 : U.1 →ₗ[K] U.2)) = 0 :=
            (finrank_range_eq_zero_iff _).mpr rfl
          exact one_ne_zero (hr.symm.trans this)⟩
      invFun := fun ⟨L, hL, hne⟩ =>
        let hU : IsSubrep (repMap K (1, 1, 0)) (L, ⊤) := fun _ _ => Submodule.mem_top
        ⟨(L, ⊤), hU, by
          have hnz : (repMap K (1, 1, 0)).restrict (fun x hx => hU x hx) ≠ 0 := by
            intro hz; apply hne
            apply Submodule.eq_of_le_of_finrank_eq
            · intro x hx
              exact congrArg Subtype.val (LinearMap.congr_fun hz ⟨x, hx⟩)
            · omega
          have hpos : 0 < Module.finrank K (LinearMap.range ((repMap K (1, 1, 0)).restrict (fun x hx => hU x hx))) := by
            by_contra h0; push Not at h0
            exact hnz ((finrank_range_eq_zero_iff _).mp (by omega))
          have hle : Module.finrank K (LinearMap.range ((repMap K (1, 1, 0)).restrict (fun x hx => hU x hx))) ≤ 1 := by
            have := LinearMap.finrank_range_le ((repMap K (1, 1, 0)).restrict (fun x hx => hU x hx))
            rw [show Module.finrank K (L, (⊤ : Submodule K _)).1 = 1 from hL] at this
            exact this
          have hr1 : Module.finrank K (LinearMap.range ((repMap K (1, 1, 0)).restrict (fun x hx => hU x hx))) = 1 := by
            omega
          dsimp only [isoClass]; rw [hr1, hL, finrank_top]; simp,
        by
          have hr := finrank_quot_range_zero_of_cod_top (repMap K (1, 1, 0)) (L, ⊤) hU rfl
          dsimp only [isoClass]; rw [hr, finrank_quot_sub, finrank_quot_sub, hL, finrank_top]
          simp⟩
      left_inv := fun ⟨U, h⟩ => by
        rcases h with ⟨hU, hu, _⟩
        apply Subtype.ext; apply Prod.ext
        · rfl
        · apply Eq.symm; apply Submodule.eq_top_of_finrank_eq
          have hdu := isoClass_restrict_dims (repMap K (1, 1, 0)) U hU
          rw [hu] at hdu; simp at hdu ⊢; omega
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [Nat.card_congr heq]
  have : FiniteDimensional K (Fin (1 + 1) → K) := inferInstance
  haveI : Fintype (Submodule K (Fin (1 + 1) → K)) := Fintype.ofFinite _
  let allL : Finset (Submodule K (Fin (1 + 1) → K)) :=
    Finset.univ.filter (fun L => Module.finrank K L = 1)
  have hmem_ker : kerφ ∈ allL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hker_dim⟩
  have hcard_all : allL.card = Fintype.card K + 1 := by
    have h1 := card_finrank_one (K := K) (V := Fin (1 + 1) → K) (by simp)
    rw [Nat.card_eq_fintype_card] at h1
    have h2 : Fintype.card { L : Submodule K (Fin (1 + 1) → K) // Module.finrank K L = 1 } = allL.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨L, hL⟩ => ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩
          invFun := fun ⟨L, hL⟩ => ⟨L, (Finset.mem_filter.mp hL).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    omega
  rw [Nat.card_eq_fintype_card]
  have h3 : Fintype.card { L : Submodule K (Fin (1 + 1) → K) // Module.finrank K L = 1 ∧ L ≠ kerφ } =
      (allL.erase kerφ).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨L, hL, hne⟩ =>
          ⟨L, Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩⟩
        invFun := fun ⟨L, hL⟩ =>
          ⟨L, (Finset.mem_filter.mp (Finset.mem_erase.mp hL).2).2, (Finset.mem_erase.mp hL).1⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [h3, Finset.card_erase_of_mem hmem_ker, hcard_all]; omega

private lemma hallNum_P0_S1_011 (K : Type*) [Field K] [Fintype K] :
    hallNum K (0, 1, 0) (0, 0, 1) (0, 1, 1) = 1 := by
  let rngφ : Submodule K (Fin (1 + 1) → K) := LinearMap.range (repMap K (0, 1, 1))
  have hrng_dim : Module.finrank K rngφ = 1 := finrank_repMap_range K (0, 1, 1)
  apply card_subrep_eq_of_unique (0, 1, 0) (0, 0, 1) (0, 1, 1) (⊤, rngφ)
  intro U
  constructor
  · rintro ⟨hU, hu, _⟩
    have hdu := isoClass_restrict_dims (repMap K (0, 1, 1)) U hU
    rw [hu] at hdu; dsimp only at hdu; simp only [Nat.add_zero] at hdu
    have hU0 : U.1 = ⊤ := Submodule.eq_top_of_finrank_eq (by
      simp at hdu ⊢; omega)
    have hle : rngφ ≤ U.2 := by
      rintro y ⟨x, rfl⟩
      exact hU x (hU0 ▸ Submodule.mem_top)
    have hU1 : U.2 = rngφ := (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
    exact Prod.ext hU0 hU1
  · rintro rfl
    have hU : IsSubrep (repMap K (0, 1, 1)) (⊤, rngφ) := fun x _ => ⟨x, rfl⟩
    refine ⟨hU, ?_, ?_⟩
    · have hr : Module.finrank K (LinearMap.range ((repMap K (0, 1, 1)).restrict (fun x hx => hU x hx))) = 1 := by
        have hcomp : rngφ.subtype.comp ((repMap K (0, 1, 1)).restrict (fun x hx => hU x hx)) =
            (repMap K (0, 1, 1)).comp (⊤ : Submodule K _).subtype := by ext x; rfl
        have h1 : LinearMap.range (rngφ.subtype.comp ((repMap K (0, 1, 1)).restrict (fun x hx => hU x hx))) =
            Submodule.map rngφ.subtype (LinearMap.range ((repMap K (0, 1, 1)).restrict (fun x hx => hU x hx))) :=
          LinearMap.range_comp _ _
        have h2 : LinearMap.range ((repMap K (0, 1, 1)).comp (⊤ : Submodule K _).subtype) = rngφ := by
          ext y; simp [rngφ]
        rw [← Submodule.finrank_map_subtype_eq rngφ, ← h1, hcomp, h2, hrng_dim]
      dsimp only [isoClass]; rw [hr, hrng_dim, finrank_top]; simp [Module.finrank_pi]
    · have hr := finrank_quot_range_zero_of_dom_top (repMap K (0, 1, 1)) (⊤, rngφ) hU rfl
      dsimp only [isoClass]; rw [hr, finrank_quot_sub, finrank_quot_sub, hrng_dim, finrank_top]
      simp [Module.finrank_pi]

private lemma hallNum_S01_S1_011 (K : Type*) [Field K] [Fintype K] :
    hallNum K (1, 0, 1) (0, 0, 1) (0, 1, 1) = 0 := by
  apply hallNum_eq_zero_of_none
  rintro U ⟨hU, hu, _⟩
  have hdu := isoClass_restrict_dims (repMap K (0, 1, 1)) U hU
  rw [hu] at hdu; dsimp only at hdu; simp only [Nat.add_zero] at hdu
  have hU0 : U.1 = ⊤ := Submodule.eq_top_of_finrank_eq (by
    simp at hdu ⊢; omega)
  have hr0 : Module.finrank K (LinearMap.range ((repMap K (0, 1, 1)).restrict (fun x hx => hU x hx))) = 0 := by
    have := congrArg (fun t : A2Class => t.2.1) hu; exact this
  have hz : (repMap K (0, 1, 1)).restrict (fun x hx => hU x hx) = 0 :=
    (finrank_range_eq_zero_iff _).mp hr0
  have hφ0 : repMap K (0, 1, 1) = 0 := by
    apply LinearMap.ext; intro x
    exact congrArg Subtype.val (LinearMap.congr_fun hz ⟨x, hU0 ▸ Submodule.mem_top⟩)
  have hr := finrank_repMap_range K (0, 1, 1)
  rw [hφ0, (finrank_range_eq_zero_iff _).mpr rfl] at hr
  dsimp only at hr; omega

private lemma hallNum_S0_S1_101 (K : Type*) [Field K] [Fintype K] :
    hallNum K (1, 0, 0) (0, 0, 1) (1, 0, 1) = 1 := by
  apply card_subrep_eq_of_unique (1, 0, 0) (0, 0, 1) (1, 0, 1) (⊤, ⊥)
  intro U
  constructor
  · rintro ⟨hU, hu, _⟩
    have hdu := isoClass_restrict_dims (repMap K (1, 0, 1)) U hU
    rw [hu] at hdu; dsimp only at hdu; simp only [Nat.add_zero] at hdu
    exact Prod.ext
      (Submodule.eq_top_of_finrank_eq (by simp at hdu ⊢; omega))
      (Submodule.finrank_eq_zero.mp hdu.2.symm)
  · rintro rfl
    have hU : IsSubrep (repMap K (1, 0, 1)) (⊤, ⊥) := fun x _ => by
      rw [repMap_zero_of_b0]; simp
    refine ⟨hU, ?_, ?_⟩
    · have hr := finrank_range_zero_of_cod_bot (repMap K (1, 0, 1)) (⊤, ⊥) hU rfl
      dsimp only [isoClass]; rw [hr, finrank_top, finrank_bot]; simp [Module.finrank_pi]
    · have hr := finrank_quot_range_zero_of_dom_top (repMap K (1, 0, 1)) (⊤, ⊥) hU rfl
      dsimp only [isoClass]; rw [hr, finrank_quot_sub, finrank_quot_sub, finrank_top, finrank_bot]
      simp [Module.finrank_pi]

private lemma hallNum_S0_S1_010 (K : Type*) [Field K] [Fintype K] :
    hallNum K (1, 0, 0) (0, 0, 1) (0, 1, 0) = 0 := by
  apply hallNum_eq_zero_of_none
  rintro U ⟨hU, hu, _⟩
  have hdu := isoClass_restrict_dims (repMap K (0, 1, 0)) U hU
  rw [hu] at hdu; dsimp only at hdu; simp only [Nat.add_zero] at hdu
  have hU0 : U.1 = ⊤ := Submodule.eq_top_of_finrank_eq (by
    simp at hdu ⊢; omega)
  have hU1 : U.2 = ⊥ := Submodule.finrank_eq_zero.mp hdu.2.symm
  have hv : repMap K (0, 1, 0) (fun _ => (1 : K)) ∈ U.2 := hU _ (hU0 ▸ Submodule.mem_top)
  rw [hU1, Submodule.mem_bot] at hv
  have h0 := congrFun hv ⟨0, by decide⟩
  simp [repMap] at h0

private lemma hallNum_S1_S0_101 (K : Type*) [Field K] [Fintype K] :
    hallNum K (0, 0, 1) (1, 0, 0) (1, 0, 1) = 1 := by
  apply card_subrep_eq_of_unique (0, 0, 1) (1, 0, 0) (1, 0, 1) (⊥, ⊤)
  intro U
  constructor
  · rintro ⟨hU, hu, _⟩
    have hdu := isoClass_restrict_dims (repMap K (1, 0, 1)) U hU
    rw [hu] at hdu; dsimp only at hdu; simp only [Nat.add_zero] at hdu
    exact Prod.ext
      (Submodule.finrank_eq_zero.mp hdu.1.symm)
      (Submodule.eq_top_of_finrank_eq (by simp at hdu ⊢; omega))
  · rintro rfl
    have hU : IsSubrep (repMap K (1, 0, 1)) (⊥, ⊤) := fun _ _ => Submodule.mem_top
    refine ⟨hU, ?_, ?_⟩
    · have hr := finrank_range_zero_of_dom_bot (repMap K (1, 0, 1)) (⊥, ⊤) hU rfl
      dsimp only [isoClass]; rw [hr, finrank_bot, finrank_top]; simp [Module.finrank_pi]
    · have hr := finrank_quot_range_zero_of_cod_top (repMap K (1, 0, 1)) (⊥, ⊤) hU rfl
      dsimp only [isoClass]; rw [hr, finrank_quot_sub, finrank_quot_sub, finrank_bot, finrank_top]
      simp [Module.finrank_pi]

private lemma hallNum_S1_S0_010 (K : Type*) [Field K] [Fintype K] :
    hallNum K (0, 0, 1) (1, 0, 0) (0, 1, 0) = 1 := by
  apply card_subrep_eq_of_unique (0, 0, 1) (1, 0, 0) (0, 1, 0) (⊥, ⊤)
  intro U
  constructor
  · rintro ⟨hU, hu, _⟩
    have hdu := isoClass_restrict_dims (repMap K (0, 1, 0)) U hU
    rw [hu] at hdu; dsimp only at hdu; simp only [Nat.add_zero] at hdu
    exact Prod.ext
      (Submodule.finrank_eq_zero.mp hdu.1.symm)
      (Submodule.eq_top_of_finrank_eq (by simp at hdu ⊢; omega))
  · rintro rfl
    have hU : IsSubrep (repMap K (0, 1, 0)) (⊥, ⊤) := fun _ _ => Submodule.mem_top
    refine ⟨hU, ?_, ?_⟩
    · have hr := finrank_range_zero_of_dom_bot (repMap K (0, 1, 0)) (⊥, ⊤) hU rfl
      dsimp only [isoClass]; rw [hr, finrank_bot, finrank_top]; simp [Module.finrank_pi]
    · have hr := finrank_quot_range_zero_of_cod_top (repMap K (0, 1, 0)) (⊥, ⊤) hU rfl
      dsimp only [isoClass]; rw [hr, finrank_quot_sub, finrank_quot_sub, finrank_bot, finrank_top]
      simp [Module.finrank_pi]

private lemma hallNum_S02_S1_201 (K : Type*) [Field K] [Fintype K] :
    hallNum K (2, 0, 0) (0, 0, 1) (2, 0, 1) = 1 := by
  apply card_subrep_eq_of_unique (2, 0, 0) (0, 0, 1) (2, 0, 1) (⊤, ⊥)
  intro U
  constructor
  · rintro ⟨hU, hu, _⟩
    have hdu := isoClass_restrict_dims (repMap K (2, 0, 1)) U hU
    rw [hu] at hdu; dsimp only at hdu; simp only [Nat.add_zero] at hdu
    exact Prod.ext
      (Submodule.eq_top_of_finrank_eq (by simp at hdu ⊢; omega))
      (Submodule.finrank_eq_zero.mp hdu.2.symm)
  · rintro rfl
    have hU : IsSubrep (repMap K (2, 0, 1)) (⊤, ⊥) := fun x _ => by
      rw [repMap_zero_of_b0]; simp
    refine ⟨hU, ?_, ?_⟩
    · have hr := finrank_range_zero_of_cod_bot (repMap K (2, 0, 1)) (⊤, ⊥) hU rfl
      dsimp only [isoClass]; rw [hr, finrank_top, finrank_bot]; simp [Module.finrank_pi]
    · have hr := finrank_quot_range_zero_of_dom_top (repMap K (2, 0, 1)) (⊤, ⊥) hU rfl
      dsimp only [isoClass]; rw [hr, finrank_quot_sub, finrank_quot_sub, finrank_top, finrank_bot]
      simp [Module.finrank_pi]

private lemma hallNum_S02_S1_110 (K : Type*) [Field K] [Fintype K] :
    hallNum K (2, 0, 0) (0, 0, 1) (1, 1, 0) = 0 := by
  apply hallNum_eq_zero_of_none
  rintro U ⟨hU, hu, _⟩
  have hdu := isoClass_restrict_dims (repMap K (1, 1, 0)) U hU
  rw [hu] at hdu; dsimp only at hdu; simp only [Nat.add_zero] at hdu
  have hU0 : U.1 = ⊤ := Submodule.eq_top_of_finrank_eq (by
    simp at hdu ⊢; omega)
  have hU1 : U.2 = ⊥ := Submodule.finrank_eq_zero.mp hdu.2.symm
  have hv : repMap K (1, 1, 0) (fun _ => (1 : K)) ∈ U.2 := hU _ (hU0 ▸ Submodule.mem_top)
  rw [hU1, Submodule.mem_bot] at hv
  have h0 := congrFun hv ⟨0, by decide⟩
  simp [repMap] at h0

private lemma hallNum_S1_S02_201 (K : Type*) [Field K] [Fintype K] :
    hallNum K (0, 0, 1) (2, 0, 0) (2, 0, 1) = 1 := by
  apply card_subrep_eq_of_unique (0, 0, 1) (2, 0, 0) (2, 0, 1) (⊥, ⊤)
  intro U
  constructor
  · rintro ⟨hU, hu, _⟩
    have hdu := isoClass_restrict_dims (repMap K (2, 0, 1)) U hU
    rw [hu] at hdu; dsimp only at hdu; simp only [Nat.add_zero] at hdu
    exact Prod.ext
      (Submodule.finrank_eq_zero.mp hdu.1.symm)
      (Submodule.eq_top_of_finrank_eq (by simp at hdu ⊢; omega))
  · rintro rfl
    have hU : IsSubrep (repMap K (2, 0, 1)) (⊥, ⊤) := fun _ _ => Submodule.mem_top
    refine ⟨hU, ?_, ?_⟩
    · have hr := finrank_range_zero_of_dom_bot (repMap K (2, 0, 1)) (⊥, ⊤) hU rfl
      dsimp only [isoClass]; rw [hr, finrank_bot, finrank_top]; simp [Module.finrank_pi]
    · have hr := finrank_quot_range_zero_of_cod_top (repMap K (2, 0, 1)) (⊥, ⊤) hU rfl
      dsimp only [isoClass]; rw [hr, finrank_quot_sub, finrank_quot_sub, finrank_bot, finrank_top]
      simp [Module.finrank_pi]

private lemma hallNum_S1_S02_110 (K : Type*) [Field K] [Fintype K] :
    hallNum K (0, 0, 1) (2, 0, 0) (1, 1, 0) = 1 := by
  apply card_subrep_eq_of_unique (0, 0, 1) (2, 0, 0) (1, 1, 0) (⊥, ⊤)
  intro U
  constructor
  · rintro ⟨hU, hu, _⟩
    have hdu := isoClass_restrict_dims (repMap K (1, 1, 0)) U hU
    rw [hu] at hdu; dsimp only at hdu; simp only [Nat.add_zero] at hdu
    exact Prod.ext
      (Submodule.finrank_eq_zero.mp hdu.1.symm)
      (Submodule.eq_top_of_finrank_eq (by simp at hdu ⊢; omega))
  · rintro rfl
    have hU : IsSubrep (repMap K (1, 1, 0)) (⊥, ⊤) := fun _ _ => Submodule.mem_top
    refine ⟨hU, ?_, ?_⟩
    · have hr := finrank_range_zero_of_dom_bot (repMap K (1, 1, 0)) (⊥, ⊤) hU rfl
      dsimp only [isoClass]; rw [hr, finrank_bot, finrank_top]; simp [Module.finrank_pi]
    · have hr := finrank_quot_range_zero_of_cod_top (repMap K (1, 1, 0)) (⊥, ⊤) hU rfl
      dsimp only [isoClass]; rw [hr, finrank_quot_sub, finrank_quot_sub, finrank_bot, finrank_top]
      simp [Module.finrank_pi]

private lemma hallNum_S12_S0_102 (K : Type*) [Field K] [Fintype K] :
    hallNum K (0, 0, 2) (1, 0, 0) (1, 0, 2) = 1 := by
  apply card_subrep_eq_of_unique (0, 0, 2) (1, 0, 0) (1, 0, 2) (⊥, ⊤)
  intro U
  constructor
  · rintro ⟨hU, hu, _⟩
    have hdu := isoClass_restrict_dims (repMap K (1, 0, 2)) U hU
    rw [hu] at hdu; dsimp only at hdu; simp only [Nat.add_zero] at hdu
    exact Prod.ext
      (Submodule.finrank_eq_zero.mp hdu.1.symm)
      (Submodule.eq_top_of_finrank_eq (by simp at hdu ⊢; omega))
  · rintro rfl
    have hU : IsSubrep (repMap K (1, 0, 2)) (⊥, ⊤) := fun _ _ => Submodule.mem_top
    refine ⟨hU, ?_, ?_⟩
    · have hr := finrank_range_zero_of_dom_bot (repMap K (1, 0, 2)) (⊥, ⊤) hU rfl
      dsimp only [isoClass]; rw [hr, finrank_bot, finrank_top]; simp [Module.finrank_pi]
    · have hr := finrank_quot_range_zero_of_cod_top (repMap K (1, 0, 2)) (⊥, ⊤) hU rfl
      dsimp only [isoClass]; rw [hr, finrank_quot_sub, finrank_quot_sub, finrank_bot, finrank_top]
      simp [Module.finrank_pi]

private lemma hallNum_S12_S0_011 (K : Type*) [Field K] [Fintype K] :
    hallNum K (0, 0, 2) (1, 0, 0) (0, 1, 1) = 1 := by
  apply card_subrep_eq_of_unique (0, 0, 2) (1, 0, 0) (0, 1, 1) (⊥, ⊤)
  intro U
  constructor
  · rintro ⟨hU, hu, _⟩
    have hdu := isoClass_restrict_dims (repMap K (0, 1, 1)) U hU
    rw [hu] at hdu; dsimp only at hdu; simp only [Nat.add_zero] at hdu
    exact Prod.ext
      (Submodule.finrank_eq_zero.mp hdu.1.symm)
      (Submodule.eq_top_of_finrank_eq (by simp at hdu ⊢; omega))
  · rintro rfl
    have hU : IsSubrep (repMap K (0, 1, 1)) (⊥, ⊤) := fun _ _ => Submodule.mem_top
    refine ⟨hU, ?_, ?_⟩
    · have hr := finrank_range_zero_of_dom_bot (repMap K (0, 1, 1)) (⊥, ⊤) hU rfl
      dsimp only [isoClass]; rw [hr, finrank_bot, finrank_top]; simp [Module.finrank_pi]
    · have hr := finrank_quot_range_zero_of_cod_top (repMap K (0, 1, 1)) (⊥, ⊤) hU rfl
      dsimp only [isoClass]; rw [hr, finrank_quot_sub, finrank_quot_sub, finrank_bot, finrank_top]
      simp [Module.finrank_pi]

private lemma hallNum_S0_S12_102 (K : Type*) [Field K] [Fintype K] :
    hallNum K (1, 0, 0) (0, 0, 2) (1, 0, 2) = 1 := by
  apply card_subrep_eq_of_unique (1, 0, 0) (0, 0, 2) (1, 0, 2) (⊤, ⊥)
  intro U
  constructor
  · rintro ⟨hU, hu, _⟩
    have hdu := isoClass_restrict_dims (repMap K (1, 0, 2)) U hU
    rw [hu] at hdu; dsimp only at hdu; simp only [Nat.add_zero] at hdu
    exact Prod.ext
      (Submodule.eq_top_of_finrank_eq (by simp at hdu ⊢; omega))
      (Submodule.finrank_eq_zero.mp hdu.2.symm)
  · rintro rfl
    have hU : IsSubrep (repMap K (1, 0, 2)) (⊤, ⊥) := fun x _ => by
      rw [repMap_zero_of_b0]; simp
    refine ⟨hU, ?_, ?_⟩
    · have hr := finrank_range_zero_of_cod_bot (repMap K (1, 0, 2)) (⊤, ⊥) hU rfl
      dsimp only [isoClass]; rw [hr, finrank_top, finrank_bot]; simp [Module.finrank_pi]
    · have hr := finrank_quot_range_zero_of_dom_top (repMap K (1, 0, 2)) (⊤, ⊥) hU rfl
      dsimp only [isoClass]; rw [hr, finrank_quot_sub, finrank_quot_sub, finrank_top, finrank_bot]
      simp [Module.finrank_pi]

private lemma hallNum_S0_S12_011 (K : Type*) [Field K] [Fintype K] :
    hallNum K (1, 0, 0) (0, 0, 2) (0, 1, 1) = 0 := by
  apply hallNum_eq_zero_of_none
  rintro U ⟨hU, hu, _⟩
  have hdu := isoClass_restrict_dims (repMap K (0, 1, 1)) U hU
  rw [hu] at hdu; dsimp only at hdu; simp only [Nat.add_zero] at hdu
  have hU0 : U.1 = ⊤ := Submodule.eq_top_of_finrank_eq (by
    simp at hdu ⊢; omega)
  have hU1 : U.2 = ⊥ := Submodule.finrank_eq_zero.mp hdu.2.symm
  have hv : repMap K (0, 1, 1) (fun _ => (1 : K)) ∈ U.2 := hU _ (hU0 ▸ Submodule.mem_top)
  rw [hU1, Submodule.mem_bot] at hv
  have h0 := congrFun hv ⟨0, by decide⟩
  simp [repMap] at h0

private lemma hallNum_P0_S0_201 (K : Type*) [Field K] [Fintype K] :
    hallNum K (0, 1, 0) (1, 0, 0) (2, 0, 1) = 0 := by
  apply hallNum_eq_zero_of_none
  rintro U ⟨hU, hu, _⟩
  have hr : Module.finrank K (LinearMap.range ((repMap K (2, 0, 1)).restrict (fun x hx => hU x hx))) = 1 := by
    have := congrArg (fun t : A2Class => t.2.1) hu; exact this
  have hz : (repMap K (2, 0, 1)).restrict (fun x hx => hU x hx) = 0 := by
    ext x; simp [repMap_zero_of_b0]
  rw [hz] at hr
  have := (finrank_range_eq_zero_iff (0 : U.1 →ₗ[K] U.2)).mpr rfl
  omega

private lemma hallNum_P0_S1_102 (K : Type*) [Field K] [Fintype K] :
    hallNum K (0, 1, 0) (0, 0, 1) (1, 0, 2) = 0 := by
  apply hallNum_eq_zero_of_none
  rintro U ⟨hU, hu, _⟩
  have hr : Module.finrank K (LinearMap.range ((repMap K (1, 0, 2)).restrict (fun x hx => hU x hx))) = 1 := by
    have := congrArg (fun t : A2Class => t.2.1) hu; exact this
  have hz : (repMap K (1, 0, 2)).restrict (fun x hx => hU x hx) = 0 := by
    ext x; simp [repMap_zero_of_b0]
  rw [hz] at hr
  have := (finrank_range_eq_zero_iff (0 : U.1 →ₗ[K] U.2)).mpr rfl
  omega

private lemma hallNum_S01_S0_range_eq (K : Type*) [Field K] [Fintype K] :
    hallNum K (1, 0, 1) (1, 0, 0) (1, 1, 0) = 1 := hallNum_S01_S0_110 K

private lemma hallA2_part (K : Type*) [Field K] [Fintype K] :
    let q : ℤ := Fintype.card K
    let E0 : A2Class →₀ ℤ := Finsupp.single (1, 0, 0) 1
    let E1 : A2Class →₀ ℤ := Finsupp.single (0, 0, 1) 1
    let P0 : A2Class →₀ ℤ := Finsupp.single (0, 1, 0) 1
    let S01 : A2Class →₀ ℤ := Finsupp.single (1, 0, 1) 1
    let unitH : A2Class →₀ ℤ := Finsupp.single (0, 0, 0) 1
    (∀ f : A2Class →₀ ℤ, hallMul K unitH f = f ∧ hallMul K f unitH = f) ∧
    hallMul K E0 E1 = S01 ∧
    hallMul K E1 E0 = P0 + S01 ∧
    hallMul K E1 E0 - hallMul K E0 E1 = P0 ∧
    P0 ≠ 0 ∧
    q • hallMul K (hallMul K E0 E0) E1 -
      (q + 1) • hallMul K (hallMul K E0 E1) E0 +
      hallMul K (hallMul K E1 E0) E0 = 0 ∧
    hallMul K (hallMul K E1 E1) E0 -
      (q + 1) • hallMul K (hallMul K E1 E0) E1 +
      q • hallMul K (hallMul K E0 E1) E1 = 0 := by
  intro q E0 E1 P0 S01 unitH
  have hE01 : hallMul K E0 E1 = S01 := by
    rw [hallMul_single_single]
    simp [show Finset.range 2 = {0, 1} by decide, hallNum_S0_S1_101, hallNum_S0_S1_010, S01]
  have hE10 : hallMul K E1 E0 = P0 + S01 := by
    rw [hallMul_single_single]
    simp [show Finset.range 2 = {0, 1} by decide, hallNum_S1_S0_101, hallNum_S1_S0_010, P0, S01, add_comm]
  have hE00 : hallMul K E0 E0 = (q + 1) • Finsupp.single (2, 0, 0) (1 : ℤ) := by
    rw [hallMul_single_single]
    simp [show Finset.range 1 = {0} by decide, hallNum_bot_lines_S0_S0, q, Finsupp.smul_single]
  have hE11 : hallMul K E1 E1 = (q + 1) • Finsupp.single (0, 0, 2) (1 : ℤ) := by
    rw [hallMul_single_single]
    simp [show Finset.range 1 = {0} by decide, hallNum_bot_lines_S1_S1, q, Finsupp.smul_single]
  refine ⟨?_, hE01, hE10, ?_, ?_, ?_, ?_⟩
  · intro f
    constructor
    · unfold hallMul
      rw [Finsupp.sum_single_index (by simp)]
      conv_rhs => rw [← Finsupp.sum_single f]
      congr 1; ext v gv
      have hmem : v ∈ (Finset.range (min (v.1 + v.2.1) (v.2.1 + v.2.2) + 1)).image
          (fun r => (v.1 + v.2.1 - r, r, v.2.1 + v.2.2 - r)) := by
        refine Finset.mem_image.mpr ⟨v.2.1, Finset.mem_range.mpr (by omega), ?_⟩
        exact Prod.ext (Nat.add_sub_cancel _ _) (Prod.ext rfl (Nat.add_sub_cancel_left _ _))
      simp only [zero_add, one_mul, hallNum_unit_left]
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hw; simp [Ne.symm hw]
      · intro h; exact (h hmem).elim
    · unfold hallMul
      conv_rhs => rw [← Finsupp.sum_single f]
      congr 1; ext u fu
      rw [Finsupp.sum_single_index (by simp)]
      have hmem : u ∈ (Finset.range (min (u.1 + u.2.1) (u.2.1 + u.2.2) + 1)).image
          (fun r => (u.1 + u.2.1 - r, r, u.2.1 + u.2.2 - r)) := by
        refine Finset.mem_image.mpr ⟨u.2.1, Finset.mem_range.mpr (by omega), ?_⟩
        exact Prod.ext (Nat.add_sub_cancel _ _) (Prod.ext rfl (Nat.add_sub_cancel_left _ _))
      simp only [add_zero, mul_one, hallNum_unit_right]
      rw [Finset.sum_eq_single u]
      · simp
      · intro w _ hw; simp [Ne.symm hw]
      · intro h; exact (h hmem).elim
  · rw [hE10, hE01]; abel
  · intro h0
    have := congrArg (fun f : A2Class →₀ ℤ => f (0, 1, 0)) h0
    simp [P0] at this
  · -- First quantum sl₃ Serre relation
    rw [hE00, hE01, hE10, hallMul_smul_left, hallMul_add_left]
    have hS02_E1 : hallMul K (Finsupp.single (2, 0, 0) 1) E1 = Finsupp.single (2, 0, 1) 1 := by
      rw [hallMul_single_single]
      simp [show Finset.range 2 = {0, 1} by decide, hallNum_S02_S1_201, hallNum_S02_S1_110]
    have hS01_E0 : hallMul K S01 E0 =
        Finsupp.single (2, 0, 1) (q + 1) + Finsupp.single (1, 1, 0) 1 := by
      rw [hallMul_single_single]
      simp [show Finset.range 2 = {0, 1} by decide, hallNum_S01_S0_201, hallNum_S01_S0_110, q, add_comm]
    have hP0_E0 : hallMul K P0 E0 = Finsupp.single (1, 1, 0) q := by
      rw [hallMul_single_single]
      simp [show Finset.range 2 = {0, 1} by decide, hallNum_P0_S0_201, hallNum_P0_S0_110, q]
    rw [hS02_E1, hS01_E0, hP0_E0]
    ext w
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.zero_apply,
      Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> ring
  · -- Second quantum sl₃ Serre relation
    rw [hE11, hE10, hE01, hallMul_smul_left, hallMul_add_left]
    have hS12_E0 : hallMul K (Finsupp.single (0, 0, 2) 1) E0 =
        Finsupp.single (1, 0, 2) 1 + Finsupp.single (0, 1, 1) 1 := by
      rw [hallMul_single_single]
      simp [show Finset.range 2 = {0, 1} by decide, hallNum_S12_S0_102, hallNum_S12_S0_011, add_comm]
    have hP0_E1 : hallMul K P0 E1 = Finsupp.single (0, 1, 1) 1 := by
      rw [hallMul_single_single]
      simp [show Finset.range 2 = {0, 1} by decide, hallNum_P0_S1_102, hallNum_P0_S1_011]
    have hS01_E1 : hallMul K S01 E1 = Finsupp.single (1, 0, 2) (q + 1) := by
      rw [hallMul_single_single]
      simp [show Finset.range 2 = {0, 1} by decide, hallNum_S01_S1_102, hallNum_S01_S1_011, q]
    rw [hS12_E0, hP0_E1, hS01_E1]
    ext w
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.zero_apply,
      Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> ring

end OMAMo306107Proof

theorem OMA.solution : type_of% @OMA.S_mo_306107.main :=
  ⟨OMAMo306107Proof.eulerRingel_part, OMAMo306107Proof.hallA2_part⟩
