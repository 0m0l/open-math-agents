import OMAStatements.S_mo_415983

namespace Mo415983Proof

/-- Restriction linear map from a subspace `V ≤ (Fin n → ℝ)` to coordinates in a finset `S`. -/
private def restrictMap {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) (S : Finset (Fin n)) :
    V →ₗ[ℝ] (S → ℝ) where
  toFun v i := v.1 i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinate evaluation functional `v ↦ v i` on `V`. -/
private def coordFun {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) (i : Fin n) : Module.Dual ℝ V where
  toFun v := v.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- If `v` is an extreme point of `[0, 1]^n ∩ V`, then the restriction map to its active
boundary coordinates `S(v) = {i | v i = 0 ∨ v i = 1}` is injective on `V`. -/
private lemma restrictMap_injective_of_extremePoint {n : ℕ} (V : Submodule ℝ (Fin n → ℝ))
    {v : Fin n → ℝ}
    (hv : v ∈ Set.extremePoints ℝ (Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ))))
    (S : Finset (Fin n)) (hS : ∀ i : Fin n, i ∈ S ↔ v i = 0 ∨ v i = 1) :
    Function.Injective (restrictMap V S) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  by_contra hw_ne
  have hv_icc : v ∈ Set.Icc (0 : Fin n → ℝ) 1 := hv.1.1
  have hv_V : v ∈ V := hv.1.2
  -- Pick `ε > 0` small enough that `v ± ε • w.1 ∈ [0, 1]^n`.
  have hcoord : ∀ i : Fin n, ∃ ε : ℝ, 0 < ε ∧
      0 ≤ v i + ε * w.1 i ∧ v i + ε * w.1 i ≤ 1 ∧
      0 ≤ v i - ε * w.1 i ∧ v i - ε * w.1 i ≤ 1 := by
    intro i
    by_cases hi : i ∈ S
    · have hwi : w.1 i = 0 := congr_fun hw ⟨i, hi⟩
      refine ⟨1, one_pos, ?_, ?_, ?_, ?_⟩
      · simpa [hwi] using hv_icc.1 i
      · simpa [hwi] using hv_icc.2 i
      · simpa [hwi] using hv_icc.1 i
      · simpa [hwi] using hv_icc.2 i
    · have h0 : 0 < v i := lt_of_le_of_ne (hv_icc.1 i) (fun h => hi ((hS i).mpr (Or.inl h.symm)))
      have h1 : v i < 1 := lt_of_le_of_ne (hv_icc.2 i) (fun h => hi ((hS i).mpr (Or.inr h)))
      let m := min (v i) (1 - v i)
      have hm : 0 < m := lt_min h0 (sub_pos.mpr h1)
      let ε := m / (|w.1 i| + 1)
      have hden : 0 < |w.1 i| + 1 := by positivity
      have hε_pos : 0 < ε := div_pos hm hden
      have hprod : |ε * w.1 i| ≤ m := by
        rw [abs_mul, abs_of_pos hε_pos]
        dsimp only [ε]
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        have h1' : m * |w.1 i| ≤ m * (|w.1 i| + 1) := by nlinarith
        exact h1'
      have hle_vi : |ε * w.1 i| ≤ v i := le_trans hprod (min_le_left _ _)
      have hle_1vi : |ε * w.1 i| ≤ 1 - v i := le_trans hprod (min_le_right _ _)
      have habs := abs_le.mp hle_vi
      have habs2 := abs_le.mp hle_1vi
      refine ⟨ε, hε_pos, ?_, ?_, ?_, ?_⟩ <;> linarith
  choose ε hε_pos hε_bound using hcoord
  let T : Finset ℝ := insert 1 (Finset.univ.image ε)
  have hT_nonempty : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ : ℝ := T.min' hT_nonempty
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact one_pos
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr'
      exact hε_pos i
  have hδ_le : ∀ i : Fin n, δ ≤ ε i := fun i =>
    Finset.min'_le T (ε i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ε (Finset.mem_univ i)))
  have hδ_bound : ∀ i : Fin n,
      0 ≤ v i + δ * w.1 i ∧ v i + δ * w.1 i ≤ 1 ∧
      0 ≤ v i - δ * w.1 i ∧ v i - δ * w.1 i ≤ 1 := by
    intro i
    have hle := hδ_le i
    have hεi := hε_pos i
    have hb := hε_bound i
    have ht0 : 0 ≤ δ / ε i := div_nonneg (le_of_lt hδ_pos) (le_of_lt hεi)
    have ht1 : δ / ε i ≤ 1 := (div_le_one hεi).mpr hle
    have hvi0 : 0 ≤ v i := hv_icc.1 i
    have hvi1 : v i ≤ 1 := hv_icc.2 i
    have hadd : v i + δ * w.1 i = (1 - δ / ε i) * v i + (δ / ε i) * (v i + ε i * w.1 i) := by
      field_simp [ne_of_gt hεi]; ring
    have hsub : v i - δ * w.1 i = (1 - δ / ε i) * v i + (δ / ε i) * (v i - ε i * w.1 i) := by
      field_simp [ne_of_gt hεi]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hadd]; nlinarith
    · rw [hadd]; nlinarith
    · rw [hsub]; nlinarith
    · rw [hsub]; nlinarith
  let x := v + δ • w.1
  let y := v - δ • w.1
  have hxK : x ∈ Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ)) :=
    ⟨⟨fun i => (hδ_bound i).1, fun i => (hδ_bound i).2.1⟩,
     V.add_mem hv_V (V.smul_mem δ w.2)⟩
  have hyK : y ∈ Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ)) :=
    ⟨⟨fun i => (hδ_bound i).2.2.1, fun i => (hδ_bound i).2.2.2⟩,
     V.sub_mem hv_V (V.smul_mem δ w.2)⟩
  have hv_mid : v ∈ openSegment ℝ x y := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext i
    dsimp only [x, y, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hxv : x = v := hv.2 hxK hyK hv_mid
  have hδw : δ • w.1 = 0 := by
    have : v + δ • w.1 = v + 0 := by simpa [x] using hxv
    exact add_left_cancel this
  have hw0 : w.1 = 0 := (smul_eq_zero.mp hδw).resolve_left (ne_of_gt hδ_pos)
  exact hw_ne (Subtype.ext hw0)

/-- If `restrictMap V S` is injective and `finrank ℝ V = m`, then there exists a subset `I ⊆ S`
of cardinality `m` such that `restrictMap V I` is already injective. -/
private lemma exists_subset_card_injective {n m : ℕ} (V : Submodule ℝ (Fin n → ℝ))
    (hm : Module.finrank ℝ V = m) (S : Finset (Fin n))
    (hinj : Function.Injective (restrictMap V S)) :
    ∃ I : Finset (Fin n), I ⊆ S ∧ I.card = m ∧ Function.Injective (restrictMap V I) := by
  classical
  have hspan : Submodule.span ℝ (Set.range (fun i : S => coordFun V i.1)) = ⊤ := by
    by_contra hne
    set W : Submodule ℝ (Module.Dual ℝ V) := Submodule.span ℝ (Set.range (fun i : S => coordFun V i.1))
    have hlt : Module.finrank ℝ W < Module.finrank ℝ (Module.Dual ℝ V) :=
      Submodule.finrank_lt hne
    have hdual_dim : Module.finrank ℝ (Module.Dual ℝ V) = Module.finrank ℝ V :=
      Subspace.dual_finrank_eq
    -- By dimension, the annihilator of `W` in `V` is nontrivial, giving a nonzero `v ∈ V`
    -- killed by all `coordFun V i` for `i ∈ S`.
    let evalMap : V →ₗ[ℝ] Module.Dual ℝ W :=
      { toFun := fun v =>
          { toFun := fun φ => φ.1 v
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        map_add' := fun v₁ v₂ => by ext φ; exact map_add φ.1 v₁ v₂
        map_smul' := fun c v => by ext φ; exact map_smul φ.1 c v }
    have hW_dual : Module.finrank ℝ (Module.Dual ℝ W) = Module.finrank ℝ W := by
      let bW := Module.Basis.ofVectorSpace ℝ W
      exact (Module.finrank_eq_card_basis bW.dualBasis).trans (Module.finrank_eq_card_basis bW).symm
    have hdim_lt : Module.finrank ℝ (Module.Dual ℝ W) < Module.finrank ℝ V := by
      rw [hW_dual, ← hdual_dim]
      exact hlt
    have hnot_inj : ¬ Function.Injective evalMap := by
      intro hev
      have hle := LinearMap.finrank_le_finrank_of_injective hev
      omega
    rw [injective_iff_map_eq_zero] at hnot_inj
    push Not at hnot_inj
    obtain ⟨v, hv_zero, hv_ne⟩ := hnot_inj
    have hv_restrict : restrictMap V S v = 0 := by
      funext ⟨i, hi⟩
      have hmem : coordFun V i ∈ W := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      have h0 : evalMap v ⟨coordFun V i, hmem⟩ = 0 := by rw [hv_zero]; rfl
      exact h0
    have hv0 : v = 0 := hinj (hv_restrict.trans (map_zero _).symm)
    exact hv_ne hv0
  -- Extract a basis of `Module.Dual ℝ V` from `Set.range (fun i : S => coordFun V i.1)`.
  obtain ⟨t, ht_sub, ht_span, ht_indep⟩ :=
    exists_linearIndependent ℝ (Set.range (fun i : S => coordFun V i.1))
  rw [hspan] at ht_span
  let b : Module.Basis t ℝ (Module.Dual ℝ V) :=
    Module.Basis.mk ht_indep (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, ht_span])
  have ht_fin : t.Finite := (Set.finite_range (fun i : S => coordFun V i.1)).subset ht_sub
  have : Finite t := ht_fin.to_subtype
  let : Fintype t := Fintype.ofFinite t
  have ht_card : Fintype.card t = m := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Subspace.dual_finrank_eq, hm] at h1
    exact h1.symm
  choose idx hidx using fun φ : t => ht_sub φ.2
  have hidx_inj : Function.Injective idx := by
    intro φ₁ φ₂ heq
    apply Subtype.ext
    rw [← hidx φ₁, ← hidx φ₂, heq]
  let I : Finset (Fin n) := Finset.univ.image (fun φ : t => (idx φ).1)
  have hI_sub : I ⊆ S := by
    intro i hi
    obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp hi
    exact (idx φ).2
  have hI_card : I.card = m := by
    have hinj' : Function.Injective (fun φ : t => (idx φ).1) :=
      fun φ₁ φ₂ h => hidx_inj (Subtype.ext h)
    rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, ht_card]
  have hI_inj : Function.Injective (restrictMap V I) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    -- Every basis vector of `Dual ℝ V` vanishes on `v`, so every linear functional vanishes on `v`.
    have hall : ∀ φ : Module.Dual ℝ V, φ v = 0 := by
      intro φ
      have hmem : φ ∈ Submodule.span ℝ (Set.range (b : t → Module.Dual ℝ V)) := by
        rw [b.span_eq]; trivial
      refine Submodule.span_induction (p := fun ψ _ => ψ v = 0)
        (fun ψ hψ => ?_)
        rfl
        (fun ψ₁ ψ₂ _ _ h1 h2 => by change ψ₁ v + ψ₂ v = 0; rw [h1, h2, add_zero])
        (fun c ψ _ h1 => by change c * ψ v = 0; rw [h1, mul_zero])
        hmem
      obtain ⟨u, rfl⟩ := hψ
      have hbu : b u = u.1 := Module.Basis.mk_apply _ _ u
      rw [hbu, ← hidx u]
      have hmemI : (idx u).1 ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ u)
      exact congr_fun hv ⟨(idx u).1, hmemI⟩
    by_contra hv_ne
    have hv1_ne : v.1 ≠ 0 := fun h => hv_ne (Subtype.ext h)
    obtain ⟨i, hi⟩ : ∃ i : Fin n, v.1 i ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hv1_ne (funext h0)
    exact hi (hall (coordFun V i))
  exact ⟨I, hI_sub, hI_card, hI_inj⟩

/-- Main theorem: the number of extreme points of `[0, 1]^n ∩ V` (where `finrank V = m` and `1 ∈ V`)
is at most `2 + n.choose m * (2 ^ m - 2)`. -/
private lemma main_proof (n m : ℕ) (V : Submodule ℝ (Fin n → ℝ))
    (hm : Module.finrank ℝ V = m) (h1V : (1 : Fin n → ℝ) ∈ V) :
    (Set.extremePoints ℝ (Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ)))).encard ≤
      ((2 + n.choose m * (2 ^ m - 2) : ℕ) : ℕ∞) := by
  classical
  set K : Set (Fin n → ℝ) := Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ))
  set E : Set (Fin n → ℝ) := Set.extremePoints ℝ K
  set E0 : Set (Fin n → ℝ) := E \ ({(0 : Fin n → ℝ), (1 : Fin n → ℝ)} : Set (Fin n → ℝ))
  -- Split `E ⊆ {0, 1} ∪ E0`.
  have hsub_union : E ⊆ ({(0 : Fin n → ℝ), (1 : Fin n → ℝ)} : Set (Fin n → ℝ)) ∪ E0 := by
    intro v hv
    by_cases h01 : v = 0 ∨ v = 1
    · exact Or.inl h01
    · exact Or.inr ⟨hv, h01⟩
  -- Define the finite index set of pairs `(I, b)` with `|I| = m` and `b : Fin n → Bool`
  -- supported on `I` and neither all-false nor all-true on `I`.
  let validPairs : Finset (Finset (Fin n) × (Fin n → Bool)) :=
    (Finset.univ.powersetCard m).biUnion (fun I =>
      ((Finset.univ : Finset (I → Bool)).filter (fun b =>
        (∃ i : I, b i = true) ∧ (∃ i : I, b i = false))).image
        (fun b => (I, fun j => if hj : j ∈ I then b ⟨j, hj⟩ else false)))
  have hvalid_card : validPairs.card ≤ n.choose m * (2 ^ m - 2) := by
    refine le_trans Finset.card_biUnion_le ?_
    have hterm : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        (((Finset.univ : Finset (I → Bool)).filter (fun b =>
          (∃ i : I, b i = true) ∧ (∃ i : I, b i = false))).image
          (fun b => (I, fun j => if hj : j ∈ I then b ⟨j, hj⟩ else false))).card ≤
        2 ^ m - 2 := by
      intro I hI
      have hI_card : I.card = m := (Finset.mem_powersetCard.mp hI).2
      refine le_trans Finset.card_image_le ?_
      by_cases hm0 : m = 0
      · have hfilt_empty : ((Finset.univ : Finset (I → Bool)).filter (fun b =>
            (∃ i : I, b i = true) ∧ (∃ i : I, b i = false))) = ∅ := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨⟨⟨i, hi⟩, _⟩, _⟩
          have : I = ∅ := Finset.card_eq_zero.mp (hI_card.trans hm0)
          subst this
          exact Finset.notMem_empty i hi
        rw [hfilt_empty, Finset.card_empty]
        exact Nat.zero_le _
      · have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨i0, hi0⟩ := hI_ne
        let fFalse : I → Bool := fun _ => false
        let fTrue : I → Bool := fun _ => true
        have hne_ft : fFalse ≠ fTrue := by
          intro h
          have := congr_fun h ⟨i0, hi0⟩
          simp [fFalse, fTrue] at this
        let F := (Finset.univ : Finset (I → Bool)).filter (fun b =>
          (∃ i : I, b i = true) ∧ (∃ i : I, b i = false))
        have hsub_sdiff : F ⊆ (Finset.univ : Finset (I → Bool)) \ {fFalse, fTrue} := by
          intro b hb
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or]
          constructor
          · intro hbf
            subst hbf
            obtain ⟨i, hi⟩ := hb.1
            simp [fFalse] at hi
          · intro hbt
            subst hbt
            obtain ⟨i, hi⟩ := hb.2
            simp [fTrue] at hi
        have hle := Finset.card_le_card hsub_sdiff
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_coe, hI_card, Finset.card_pair hne_ft] at hle
        exact hle
    calc ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            (((Finset.univ : Finset (I → Bool)).filter (fun b =>
              (∃ i : I, b i = true) ∧ (∃ i : I, b i = false))).image
              (fun b => (I, fun j => if hj : j ∈ I then b ⟨j, hj⟩ else false))).card
        ≤ ∑ _I ∈ (Finset.univ : Finset (Fin n)).powersetCard m, (2 ^ m - 2) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.univ : Finset (Fin n)).powersetCard m).card * (2 ^ m - 2) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = n.choose m * (2 ^ m - 2) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- Every `v ∈ E0` maps injectively into `validPairs` via its witness `(I, b)` with `restrictMap V I` injective.
  have hE0_witness : ∀ v : E0,
      ∃ p : Finset (Fin n) × (Fin n → Bool),
        p ∈ validPairs ∧
        Function.Injective (restrictMap V p.1) ∧
        ∀ i ∈ p.1, v.1 i = if p.2 i then 1 else 0 := by
    intro ⟨v, hvE, hv01⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun i => v i = 0 ∨ v i = 1)
    have hS : ∀ i : Fin n, i ∈ S ↔ v i = 0 ∨ v i = 1 := fun i => by simp [S]
    have hS_inj := restrictMap_injective_of_extremePoint V hvE S hS
    obtain ⟨I, hIS, hI_card, hI_inj⟩ := exists_subset_card_injective V hm S hS_inj
    let b : I → Bool := fun i => decide (v i.1 = 1)
    have hb_val : ∀ i : I, v i.1 = if b i then 1 else 0 := by
      intro ⟨i, hi⟩
      have h01 := (hS i).mp (hIS hi)
      rcases h01 with h0 | h1
      · simp [b, h0]
      · simp [b, h1]
    have hb_true : ∃ i : I, b i = true := by
      by_contra hnone
      push Not at hnone
      have hv0 : restrictMap V I ⟨v, hvE.1.2⟩ = restrictMap V I 0 := by
        funext i
        have hi := hb_val i
        have hbf : b i = false := Bool.eq_false_iff.mpr (hnone i)
        simp [restrictMap, hi, hbf]
      have heq : (⟨v, hvE.1.2⟩ : V) = 0 := hI_inj hv0
      exact hv01 (Or.inl (congr_arg Subtype.val heq))
    have hb_false : ∃ i : I, b i = false := by
      by_contra hnone
      push Not at hnone
      have hv1 : restrictMap V I ⟨v, hvE.1.2⟩ = restrictMap V I ⟨1, h1V⟩ := by
        funext i
        have hi := hb_val i
        have hbt : b i = true := by
          cases h : b i
          · exact absurd h (hnone i)
          · rfl
        simp [restrictMap, hi, hbt]
      have heq : (⟨v, hvE.1.2⟩ : V) = ⟨1, h1V⟩ := hI_inj hv1
      exact hv01 (Or.inr (congr_arg Subtype.val heq))
    let p : Finset (Fin n) × (Fin n → Bool) :=
      (I, fun j => if hj : j ∈ I then b ⟨j, hj⟩ else false)
    refine ⟨p, ?_, hI_inj, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI_card⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_true, hb_false⟩, rfl⟩
    · intro i hi
      simpa [p, hi] using hb_val ⟨i, hi⟩
  choose f hf_mem hf_inj hf_eq using hE0_witness
  -- `f : E0 → Finset (Fin n) × (Fin n → Bool)` is injective!
  have hf_injective : Function.Injective f := by
    intro v₁ v₂ hfeq
    apply Subtype.ext
    have hV : (⟨v₁.1, v₁.2.1.1.2⟩ : V) = ⟨v₂.1, v₂.2.1.1.2⟩ := by
      apply hf_inj v₁
      funext ⟨i, hi⟩
      have h1 := hf_eq v₁ i hi
      have h2 := hf_eq v₂ i (hfeq ▸ hi)
      have h2' : v₂.1 i = if (f v₁).2 i then 1 else 0 := by simpa [hfeq] using h2
      exact h1.trans h2'.symm
    exact congr_arg (fun u : V => u.1) hV
  have hE0_le : E0.encard ≤ (validPairs.card : ℕ∞) := by
    rw [← ENat.card_coe_set_eq]
    calc ENat.card E0 ≤ ENat.card validPairs :=
          ENat.card_le_card_of_injective (f := fun v : E0 => (⟨f v, hf_mem v⟩ : validPairs))
            (fun v₁ v₂ h => hf_injective (congr_arg Subtype.val h))
      _ = (validPairs.card : ℕ∞) := by rw [ENat.card_eq_coe_fintype_card, Fintype.card_coe]
  have h01_le : ({(0 : Fin n → ℝ), (1 : Fin n → ℝ)} : Set (Fin n → ℝ)).encard ≤ 2 := by
    calc ({(0 : Fin n → ℝ), (1 : Fin n → ℝ)} : Set (Fin n → ℝ)).encard
        ≤ ({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)).encard + ({(1 : Fin n → ℝ)} : Set (Fin n → ℝ)).encard := by
          rw [Set.insert_eq]
          exact Set.encard_union_le {(0 : Fin n → ℝ)} {(1 : Fin n → ℝ)}
      _ = 1 + 1 := by rw [Set.encard_singleton, Set.encard_singleton]
      _ = 2 := by norm_num
  calc E.encard
      ≤ (({(0 : Fin n → ℝ), (1 : Fin n → ℝ)} : Set (Fin n → ℝ)) ∪ E0).encard :=
        Set.encard_le_encard hsub_union
    _ ≤ ({(0 : Fin n → ℝ), (1 : Fin n → ℝ)} : Set (Fin n → ℝ)).encard + E0.encard :=
        Set.encard_union_le _ _
    _ ≤ 2 + (validPairs.card : ℕ∞) := add_le_add h01_le hE0_le
    _ ≤ 2 + ((n.choose m * (2 ^ m - 2) : ℕ) : ℕ∞) :=
        add_le_add le_rfl (Nat.cast_le.mpr hvalid_card)
    _ = ((2 + n.choose m * (2 ^ m - 2) : ℕ) : ℕ∞) := by
        push_cast; rfl

end Mo415983Proof

theorem OMA.solution : type_of% @OMA.S_mo_415983.main :=
  Mo415983Proof.main_proof
