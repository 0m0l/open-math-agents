import OMAReductions.R_mo_491212_R1

namespace OMA.P_mo_491212_R1_H1

open Filter OMA.S_mo_491212
open scoped BigOperators

private def layer0 {n : ℕ} (L : Layering n) : Finset (Fin n) :=
  Finset.univ.filter fun x => L x = 0

private def layer1 {n : ℕ} (L : Layering n) : Finset (Fin n) :=
  Finset.univ.filter fun x => L x = 1

private def layer2 {n : ℕ} (L : Layering n) : Finset (Fin n) :=
  Finset.univ.filter fun x => L x = 2

private lemma optionalPairs_eq_union {n : ℕ} (L : Layering n) :
    optionalPairs L = (layer0 L ×ˢ layer1 L) ∪ (layer1 L ×ˢ layer2 L) := by
  ext ⟨x, y⟩
  simp only [optionalPairs, layer0, layer1, layer2, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_product]
  constructor
  · intro h
    have hx := (L x).isLt
    have hy := (L y).isLt
    have h01 : (L x).val = 0 ∨ (L x).val = 1 := by omega
    rcases h01 with hx0 | hx1
    · left; exact ⟨Fin.ext hx0, Fin.ext (by omega)⟩
    · right; exact ⟨Fin.ext hx1, Fin.ext (by omega)⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> simp [hx, hy]

private lemma layers_card_sum {n : ℕ} (L : Layering n) :
    (layer0 L).card + (layer1 L).card + (layer2 L).card = n := by
  have hu : layer0 L ∪ layer1 L ∪ layer2 L = Finset.univ := by
    ext x
    simp only [layer0, layer1, layer2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    have hx := (L x).isLt
    have : (L x).val = 0 ∨ (L x).val = 1 ∨ (L x).val = 2 := by omega
    rcases this with h0 | h1 | h2
    · left; left; exact Fin.ext h0
    · left; right; exact Fin.ext h1
    · right; exact Fin.ext h2
  have h01 : Disjoint (layer0 L) (layer1 L) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [layer0, layer1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact absurd (h1.symm.trans h2) (by decide)
  have h012 : Disjoint (layer0 L ∪ layer1 L) (layer2 L) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [layer0, layer1, layer2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    rcases h1 with h0 | h1
    · exact absurd (h0.symm.trans h2) (by decide)
    · exact absurd (h1.symm.trans h2) (by decide)
  have hc := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint h012, Finset.card_union_of_disjoint h01,
    Finset.card_univ, Fintype.card_fin] at hc
  exact hc

private lemma optionalPairs_card {n : ℕ} (L : Layering n) :
    (optionalPairs L).card = (layer1 L).card * (n - (layer1 L).card) := by
  have hdisj : Disjoint (layer0 L ×ˢ layer1 L) (layer1 L ×ˢ layer2 L) := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [layer0, layer1, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    exact absurd (h1.1.symm.trans h2.1) (by decide)
  rw [optionalPairs_eq_union, Finset.card_union_of_disjoint hdisj,
    Finset.card_product, Finset.card_product]
  have hsum := layers_card_sum L
  have h02 : (layer0 L).card + (layer2 L).card = n - (layer1 L).card := by omega
  calc (layer0 L).card * (layer1 L).card + (layer1 L).card * (layer2 L).card
      = (layer1 L).card * ((layer0 L).card + (layer2 L).card) := by ring
    _ = (layer1 L).card * (n - (layer1 L).card) := by rw [h02]

private lemma normalizer_pos (n : ℕ) : 0 < normalizer n := by
  unfold normalizer
  have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hle := Finset.single_le_sum
    (f := fun b => n.choose b * 2 ^ (n - b) * 2 ^ (b * (n - b)))
    (fun _ _ => Nat.zero_le _) h0
  have hpos : 0 < n.choose 0 * 2 ^ (n - 0) * 2 ^ (0 * (n - 0)) := by
    simp only [Nat.choose_zero_right, Nat.sub_zero, zero_mul, pow_zero, one_mul, mul_one]
    positivity
  omega

private lemma card_layering_fixed_M {n : ℕ} (M : Finset (Fin n)) :
    (Finset.univ.filter fun L : Layering n => layer1 L = M).card = 2 ^ (n - M.card) := by
  classical
  have heq : {L : Layering n // layer1 L = M} ≃ (Mᶜ : Finset (Fin n)).powerset :=
    { toFun := fun ⟨L, hL⟩ =>
        ⟨layer0 L, Finset.mem_powerset.mpr fun x hx => by
          rw [Finset.mem_compl, ← hL]
          simp only [layer0, layer1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          intro h1
          exact absurd (hx.symm.trans h1) (by decide)⟩
      invFun := fun ⟨A, hA⟩ =>
        ⟨fun x => if x ∈ M then 1 else if x ∈ A then 0 else 2, by
          ext x
          simp only [layer1, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hxM : x ∈ M
          · simp [hxM]
          · by_cases hxA : x ∈ A <;> simp [hxM, hxA]⟩
      left_inv := fun ⟨L, hL⟩ => by
        apply Subtype.ext
        funext x
        by_cases hxM : x ∈ M
        · simp only [if_pos hxM]
          have hmem : x ∈ layer1 L := by rwa [hL]
          exact (Finset.mem_filter.mp hmem).2.symm
        · simp only [if_neg hxM]
          by_cases hx0 : L x = 0
          · have hmem : x ∈ layer0 L := by simp [layer0, hx0]
            simp [hmem, hx0]
          · have hnot0 : x ∉ layer0 L := by simp [layer0, hx0]
            have hnot1 : L x ≠ 1 := by
              intro h1
              have hmem : x ∈ layer1 L := by simp [layer1, h1]
              rw [hL] at hmem
              exact hxM hmem
            simp only [if_neg hnot0]
            have hlt := (L x).isLt
            have hne0 : (L x).val ≠ 0 := fun hv => hx0 (Fin.ext hv)
            have hne1 : (L x).val ≠ 1 := fun hv => hnot1 (Fin.ext hv)
            exact (Fin.ext (by omega)).symm
      right_inv := fun ⟨A, hA⟩ => by
        apply Subtype.ext
        ext x
        simp only [layer0, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hxM : x ∈ M
        · have hxA : x ∉ A := by
            intro h
            exact (Finset.mem_compl.mp (Finset.mem_powerset.mp hA h)) hxM
          simp [hxM, hxA]
        · by_cases hxA : x ∈ A <;> simp [hxM, hxA] }
  have hc := Fintype.card_congr heq
  rw [Fintype.card_subtype, Fintype.card_coe, Finset.card_powerset, Finset.card_compl,
    Fintype.card_fin] at hc
  exact hc

private lemma card_layering_fixed_M_small_layer0 {n : ℕ} (M : Finset (Fin n)) (m : ℕ) :
    (Finset.univ.filter fun L : Layering n => layer1 L = M ∧ (layer0 L).card < m).card =
      ∑ j ∈ Finset.range m, (n - M.card).choose j := by
  classical
  have hbij :
      (Finset.univ.filter fun L : Layering n => layer1 L = M ∧ (layer0 L).card < m).card =
      ((Mᶜ : Finset (Fin n)).powerset.filter fun A => A.card < m).card := by
    refine Finset.card_bij (fun L _ => layer0 L) ?_ ?_ ?_
    · intro L hL
      obtain ⟨hM, hlt⟩ := (Finset.mem_filter.mp hL).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx => ?_, hlt⟩
      rw [Finset.mem_compl, ← hM]
      simp only [layer0, layer1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro h1
      exact absurd (hx.symm.trans h1) (by decide)
    · intro L₁ hL₁ L₂ hL₂ h0
      have hM₁ := (Finset.mem_filter.mp hL₁).2.1
      have hM₂ := (Finset.mem_filter.mp hL₂).2.1
      funext x
      by_cases hx1 : L₁ x = 1
      · have hxM : x ∈ M := by rw [← hM₁]; simp [layer1, hx1]
        have hx1' : L₂ x = 1 := by
          have : x ∈ layer1 L₂ := by rwa [hM₂]
          exact (Finset.mem_filter.mp this).2
        exact hx1.trans hx1'.symm
      · by_cases hx0 : L₁ x = 0
        · have hx0' : L₂ x = 0 := by
            have : x ∈ layer0 L₂ := by rw [← h0]; simp [layer0, hx0]
            exact (Finset.mem_filter.mp this).2
          exact hx0.trans hx0'.symm
        · have hx2 : L₁ x = 2 := by
            have hlt := (L₁ x).isLt
            have hne0 : (L₁ x).val ≠ 0 := fun hv => hx0 (Fin.ext hv)
            have hne1 : (L₁ x).val ≠ 1 := fun hv => hx1 (Fin.ext hv)
            exact Fin.ext (by omega)
          have hxnot1 : L₂ x ≠ 1 := by
            intro h
            have : x ∈ M := by rw [← hM₂]; simp [layer1, h]
            have : x ∈ layer1 L₁ := by rwa [hM₁]
            exact hx1 (Finset.mem_filter.mp this).2
          have hxnot0 : L₂ x ≠ 0 := by
            intro h
            have : x ∈ layer0 L₂ := by simp [layer0, h]
            rw [← h0] at this
            exact hx0 (Finset.mem_filter.mp this).2
          have hx2' : L₂ x = 2 := by
            have hlt := (L₂ x).isLt
            have hne0 : (L₂ x).val ≠ 0 := fun hv => hxnot0 (Fin.ext hv)
            have hne1 : (L₂ x).val ≠ 1 := fun hv => hxnot1 (Fin.ext hv)
            exact Fin.ext (by omega)
          exact hx2.trans hx2'.symm
    · intro A hA
      obtain ⟨hsub, hlt⟩ := Finset.mem_filter.mp hA
      refine ⟨fun x => if x ∈ M then 1 else if x ∈ A then 0 else 2, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · ext x
          simp only [layer1, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hxM : x ∈ M
          · simp [hxM]
          · by_cases hxA : x ∈ A <;> simp [hxM, hxA]
        · have hAeq : layer0 (fun x => if x ∈ M then 1 else if x ∈ A then 0 else 2) = A := by
            ext x
            simp only [layer0, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hxM : x ∈ M
            · have hxA : x ∉ A := fun h => (Finset.mem_compl.mp (Finset.mem_powerset.mp hsub h)) hxM
              simp [hxM, hxA]
            · by_cases hxA : x ∈ A <;> simp [hxM, hxA]
          rwa [hAeq]
      · ext x
        simp only [layer0, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hxM : x ∈ M
        · have hxA : x ∉ A := fun h => (Finset.mem_compl.mp (Finset.mem_powerset.mp hsub h)) hxM
          simp [hxM, hxA]
        · by_cases hxA : x ∈ A <;> simp [hxM, hxA]
  rw [hbij]
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range m)
    (fun A hA => Finset.mem_range.mpr (Finset.mem_filter.mp hA).2)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hpc : (((Mᶜ : Finset (Fin n)).powerset.filter fun A => A.card < m).filter fun A => A.card = j) =
      Finset.powersetCard j (Mᶜ : Finset (Fin n)) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, _⟩, rfl⟩; exact ⟨hsub, rfl⟩
    · rintro ⟨hsub, rfl⟩; exact ⟨⟨hsub, Finset.mem_range.mp hj⟩, rfl⟩
  rw [hpc, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]

private lemma card_layering_fixed_M_small_layer2 {n : ℕ} (M : Finset (Fin n)) (m : ℕ) :
    (Finset.univ.filter fun L : Layering n => layer1 L = M ∧ (layer2 L).card < m).card =
      ∑ j ∈ Finset.range m, (n - M.card).choose j := by
  classical
  let flip : Layering n → Layering n := fun L x =>
    if L x = 0 then 2 else if L x = 2 then 0 else 1
  have hbij :
      (Finset.univ.filter fun L : Layering n => layer1 L = M ∧ (layer2 L).card < m).card =
      (Finset.univ.filter fun L : Layering n => layer1 L = M ∧ (layer0 L).card < m).card := by
    refine Finset.card_bij (fun L _ => flip L) ?_ ?_ ?_
    · intro L hL
      obtain ⟨hM, hlt⟩ := (Finset.mem_filter.mp hL).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [← hM]
        ext x
        simp only [layer1, flip, Finset.mem_filter, Finset.mem_univ, true_and]
        match L x with
        | 0 => simp
        | 1 => simp
        | 2 => simp
      · have h02 : layer0 (flip L) = layer2 L := by
          ext x
          simp only [layer0, layer2, flip, Finset.mem_filter, Finset.mem_univ, true_and]
          match L x with
          | 0 => simp
          | 1 => simp
          | 2 => simp
        rwa [h02]
    · intro L₁ _ L₂ _ h
      funext x
      have hx := congrFun h x
      dsimp only [flip] at hx
      match h1 : L₁ x, h2 : L₂ x with
      | 0, 0 => rfl
      | 0, 1 => simp [h1, h2] at hx
      | 0, 2 => simp [h1, h2] at hx
      | 1, 0 => simp [h1, h2] at hx
      | 1, 1 => rfl
      | 1, 2 => simp [h1, h2] at hx
      | 2, 0 => simp [h1, h2] at hx
      | 2, 1 => simp [h1, h2] at hx
      | 2, 2 => rfl
    · intro L hL
      obtain ⟨hM, hlt⟩ := (Finset.mem_filter.mp hL).2
      refine ⟨flip L, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [← hM]
          ext x
          simp only [layer1, flip, Finset.mem_filter, Finset.mem_univ, true_and]
          match L x with
          | 0 => simp
          | 1 => simp
          | 2 => simp
        · have h20 : layer2 (flip L) = layer0 L := by
            ext x
            simp only [layer0, layer2, flip, Finset.mem_filter, Finset.mem_univ, true_and]
            match L x with
            | 0 => simp
            | 1 => simp
            | 2 => simp
          rwa [h20]
      · funext x
        by_cases h0 : L x = 0
        · simp [flip, h0]
        · by_cases h2 : L x = 2
          · simp [flip, h2]
          · have h1 : L x = 1 := by
              have hlt := (L x).isLt
              have hne0 : (L x).val ≠ 0 := fun hv => h0 (Fin.ext hv)
              have hne2 : (L x).val ≠ 2 := fun hv => h2 (Fin.ext hv)
              exact Fin.ext (by omega)
            simp [flip, h1]
  rw [hbij, card_layering_fixed_M_small_layer0]

private lemma sum_powerset_card_eq_normalizer (n : ℕ) :
    (∑ L : Layering n, ((optionalPairs L).powerset).card) = normalizer n := by
  classical
  have h1 : ∀ L : Layering n,
      ((optionalPairs L).powerset).card = 2 ^ ((layer1 L).card * (n - (layer1 L).card)) := by
    intro L
    rw [Finset.card_powerset, optionalPairs_card]
  simp_rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun L : Layering n => layer1 L) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hfiber : ∀ M : Finset (Fin n),
      (∑ L ∈ Finset.univ.filter (fun L : Layering n => layer1 L = M),
        2 ^ ((layer1 L).card * (n - (layer1 L).card))) =
      2 ^ (n - M.card) * 2 ^ (M.card * (n - M.card)) := by
    intro M
    calc ∑ L ∈ Finset.univ.filter (fun L : Layering n => layer1 L = M),
            2 ^ ((layer1 L).card * (n - (layer1 L).card))
        = ∑ _L ∈ Finset.univ.filter (fun L : Layering n => layer1 L = M),
            2 ^ (M.card * (n - M.card)) := by
            refine Finset.sum_congr rfl fun L hL => ?_
            rw [(Finset.mem_filter.mp hL).2]
      _ = (Finset.univ.filter (fun L : Layering n => layer1 L = M)).card *
            2 ^ (M.card * (n - M.card)) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = 2 ^ (n - M.card) * 2 ^ (M.card * (n - M.card)) := by
            rw [card_layering_fixed_M]
  simp_rw [hfiber]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun M : Finset (Fin n) => M.card) (t := Finset.range (n + 1))
    (fun M _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [Fintype.card_fin] using M.card_le_univ)))]
  unfold normalizer
  refine Finset.sum_congr rfl fun b _ => ?_
  have hconst :
      (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) => M.card = b),
        2 ^ (n - M.card) * 2 ^ (M.card * (n - M.card))) =
      (Finset.univ.filter (fun M : Finset (Fin n) => M.card = b)).card *
        (2 ^ (n - b) * 2 ^ (b * (n - b))) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [(Finset.mem_filter.mp hM).2]
  rw [hconst, ← mul_assoc]
  congr 2
  have hpc : Finset.univ.filter (fun M : Finset (Fin n) => M.card = b) =
      Finset.powersetCard b (Finset.univ : Finset (Fin n)) := by
    ext M
    simp [Finset.mem_powersetCard]
  rw [hpc, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private def IsGood {n : ℕ} (L : Layering n) (S : Finset (Fin n × Fin n)) : Prop :=
  (∃ x : Fin n, L x = 0) ∧
  (∃ z : Fin n, L z = 2) ∧
  ∀ y : Fin n, L y = 1 →
    (∃ x : Fin n, L x = 0 ∧ (x, y) ∈ S) ∧ (∃ z : Fin n, L z = 2 ∧ (y, z) ∈ S)

private lemma layer_lt_of_rel_ne {n : ℕ} {L : Layering n} {S : Finset (Fin n × Fin n)}
    (hS : S ⊆ optionalPairs L) {x y : Fin n} (hxy : relationFromLayers L S x y = true)
    (hne : x ≠ y) : (L x).val < (L y).val := by
  simp only [relationFromLayers, decide_eq_true_eq] at hxy
  rcases hxy with rfl | ⟨hx0, hy2⟩ | hmem
  · exact absurd rfl hne
  · omega
  · have hopt := (Finset.mem_filter.mp (hS hmem)).2
    dsimp only at hopt
    omega

private lemma layer_eq_zero_iff_no_pred {n : ℕ} {L : Layering n} {S : Finset (Fin n × Fin n)}
    (hS : S ⊆ optionalPairs L) (hgood : IsGood L S) (x : Fin n) :
    L x = 0 ↔ ¬ ∃ u : Fin n, u ≠ x ∧ relationFromLayers L S u x = true := by
  constructor
  · intro hx0 ⟨u, hne, hux⟩
    have hlt := layer_lt_of_rel_ne hS hux hne
    rw [hx0] at hlt
    change (L u).val < 0 at hlt
    omega
  · intro hno
    rcases hgood with ⟨⟨x0, hx0⟩, _, hmid⟩
    match h : L x with
    | 0 => rfl
    | 1 =>
      obtain ⟨⟨u, hu0, huS⟩, _⟩ := hmid x h
      exfalso
      apply hno
      refine ⟨u, ?_, ?_⟩
      · intro heq
        rw [heq, h] at hu0
        exact absurd hu0 (by decide)
      · simp [relationFromLayers, huS]
    | 2 =>
      exfalso
      apply hno
      refine ⟨x0, ?_, ?_⟩
      · intro heq
        rw [heq, h] at hx0
        exact absurd hx0 (by decide)
      · simp [relationFromLayers, hx0, h]

private lemma layer_eq_two_iff_no_succ {n : ℕ} {L : Layering n} {S : Finset (Fin n × Fin n)}
    (hS : S ⊆ optionalPairs L) (hgood : IsGood L S) (x : Fin n) :
    L x = 2 ↔ ¬ ∃ z : Fin n, z ≠ x ∧ relationFromLayers L S x z = true := by
  constructor
  · intro hx2 ⟨z, hne, hxz⟩
    have hlt := layer_lt_of_rel_ne hS hxz hne.symm
    have hzl := (L z).isLt
    rw [hx2] at hlt
    change 2 < (L z).val at hlt
    omega
  · intro hno
    rcases hgood with ⟨_, ⟨z2, hz2⟩, hmid⟩
    match h : L x with
    | 0 =>
      exfalso
      apply hno
      refine ⟨z2, ?_, ?_⟩
      · intro heq
        rw [heq, h] at hz2
        exact absurd hz2 (by decide)
      · simp [relationFromLayers, h, hz2]
    | 1 =>
      obtain ⟨_, ⟨z, hz2', hzS⟩⟩ := hmid x h
      exfalso
      apply hno
      refine ⟨z, ?_, ?_⟩
      · intro heq
        rw [heq, h] at hz2'
        exact absurd hz2' (by decide)
      · simp [relationFromLayers, hzS]
    | 2 => rfl

private lemma relationFromLayers_injOn_good {n : ℕ}
    {L₁ L₂ : Layering n} {S₁ S₂ : Finset (Fin n × Fin n)}
    (hS₁ : S₁ ⊆ optionalPairs L₁) (hS₂ : S₂ ⊆ optionalPairs L₂)
    (hg₁ : IsGood L₁ S₁) (hg₂ : IsGood L₂ S₂)
    (heq : relationFromLayers L₁ S₁ = relationFromLayers L₂ S₂) :
    L₁ = L₂ ∧ S₁ = S₂ := by
  have hL : L₁ = L₂ := by
    funext x
    have h0 : L₁ x = 0 ↔ L₂ x = 0 := by
      rw [layer_eq_zero_iff_no_pred hS₁ hg₁, layer_eq_zero_iff_no_pred hS₂ hg₂, heq]
    have h2 : L₁ x = 2 ↔ L₂ x = 2 := by
      rw [layer_eq_two_iff_no_succ hS₁ hg₁, layer_eq_two_iff_no_succ hS₂ hg₂, heq]
    match h1x : L₁ x, h2x : L₂ x with
    | 0, 0 => rfl
    | 0, 1 => simp [h1x, h2x] at h0
    | 0, 2 => simp [h1x, h2x] at h0
    | 1, 0 => simp [h1x, h2x] at h0
    | 1, 1 => rfl
    | 1, 2 => simp [h1x, h2x] at h2
    | 2, 0 => simp [h1x, h2x] at h2
    | 2, 1 => simp [h1x, h2x] at h2
    | 2, 2 => rfl
  subst hL
  refine ⟨rfl, ?_⟩
  ext ⟨x, y⟩
  constructor
  · intro hxy
    have hopt := (Finset.mem_filter.mp (hS₁ hxy)).2
    dsimp only at hopt
    have hrel : relationFromLayers L₁ S₂ x y = true := by
      rw [← heq]
      simp [relationFromLayers, hxy]
    simp only [relationFromLayers, decide_eq_true_eq] at hrel
    rcases hrel with rfl | ⟨hx0, hy2⟩ | hmem
    · omega
    · omega
    · exact hmem
  · intro hxy
    have hopt := (Finset.mem_filter.mp (hS₂ hxy)).2
    dsimp only at hopt
    have hrel : relationFromLayers L₁ S₁ x y = true := by
      rw [heq]
      simp [relationFromLayers, hxy]
    simp only [relationFromLayers, decide_eq_true_eq] at hrel
    rcases hrel with rfl | ⟨hx0, hy2⟩ | hmem
    · omega
    · omega
    · exact hmem

private noncomputable def imgCard (n : ℕ) : ℕ :=
  Nat.card {R : Rel n // ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R}

private noncomputable def goodCount (n : ℕ) : ℕ := by
  classical
  exact ∑ L : Layering n, ((optionalPairs L).powerset.filter fun S => IsGood L S).card

private noncomputable def badCount (n : ℕ) : ℕ := by
  classical
  exact ∑ L : Layering n, ((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card

private lemma goodCount_add_badCount (n : ℕ) :
    goodCount n + badCount n = normalizer n := by
  classical
  unfold goodCount badCount
  rw [← Finset.sum_add_distrib, ← sum_powerset_card_eq_normalizer]
  refine Finset.sum_congr rfl fun L _ => ?_
  exact Finset.card_filter_add_card_filter_not (fun S => IsGood L S)

private lemma imgCard_le_normalizer (n : ℕ) : imgCard n ≤ normalizer n := by
  classical
  unfold imgCard
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let allPairs : Finset (Σ L : Layering n, Finset (Fin n × Fin n)) :=
    Finset.univ.sigma fun L => (optionalPairs L).powerset
  have hsub : (Finset.univ.filter fun R : Rel n =>
      ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R) ⊆
      allPairs.image (fun p => relationFromLayers p.1 p.2) := by
    intro R hR
    obtain ⟨L, S, hS, rfl⟩ := (Finset.mem_filter.mp hR).2
    exact Finset.mem_image.mpr ⟨⟨L, S⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ L, Finset.mem_powerset.mpr hS⟩, rfl⟩
  calc (Finset.univ.filter fun R : Rel n =>
          ∃ L : Layering n, ∃ S ⊆ optionalPairs L, relationFromLayers L S = R).card
      ≤ (allPairs.image (fun p => relationFromLayers p.1 p.2)).card := Finset.card_le_card hsub
    _ ≤ allPairs.card := Finset.card_image_le
    _ = ∑ L : Layering n, ((optionalPairs L).powerset).card := Finset.card_sigma _ _
    _ = normalizer n := sum_powerset_card_eq_normalizer n

private lemma goodCount_le_imgCard (n : ℕ) : goodCount n ≤ imgCard n := by
  classical
  unfold goodCount imgCard
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let goodPairs : Finset (Σ L : Layering n, Finset (Fin n × Fin n)) :=
    Finset.univ.sigma fun L => (optionalPairs L).powerset.filter fun S => IsGood L S
  have hcard : goodPairs.card =
      ∑ L : Layering n, ((optionalPairs L).powerset.filter fun S => IsGood L S).card :=
    Finset.card_sigma _ _
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun p => relationFromLayers p.1 p.2) ?_ ?_
  · intro p hp
    rcases p with ⟨L, S⟩
    have hmem := (Finset.mem_sigma.mp hp).2
    have hS : S ⊆ optionalPairs L := Finset.mem_powerset.mp (Finset.mem_filter.mp hmem).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨L, S, hS, rfl⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases p₁ with ⟨L₁, S₁⟩
    rcases p₂ with ⟨L₂, S₂⟩
    have h1 := Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2
    have h2 := Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2
    obtain ⟨hL, hS⟩ := relationFromLayers_injOn_good
      (Finset.mem_powerset.mp h1.1) (Finset.mem_powerset.mp h2.1) h1.2 h2.2 heq
    subst hL
    subst hS
    rfl

private lemma normalizer_ge_mid (n : ℕ) :
    2 ^ ((n / 2) * (n - n / 2)) ≤ normalizer n := by
  unfold normalizer
  have hmem : n / 2 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum
    (f := fun b => n.choose b * 2 ^ (n - b) * 2 ^ (b * (n - b)))
    (fun _ _ => Nat.zero_le _) hmem
  have hpos1 : 1 ≤ n.choose (n / 2) := Nat.choose_pos (by omega)
  have hpos2 : 1 ≤ 2 ^ (n - n / 2) := Nat.one_le_pow _ _ (by norm_num)
  have hmul : 1 ≤ n.choose (n / 2) * 2 ^ (n - n / 2) := Nat.mul_pos hpos1 hpos2
  calc 2 ^ ((n / 2) * (n - n / 2))
      = 1 * 2 ^ ((n / 2) * (n - n / 2)) := (one_mul _).symm
    _ ≤ n.choose (n / 2) * 2 ^ (n - n / 2) * 2 ^ ((n / 2) * (n - n / 2)) :=
        Nat.mul_le_mul_right _ hmul
    _ ≤ normalizer n := hle

private lemma far_b_exp_gap {n b : ℕ} (hn : 108 ≤ n) (hb : b ≤ n)
    (hfar : 3 * b < n ∨ 2 * n < 3 * b) :
    b * (n - b) + 2 * n ≤ (n / 2) * (n - n / 2) := by
  let m := n / 2
  have hm_le : m ≤ n := by omega
  have h1 : 36 * (b * (n - b) + 2 * n) ≤ 36 * (m * (n - m)) := by
    have hm_bound : (n : ℤ) - 1 ≤ 2 * (m : ℤ) ∧ 2 * (m : ℤ) ≤ (n : ℤ) := by
      omega
    zify [hb, hm_le] at hfar hn ⊢
    rcases hfar with hlt | hgt
    · nlinarith
    · nlinarith
  exact Nat.le_of_mul_le_mul_left h1 (by norm_num)

private lemma binom_tail_bound {k m : ℕ} (hm : 4 * m ≤ k) :
    ((∑ j ∈ Finset.range m, k.choose j : ℕ) : ℝ) ≤
      (2 ^ k : ℝ) * (8 * (16 / 27 : ℝ) ^ m) := by
  have hnat : (∑ j ∈ Finset.range m, k.choose j) * 3 ^ (k - m) ≤ 4 ^ k := by
    calc (∑ j ∈ Finset.range m, k.choose j) * 3 ^ (k - m)
        = ∑ j ∈ Finset.range m, k.choose j * 3 ^ (k - m) := Finset.sum_mul _ _ _
      _ ≤ ∑ j ∈ Finset.range m, k.choose j * 3 ^ (k - j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjm : j < m := Finset.mem_range.mp hj
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ ∑ j ∈ Finset.range (k + 1), k.choose j * 3 ^ (k - j) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro j hj
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      _ = (1 + 3) ^ k := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [mul_comm]
      _ = 4 ^ k := by norm_num
  have hnatR : ((∑ j ∈ Finset.range m, k.choose j : ℕ) : ℝ) * (3 ^ (k - m) : ℝ) ≤ (4 ^ k : ℝ) := by
    exact_mod_cast hnat
  have h3pow : (27 : ℝ) ^ (k / 4) ≤ (3 ^ (k - m) : ℝ) := by
    have hle : 3 * (k / 4) ≤ k - m := by omega
    calc (27 : ℝ) ^ (k / 4) = ((3 : ℝ) ^ 3) ^ (k / 4) := by norm_num
      _ = (3 : ℝ) ^ (3 * (k / 4)) := by rw [← pow_mul]
      _ ≤ (3 : ℝ) ^ (k - m) := by exact pow_le_pow_right₀ (by norm_num) hle
  have h2pow : (2 : ℝ) ^ k ≤ 8 * (16 : ℝ) ^ (k / 4) := by
    have hrem : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
    have hmod : k % 4 ≤ 3 := by omega
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ (4 * (k / 4) + k % 4) := by rw [← hrem]
      _ = ((2 : ℝ) ^ 4) ^ (k / 4) * (2 : ℝ) ^ (k % 4) := by rw [pow_add, pow_mul]
      _ = (16 : ℝ) ^ (k / 4) * (2 : ℝ) ^ (k % 4) := by norm_num
      _ ≤ (16 : ℝ) ^ (k / 4) * (2 : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hmod) (by positivity)
      _ = 8 * (16 : ℝ) ^ (k / 4) := by ring
  have hratio : (16 / 27 : ℝ) ^ (k / 4) ≤ (16 / 27 : ℝ) ^ m := by
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h4eq : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
    rw [← mul_pow]; norm_num
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (k - m) := by positivity
  have h27pos : (0 : ℝ) < (27 : ℝ) ^ (k / 4) := by positivity
  rw [← le_div_iff₀ h3pos] at hnatR
  calc ((∑ j ∈ Finset.range m, k.choose j : ℕ) : ℝ)
      ≤ (4 : ℝ) ^ k / (3 : ℝ) ^ (k - m) := hnatR
    _ = (2 : ℝ) ^ k * ((2 : ℝ) ^ k / (3 : ℝ) ^ (k - m)) := by rw [h4eq, mul_div_assoc]
    _ ≤ (2 : ℝ) ^ k * ((8 * (16 : ℝ) ^ (k / 4)) / (27 : ℝ) ^ (k / 4)) := by
        gcongr
    _ = (2 : ℝ) ^ k * (8 * (16 / 27 : ℝ) ^ (k / 4)) := by rw [mul_div_assoc, div_pow]
    _ ≤ (2 : ℝ) ^ k * (8 * (16 / 27 : ℝ) ^ m) := by gcongr

open Classical in
private lemma bad_for_large_layers_bound {n : ℕ} (hn : 12 ≤ n) (L : Layering n)
    (ha : n / 12 ≤ (layer0 L).card) (hc : n / 12 ≤ (layer2 L).card) :
    (((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card : ℝ) ≤
      2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12) * (((optionalPairs L).powerset).card : ℝ) := by
  classical
  have ha_pos : 0 < (layer0 L).card := by omega
  have hc_pos : 0 < (layer2 L).card := by omega
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp ha_pos
  obtain ⟨z2, hz2⟩ := Finset.card_pos.mp hc_pos
  have hx0' : L x0 = 0 := (Finset.mem_filter.mp hx0).2
  have hz2' : L z2 = 2 := (Finset.mem_filter.mp hz2).2
  let missIn (y : Fin n) : Finset (Finset (Fin n × Fin n)) :=
    (optionalPairs L \ (layer0 L ×ˢ {y})).powerset
  let missOut (y : Fin n) : Finset (Finset (Fin n × Fin n)) :=
    (optionalPairs L \ ({y} ×ˢ layer2 L)).powerset
  have hsub : ((optionalPairs L).powerset.filter fun S => ¬ IsGood L S) ⊆
      (layer1 L).biUnion (fun y => missIn y ∪ missOut y) := by
    intro S hS
    obtain ⟨hSpow, hnot⟩ := Finset.mem_filter.mp hS
    have hSsub : S ⊆ optionalPairs L := Finset.mem_powerset.mp hSpow
    have hex : ∃ y : Fin n, L y = 1 ∧
        ((∀ x : Fin n, L x = 0 → (x, y) ∉ S) ∨ (∀ z : Fin n, L z = 2 → (y, z) ∉ S)) := by
      by_contra hall
      push Not at hall
      apply hnot
      refine ⟨⟨x0, hx0'⟩, ⟨z2, hz2'⟩, fun y hy => ?_⟩
      exact hall y hy
    obtain ⟨y, hy1, hmiss⟩ := hex
    refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1⟩, ?_⟩
    rcases hmiss with hin | hout
    · apply Finset.mem_union_left
      refine Finset.mem_powerset.mpr fun p hp => Finset.mem_sdiff.mpr ⟨hSsub hp, ?_⟩
      intro hprod
      rcases p with ⟨x, y'⟩
      simp only [Finset.mem_product, Finset.mem_singleton, layer0, Finset.mem_filter,
        Finset.mem_univ, true_and] at hprod
      rcases hprod with ⟨hx, rfl⟩
      exact hin x hx hp
    · apply Finset.mem_union_right
      refine Finset.mem_powerset.mpr fun p hp => Finset.mem_sdiff.mpr ⟨hSsub hp, ?_⟩
      intro hprod
      rcases p with ⟨y', z⟩
      simp only [Finset.mem_product, Finset.mem_singleton, layer2, Finset.mem_filter,
        Finset.mem_univ, true_and] at hprod
      rcases hprod with ⟨rfl, hz⟩
      exact hout z hz hp
  have hcard_le : ((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card ≤
      ∑ y ∈ layer1 L, ((missIn y).card + (missOut y).card) := by
    calc ((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card
        ≤ ((layer1 L).biUnion (fun y => missIn y ∪ missOut y)).card := Finset.card_le_card hsub
      _ ≤ ∑ y ∈ layer1 L, (missIn y ∪ missOut y).card := Finset.card_biUnion_le
      _ ≤ ∑ y ∈ layer1 L, ((missIn y).card + (missOut y).card) :=
          Finset.sum_le_sum fun y _ => Finset.card_union_le _ _
  have hterm : ∀ y ∈ layer1 L,
      (((missIn y).card + (missOut y).card : ℕ) : ℝ) ≤
        2 * (2 : ℝ)⁻¹ ^ (n / 12) * (((optionalPairs L).powerset).card : ℝ) := by
    intro y hy
    have hsubIn : layer0 L ×ˢ {y} ⊆ optionalPairs L := by
      intro ⟨x, y'⟩ hp
      simp only [Finset.mem_product, Finset.mem_singleton] at hp
      rw [optionalPairs_eq_union]
      exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hp.1, hp.2 ▸ hy⟩)
    have hsubOut : {y} ×ˢ layer2 L ⊆ optionalPairs L := by
      intro ⟨y', z⟩ hp
      simp only [Finset.mem_product, Finset.mem_singleton] at hp
      rw [optionalPairs_eq_union]
      exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hp.1 ▸ hy, hp.2⟩)
    have hcardIn : (missIn y).card = 2 ^ ((optionalPairs L).card - (layer0 L).card) := by
      dsimp only [missIn]
      rw [Finset.card_powerset, Finset.card_sdiff_of_subset hsubIn,
        Finset.card_product, Finset.card_singleton, mul_one]
    have hcardOut : (missOut y).card = 2 ^ ((optionalPairs L).card - (layer2 L).card) := by
      dsimp only [missOut]
      rw [Finset.card_powerset, Finset.card_sdiff_of_subset hsubOut,
        Finset.card_product, Finset.card_singleton, one_mul]
    have hleIn : (layer0 L).card ≤ (optionalPairs L).card := by
      simpa using Finset.card_le_card hsubIn
    have hleOut : (layer2 L).card ≤ (optionalPairs L).card := by
      simpa using Finset.card_le_card hsubOut
    have hpowIn : ((missIn y).card : ℝ) =
        (2 : ℝ)⁻¹ ^ (layer0 L).card * (((optionalPairs L).powerset).card : ℝ) := by
      rw [hcardIn, Finset.card_powerset]
      push_cast
      rw [inv_pow, ← div_eq_inv_mul, eq_div_iff (by positivity)]
      rw [← pow_add, Nat.sub_add_cancel hleIn]
    have hpowOut : ((missOut y).card : ℝ) =
        (2 : ℝ)⁻¹ ^ (layer2 L).card * (((optionalPairs L).powerset).card : ℝ) := by
      rw [hcardOut, Finset.card_powerset]
      push_cast
      rw [inv_pow, ← div_eq_inv_mul, eq_div_iff (by positivity)]
      rw [← pow_add, Nat.sub_add_cancel hleOut]
    push_cast
    rw [hpowIn, hpowOut]
    have h1 : (2 : ℝ)⁻¹ ^ (layer0 L).card ≤ (2 : ℝ)⁻¹ ^ (n / 12) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) ha
    have h2 : (2 : ℝ)⁻¹ ^ (layer2 L).card ≤ (2 : ℝ)⁻¹ ^ (n / 12) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hc
    have hnonneg : (0 : ℝ) ≤ (((optionalPairs L).powerset).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hlayer1 : ((layer1 L).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by simpa [Fintype.card_fin] using (layer1 L).card_le_univ)
  calc (((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card : ℝ)
      ≤ ∑ y ∈ layer1 L, (((missIn y).card + (missOut y).card : ℕ) : ℝ) := by
          exact_mod_cast hcard_le
    _ ≤ ∑ _y ∈ layer1 L, (2 * (2 : ℝ)⁻¹ ^ (n / 12) * (((optionalPairs L).powerset).card : ℝ)) :=
          Finset.sum_le_sum hterm
    _ = ((layer1 L).card : ℝ) *
          (2 * (2 : ℝ)⁻¹ ^ (n / 12) * (((optionalPairs L).powerset).card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (2 * (2 : ℝ)⁻¹ ^ (n / 12) * (((optionalPairs L).powerset).card : ℝ)) := by
          have hnn : 0 ≤ 2 * (2 : ℝ)⁻¹ ^ (n / 12) * (((optionalPairs L).powerset).card : ℝ) := by
            positivity
          exact mul_le_mul_of_nonneg_right hlayer1 hnn
    _ = 2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12) * (((optionalPairs L).powerset).card : ℝ) := by ring

private lemma badCount_le {n : ℕ} (hn : 108 ≤ n) :
    (badCount n : ℝ) ≤
      ((3 / 4 : ℝ) ^ n + 16 * (16 / 27 : ℝ) ^ (n / 12) +
        2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12)) * (normalizer n : ℝ) := by
  classical
  let f : Layering n → ℝ := fun L =>
    (((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card : ℝ)
  let S_far : Finset (Layering n) :=
    Finset.univ.filter fun L => 3 * (layer1 L).card < n ∨ 2 * n < 3 * (layer1 L).card
  let S_small : Finset (Layering n) :=
    Finset.univ.filter fun L =>
      3 * (layer1 L).card ≤ 2 * n ∧ ((layer0 L).card < n / 12 ∨ (layer2 L).card < n / 12)
  let S_large : Finset (Layering n) :=
    Finset.univ.filter fun L => n / 12 ≤ (layer0 L).card ∧ n / 12 ≤ (layer2 L).card
  have hcover : (Finset.univ : Finset (Layering n)) ⊆ S_far ∪ S_small ∪ S_large := by
    intro L _
    by_cases hfar : 3 * (layer1 L).card < n ∨ 2 * n < 3 * (layer1 L).card
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfar⟩))
    · by_cases hsm : (layer0 L).card < n / 12 ∨ (layer2 L).card < n / 12
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hsm⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩)
  have hsplit : (badCount n : ℝ) ≤
      (∑ L ∈ S_far, f L) + (∑ L ∈ S_small, f L) + (∑ L ∈ S_large, f L) := by
    unfold badCount
    rw [Nat.cast_sum]
    have hnn : ∀ L : Layering n, 0 ≤ f L := fun _ => Nat.cast_nonneg _
    have hsum_union : ∀ A B : Finset (Layering n),
        (∑ L ∈ A ∪ B, f L) ≤ (∑ L ∈ A, f L) + ∑ L ∈ B, f L := by
      intro A B
      have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
      have h2 : 0 ≤ ∑ L ∈ A ∩ B, f L := Finset.sum_nonneg fun L _ => hnn L
      linarith
    calc ∑ L : Layering n, f L
        ≤ ∑ L ∈ S_far ∪ S_small ∪ S_large, f L :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun L _ _ => hnn L)
      _ ≤ (∑ L ∈ S_far ∪ S_small, f L) + ∑ L ∈ S_large, f L :=
          hsum_union (S_far ∪ S_small) S_large
      _ ≤ (∑ L ∈ S_far, f L) + (∑ L ∈ S_small, f L) + ∑ L ∈ S_large, f L := by
          gcongr
          exact hsum_union S_far S_small
  have hfar_bound : (∑ L ∈ S_far, f L) ≤ (3 / 4 : ℝ) ^ n * (normalizer n : ℝ) := by
    have hterm : ∀ L ∈ S_far, f L ≤ (2 : ℝ) ^ ((n / 2) * (n - n / 2)) / (4 : ℝ) ^ n := by
      intro L hL
      have hfar := (Finset.mem_filter.mp hL).2
      have hb : (layer1 L).card ≤ n := by
        simpa [Fintype.card_fin] using (layer1 L).card_le_univ
      have hgap := far_b_exp_gap hn hb hfar
      have hle_pow : ((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card ≤
          2 ^ ((layer1 L).card * (n - (layer1 L).card)) := by
        calc ((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card
            ≤ ((optionalPairs L).powerset).card := Finset.card_filter_le _ _
          _ = 2 ^ ((layer1 L).card * (n - (layer1 L).card)) := by
              rw [Finset.card_powerset, optionalPairs_card]
      have hmul : (2 : ℝ) ^ ((layer1 L).card * (n - (layer1 L).card)) * (4 : ℝ) ^ n ≤
          (2 : ℝ) ^ ((n / 2) * (n - n / 2)) := by
        have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
          rw [pow_mul]; norm_num
        rw [h4, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) hgap
      have hcast : f L ≤ (2 : ℝ) ^ ((layer1 L).card * (n - (layer1 L).card)) := by
        change (((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card : ℝ) ≤ _
        exact_mod_cast hle_pow
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right hcast (by positivity)).trans hmul
    have hcard_far : (S_far.card : ℝ) ≤ (3 : ℝ) ^ n := by
      have h1 : S_far.card ≤ Fintype.card (Layering n) := Finset.card_le_univ S_far
      have h2 : Fintype.card (Layering n) = 3 ^ n := by
        simp [Layering, Fintype.card_fin]
      exact_mod_cast (h1.trans_eq h2)
    have hmid : ((2 : ℝ) ^ ((n / 2) * (n - n / 2))) ≤ (normalizer n : ℝ) := by
      exact_mod_cast normalizer_ge_mid n
    calc ∑ L ∈ S_far, f L
        ≤ ∑ _L ∈ S_far, ((2 : ℝ) ^ ((n / 2) * (n - n / 2)) / (4 : ℝ) ^ n) :=
          Finset.sum_le_sum hterm
      _ = (S_far.card : ℝ) * ((2 : ℝ) ^ ((n / 2) * (n - n / 2)) / (4 : ℝ) ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 : ℝ) ^ n * ((normalizer n : ℝ) / (4 : ℝ) ^ n) := by
          gcongr
      _ = (3 / 4 : ℝ) ^ n * (normalizer n : ℝ) := by
          rw [div_pow]; ring
  have hsmall_bound : (∑ L ∈ S_small, f L) ≤
      16 * (16 / 27 : ℝ) ^ (n / 12) * (normalizer n : ℝ) := by
    have hle_pow : ∀ L : Layering n,
        f L ≤ (2 : ℝ) ^ ((layer1 L).card * (n - (layer1 L).card)) := by
      intro L
      have h1 : ((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card ≤
          2 ^ ((layer1 L).card * (n - (layer1 L).card)) := by
        calc ((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card
            ≤ ((optionalPairs L).powerset).card := Finset.card_filter_le _ _
          _ = 2 ^ ((layer1 L).card * (n - (layer1 L).card)) := by
              rw [Finset.card_powerset, optionalPairs_card]
      change (((optionalPairs L).powerset.filter fun S => ¬ IsGood L S).card : ℝ) ≤ _
      exact_mod_cast h1
    calc ∑ L ∈ S_small, f L
        ≤ ∑ L ∈ S_small, (2 : ℝ) ^ ((layer1 L).card * (n - (layer1 L).card)) :=
          Finset.sum_le_sum fun L _ => hle_pow L
      _ = ∑ M ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun M => 3 * M.card ≤ 2 * n),
            ∑ L ∈ S_small.filter (fun L => layer1 L = M),
              (2 : ℝ) ^ ((layer1 L).card * (n - (layer1 L).card)) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun L : Layering n => layer1 L)]
          intro L hL
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hL).2.1⟩
      _ ≤ ∑ M ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun M => 3 * M.card ≤ 2 * n),
            16 * (16 / 27 : ℝ) ^ (n / 12) *
              ((2 : ℝ) ^ (n - M.card) * (2 : ℝ) ^ (M.card * (n - M.card))) := by
          refine Finset.sum_le_sum fun M hM => ?_
          have hMle : 3 * M.card ≤ 2 * n := (Finset.mem_filter.mp hM).2
          have hconst :
              (∑ L ∈ S_small.filter (fun L => layer1 L = M),
                (2 : ℝ) ^ ((layer1 L).card * (n - (layer1 L).card))) =
              ((S_small.filter (fun L => layer1 L = M)).card : ℝ) *
                (2 : ℝ) ^ (M.card * (n - M.card)) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun L hL => ?_
            rw [(Finset.mem_filter.mp hL).2]
          rw [hconst]
          have hsubM : S_small.filter (fun L => layer1 L = M) ⊆
              (Finset.univ.filter fun L : Layering n => layer1 L = M ∧ (layer0 L).card < n / 12) ∪
              (Finset.univ.filter fun L : Layering n => layer1 L = M ∧ (layer2 L).card < n / 12) := by
            intro L hL
            obtain ⟨hLsm, hLM⟩ := Finset.mem_filter.mp hL
            rcases (Finset.mem_filter.mp hLsm).2.2 with h0 | h2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLM, h0⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLM, h2⟩)
          have hcardM : ((S_small.filter (fun L => layer1 L = M)).card : ℝ) ≤
              2 * ((∑ j ∈ Finset.range (n / 12), (n - M.card).choose j : ℕ) : ℝ) := by
            have hc1 := (Finset.card_le_card hsubM).trans (Finset.card_union_le _ _)
            rw [card_layering_fixed_M_small_layer0, card_layering_fixed_M_small_layer2, ← two_mul] at hc1
            exact_mod_cast hc1
          have htail := binom_tail_bound (k := n - M.card) (m := n / 12) (by omega)
          have hcardM2 : ((S_small.filter (fun L => layer1 L = M)).card : ℝ) ≤
              16 * (16 / 27 : ℝ) ^ (n / 12) * (2 : ℝ) ^ (n - M.card) := by
            nlinarith
          have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (M.card * (n - M.card)) := by positivity
          calc ((S_small.filter (fun L => layer1 L = M)).card : ℝ) * (2 : ℝ) ^ (M.card * (n - M.card))
              ≤ (16 * (16 / 27 : ℝ) ^ (n / 12) * (2 : ℝ) ^ (n - M.card)) *
                  (2 : ℝ) ^ (M.card * (n - M.card)) :=
                mul_le_mul_of_nonneg_right hcardM2 hpow_nn
            _ = 16 * (16 / 27 : ℝ) ^ (n / 12) *
                  ((2 : ℝ) ^ (n - M.card) * (2 : ℝ) ^ (M.card * (n - M.card))) := by ring
      _ ≤ ∑ M : Finset (Fin n),
            16 * (16 / 27 : ℝ) ^ (n / 12) *
              ((2 : ℝ) ^ (n - M.card) * (2 : ℝ) ^ (M.card * (n - M.card))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = 16 * (16 / 27 : ℝ) ^ (n / 12) *
            ∑ M : Finset (Fin n), ((2 : ℝ) ^ (n - M.card) * (2 : ℝ) ^ (M.card * (n - M.card))) := by
          rw [← Finset.mul_sum]
      _ = 16 * (16 / 27 : ℝ) ^ (n / 12) * (normalizer n : ℝ) := by
          congr 1
          have hsumM : (∑ M : Finset (Fin n), 2 ^ (n - M.card) * 2 ^ (M.card * (n - M.card))) =
              normalizer n := by
            rw [← sum_powerset_card_eq_normalizer]
            have h1 : ∀ L : Layering n,
                ((optionalPairs L).powerset).card = 2 ^ ((layer1 L).card * (n - (layer1 L).card)) := by
              intro L; rw [Finset.card_powerset, optionalPairs_card]
            simp_rw [h1]
            rw [← Finset.sum_fiberwise_of_maps_to
              (g := fun L : Layering n => layer1 L) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun M _ => ?_
            calc 2 ^ (n - M.card) * 2 ^ (M.card * (n - M.card))
                = (Finset.univ.filter (fun L : Layering n => layer1 L = M)).card *
                    2 ^ (M.card * (n - M.card)) := by rw [card_layering_fixed_M]
              _ = ∑ _L ∈ Finset.univ.filter (fun L : Layering n => layer1 L = M),
                    2 ^ (M.card * (n - M.card)) := by rw [Finset.sum_const, smul_eq_mul]
              _ = ∑ L ∈ Finset.univ.filter (fun L : Layering n => layer1 L = M),
                    2 ^ ((layer1 L).card * (n - (layer1 L).card)) := by
                  refine Finset.sum_congr rfl fun L hL => ?_
                  rw [(Finset.mem_filter.mp hL).2]
          exact_mod_cast hsumM
  have hlarge_bound : (∑ L ∈ S_large, f L) ≤
      2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12) * (normalizer n : ℝ) := by
    calc ∑ L ∈ S_large, f L
        ≤ ∑ L ∈ S_large,
            2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12) * (((optionalPairs L).powerset).card : ℝ) := by
          refine Finset.sum_le_sum fun L hL => ?_
          obtain ⟨ha, hc⟩ := (Finset.mem_filter.mp hL).2
          exact bad_for_large_layers_bound (by omega) L ha hc
      _ ≤ ∑ L : Layering n,
            2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12) * (((optionalPairs L).powerset).card : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = 2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12) *
            ∑ L : Layering n, (((optionalPairs L).powerset).card : ℝ) := by
          rw [← Finset.mul_sum]
      _ = 2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12) * (normalizer n : ℝ) := by
          rw [← Nat.cast_sum, sum_powerset_card_eq_normalizer]
  nlinarith

private lemma tendsto_div12 : Tendsto (fun n : ℕ => n / 12) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨12 * b, fun n hn => by omega⟩

private lemma tendsto_badCount_div_normalizer :
    Tendsto (fun n : ℕ => (badCount n : ℝ) / (normalizer n : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ => (3 / 4 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 : Tendsto (fun n : ℕ => 16 * (16 / 27 : ℝ) ^ (n / 12)) atTop (nhds 0) := by
    have hbase : Tendsto (fun m : ℕ => 16 * (16 / 27 : ℝ) ^ m) atTop (nhds (16 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 16
    simpa [Function.comp_def] using hbase.comp tendsto_div12
  have h3 : Tendsto (fun n : ℕ => 2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12)) atTop (nhds 0) := by
    have hbase1 : Tendsto (fun m : ℕ => ((m : ℝ) ^ 1) / (2 : ℝ) ^ m) atTop (nhds 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num)
    have hbase0 : Tendsto (fun m : ℕ => (2 : ℝ)⁻¹ ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hdom : Tendsto (fun n : ℕ =>
        24 * (((n / 12 : ℕ) : ℝ) ^ 1 / (2 : ℝ) ^ (n / 12)) + 24 * (2 : ℝ)⁻¹ ^ (n / 12))
        atTop (nhds 0) := by
      have ha := (hbase1.const_mul 24).comp tendsto_div12
      have hb := (hbase0.const_mul 24).comp tendsto_div12
      simpa using ha.add hb
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hdom
    have hn_le : (n : ℝ) ≤ 12 * ((n / 12 : ℕ) : ℝ) + 12 := by
      exact_mod_cast (show n ≤ 12 * (n / 12) + 12 by omega)
    have hinv : (2 : ℝ)⁻¹ ^ (n / 12) = 1 / (2 : ℝ) ^ (n / 12) := by
      rw [inv_pow, one_div]
    calc 2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12)
        ≤ 2 * (12 * ((n / 12 : ℕ) : ℝ) + 12) * (2 : ℝ)⁻¹ ^ (n / 12) := by
          gcongr
      _ = 24 * (((n / 12 : ℕ) : ℝ) ^ 1 / (2 : ℝ) ^ (n / 12)) + 24 * (2 : ℝ)⁻¹ ^ (n / 12) := by
          rw [pow_one, hinv]; ring
  have hsum : Tendsto (fun n : ℕ =>
      (3 / 4 : ℝ) ^ n + 16 * (16 / 27 : ℝ) ^ (n / 12) +
        2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (n / 12)) atTop (nhds 0) := by
    simpa using (h1.add h2).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 108] with n hn
  have hpos : (0 : ℝ) < (normalizer n : ℝ) := Nat.cast_pos.mpr (normalizer_pos n)
  exact (div_le_iff₀ hpos).mpr (badCount_le hn)

end OMA.P_mo_491212_R1_H1

theorem OMA.solution : OMA.R_mo_491212_R1.H1 := by
  unfold OMA.R_mo_491212_R1.H1
  have hlow : Filter.Tendsto
      (fun n : ℕ => 1 - (OMA.P_mo_491212_R1_H1.badCount n : ℝ) / (OMA.S_mo_491212.normalizer n : ℝ))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub OMA.P_mo_491212_R1_H1.tendsto_badCount_div_normalizer
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · refine Filter.Eventually.of_forall fun n => ?_
    have hpos : (0 : ℝ) < (OMA.S_mo_491212.normalizer n : ℝ) :=
      Nat.cast_pos.mpr (OMA.P_mo_491212_R1_H1.normalizer_pos n)
    have hadd : (OMA.P_mo_491212_R1_H1.goodCount n : ℝ) +
        (OMA.P_mo_491212_R1_H1.badCount n : ℝ) = (OMA.S_mo_491212.normalizer n : ℝ) := by
      exact_mod_cast OMA.P_mo_491212_R1_H1.goodCount_add_badCount n
    have hle : (OMA.P_mo_491212_R1_H1.goodCount n : ℝ) ≤
        (OMA.P_mo_491212_R1_H1.imgCard n : ℝ) := by
      exact_mod_cast OMA.P_mo_491212_R1_H1.goodCount_le_imgCard n
    change 1 - (OMA.P_mo_491212_R1_H1.badCount n : ℝ) / (OMA.S_mo_491212.normalizer n : ℝ) ≤
      (OMA.P_mo_491212_R1_H1.imgCard n : ℝ) / (OMA.S_mo_491212.normalizer n : ℝ)
    rw [sub_le_iff_le_add, ← add_div, one_le_div hpos]
    linarith
  · refine Filter.Eventually.of_forall fun n => ?_
    have hpos : (0 : ℝ) < (OMA.S_mo_491212.normalizer n : ℝ) :=
      Nat.cast_pos.mpr (OMA.P_mo_491212_R1_H1.normalizer_pos n)
    have hle : (OMA.P_mo_491212_R1_H1.imgCard n : ℝ) ≤
        (OMA.S_mo_491212.normalizer n : ℝ) := by
      exact_mod_cast OMA.P_mo_491212_R1_H1.imgCard_le_normalizer n
    change (OMA.P_mo_491212_R1_H1.imgCard n : ℝ) / (OMA.S_mo_491212.normalizer n : ℝ) ≤ 1
    exact (div_le_one hpos).mpr hle
