import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R1

/-!
# Block-partition extraction of four-strip transversal four-point lines

Proves `Erdos101.erdos_101.R20.H2.R3.H3.R1.H2.R1.H1`:
partitioning the left and right sides of `t` into `m` consecutive blocks along `p 0`,
lines with two points in a single block are charged to distinct intra-block pairs,
and pigeonholing the surviving lines across the at most `m^2` pairs of inter-block cuts
yields cuts `a < t < b` retaining a positive fraction of four-point transversal lines.
-/

-- Step Erdos101.erdos_101.R20.H2.R3.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R20.H2.R3.H3.R1.H2.R1
-- Credit: @ordinarybob

open EuclideanGeometry
open scoped Classical

private lemma affineSpan_pair_eq_of_mem {p₀ q₀ u v : ℝ²} (huv : u ≠ v)
    (hu : u ∈ affineSpan ℝ ({p₀, q₀} : Set ℝ²))
    (hv : v ∈ affineSpan ℝ ({p₀, q₀} : Set ℝ²)) :
    affineSpan ℝ ({u, v} : Set ℝ²) = affineSpan ℝ ({p₀, q₀} : Set ℝ²) := by
  apply le_antisymm
  · exact affineSpan_le.mpr (Set.pair_subset hu hv)
  · intro w hw
    have hdir : (affineSpan ℝ ({p₀, q₀} : Set ℝ²)).direction = Submodule.span ℝ {p₀ -ᵥ q₀} := by
      rw [direction_affineSpan, vectorSpan_pair]
    have hvu_mem : v -ᵥ u ∈ Submodule.span ℝ ({p₀ -ᵥ q₀} : Set ℝ²) := by
      rw [← hdir]
      exact AffineSubspace.vsub_mem_direction hv hu
    have hwu_mem : w -ᵥ u ∈ Submodule.span ℝ ({p₀ -ᵥ q₀} : Set ℝ²) := by
      rw [← hdir]
      exact AffineSubspace.vsub_mem_direction hw hu
    rcases Submodule.mem_span_singleton.mp hvu_mem with ⟨c, hc⟩
    rcases Submodule.mem_span_singleton.mp hwu_mem with ⟨r, hr⟩
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hc
      exact huv (vsub_eq_zero_iff_eq.mp hc.symm).symm
    have hwu_eq : w -ᵥ u = (r * c⁻¹) • (v -ᵥ u) := by
      rw [← hc, ← hr, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    have huM : u ∈ affineSpan ℝ ({u, v} : Set ℝ²) :=
      subset_affineSpan ℝ _ (Set.mem_insert u _)
    have hvM : v ∈ affineSpan ℝ ({u, v} : Set ℝ²) :=
      subset_affineSpan ℝ _ (Set.mem_insert_of_mem u (Set.mem_singleton v))
    have hvuM : v -ᵥ u ∈ (affineSpan ℝ ({u, v} : Set ℝ²)).direction :=
      AffineSubspace.vsub_mem_direction hvM huM
    have hdirM : w -ᵥ u ∈ (affineSpan ℝ ({u, v} : Set ℝ²)).direction := by
      rw [hwu_eq]
      exact Submodule.smul_mem _ _ hvuM
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hdirM huM

private lemma eq_affineSpan_pair_of_mem_linesWithPointsFor {T : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    {u v : ℝ²} (hL : L ∈ linesWithPointsFor 4 T) (huv : u ≠ v) (hu : u ∈ L) (hv : v ∈ L) :
    L = affineSpan ℝ ({u, v} : Set ℝ²) := by
  rcases hL.1 with ⟨p₀, _, q₀, _, _, rfl⟩
  exact (affineSpan_pair_eq_of_mem huv hu hv).symm

private noncomputable def cutVal (X : Finset ℝ) (q k : ℕ) : ℝ :=
  if h : 0 < k * q ∧ k * q < X.card then
    let e := X.orderIsoOfFin rfl
    ((e ⟨k * q - 1, by omega⟩ : ℝ) + (e ⟨k * q, h.2⟩ : ℝ)) / 2
  else 0

private lemma exists_block_partition (S : Finset ℝ²) (n m : ℕ) (hSn : S.card ≤ n) (hm : 0 < m)
    (hinj : Set.InjOn (fun p : ℝ² => p 0) (S : Set ℝ²)) :
    ∃ (I : Finset ℕ) (cut : ℕ → ℝ) (P : Finset (ℝ² × ℝ²)),
      I.card ≤ m ∧
      (∀ k ∈ I, ∃ x ∈ S, ∃ y ∈ S, x 0 < cut k ∧ cut k < y 0) ∧
      (P.card : ℝ) ≤ (m : ℝ) * ((n : ℝ) / (m : ℝ) + 1) ^ 2 ∧
      (∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ →
        (p₁, p₂) ∈ P ∨
        ∃ k ∈ I, (p₁ 0 < cut k ∧ cut k < p₂ 0) ∨ (p₂ 0 < cut k ∧ cut k < p₁ 0)) := by
  let X : Finset ℝ := S.image (fun p : ℝ² => p 0)
  have hXcard : X.card = S.card := Finset.card_image_of_injOn hinj
  let e : Fin X.card ≃o X := X.orderIsoOfFin rfl
  let q : ℕ := X.card / m + 1
  have hq_pos : 0 < q := Nat.succ_pos _
  let rank : ℝ² → ℕ := fun p =>
    if h : p 0 ∈ X then (e.symm ⟨p 0, h⟩).val else 0
  have hrank_lt : ∀ p ∈ S, rank p < X.card := by
    intro p hp
    have hx : p 0 ∈ X := Finset.mem_image_of_mem _ hp
    simp only [rank, dif_pos hx]
    exact (e.symm ⟨p 0, hx⟩).isLt
  have he_rank : ∀ p (hp : p ∈ S), (e ⟨rank p, hrank_lt p hp⟩ : ℝ) = p 0 := by
    intro p hp
    have hx : p 0 ∈ X := Finset.mem_image_of_mem _ hp
    have h1 : (⟨rank p, hrank_lt p hp⟩ : Fin X.card) = e.symm ⟨p 0, hx⟩ := by
      ext
      simp only [rank, dif_pos hx]
    rw [h1, OrderIso.apply_symm_apply]
  let block : ℝ² → ℕ := fun p => rank p / q
  have hblock_lt : ∀ p ∈ S, block p < m := by
    intro p hp
    have hlt := hrank_lt p hp
    have hmq : X.card < q * m := by
      dsimp [q]
      have hdiv := Nat.div_add_mod X.card m
      have hmod := Nat.mod_lt X.card hm
      nlinarith
    exact Nat.div_lt_of_lt_mul (lt_trans hlt hmq)
  let I : Finset ℕ := (Finset.range m).filter (fun k => 0 < k * q ∧ k * q < X.card)
  let cut : ℕ → ℝ := cutVal X q
  let P : Finset (ℝ² × ℝ²) :=
    (S ×ˢ S).filter (fun uv => uv.1 ≠ uv.2 ∧ block uv.1 = block uv.2)
  refine ⟨I, cut, P, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    have hx_mem : (e ⟨k * q - 1, by omega⟩ : ℝ) ∈ X := (e ⟨k * q - 1, by omega⟩).2
    have hy_mem : (e ⟨k * q, hk'.2⟩ : ℝ) ∈ X := (e ⟨k * q, hk'.2⟩).2
    rcases Finset.mem_image.mp hx_mem with ⟨x, hxS, hx0⟩
    rcases Finset.mem_image.mp hy_mem with ⟨y, hyS, hy0⟩
    have hlt_idx : (⟨k * q - 1, by omega⟩ : Fin X.card) < ⟨k * q, hk'.2⟩ := by
      change k * q - 1 < k * q
      omega
    have hlt_val : (e ⟨k * q - 1, by omega⟩ : ℝ) < (e ⟨k * q, hk'.2⟩ : ℝ) :=
      e.strictMono hlt_idx
    have hcut_eq : cut k = ((e ⟨k * q - 1, by omega⟩ : ℝ) + (e ⟨k * q, hk'.2⟩ : ℝ)) / 2 := by
      simp only [cut, cutVal, dif_pos hk']
      rfl
    refine ⟨x, hxS, y, hyS, ?_, ?_⟩ <;> linarith
  · have hP_sub : P ⊆ (Finset.range m).biUnion (fun j =>
        let B := S.filter (fun p => block p = j)
        B ×ˢ B) := by
      intro uv huv
      rcases Finset.mem_filter.mp huv with ⟨huvS, _, hbeq⟩
      rcases Finset.mem_product.mp huvS with ⟨huS, hvS⟩
      refine Finset.mem_biUnion.mpr ⟨block uv.1, Finset.mem_range.mpr (hblock_lt uv.1 huS), ?_⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨huS, rfl⟩, Finset.mem_filter.mpr ⟨hvS, hbeq.symm⟩⟩
    have hB_card : ∀ j ∈ Finset.range m, (S.filter (fun p => block p = j)).card ≤ q := by
      intro j _
      let f : ℝ² → ℕ := fun p => rank p - j * q
      have hmaps : Set.MapsTo f (S.filter (fun p => block p = j) : Set ℝ²)
          (Finset.range q : Set ℕ) := by
        intro p hp
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp) with ⟨_, hbp⟩
        dsimp only [block] at hbp
        have hlt : rank p < (j + 1) * q := by
          have : rank p / q < j + 1 := by omega
          exact (Nat.div_lt_iff_lt_mul hq_pos).mp this
        have hge : j * q ≤ rank p := by
          have : j ≤ rank p / q := by omega
          exact (Nat.le_div_iff_mul_le hq_pos).mp this
        have hsub_lt : rank p - j * q < q := by
          have hadd : rank p < j * q + q := by linarith
          omega
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr hsub_lt)
      have hinjf : Set.InjOn f (S.filter (fun p => block p = j) : Set ℝ²) := by
        intro p₁ hp₁ p₂ hp₂ hfeq
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp₁) with ⟨hp₁S, hb₁⟩
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp₂) with ⟨hp₂S, hb₂⟩
        dsimp only [block] at hb₁ hb₂
        have hge₁ : j * q ≤ rank p₁ := (Nat.le_div_iff_mul_le hq_pos).mp (by omega)
        have hge₂ : j * q ≤ rank p₂ := (Nat.le_div_iff_mul_le hq_pos).mp (by omega)
        have hr_eq : rank p₁ = rank p₂ := by dsimp [f] at hfeq; omega
        have h0_eq : p₁ 0 = p₂ 0 := by
          rw [← he_rank p₁ hp₁S, ← he_rank p₂ hp₂S]
          exact congrArg (fun k : Fin X.card => (e k : ℝ)) (Fin.ext hr_eq)
        exact hinj hp₁S hp₂S h0_eq
      calc (S.filter (fun p => block p = j)).card
          ≤ (Finset.range q).card := Finset.card_le_card_of_injOn f hmaps hinjf
        _ = q := Finset.card_range q
    have hP_nat : P.card ≤ m * q ^ 2 := by
      calc P.card
          ≤ ((Finset.range m).biUnion (fun j =>
              (S.filter (fun p => block p = j)) ×ˢ (S.filter (fun p => block p = j)))).card :=
            Finset.card_le_card hP_sub
        _ ≤ ∑ j ∈ Finset.range m,
              ((S.filter (fun p => block p = j)) ×ˢ (S.filter (fun p => block p = j))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.range m, q ^ 2 := by
            apply Finset.sum_le_sum
            intro j hj
            rw [Finset.card_product, ← sq]
            exact Nat.pow_le_pow_left (hB_card j hj) 2
        _ = m * q ^ 2 := by simp
    have hq_real : (q : ℝ) ≤ (n : ℝ) / (m : ℝ) + 1 := by
      dsimp [q]
      push_cast
      have hdiv : ((X.card / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)]
        have hmul : X.card / m * m ≤ n := by
          calc X.card / m * m ≤ X.card := Nat.div_mul_le_self X.card m
            _ = S.card := hXcard
            _ ≤ n := hSn
        exact_mod_cast hmul
      linarith
    calc (P.card : ℝ)
        ≤ ((m * q ^ 2 : ℕ) : ℝ) := by exact_mod_cast hP_nat
      _ = (m : ℝ) * (q : ℝ) ^ 2 := by push_cast; ring
      _ ≤ (m : ℝ) * ((n : ℝ) / (m : ℝ) + 1) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
          exact pow_le_pow_left₀ (Nat.cast_nonneg q) hq_real 2
  · intro p₁ hp₁ p₂ hp₂ hne
    by_cases hbeq : block p₁ = block p₂
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₁, hp₂⟩, hne, hbeq⟩
    · right
      have hsep : ∀ u ∈ S, ∀ v ∈ S, block u < block v →
          ∃ k ∈ I, u 0 < cut k ∧ cut k < v 0 := by
        intro u hu v hv hblt
        let k := block v
        have hkm : k < m := hblock_lt v hv
        have hkpos : 0 < k := by omega
        have hkq_pos : 0 < k * q := Nat.mul_pos hkpos hq_pos
        have hkq_le_v : k * q ≤ rank v := Nat.div_mul_le_self (rank v) q
        have hkq_lt : k * q < X.card := lt_of_le_of_lt hkq_le_v (hrank_lt v hv)
        have hru_lt : rank u < k * q := (Nat.div_lt_iff_lt_mul hq_pos).mp hblt
        have hru_le : rank u ≤ k * q - 1 := by omega
        have hkI : k ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkm, hkq_pos, hkq_lt⟩
        have hlt_idx : (⟨k * q - 1, by omega⟩ : Fin X.card) < ⟨k * q, hkq_lt⟩ := by
          change k * q - 1 < k * q
          omega
        have hlt_mid : (e ⟨k * q - 1, by omega⟩ : ℝ) < (e ⟨k * q, hkq_lt⟩ : ℝ) :=
          e.strictMono hlt_idx
        have hu_le : u 0 ≤ (e ⟨k * q - 1, by omega⟩ : ℝ) := by
          rw [← he_rank u hu]
          exact e.monotone (show (⟨rank u, hrank_lt u hu⟩ : Fin X.card) ≤ ⟨k * q - 1, by omega⟩
            from hru_le)
        have hv_ge : (e ⟨k * q, hkq_lt⟩ : ℝ) ≤ v 0 := by
          rw [← he_rank v hv]
          exact e.monotone (show (⟨k * q, hkq_lt⟩ : Fin X.card) ≤ ⟨rank v, hrank_lt v hv⟩
            from hkq_le_v)
        have hcut_eq : cut k = ((e ⟨k * q - 1, by omega⟩ : ℝ) + (e ⟨k * q, hkq_lt⟩ : ℝ)) / 2 := by
          have hk' : 0 < k * q ∧ k * q < X.card := ⟨hkq_pos, hkq_lt⟩
          simp only [cut, cutVal, dif_pos hk']
          rfl
        refine ⟨k, hkI, ?_, ?_⟩ <;> linarith
      rcases lt_or_gt_of_ne hbeq with hlt | hgt
      · rcases hsep p₁ hp₁ p₂ hp₂ hlt with ⟨k, hkI, h1, h2⟩
        exact ⟨k, hkI, Or.inl ⟨h1, h2⟩⟩
      · rcases hsep p₂ hp₂ p₁ hp₁ hgt with ⟨k, hkI, h1, h2⟩
        exact ⟨k, hkI, Or.inr ⟨h1, h2⟩⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R1.H1 := by
  intro δ hδ
  let m : ℕ := ⌈8 / δ⌉₊ + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_ge : 8 / δ ≤ (m : ℝ) := by
    have h1 : 8 / δ ≤ (⌈8 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈8 / δ⌉₊ : ℝ) ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith
    exact h1.trans h2
  let ε : ℝ := δ / (2 * (m : ℝ) ^ 2)
  have hε : 0 < ε := by positivity
  let N : ℕ := max (⌈24 / δ⌉₊ + 1) (2 * m)
  refine ⟨ε, hε, N, ?_⟩
  intro T hTN hinj t B hBcard hBspec
  let n := T.card
  have hnN : N ≤ n := hTN
  have hn_ge_2m : 2 * m ≤ n := (le_max_right _ _).trans hnN
  have hn_ge_24 : 24 / δ ≤ (n : ℝ) := by
    have h1 : 24 / δ ≤ (⌈24 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈24 / δ⌉₊ : ℝ) ≤ (N : ℝ) := by
      have : ⌈24 / δ⌉₊ + 1 ≤ N := le_max_left _ _
      exact_mod_cast (by omega : ⌈24 / δ⌉₊ ≤ N)
    exact h1.trans (h2.trans (by exact_mod_cast hnN))
  let TL : Finset ℝ² := T.filter (fun p => p 0 < t)
  let TR : Finset ℝ² := T.filter (fun p => t < p 0)
  have hTL_inj : Set.InjOn (fun p : ℝ² => p 0) (TL : Set ℝ²) :=
    hinj.mono (by intro p hp; exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1)
  have hTR_inj : Set.InjOn (fun p : ℝ² => p 0) (TR : Set ℝ²) :=
    hinj.mono (by intro p hp; exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1)
  obtain ⟨IL, cutL, PL, hIL_card, hIL_bounds, hPL_card, hPL_sep⟩ :=
    exists_block_partition TL n m (Finset.card_filter_le _ _) hm_pos hTL_inj
  obtain ⟨IR, cutR, PR, hIR_card, hIR_bounds, hPR_card, hPR_sep⟩ :=
    exists_block_partition TR n m (Finset.card_filter_le _ _) hm_pos hTR_inj
  let badL : Finset (AffineSubspace ℝ ℝ²) := PL.image (fun uv => affineSpan ℝ ({uv.1, uv.2} : Set ℝ²))
  let badR : Finset (AffineSubspace ℝ ℝ²) := PR.image (fun uv => affineSpan ℝ ({uv.1, uv.2} : Set ℝ²))
  let Bgood : Finset (AffineSubspace ℝ ℝ²) := B \ (badL ∪ badR)
  have hbad_bound : ((badL ∪ badR).card : ℝ) ≤ (δ / 2) * (n : ℝ) ^ 2 := by
    have h1 : ((badL ∪ badR).card : ℝ) ≤ (PL.card : ℝ) + (PR.card : ℝ) := by
      have hnat : (badL ∪ badR).card ≤ PL.card + PR.card :=
        (Finset.card_union_le badL badR).trans
          (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      exact_mod_cast hnat
    have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hterm1 : 2 * (n : ℝ) ^ 2 / (m : ℝ) ≤ (δ / 4) * (n : ℝ) ^ 2 := by
      have h8 : 8 ≤ (m : ℝ) * δ := (div_le_iff₀ hδ).mp hm_ge
      rw [div_le_iff₀ hm_r]
      nlinarith
    have hterm2 : 4 * (n : ℝ) + 2 * (m : ℝ) ≤ (δ / 4) * (n : ℝ) ^ 2 := by
      have h2m : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_2m
      have h24 : 24 ≤ (n : ℝ) * δ := (div_le_iff₀ hδ).mp hn_ge_24
      nlinarith
    have hexpand : 2 * ((m : ℝ) * ((n : ℝ) / (m : ℝ) + 1) ^ 2) =
        2 * (n : ℝ) ^ 2 / (m : ℝ) + 4 * (n : ℝ) + 2 * (m : ℝ) := by
      field_simp
      ring
    linarith
  have hBgood_card : (δ / 2) * (n : ℝ) ^ 2 ≤ (Bgood.card : ℝ) := by
    have hsub : B.card ≤ Bgood.card + (badL ∪ badR).card := by
      calc B.card ≤ (Bgood ∪ (badL ∪ badR)).card :=
            Finset.card_le_card (by intro x hx; by_cases h : x ∈ badL ∪ badR <;> simp [Bgood, hx, h])
        _ ≤ Bgood.card + (badL ∪ badR).card := Finset.card_union_le _ _
    have hsub_r : (B.card : ℝ) ≤ (Bgood.card : ℝ) + ((badL ∪ badR).card : ℝ) := by
      exact_mod_cast hsub
    linarith
  let fiber : ℕ × ℕ → Finset (AffineSubspace ℝ ℝ²) := fun kk =>
    B.filter (fun L =>
      (∃ p ∈ T, p ∈ L ∧ p 0 < cutL kk.1) ∧
      (∃ p ∈ T, p ∈ L ∧ cutL kk.1 < p 0 ∧ p 0 < t) ∧
      (∃ p ∈ T, p ∈ L ∧ t < p 0 ∧ p 0 < cutR kk.2) ∧
      (∃ p ∈ T, p ∈ L ∧ cutR kk.2 < p 0))
  have hBgood_sub : Bgood ⊆ (IL ×ˢ IR).biUnion fiber := by
    intro L hL
    rcases Finset.mem_sdiff.mp hL with ⟨hLB, hLnotbad⟩
    have hLnotL : L ∉ badL := fun h => hLnotbad (Finset.mem_union_left _ h)
    have hLnotR : L ∉ badR := fun h => hLnotbad (Finset.mem_union_right _ h)
    rcases hBspec L hLB with ⟨hL4, hLleft, hLright⟩
    obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by omega) hLleft)
    obtain ⟨hp₁T, hp₁L, hp₁t⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂T, hp₂L, hp₂t⟩ := Finset.mem_filter.mp hp₂
    have hp₁TL : p₁ ∈ TL := Finset.mem_filter.mpr ⟨hp₁T, hp₁t⟩
    have hp₂TL : p₂ ∈ TL := Finset.mem_filter.mpr ⟨hp₂T, hp₂t⟩
    have hleft_cut : ∃ k₁ ∈ IL,
        (∃ p ∈ T, p ∈ L ∧ p 0 < cutL k₁) ∧ (∃ p ∈ T, p ∈ L ∧ cutL k₁ < p 0 ∧ p 0 < t) := by
      rcases hPL_sep p₁ hp₁TL p₂ hp₂TL hpne with hP | ⟨k₁, hk₁, hord⟩
      · exfalso
        apply hLnotL
        refine Finset.mem_image.mpr ⟨(p₁, p₂), hP, ?_⟩
        exact (eq_affineSpan_pair_of_mem_linesWithPointsFor hL4 hpne hp₁L hp₂L).symm
      · rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨k₁, hk₁, ⟨p₁, hp₁T, hp₁L, h1⟩, ⟨p₂, hp₂T, hp₂L, h2, hp₂t⟩⟩
        · exact ⟨k₁, hk₁, ⟨p₂, hp₂T, hp₂L, h1⟩, ⟨p₁, hp₁T, hp₁L, h2, hp₁t⟩⟩
    obtain ⟨q₁, hq₁, q₂, hq₂, hqne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by omega) hLright)
    obtain ⟨hq₁T, hq₁L, hq₁t⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨hq₂T, hq₂L, hq₂t⟩ := Finset.mem_filter.mp hq₂
    have hq₁TR : q₁ ∈ TR := Finset.mem_filter.mpr ⟨hq₁T, hq₁t⟩
    have hq₂TR : q₂ ∈ TR := Finset.mem_filter.mpr ⟨hq₂T, hq₂t⟩
    have hright_cut : ∃ k₂ ∈ IR,
        (∃ p ∈ T, p ∈ L ∧ t < p 0 ∧ p 0 < cutR k₂) ∧ (∃ p ∈ T, p ∈ L ∧ cutR k₂ < p 0) := by
      rcases hPR_sep q₁ hq₁TR q₂ hq₂TR hqne with hP | ⟨k₂, hk₂, hord⟩
      · exfalso
        apply hLnotR
        refine Finset.mem_image.mpr ⟨(q₁, q₂), hP, ?_⟩
        exact (eq_affineSpan_pair_of_mem_linesWithPointsFor hL4 hqne hq₁L hq₂L).symm
      · rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨k₂, hk₂, ⟨q₁, hq₁T, hq₁L, hq₁t, h1⟩, ⟨q₂, hq₂T, hq₂L, h2⟩⟩
        · exact ⟨k₂, hk₂, ⟨q₂, hq₂T, hq₂L, hq₂t, h1⟩, ⟨q₁, hq₁T, hq₁L, h2⟩⟩
    rcases hleft_cut with ⟨k₁, hk₁, hl1, hl2⟩
    rcases hright_cut with ⟨k₂, hk₂, hr1, hr2⟩
    refine Finset.mem_biUnion.mpr ⟨(k₁, k₂), Finset.mem_product.mpr ⟨hk₁, hk₂⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hLB, hl1, hl2, hr1, hr2⟩
  have hBgood_pos : 0 < Bgood.card := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hpos_r : (0 : ℝ) < (Bgood.card : ℝ) := lt_of_lt_of_le (by positivity) hBgood_card
    exact_mod_cast hpos_r
  have hprod_ne : (IL ×ˢ IR).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub_e : Bgood ⊆ ∅ := by simpa [hemp] using hBgood_sub
    have : Bgood.card = 0 := Finset.card_eq_zero.mpr (Finset.subset_empty.mp hsub_e)
    omega
  obtain ⟨⟨k₁, k₂⟩, hkmem, hkmax⟩ :=
    Finset.exists_max_image (IL ×ˢ IR) (fun kk => (fiber kk).card) hprod_ne
  have hk₁ : k₁ ∈ IL := (Finset.mem_product.mp hkmem).1
  have hk₂ : k₂ ∈ IR := (Finset.mem_product.mp hkmem).2
  have ha_lt_t : cutL k₁ < t := by
    rcases hIL_bounds k₁ hk₁ with ⟨_, _, y, hyTL, _, hlt⟩
    exact lt_trans hlt (Finset.mem_filter.mp hyTL).2
  have ht_lt_b : t < cutR k₂ := by
    rcases hIR_bounds k₂ hk₂ with ⟨x, hxTR, _, _, hlt, _⟩
    exact lt_trans (Finset.mem_filter.mp hxTR).2 hlt
  have hcard_le : Bgood.card ≤ (IL ×ˢ IR).card * (fiber (k₁, k₂)).card := by
    calc Bgood.card
        ≤ ((IL ×ˢ IR).biUnion fiber).card := Finset.card_le_card hBgood_sub
      _ ≤ ∑ kk ∈ IL ×ˢ IR, (fiber kk).card := Finset.card_biUnion_le
      _ ≤ ∑ _kk ∈ IL ×ˢ IR, (fiber (k₁, k₂)).card := Finset.sum_le_sum fun kk hkk => hkmax kk hkk
      _ = (IL ×ˢ IR).card * (fiber (k₁, k₂)).card := by simp
  have hprod_card : (IL ×ˢ IR).card ≤ m ^ 2 := by
    rw [Finset.card_product, sq]
    exact Nat.mul_le_mul hIL_card hIR_card
  have hfiber_card : ε * (n : ℝ) ^ 2 ≤ ((fiber (k₁, k₂)).card : ℝ) := by
    have h1 : (Bgood.card : ℝ) ≤ (m : ℝ) ^ 2 * ((fiber (k₁, k₂)).card : ℝ) := by
      have hnat : Bgood.card ≤ m ^ 2 * (fiber (k₁, k₂)).card :=
        hcard_le.trans (Nat.mul_le_mul_right _ hprod_card)
      exact_mod_cast hnat
    have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ) ^ 2)]
    nlinarith
  refine ⟨cutL k₁, cutR k₂, ha_lt_t, ht_lt_b, fiber (k₁, k₂), hfiber_card, ?_⟩
  intro L hL
  rcases Finset.mem_filter.mp hL with ⟨hLB, h1, h2, h3, h4⟩
  exact ⟨(hBspec L hLB).1, h1, h2, h3, h4⟩
