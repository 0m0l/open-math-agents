import OMAReductions.R_wp_dirac_motzkin_conjecture_R1_H3_R1

/-!
# Proof of Elementary Structural Regimes for Dirac-Motzkin (`n ≥ 26`)

Unconditionally proves `OMA.R_wp_dirac_motzkin_conjecture_R1_H3_R1.H1`, establishing
`S.card / 2 ≤ ordinaryLines S` for non-collinear planar point sets `S` with `26 ≤ S.card`
in all three elementary structural regimes:

1. **High-collinearity regime** (`S.card ≤ 2 * L.card` for some collinear `L ⊆ S`):
   extends `L` to its maximal collinear set `M ⊆ S` with complement `R = S \ M` (`1 ≤ r = R.card`,
   `2 * r ≤ S.card`). Each `u ∈ R` has at most `r - 1` points of `M` blocked by collinear triples
   with `R.erase u`, yielding at least `M.card - (r - 1) = S.card + 1 - 2 * r` ordinary lines
   incident to `u` and disjoint across `u ∈ R`, hence
   `ordinaryLines S ≥ r * (S.card + 1 - 2 * r) ≥ S.card / 2`.
2. **Unique-rich-line regime** (all collinear triples of `S` lie on a single collinear `L ⊆ S`):
   every pair in `(S.powersetCard 2) \ (L.powersetCard 2)` is an ordinary line, giving
   `ordinaryLines S ≥ S.card.choose 2 - L.card.choose 2 ≥ S.card - 1 ≥ S.card / 2`.
3. **Sparse-collinearity regime** (`3 * T₃(S) + S.card / 2 ≤ S.card.choose 2`):
   every non-ordinary pair lies in `U.powersetCard 2` for some collinear triple `U`, so
   `NonOrd.card ≤ 3 * T₃(S)` and `S.card / 2 ≤ S.card.choose 2 - 3 * T₃(S) ≤ ordinaryLines S`.
-/

namespace OMA.DiracMotzkinElementaryRegimes

open OMA.S_wp_dirac_motzkin_conjecture

private lemma collinear_triple_iff_exists_smul {p q x : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) :
    Collinear ℝ ({p, q, x} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      ∃ t : ℝ, x = t • (q - p) + p := by
  constructor
  · intro hcol
    obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 hcol
    obtain ⟨rp, hp⟩ := hv p (by simp)
    obtain ⟨rq, hq⟩ := hv q (by simp)
    obtain ⟨rx, hx⟩ := hv x (by simp)
    simp only [vadd_eq_add] at hp hq hx
    have hr : rq - rp ≠ 0 := by
      intro h0
      have heq : rq = rp := sub_eq_zero.1 h0
      apply hpq
      rw [hp, hq, heq]
    refine ⟨(rx - rp) / (rq - rp), ?_⟩
    have hqp : q - p = (rq - rp) • v := by
      rw [hq, hp, sub_smul]
      abel
    rw [hqp, smul_smul, div_mul_cancel₀ _ hr, hp, sub_smul, hx]
    abel
  · rintro ⟨t, rfl⟩
    refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨p, q - p, ?_⟩
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨0, by simp [vadd_eq_add]⟩
    · exact ⟨1, by simp [vadd_eq_add]⟩
    · exact ⟨t, by simp [vadd_eq_add]⟩

private lemma collinear_perm_12 {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    Collinear ℝ ({b, a, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  simpa [Set.insert_comm a b] using h

private lemma collinear_perm_23 {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    Collinear ℝ ({a, c, b} : Set (EuclideanSpace ℝ (Fin 2))) := by
  simpa [Set.pair_comm b c] using h

private lemma not_collinear_off_line_pair {p q u v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q)
    (hu : ¬ Collinear ℝ ({p, q, u} : Set (EuclideanSpace ℝ (Fin 2))))
    (hv₁ : Collinear ℝ ({p, q, v₁} : Set (EuclideanSpace ℝ (Fin 2))))
    (hv₂ : Collinear ℝ ({p, q, v₂} : Set (EuclideanSpace ℝ (Fin 2))))
    (hne : v₁ ≠ v₂) :
    ¬ Collinear ℝ ({v₁, v₂, u} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  obtain ⟨t₁, rfl⟩ := (collinear_triple_iff_exists_smul hpq).1 hv₁
  obtain ⟨t₂, rfl⟩ := (collinear_triple_iff_exists_smul hpq).1 hv₂
  obtain ⟨s, rfl⟩ := (collinear_triple_iff_exists_smul hne).1 hcol
  apply hu
  refine (collinear_triple_iff_exists_smul hpq).2 ⟨s * (t₂ - t₁) + t₁, ?_⟩
  have hsub : (t₂ • (q - p) + p) - (t₁ • (q - p) + p) = (t₂ - t₁) • (q - p) := by
    rw [sub_smul]
    abel
  rw [hsub, smul_smul, add_smul]
  abel

private lemma eq_of_collinear_off_line_inter {p q u w v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (huw : u ≠ w)
    (hu : ¬ Collinear ℝ ({p, q, u} : Set (EuclideanSpace ℝ (Fin 2))))
    (hv₁ : Collinear ℝ ({p, q, v₁} : Set (EuclideanSpace ℝ (Fin 2))))
    (hv₂ : Collinear ℝ ({p, q, v₂} : Set (EuclideanSpace ℝ (Fin 2))))
    (hc₁ : Collinear ℝ ({u, w, v₁} : Set (EuclideanSpace ℝ (Fin 2))))
    (hc₂ : Collinear ℝ ({u, w, v₂} : Set (EuclideanSpace ℝ (Fin 2)))) :
    v₁ = v₂ := by
  by_contra hne
  apply not_collinear_off_line_pair hpq hu hv₁ hv₂ hne
  obtain ⟨s₁, hs₁⟩ := (collinear_triple_iff_exists_smul huw).1 hc₁
  obtain ⟨s₂, hs₂⟩ := (collinear_triple_iff_exists_smul huw).1 hc₂
  have hs : s₂ - s₁ ≠ 0 := by
    intro h0
    apply hne
    rw [hs₁, hs₂, sub_eq_zero.1 h0]
  refine (collinear_triple_iff_exists_smul hne).2 ⟨-s₁ / (s₂ - s₁), ?_⟩
  have hsub : v₂ - v₁ = (s₂ - s₁) • (w - u) := by
    rw [hs₂, hs₁, sub_smul]
    abel
  rw [hsub, smul_smul, div_mul_cancel₀ _ hs, hs₁, neg_smul]
  abel

private lemma ordinaryLines_eq_card (S : Finset (EuclideanSpace ℝ (Fin 2)))
    [DecidablePred fun T : Finset (EuclideanSpace ℝ (Fin 2)) =>
      ∀ r ∈ S, Collinear ℝ (insert r (T : Set (EuclideanSpace ℝ (Fin 2)))) → r ∈ T] :
    ordinaryLines S =
      ((S.powersetCard 2).filter fun T : Finset (EuclideanSpace ℝ (Fin 2)) =>
        ∀ r ∈ S, Collinear ℝ (insert r (T : Set (EuclideanSpace ℝ (Fin 2)))) → r ∈ T).card := by
  classical
  unfold ordinaryLines
  symm
  refine Finset.card_bij (fun T _ => (T : Set (EuclideanSpace ℝ (Fin 2)))) ?_ ?_ ?_
  · intro T hT
    obtain ⟨hT2, hord⟩ := Finset.mem_filter.1 hT
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · change (T : Set (EuclideanSpace ℝ (Fin 2))) ∈
        (S.powersetCard 2).sup fun a : Finset (EuclideanSpace ℝ (Fin 2)) =>
          ({(a : Set (EuclideanSpace ℝ (Fin 2)))} : Finset (Set (EuclideanSpace ℝ (Fin 2))))
      exact Finset.mem_sup.2 ⟨T, hT2, Finset.mem_singleton_self _⟩
    · intro r hr hcol
      exact Finset.mem_coe.2 (hord r hr hcol)
  · intro T₁ _ T₂ _ hEq
    exact Finset.coe_injective hEq
  · intro U hU
    obtain ⟨hU2, hord⟩ := Finset.mem_filter.1 hU
    change U ∈ (S.powersetCard 2).sup fun a : Finset (EuclideanSpace ℝ (Fin 2)) =>
      ({(a : Set (EuclideanSpace ℝ (Fin 2)))} : Finset (Set (EuclideanSpace ℝ (Fin 2)))) at hU2
    obtain ⟨T, hT2, hUT⟩ := Finset.mem_sup.1 hU2
    rw [Finset.mem_singleton] at hUT
    subst hUT
    refine ⟨T, Finset.mem_filter.2 ⟨hT2, ?_⟩, rfl⟩
    intro r hr hcol
    exact Finset.mem_coe.1 (hord r hr hcol)

private lemma half_le_prod_linear (n r : ℕ) (hr : 1 ≤ r) (h2r : 2 * r ≤ n) :
    n / 2 ≤ r * (n + 1 - 2 * r) := by
  set d := n - 2 * r
  have hn : n = 2 * r + d := by omega
  have hsub : n + 1 - 2 * r = d + 1 := by omega
  rw [hsub, hn]
  have hmul : 2 * r + d ≤ 2 * (r * (d + 1)) := by
    have hd : d ≤ 2 * r * d := by nlinarith
    nlinarith
  omega

private lemma regime_high_collinearity (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) (hcard : 26 ≤ S.card)
    {L : Finset (EuclideanSpace ℝ (Fin 2))} (hLS : L ⊆ S)
    (hLcol : Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2))))
    (hLcard : S.card ≤ 2 * L.card) :
    S.card / 2 ≤ ordinaryLines S := by
  classical
  have hL2 : 1 < L.card := by omega
  obtain ⟨p, hpL, q, hqL, hpq⟩ := Finset.one_lt_card.1 hL2
  let M : Finset (EuclideanSpace ℝ (Fin 2)) :=
    S.filter fun x => Collinear ℝ ({p, q, x} : Set (EuclideanSpace ℝ (Fin 2)))
  have hMS : M ⊆ S := Finset.filter_subset _ _
  have hLM : L ⊆ M := by
    intro x hxL
    refine Finset.mem_filter.2 ⟨hLS hxL, hLcol.subset ?_⟩
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact Finset.mem_coe.2 hpL
    · exact Finset.mem_coe.2 hqL
    · exact Finset.mem_coe.2 hxL
  have hMcard : S.card ≤ 2 * M.card :=
    le_trans hLcard (Nat.mul_le_mul_left 2 (Finset.card_le_card hLM))
  have hMcol : Collinear ℝ (M : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨p, q - p, ?_⟩
    intro x hxM
    have hxc : Collinear ℝ ({p, q, x} : Set (EuclideanSpace ℝ (Fin 2))) :=
      (Finset.mem_filter.1 (Finset.mem_coe.1 hxM)).2
    obtain ⟨t, ht⟩ := (collinear_triple_iff_exists_smul hpq).1 hxc
    exact ⟨t, by simpa [vadd_eq_add] using ht⟩
  let R : Finset (EuclideanSpace ℝ (Fin 2)) := S \ M
  have hMR_add : R.card + M.card = S.card := Finset.card_sdiff_add_card_eq_card hMS
  have hRpos : 1 ≤ R.card := by
    by_contra h0
    have hR0 : R.card = 0 := by omega
    have hSM : S ⊆ M := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hR0)
    exact hS (hMcol.subset (Finset.coe_subset.2 hSM))
  have h2R : 2 * R.card ≤ S.card := by omega
  let Bad : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2)) := fun u =>
    M.filter fun v => ∃ w ∈ R.erase u, Collinear ℝ ({u, w, v} : Set (EuclideanSpace ℝ (Fin 2)))
  let Good : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2)) := fun u =>
    M \ Bad u
  have hGood_card : ∀ u ∈ R, S.card + 1 - 2 * R.card ≤ (Good u).card := by
    intro u huR
    have huS : u ∈ S := (Finset.mem_sdiff.1 huR).1
    have huM : u ∉ M := (Finset.mem_sdiff.1 huR).2
    have hu_ncol : ¬ Collinear ℝ ({p, q, u} : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro hcu
      exact huM (Finset.mem_filter.2 ⟨huS, hcu⟩)
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v =>
      if hv : ∃ w ∈ R.erase u, Collinear ℝ ({u, w, v} : Set (EuclideanSpace ℝ (Fin 2))) then
        Classical.choose hv
      else u
    have hBad_le : (Bad u).card ≤ (R.erase u).card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro v hv
        have hvex : ∃ w ∈ R.erase u, Collinear ℝ ({u, w, v} : Set (EuclideanSpace ℝ (Fin 2))) :=
          (Finset.mem_filter.1 hv).2
        have hfv : f v = Classical.choose hvex := dif_pos hvex
        rw [hfv]
        exact (Classical.choose_spec hvex).1
      · intro v₁ hv₁ v₂ hv₂ hfeq
        have hv₁M : v₁ ∈ M := (Finset.mem_filter.1 hv₁).1
        have hv₂M : v₂ ∈ M := (Finset.mem_filter.1 hv₂).1
        have hv₁ex : ∃ w ∈ R.erase u, Collinear ℝ ({u, w, v₁} : Set (EuclideanSpace ℝ (Fin 2))) :=
          (Finset.mem_filter.1 hv₁).2
        have hv₂ex : ∃ w ∈ R.erase u, Collinear ℝ ({u, w, v₂} : Set (EuclideanSpace ℝ (Fin 2))) :=
          (Finset.mem_filter.1 hv₂).2
        have hfv₁ : f v₁ = Classical.choose hv₁ex := dif_pos hv₁ex
        have hfv₂ : f v₂ = Classical.choose hv₂ex := dif_pos hv₂ex
        have hw₁ : f v₁ ∈ R.erase u ∧ Collinear ℝ ({u, f v₁, v₁} : Set (EuclideanSpace ℝ (Fin 2))) := by
          rw [hfv₁]
          exact Classical.choose_spec hv₁ex
        have hw₂ : f v₂ ∈ R.erase u ∧ Collinear ℝ ({u, f v₂, v₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
          rw [hfv₂]
          exact Classical.choose_spec hv₂ex
        have huw : u ≠ f v₁ := Ne.symm (Finset.mem_erase.1 hw₁.1).1
        have hc₂ : Collinear ℝ ({u, f v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
          rw [hfeq]
          exact hw₂.2
        exact eq_of_collinear_off_line_inter hpq huw hu_ncol
          (Finset.mem_filter.1 hv₁M).2 (Finset.mem_filter.1 hv₂M).2 hw₁.2 hc₂
    have hBad_sub : Bad u ⊆ M := Finset.filter_subset _ _
    have hGM : (Good u).card + (Bad u).card = M.card := Finset.card_sdiff_add_card_eq_card hBad_sub
    have hRerase : (R.erase u).card = R.card - 1 := Finset.card_erase_of_mem huR
    omega
  let Ord : Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
    (S.powersetCard 2).filter fun T =>
      ∀ r ∈ S, Collinear ℝ (insert r (T : Set (EuclideanSpace ℝ (Fin 2)))) → r ∈ T
  let Pairs : Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
    R.biUnion fun u => (Good u).image fun v => ({u, v} : Finset (EuclideanSpace ℝ (Fin 2)))
  have hPairs_sub : Pairs ⊆ Ord := by
    intro T hT
    obtain ⟨u, huR, hTu⟩ := Finset.mem_biUnion.1 hT
    obtain ⟨v, hvG, rfl⟩ := Finset.mem_image.1 hTu
    have huS : u ∈ S := (Finset.mem_sdiff.1 huR).1
    have huM : u ∉ M := (Finset.mem_sdiff.1 huR).2
    have hu_ncol : ¬ Collinear ℝ ({p, q, u} : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro hcu
      exact huM (Finset.mem_filter.2 ⟨huS, hcu⟩)
    have hvM : v ∈ M := (Finset.mem_sdiff.1 hvG).1
    have hvBad : v ∉ Bad u := (Finset.mem_sdiff.1 hvG).2
    have hvS : v ∈ S := hMS hvM
    have huv : u ≠ v := fun h => huM (h ▸ hvM)
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair huv⟩, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact huS
      · exact hvS
    · intro r hrS hrcol
      have hrcol' : Collinear ℝ ({r, u, v} : Set (EuclideanSpace ℝ (Fin 2))) := by
        simpa [Finset.coe_insert, Finset.coe_singleton] using hrcol
      by_cases hrM : r ∈ M
      · by_cases hrv : r = v
        · simp [hrv]
        · exfalso
          have hcol_vru : Collinear ℝ ({v, r, u} : Set (EuclideanSpace ℝ (Fin 2))) :=
            collinear_perm_12 (collinear_perm_23 hrcol')
          exact not_collinear_off_line_pair hpq hu_ncol
            (Finset.mem_filter.1 hvM).2 (Finset.mem_filter.1 hrM).2 (Ne.symm hrv) hcol_vru
      · by_cases hru : r = u
        · simp [hru]
        · exfalso
          have hrR : r ∈ R.erase u := Finset.mem_erase.2 ⟨hru, Finset.mem_sdiff.2 ⟨hrS, hrM⟩⟩
          have hcol_urv : Collinear ℝ ({u, r, v} : Set (EuclideanSpace ℝ (Fin 2))) :=
            collinear_perm_12 hrcol'
          exact hvBad (Finset.mem_filter.2 ⟨hvM, r, hrR, hcol_urv⟩)
  have hdisj : Set.PairwiseDisjoint (R : Set (EuclideanSpace ℝ (Fin 2)))
      (fun u => (Good u).image fun v => ({u, v} : Finset (EuclideanSpace ℝ (Fin 2)))) := by
    intro u₁ hu₁ u₂ hu₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hT₁ hT₂
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.1 hT₁
    obtain ⟨v₂, hv₂, hEq⟩ := Finset.mem_image.1 hT₂
    have hu₁M : u₁ ∉ M := (Finset.mem_sdiff.1 (Finset.mem_coe.1 hu₁)).2
    have hv₂M : v₂ ∈ M := (Finset.mem_sdiff.1 hv₂).1
    have hmem : u₁ ∈ ({u₂, v₂} : Finset (EuclideanSpace ℝ (Fin 2))) := by
      rw [hEq]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hne rfl
    · exact hu₁M hv₂M
  have hPairs_card : Pairs.card = ∑ u ∈ R, (Good u).card := by
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun u huR => ?_
    have huM : u ∉ M := (Finset.mem_sdiff.1 huR).2
    refine Finset.card_image_of_injOn ?_
    intro v₁ hv₁ v₂ hv₂ hEq
    dsimp only at hEq
    have hv₁M : v₁ ∈ M := (Finset.mem_sdiff.1 hv₁).1
    have hmem : v₁ ∈ ({u, v₂} : Finset (EuclideanSpace ℝ (Fin 2))) := by
      rw [← hEq]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact absurd hv₁M huM
    · rfl
  have hsum_ge : R.card * (S.card + 1 - 2 * R.card) ≤ Pairs.card := by
    rw [hPairs_card]
    calc
      R.card * (S.card + 1 - 2 * R.card) = ∑ _u ∈ R, (S.card + 1 - 2 * R.card) := by
        simp [Finset.sum_const]
      _ ≤ ∑ u ∈ R, (Good u).card := Finset.sum_le_sum hGood_card
  have hOrd_le : Pairs.card ≤ ordinaryLines S := by
    rw [ordinaryLines_eq_card]
    exact Finset.card_le_card hPairs_sub
  exact le_trans (half_le_prod_linear S.card R.card hRpos h2R) (le_trans hsum_ge hOrd_le)

private lemma regime_unique_rich_line (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) (hcard : 26 ≤ S.card)
    {L : Finset (EuclideanSpace ℝ (Fin 2))} (hLS : L ⊆ S)
    (hLcol : Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2))))
    (huniq : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c →
      Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) →
      a ∈ L ∧ b ∈ L ∧ c ∈ L) :
    S.card / 2 ≤ ordinaryLines S := by
  classical
  have hLne : L ≠ S := by
    intro hEq
    exact hS (hEq ▸ hLcol)
  have hLlt : L.card < S.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hLS, hLne⟩)
  let Ord : Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
    (S.powersetCard 2).filter fun T =>
      ∀ r ∈ S, Collinear ℝ (insert r (T : Set (EuclideanSpace ℝ (Fin 2)))) → r ∈ T
  have hsub : (S.powersetCard 2) \ (L.powersetCard 2) ⊆ Ord := by
    intro T hT
    obtain ⟨hTS2, hTL2⟩ := Finset.mem_sdiff.1 hT
    refine Finset.mem_filter.2 ⟨hTS2, ?_⟩
    obtain ⟨hTS, hTcard⟩ := Finset.mem_powersetCard.1 hTS2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hTcard
    intro r hrS hrcol
    by_contra hrT
    have hra : r ≠ a := fun h => hrT (by simp [h])
    have hrb : r ≠ b := fun h => hrT (by simp [h])
    have haS : a ∈ S := hTS (by simp)
    have hbS : b ∈ S := hTS (by simp)
    have hrcol' : Collinear ℝ ({r, a, b} : Set (EuclideanSpace ℝ (Fin 2))) := by
      simpa [Finset.coe_insert, Finset.coe_singleton] using hrcol
    have ⟨_, haL, hbL⟩ := huniq r hrS a haS b hbS hra hab hrb hrcol'
    apply hTL2
    refine Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair hab⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact haL
    · exact hbL
  have hL2sub : L.powersetCard 2 ⊆ S.powersetCard 2 := Finset.powersetCard_mono hLS
  have hdiff : ((S.powersetCard 2) \ (L.powersetCard 2)).card + (L.powersetCard 2).card =
      (S.powersetCard 2).card :=
    Finset.card_sdiff_add_card_eq_card hL2sub
  rw [Finset.card_powersetCard, Finset.card_powersetCard] at hdiff
  have hOrd_ge : ((S.powersetCard 2) \ (L.powersetCard 2)).card ≤ ordinaryLines S := by
    calc
      ((S.powersetCard 2) \ (L.powersetCard 2)).card ≤ Ord.card := Finset.card_le_card hsub
      _ = ordinaryLines S := (ordinaryLines_eq_card S).symm
  have hch_le : L.card.choose 2 ≤ (S.card - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
  obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by omega⟩
  have hstep : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rw [hk] at hdiff hch_le hcard ⊢
  simp only [Nat.add_sub_cancel] at hch_le
  omega

private lemma regime_sparse_triples (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hsparse : 3 * (@Finset.filter _ (fun U : Finset (EuclideanSpace ℝ (Fin 2)) =>
        Collinear ℝ (U : Set (EuclideanSpace ℝ (Fin 2))))
        (fun _ => Classical.propDecidable _) (S.powersetCard 3)).card + S.card / 2 ≤
      S.card.choose 2) :
    S.card / 2 ≤ ordinaryLines S := by
  classical
  let ColTriples : Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
    @Finset.filter _ (fun U : Finset (EuclideanSpace ℝ (Fin 2)) =>
      Collinear ℝ (U : Set (EuclideanSpace ℝ (Fin 2))))
      (fun _ => Classical.propDecidable _) (S.powersetCard 3)
  let Ord : Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
    (S.powersetCard 2).filter fun T =>
      ∀ r ∈ S, Collinear ℝ (insert r (T : Set (EuclideanSpace ℝ (Fin 2)))) → r ∈ T
  let NonOrd : Finset (Finset (EuclideanSpace ℝ (Fin 2))) :=
    (S.powersetCard 2) \ Ord
  have hsum : NonOrd.card + Ord.card = S.card.choose 2 := by
    have h1 : NonOrd.card + Ord.card = (S.powersetCard 2).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    rw [Finset.card_powersetCard] at h1
    exact h1
  have hsub : NonOrd ⊆ ColTriples.biUnion (fun U => U.powersetCard 2) := by
    intro T hT
    obtain ⟨hT2, hnotOrd⟩ := Finset.mem_sdiff.1 hT
    have hnot : ¬ ∀ r ∈ S, Collinear ℝ (insert r (T : Set (EuclideanSpace ℝ (Fin 2)))) → r ∈ T := by
      intro hfor
      exact hnotOrd (Finset.mem_filter.2 ⟨hT2, hfor⟩)
    obtain ⟨hTS, hTcard⟩ := Finset.mem_powersetCard.1 hT2
    have hex : ∃ r ∈ S, Collinear ℝ (insert r (T : Set (EuclideanSpace ℝ (Fin 2)))) ∧ r ∉ T := by
      by_contra hno
      apply hnot
      intro r hrS hrcol
      by_contra hrT
      exact hno ⟨r, hrS, hrcol, hrT⟩
    obtain ⟨r, hrS, hrcol, hrT⟩ := hex
    refine Finset.mem_biUnion.2 ⟨insert r T, ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
      · exact Finset.insert_subset_iff.2 ⟨hrS, hTS⟩
      · rw [Finset.card_insert_of_notMem hrT, hTcard]
      · simpa [Finset.coe_insert] using hrcol
    · exact Finset.mem_powersetCard.2 ⟨Finset.subset_insert r T, hTcard⟩
  have hNonOrd : NonOrd.card ≤ 3 * ColTriples.card := by
    calc
      NonOrd.card ≤ (ColTriples.biUnion (fun U => U.powersetCard 2)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ U ∈ ColTriples, (U.powersetCard 2).card := Finset.card_biUnion_le
      _ = ∑ _U ∈ ColTriples, 3 := by
        refine Finset.sum_congr rfl fun U hU => ?_
        have hU3 : U.card = 3 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hU).1).2
        rw [Finset.card_powersetCard, hU3]
        decide
      _ = 3 * ColTriples.card := by simp [mul_comm]
  have hsparse' : 3 * ColTriples.card + S.card / 2 ≤ S.card.choose 2 := hsparse
  have hOrd : ordinaryLines S = Ord.card := ordinaryLines_eq_card S
  omega

theorem main : OMA.R_wp_dirac_motzkin_conjecture_R1_H3_R1.H1 := by
  intro S hS hcard hreg
  rcases hreg with ⟨L, hLS, hLcol, hLcard⟩ | ⟨L, hLS, hLcol, huniq⟩ | hsparse
  · exact regime_high_collinearity S hS hcard hLS hLcol hLcard
  · exact regime_unique_rich_line S hS hcard hLS hLcol huniq
  · exact regime_sparse_triples S hsparse

end OMA.DiracMotzkinElementaryRegimes

theorem OMA.solution : OMA.R_wp_dirac_motzkin_conjecture_R1_H3_R1.H1 :=
  OMA.DiracMotzkinElementaryRegimes.main
