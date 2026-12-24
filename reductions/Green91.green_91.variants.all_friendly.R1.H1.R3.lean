import OMAReductions.R_Green91_green_91_variants_all_friendly_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Reduction of `OMA.R_Green91_green_91_variants_all_friendly_R1.H1` via the Seidel balanced-switching
minimum-degree gauge, overlap-distribution Cauchy-Schwarz, complement half-range folding, and
permutation-invariant finite-graph edit concentration:

- `H1`: Exact Seidel balanced-switching gauge identity transforming paired-bisection friendliness
  counts for any balanced cuts `s, t` into minimum-degree (`m + r <= K.degree v`) graph counts with
  a canonical initial-segment cut of size `2 * (m - (t ∩ s).card)`.
- `H2`: Complement symmetry and endpoint folding of the Seidel minimum-degree overlap sum onto the
  strictly interior half-range `1 <= k <= m / 2` plus the two diagonal endpoint terms.
- `H3`: Positive first-moment growth and interior half-range (`1 <= k <= m / 2`) second-moment ratio
  bound in the Seidel minimum-degree gauge at integer square-root margin.
- `H4`: Finite-graph max-degree edit concentration for permutation-invariant graph families of
  uniformly positive density.
-/

open scoped Classical

namespace OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R3

def H1 : Prop :=
  ∀ (m : ℕ) (r : ℤ) (s t : Finset (Fin (2 * m))),
    s.card = m → t.card = m →
    ((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
      (fun G => (∀ v : Fin (2 * m), r ≤ Green91.friendliness G s v) ∧
        (∀ v : Fin (2 * m), r ≤ Green91.friendliness G t v))).card =
    ((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
      (fun K => (∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ)) ∧
        (∀ v : Fin (2 * m), r ≤ Green91.friendliness K
          (Finset.univ.filter fun u : Fin (2 * m) => u.1 < 2 * (m - (t ∩ s).card)) v +
          if v.1 < 2 * (m - (t ∩ s).card) then
            2 * ((t ∩ s).card : ℤ) - (m : ℤ)
          else
            (m : ℤ) - 2 * ((t ∩ s).card : ℤ)))).card

def H2 : Prop :=
  ∀ (m : ℕ) (r : ℤ),
    (∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) ^ 2 *
        ((((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
          (fun K => (∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ)) ∧
            (∀ v : Fin (2 * m), r ≤ Green91.friendliness K
              (Finset.univ.filter fun u : Fin (2 * m) => u.1 < 2 * (m - k)) v +
              if v.1 < 2 * (m - k) then
                2 * (k : ℤ) - (m : ℤ)
              else
                (m : ℤ) - 2 * (k : ℤ)))).card : ℕ) : ℝ)) ≤
    2 * ((((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
      (fun K => ∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ))).card : ℕ) : ℝ) +
    2 * (∑ k ∈ Finset.Icc 1 (m / 2),
      (m.choose k : ℝ) ^ 2 *
        ((((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
          (fun K => (∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ)) ∧
            (∀ v : Fin (2 * m), r ≤ Green91.friendliness K
              (Finset.univ.filter fun u : Fin (2 * m) => u.1 < 2 * (m - k)) v +
              if v.1 < 2 * (m - k) then
                2 * (k : ℤ) - (m : ℤ)
              else
                (m : ℤ) - 2 * (k : ℤ)))).card : ℕ) : ℝ))

def H3 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    let r : ℤ := (Nat.ceil (c * Real.sqrt (m : ℝ)) : ℤ)
    let M : ℝ := (((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
      (fun K => ∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ))).card : ℕ)
    (2 : ℝ) ^ ((2 * m).choose 2) < C * ((2 * m).choose m : ℝ) * M ∧
    (2 : ℝ) ^ ((2 * m).choose 2) *
      (∑ k ∈ Finset.Icc 1 (m / 2),
        (m.choose k : ℝ) ^ 2 *
          ((((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
            (fun K => (∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ)) ∧
              (∀ v : Fin (2 * m), r ≤ Green91.friendliness K
                (Finset.univ.filter fun u : Fin (2 * m) => u.1 < 2 * (m - k)) v +
                if v.1 < 2 * (m - k) then
                  2 * (k : ℤ) - (m : ℤ)
                else
                  (m : ℤ) - 2 * (k : ℤ)))).card : ℕ) : ℝ)) ≤
      C * ((2 * m).choose m : ℝ) * M ^ 2

def H4 : Prop :=
  ∀ (δ ε a : ℝ), 0 < δ → 0 < ε → 0 < a → ∃ m₁ : ℕ,
    ∀ (m : ℕ), m₁ ≤ m → ∀ (𝒜 : Finset (SimpleGraph (Fin (2 * m)))),
      (∀ (e : Equiv.Perm (Fin (2 * m))) (G : SimpleGraph (Fin (2 * m))),
        G ∈ 𝒜 ↔ G.comap e ∈ 𝒜) →
      δ * (2 : ℝ) ^ ((2 * m).choose 2) ≤ (𝒜.card : ℝ) →
      (1 - ε) * (2 : ℝ) ^ ((2 * m).choose 2) ≤
        ((((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
          (fun G => ∃ G' ∈ 𝒜, ∀ v : Fin (2 * m),
            (((Finset.univ : Finset (Fin (2 * m))).filter
              (fun w => ¬ (G.Adj v w ↔ G'.Adj v w))).card : ℝ) ≤
              a * Real.sqrt (m : ℝ))).card : ℕ) : ℝ)

section

private noncomputable def graphEquivFinsetEdges (n : ℕ) :
    SimpleGraph (Fin n) ≃ Finset {e : Sym2 (Fin n) // e ∈ Sym2.diagSetᶜ} where
  toFun G := Finset.univ.filter fun e => e.1 ∈ G.edgeSet
  invFun S := SimpleGraph.fromEdgeSet
    (Subtype.val '' (S : Set {e : Sym2 (Fin n) // e ∈ Sym2.diagSetᶜ}))
  left_inv G := by
    have hset : Subtype.val '' ((Finset.univ.filter fun e : {e : Sym2 (Fin n) // e ∈ Sym2.diagSetᶜ} =>
        e.1 ∈ G.edgeSet) : Set {e : Sym2 (Fin n) // e ∈ Sym2.diagSetᶜ}) = G.edgeSet := by
      ext e
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨e', _⟩, he', rfl⟩
        exact he'
      · intro he
        exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet he⟩, he, rfl⟩
    change SimpleGraph.fromEdgeSet
      (Subtype.val '' ((Finset.univ.filter fun e : {e : Sym2 (Fin n) // e ∈ Sym2.diagSetᶜ} =>
        e.1 ∈ G.edgeSet) : Set {e : Sym2 (Fin n) // e ∈ Sym2.diagSetᶜ})) = G
    rw [hset, SimpleGraph.fromEdgeSet_edgeSet]
  right_inv S := by
    ext ⟨e, he⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.edgeSet_fromEdgeSet,
      Set.mem_sdiff, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨⟨⟨e', he'⟩, hS, hEq⟩, _⟩
      have hsub : (⟨e', he'⟩ : {x : Sym2 (Fin n) // x ∈ Sym2.diagSetᶜ}) = ⟨e, he⟩ :=
        Subtype.ext hEq
      rwa [← hsub]
    · intro hS
      exact ⟨⟨⟨e, he⟩, hS, rfl⟩, he⟩

private lemma card_graphEquivFinsetEdges (n : ℕ) (G : SimpleGraph (Fin n)) :
    (graphEquivFinsetEdges n G).card = G.edgeFinset.card := by
  have himg : (graphEquivFinsetEdges n G).image Subtype.val = G.edgeFinset := by
    ext e
    simp only [Finset.mem_image, graphEquivFinsetEdges, Equiv.coe_fn_mk, Finset.mem_filter,
      Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨⟨e', _⟩, he', rfl⟩
      exact he'
    · intro he
      exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet he⟩, he, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]

private lemma card_nonDiag_sym2 (n : ℕ) :
    Fintype.card {e : Sym2 (Fin n) // e ∈ Sym2.diagSetᶜ} = n.choose 2 := by
  rw [Sym2.card_diagSet_compl, Fintype.card_fin]

private lemma edgeFinset_card_le_choose (n : ℕ) (G : SimpleGraph (Fin n)) :
    G.edgeFinset.card ≤ n.choose 2 := by
  rw [← card_graphEquivFinsetEdges n G, ← card_nonDiag_sym2 n]
  exact Finset.card_le_univ _

private lemma binomialRandom_half_singleton (n : ℕ) (G : SimpleGraph (Fin n)) :
    SimpleGraph.binomialRandom (Fin n) ⟨1 / 2, by norm_num⟩ {G} =
      ((2 : ENNReal) ^ (n.choose 2))⁻¹ := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  change SimpleGraph.binomialRandom (Fin n) p {G} = ((2 : ENNReal) ^ (n.choose 2))⁻¹
  rw [SimpleGraph.binomialRandom_singleton]
  have hp_symm : unitInterval.symm p = p := by
    apply Subtype.ext
    change (1 : ℝ) - 1 / 2 = 1 / 2
    norm_num
  rw [hp_symm]
  have hncard_eq : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hnat_card : Nat.card (Fin n) = n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hncard_eq, hnat_card]
  have hle : G.edgeFinset.card ≤ n.choose 2 := edgeFinset_card_le_choose n G
  rw [← pow_add, Nat.add_sub_of_le hle]
  have h2nn : unitInterval.toNNReal p * 2 = 1 := by
    apply NNReal.eq
    change (1 / 2 : ℝ) * 2 = 1
    norm_num
  have h2e : (unitInterval.toNNReal p : ENNReal) * 2 = 1 := by
    exact_mod_cast h2nn
  have hp_inv : (unitInterval.toNNReal p : ENNReal) = (2 : ENNReal)⁻¹ := by
    calc (unitInterval.toNNReal p : ENNReal)
        = (unitInterval.toNNReal p : ENNReal) * (2 * (2 : ENNReal)⁻¹) := by
            rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
      _ = ((unitInterval.toNNReal p : ENNReal) * 2) * (2 : ENNReal)⁻¹ := by rw [mul_assoc]
      _ = (2 : ENNReal)⁻¹ := by rw [h2e, one_mul]
  rw [hp_inv, ENNReal.inv_pow]

private lemma green91_prob_eq_card_div (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    Green91.prob n P =
      (((Finset.univ : Finset (SimpleGraph (Fin n))).filter P).card : ENNReal) /
        (2 : ENNReal) ^ (n.choose 2) := by
  unfold Green91.prob
  have hset : ({G : SimpleGraph (Fin n) | P G} : Set (SimpleGraph (Fin n))) =
      ⋃ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter P, ({G} : Set _) := by
    ext G
    simp
  have hdisj : Set.PairwiseDisjoint
      (((Finset.univ : Finset (SimpleGraph (Fin n))).filter P) : Set (SimpleGraph (Fin n)))
      (fun G : SimpleGraph (Fin n) => ({G} : Set (SimpleGraph (Fin n)))) := by
    intro G₁ _ G₂ _ hne
    exact Set.disjoint_singleton.mpr hne
  have hmeas : ∀ G : SimpleGraph (Fin n), MeasurableSet ({G} : Set (SimpleGraph (Fin n))) := by
    intro G
    have hpre : ({G} : Set (SimpleGraph (Fin n))) = SimpleGraph.edgeSet ⁻¹' {G.edgeSet} := by
      ext K
      simp
    rw [hpre]
    exact (MeasurableSet.singleton G.edgeSet).preimage SimpleGraph.measurableEmbedding_edgeSet.measurable
  rw [hset, MeasureTheory.measure_biUnion_finset hdisj (fun G _ => hmeas G)]
  simp_rw [binomialRandom_half_singleton]
  rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private lemma friendliness_empty {n : ℕ} (K : SimpleGraph (Fin n)) (v : Fin n) :
    Green91.friendliness K ∅ v = (K.degree v : ℤ) := by
  unfold Green91.friendliness
  have hsame : (Finset.univ.filter fun w : Fin n => K.Adj v w ∧ (w ∈ (∅ : Finset (Fin n)) ↔ v ∈ (∅ : Finset (Fin n)))).card =
      K.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply congrArg Finset.card
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  have hdiff : (Finset.univ.filter fun w : Fin n => K.Adj v w ∧ ¬ (w ∈ (∅ : Finset (Fin n)) ↔ v ∈ (∅ : Finset (Fin n)))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _
    simp
  rw [hsame, hdiff]
  ring

private lemma single_cut_eq_minDegree (h1 : H1) (m : ℕ) (r : ℤ)
    (s : Finset (Fin (2 * m))) (hs : s.card = m) :
    ((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
      (fun G => ∀ v : Fin (2 * m), r ≤ Green91.friendliness G s v)).card =
    ((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
      (fun K => ∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ))).card := by
  have hpair := h1 m r s s hs hs
  have hlhs : ((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
      (fun G => (∀ v : Fin (2 * m), r ≤ Green91.friendliness G s v) ∧
        (∀ v : Fin (2 * m), r ≤ Green91.friendliness G s v))) =
      ((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
        (fun G => ∀ v : Fin (2 * m), r ≤ Green91.friendliness G s v)) := by
    ext G
    simp
  have hrhs : ((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
      (fun K => (∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ)) ∧
        (∀ v : Fin (2 * m), r ≤ Green91.friendliness K
          (Finset.univ.filter fun u : Fin (2 * m) => u.1 < 2 * (m - (s ∩ s).card)) v +
          if v.1 < 2 * (m - (s ∩ s).card) then
            2 * ((s ∩ s).card : ℤ) - (m : ℤ)
          else
            (m : ℤ) - 2 * ((s ∩ s).card : ℤ)))) =
      ((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
        (fun K => ∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ))) := by
    have hss : (s ∩ s).card = m := by rw [Finset.inter_self, hs]
    have hempty : (Finset.univ.filter fun u : Fin (2 * m) => u.1 < 2 * (m - (s ∩ s).card)) = ∅ := by
      rw [hss, Nat.sub_self, Nat.mul_zero]
      ext u
      simp
    ext K
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro hdeg v
    rw [hempty, friendliness_empty]
    simp only [hss, Nat.sub_self, Nat.mul_zero, Nat.not_lt_zero, ↓reduceIte]
    have hv := hdeg v
    linarith
  rw [← hlhs, hpair, hrhs]

private lemma overlap_count {m : ℕ} (s : Finset (Fin (2 * m))) (hs : s.card = m) (k : ℕ) :
    (((Finset.univ : Finset (Fin (2 * m))).powersetCard m).filter
      fun t => (t ∩ s).card = k).card = (m.choose k) ^ 2 := by
  let cuts := (Finset.univ : Finset (Fin (2 * m))).powersetCard m
  let L := cuts.filter fun t => (t ∩ s).card = k
  let A := s.powersetCard k
  let B := sᶜ.powersetCard (m - k)
  have he : L.card = (A ×ˢ B).card := by
    apply Finset.card_bij (fun t _ => (t ∩ s, t \ s))
    · intro t ht
      obtain ⟨hb, hk⟩ := Finset.mem_filter.mp ht
      have htc := (Finset.mem_powersetCard.mp hb).2
      have hkc := Finset.card_sdiff_add_card_inter t s
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hk⟩,
        Finset.mem_powersetCard.mpr ⟨?_, by change (t \ s).card = m - k; omega⟩⟩
      intro x hx
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
    · intro t _ u _ h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      ext x
      by_cases hxs : x ∈ s
      · simpa only [Finset.mem_inter, hxs, and_true] using (Finset.ext_iff.mp h₁ x)
      · simpa only [Finset.mem_sdiff, hxs, not_false_eq_true, and_true] using (Finset.ext_iff.mp h₂ x)
    · rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      obtain ⟨has, hak⟩ := Finset.mem_powersetCard.mp ha
      obtain ⟨hbs, hbk⟩ := Finset.mem_powersetCard.mp hb
      have disj : Disjoint a b :=
        Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_compl.mp (hbs hy)) (has hx)
      have left : (a ∪ b) ∩ s = a := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hx, hsx⟩ => hx.elim id fun hb' => False.elim ((Finset.mem_compl.mp (hbs hb')) hsx),
          fun hx => ⟨Or.inl hx, has hx⟩⟩
      have right : (a ∪ b) \ s = b := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨hx, hsx⟩ => hx.elim (fun ha' => False.elim (hsx (has ha'))) id,
          fun hx => ⟨Or.inr hx, Finset.mem_compl.mp (hbs hx)⟩⟩
      have hkm : k ≤ m :=
        hak.symm.le.trans ((Finset.card_le_card has).trans_eq hs)
      refine ⟨a ∪ b, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, by rw [left, hak]⟩,
        Prod.ext left right⟩
      rw [Finset.card_union_of_disjoint disj, hak, hbk]
      omega
  change L.card = _
  rw [he, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_compl, Fintype.card_fin, hs]
  have hdiff : 2 * m - m = m := by omega
  rw [hdiff, pow_two]
  by_cases hk : k ≤ m
  · rw [Nat.choose_symm hk]
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k), zero_mul, zero_mul]

private lemma sum_overlap {m : ℕ} (s : Finset (Fin (2 * m))) (hs : s.card = m) (q : ℕ → ℝ) :
    (∑ t ∈ (Finset.univ : Finset (Fin (2 * m))).powersetCard m, q (t ∩ s).card) =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) ^ 2 * q k := by
  let cuts := (Finset.univ : Finset (Fin (2 * m))).powersetCard m
  have maps : ∀ t ∈ cuts, (t ∩ s).card ∈ Finset.range (m + 1) := fun t _ =>
    Finset.mem_range.mpr (by
      have hle : (t ∩ s).card ≤ s.card := Finset.card_le_card Finset.inter_subset_right
      omega)
  rw [← Finset.sum_fiberwise_of_maps_to' maps q]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_const, nsmul_eq_mul, overlap_count s hs k, Nat.cast_pow]

private lemma paley_zygmund_seidel (h1 : H1) (m : ℕ) (r : ℤ) :
    let M : ℝ := (((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
      (fun K => ∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ))).card : ℕ)
    let J : ℕ → ℝ := fun k => (((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
      (fun K => (∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ)) ∧
        (∀ v : Fin (2 * m), r ≤ Green91.friendliness K
          (Finset.univ.filter fun u : Fin (2 * m) => u.1 < 2 * (m - k)) v +
          if v.1 < 2 * (m - k) then
            2 * (k : ℤ) - (m : ℤ)
          else
            (m : ℤ) - 2 * (k : ℤ)))).card : ℕ)
    let W := (Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
      (fun G => ∃ s : Finset (Fin (2 * m)), s.card = m ∧
        ∀ v : Fin (2 * m), r ≤ Green91.friendliness G s v)
    ((2 * m).choose m : ℝ) * M ^ 2 ≤
      (W.card : ℝ) * (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) ^ 2 * J k) := by
  intro M J W
  let cuts := (Finset.univ : Finset (Fin (2 * m))).powersetCard m
  let qual (G : SimpleGraph (Fin (2 * m))) (s : Finset (Fin (2 * m))) : Prop :=
    ∀ v : Fin (2 * m), r ≤ Green91.friendliness G s v
  let wt (G : SimpleGraph (Fin (2 * m))) (s : Finset (Fin (2 * m))) : ℝ :=
    if qual G s then 1 else 0
  let cnt (G : SimpleGraph (Fin (2 * m))) : ℕ := (cuts.filter (qual G)).card
  have hcnt_sum (G : SimpleGraph (Fin (2 * m))) : (cnt G : ℝ) = ∑ s ∈ cuts, wt G s := by
    simp only [cnt, wt, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hwt_joint (s t : Finset (Fin (2 * m))) :
      (∑ G : SimpleGraph (Fin (2 * m)), wt G t * wt G s) =
        ((((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
          (fun G => qual G s ∧ qual G t)).card : ℕ) : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro G _
    by_cases hs : qual G s <;> by_cases ht : qual G t <;> simp [wt, hs, ht]
  have hfirst : (∑ G : SimpleGraph (Fin (2 * m)), (cnt G : ℝ)) = ((2 * m).choose m : ℝ) * M := by
    simp_rw [hcnt_sum]
    rw [Finset.sum_comm]
    have hsame : ∀ s ∈ cuts, (∑ G : SimpleGraph (Fin (2 * m)), wt G s) = M := by
      intro s hs
      have hsc : s.card = m := (Finset.mem_powersetCard.mp hs).2
      have hsq : (∑ G : SimpleGraph (Fin (2 * m)), wt G s) =
          (((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter (qual · s)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro G _
        by_cases hq : qual G s <;> simp [wt, hq]
      rw [hsq]
      dsimp [M, qual]
      exact_mod_cast single_cut_eq_minDegree h1 m r s hsc
    rw [Finset.sum_congr rfl hsame, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  have hsecond : (∑ G : SimpleGraph (Fin (2 * m)), (cnt G : ℝ) ^ 2) =
      ((2 * m).choose m : ℝ) * (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) ^ 2 * J k) := by
    have hexp (G : SimpleGraph (Fin (2 * m))) : (cnt G : ℝ) ^ 2 =
        ∑ s ∈ cuts, ∑ t ∈ cuts, wt G t * wt G s := by
      rw [hcnt_sum, pow_two, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_mul]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hblk : ∀ s ∈ cuts,
        (∑ G : SimpleGraph (Fin (2 * m)), ∑ t ∈ cuts, wt G t * wt G s) =
          ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) ^ 2 * J k := by
      intro s hs
      have hsc : s.card = m := (Finset.mem_powersetCard.mp hs).2
      rw [Finset.sum_comm]
      simp_rw [hwt_joint]
      have hpair_eq : ∀ t ∈ cuts,
          ((((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
            (fun G => qual G s ∧ qual G t)).card : ℕ) : ℝ) = J (t ∩ s).card := by
        intro t ht
        have htc : t.card = m := (Finset.mem_powersetCard.mp ht).2
        dsimp [J, qual]
        exact_mod_cast h1 m r s t hsc htc
      rw [Finset.sum_congr rfl hpair_eq]
      exact sum_overlap s hsc J
    rw [Finset.sum_congr rfl hblk, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  have hW_mem (G : SimpleGraph (Fin (2 * m))) : G ∈ W ↔ 0 < cnt G := by
    simp [W, cnt, cuts, qual, Finset.card_pos, Finset.Nonempty]
  have hcs := sq_sum_le_card_mul_sum_sq (s := W) (f := fun G : SimpleGraph (Fin (2 * m)) => (cnt G : ℝ))
  have hs₁ : (∑ G ∈ W, (cnt G : ℝ)) = ∑ G : SimpleGraph (Fin (2 * m)), (cnt G : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ W)]
    intro G _ hnotW
    rw [hW_mem, not_lt, Nat.le_zero] at hnotW
    simp [hnotW]
  have hs₂ : (∑ G ∈ W, (cnt G : ℝ) ^ 2) = ∑ G : SimpleGraph (Fin (2 * m)), (cnt G : ℝ) ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ W)]
    intro G _ hnotW
    rw [hW_mem, not_lt, Nat.le_zero] at hnotW
    simp [hnotW]
  rw [hs₁, hs₂, hfirst, hsecond] at hcs
  let B : ℝ := ((2 * m).choose m : ℝ)
  have hbpos : 0 < B := by
    dsimp [B]
    exact_mod_cast Nat.choose_pos (show m ≤ 2 * m by omega)
  apply le_of_mul_le_mul_left (a := B) _ hbpos
  calc B * (B * M ^ 2) = (B * M) ^ 2 := by ring
    _ ≤ (W.card : ℝ) * (B * ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) ^ 2 * J k) := hcs
    _ = B * ((W.card : ℝ) * ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) ^ 2 * J k) := by ring

private lemma friendliness_comap_perm {n : ℕ} (e : Equiv.Perm (Fin n))
    (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (v : Fin n) :
    Green91.friendliness (G.comap e) (s.map e.symm.toEmbedding) v =
      Green91.friendliness G s (e v) := by
  have hmem (w : Fin n) : w ∈ s.map e.symm.toEmbedding ↔ e w ∈ s := by
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa using hu
    · intro hw
      exact ⟨e w, hw, e.symm_apply_apply w⟩
  unfold Green91.friendliness
  congr 2
  all_goals
    apply Finset.card_bijective e e.bijective
    intro w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.comap_adj, hmem]

private lemma margin_loss {n : ℕ} (G G' : SimpleGraph (Fin n))
    (s : Finset (Fin n)) (v : Fin n) :
    Green91.friendliness G' s v - Green91.friendliness G s v ≤
      (((Finset.univ : Finset (Fin n)).filter fun w => ¬ (G.Adj v w ↔ G'.Adj v w)).card : ℤ) := by
  unfold Green91.friendliness
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro w _
  by_cases hg : G.Adj v w <;> by_cases hg' : G'.Adj v w <;>
    by_cases hs : (w ∈ s ↔ v ∈ s) <;> simp [hg, hg', hs]

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green91_green_91_variants_all_friendly_R1.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨c, hc_pos, C, hC_pos, m₀, hm₀⟩ := h3
  rw [OMA.R_Green91_green_91_variants_all_friendly_R1.H1, tendsto_order]
  refine ⟨?_, ?_⟩
  · intro a ha
    have ha_ne_top : a ≠ ⊤ := ne_top_of_lt ha
    have ha_real_lt : a.toReal < 1 := by
      have h1_eq : (1 : ENNReal).toReal = 1 := by simp
      rw [← h1_eq]
      exact (ENNReal.toReal_lt_toReal ha_ne_top ENNReal.one_ne_top).mpr ha
    let ε : ℝ := (1 - a.toReal) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    have hδ_pos : 0 < (4 * C)⁻¹ := inv_pos.mpr (by positivity)
    have hc2_pos : 0 < c / 2 := by positivity
    obtain ⟨m₁, hm₁⟩ := h4 (4 * C)⁻¹ ε (c / 2) hδ_pos hε_pos hc2_pos
    let m₂ : ℕ := Nat.ceil ((4 / c) ^ 2)
    let M_cut : ℕ := max (max m₀ m₁) m₂
    rw [Filter.eventually_atTop]
    refine ⟨M_cut, fun m hm => ?_⟩
    have hm_ge0 : m₀ ≤ m := le_trans (le_trans (le_max_left m₀ m₁) (le_max_left _ m₂)) hm
    have hm_ge1 : m₁ ≤ m := le_trans (le_trans (le_max_right m₀ m₁) (le_max_left _ m₂)) hm
    have hm_ge2 : m₂ ≤ m := le_trans (le_max_right _ m₂) hm
    let N : ℕ := (2 * m).choose 2
    let r : ℤ := (Nat.ceil (c * Real.sqrt (m : ℝ)) : ℤ)
    let M : ℝ := (((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
      (fun K => ∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ))).card : ℕ)
    let J : ℕ → ℝ := fun k => (((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
      (fun K => (∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ)) ∧
        (∀ v : Fin (2 * m), r ≤ Green91.friendliness K
          (Finset.univ.filter fun u : Fin (2 * m) => u.1 < 2 * (m - k)) v +
          if v.1 < 2 * (m - k) then
            2 * (k : ℤ) - (m : ℤ)
          else
            (m : ℤ) - 2 * (k : ℤ)))).card : ℕ)
    let 𝒜 := (Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
      (fun G => ∃ s : Finset (Fin (2 * m)), s.card = m ∧
        ∀ v : Fin (2 * m), r ≤ Green91.friendliness G s v)
    obtain ⟨hfirst_lt, hint_le⟩ := hm₀ m hm_ge0
    change (2 : ℝ) ^ N < C * ((2 * m).choose m : ℝ) * M at hfirst_lt
    change (2 : ℝ) ^ N * (∑ k ∈ Finset.Icc 1 (m / 2), (m.choose k : ℝ) ^ 2 * J k) ≤
      C * ((2 * m).choose m : ℝ) * M ^ 2 at hint_le
    have hD_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hB_pos : (0 : ℝ) < ((2 * m).choose m : ℝ) := by
      exact_mod_cast Nat.choose_pos (show m ≤ 2 * m by omega)
    have hM_pos : 0 < M := by
      by_contra hnot
      have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
      have hM_zero : M = 0 := le_antisymm (le_of_not_gt hnot) hM_nonneg
      rw [hM_zero, mul_zero] at hfirst_lt
      linarith
    have hfold : (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) ^ 2 * J k) ≤
        2 * M + 2 * (∑ k ∈ Finset.Icc 1 (m / 2), (m.choose k : ℝ) ^ 2 * J k) := h2 m r
    have htot_overlap : (2 : ℝ) ^ N * (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) ^ 2 * J k) ≤
        (4 * C) * ((2 * m).choose m : ℝ) * M ^ 2 := by
      have h1_part : (2 : ℝ) ^ N * (2 * M) ≤ (2 * C) * ((2 * m).choose m : ℝ) * M ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right (le_of_lt hfirst_lt) (by positivity : 0 ≤ 2 * M)
        nlinarith
      have h2_part : (2 : ℝ) ^ N * (2 * ∑ k ∈ Finset.Icc 1 (m / 2), (m.choose k : ℝ) ^ 2 * J k) ≤
          (2 * C) * ((2 * m).choose m : ℝ) * M ^ 2 := by
        nlinarith [hint_le]
      calc (2 : ℝ) ^ N * (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) ^ 2 * J k)
          ≤ (2 : ℝ) ^ N * (2 * M + 2 * ∑ k ∈ Finset.Icc 1 (m / 2), (m.choose k : ℝ) ^ 2 * J k) :=
            mul_le_mul_of_nonneg_left hfold (le_of_lt hD_pos)
        _ = (2 : ℝ) ^ N * (2 * M) +
              (2 : ℝ) ^ N * (2 * ∑ k ∈ Finset.Icc 1 (m / 2), (m.choose k : ℝ) ^ 2 * J k) := by ring
        _ ≤ (4 * C) * ((2 * m).choose m : ℝ) * M ^ 2 := by linarith
    have hpz := paley_zygmund_seidel h1 m r
    have h𝒜_dens : (4 * C)⁻¹ * (2 : ℝ) ^ N ≤ (𝒜.card : ℝ) := by
      have hA_pos : 0 < ((2 * m).choose m : ℝ) * M ^ 2 := mul_pos hB_pos (pow_pos hM_pos 2)
      have hscaled := mul_le_mul_of_nonneg_left htot_overlap (Nat.cast_nonneg 𝒜.card)
      have hout : (2 : ℝ) ^ N ≤ (𝒜.card : ℝ) * (4 * C) := by
        apply le_of_mul_le_mul_right (a := ((2 * m).choose m : ℝ) * M ^ 2) _ hA_pos
        calc (2 : ℝ) ^ N * (((2 * m).choose m : ℝ) * M ^ 2)
            ≤ (2 : ℝ) ^ N * ((𝒜.card : ℝ) * ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) ^ 2 * J k) :=
              mul_le_mul_of_nonneg_left hpz (le_of_lt hD_pos)
          _ = (𝒜.card : ℝ) * ((2 : ℝ) ^ N * ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) ^ 2 * J k) := by ring
          _ ≤ (𝒜.card : ℝ) * ((4 * C) * ((2 * m).choose m : ℝ) * M ^ 2) := hscaled
          _ = ((𝒜.card : ℝ) * (4 * C)) * (((2 * m).choose m : ℝ) * M ^ 2) := by ring
      rw [inv_mul_le_iff₀ (by positivity : 0 < 4 * C)]
      linarith
    have h𝒜_perm : ∀ (e : Equiv.Perm (Fin (2 * m))) (G : SimpleGraph (Fin (2 * m))),
        G ∈ 𝒜 ↔ G.comap e ∈ 𝒜 := by
      have hfwd : ∀ (e : Equiv.Perm (Fin (2 * m))) (G : SimpleGraph (Fin (2 * m))),
          G ∈ 𝒜 → G.comap e ∈ 𝒜 := by
        intro e G hG
        obtain ⟨_, s, hs, hfr⟩ := Finset.mem_filter.mp hG
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.map e.symm.toEmbedding, ?_, ?_⟩
        · rw [Finset.card_map, hs]
        · intro v
          rw [friendliness_comap_perm]
          exact hfr (e v)
      intro e G
      refine ⟨hfwd e G, fun hcom => ?_⟩
      have hback := hfwd e.symm (G.comap e) hcom
      have hcomp : (G.comap e).comap e.symm = G := by
        ext u w
        simp
      rwa [hcomp] at hback
    have hexp_card := hm₁ m hm_ge1 𝒜 h𝒜_perm h𝒜_dens
    let Near := (Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
      (fun G => ∃ G' ∈ 𝒜, ∀ v : Fin (2 * m),
        (((Finset.univ : Finset (Fin (2 * m))).filter
          (fun w => ¬ (G.Adj v w ↔ G'.Adj v w))).card : ℝ) ≤ (c / 2) * Real.sqrt (m : ℝ))
    let Good : SimpleGraph (Fin (2 * m)) → Prop := fun G =>
      ∃ s : Finset (Fin (2 * m)), s.card = m ∧ ∀ v : Fin (2 * m), 2 ≤ Green91.friendliness G s v
    let GoodSet := (Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter Good
    have hlarge_sqrt : (2 : ℝ) ≤ (c / 2) * Real.sqrt (m : ℝ) := by
      have h4le : (4 / c) ^ 2 ≤ (m : ℝ) := by
        have hceil : (4 / c) ^ 2 ≤ (Nat.ceil ((4 / c) ^ 2) : ℝ) := Nat.le_ceil _
        exact hceil.trans (by exact_mod_cast hm_ge2)
      have h4pos : 0 < 4 / c := by positivity
      have hsq : 4 / c ≤ Real.sqrt (m : ℝ) := by
        rw [← Real.sqrt_sq (le_of_lt h4pos)]
        exact Real.sqrt_le_sqrt h4le
      have hmul : (c / 2) * (4 / c) = 2 := by
        field_simp [ne_of_gt hc_pos]
        ring
      calc (2 : ℝ) = (c / 2) * (4 / c) := hmul.symm
        _ ≤ (c / 2) * Real.sqrt (m : ℝ) := mul_le_mul_of_nonneg_left hsq (le_of_lt hc2_pos)
    have hr_ge : c * Real.sqrt (m : ℝ) ≤ (r : ℝ) := by
      dsimp [r]
      exact_mod_cast Nat.le_ceil (c * Real.sqrt (m : ℝ))
    have hsub_good : Near ⊆ GoodSet := by
      intro G hG
      obtain ⟨_, G', hG', hedits⟩ := Finset.mem_filter.mp hG
      obtain ⟨_, s, hs, hfr'⟩ := Finset.mem_filter.mp hG'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, fun v => ?_⟩
      have hloss : (Green91.friendliness G' s v : ℝ) - (Green91.friendliness G s v : ℝ) ≤
          (((Finset.univ : Finset (Fin (2 * m))).filter
            (fun w => ¬ (G.Adj v w ↔ G'.Adj v w))).card : ℝ) := by
        exact_mod_cast margin_loss G G' s v
      have hfr'_real : (r : ℝ) ≤ (Green91.friendliness G' s v : ℝ) := by
        exact_mod_cast hfr' v
      have h2_real : (2 : ℝ) ≤ (Green91.friendliness G s v : ℝ) := by
        linarith [hedits v, hlarge_sqrt, hr_ge, hfr'_real, hloss]
      exact_mod_cast h2_real
    have hGood_ge : (1 - ε) * (2 : ℝ) ^ N ≤ (GoodSet.card : ℝ) := by
      have hcard_le : (Near.card : ℝ) ≤ (GoodSet.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_good
      exact hexp_card.trans hcard_le
    have hratio_ge : 1 - ε ≤ (GoodSet.card : ℝ) / (2 : ℝ) ^ N :=
      (le_div_iff₀ hD_pos).mpr hGood_ge
    have ha_lt_ratio : a.toReal < (GoodSet.card : ℝ) / (2 : ℝ) ^ N := by
      have hlt : a.toReal < 1 - ε := by dsimp only [ε]; linarith
      exact lt_of_lt_of_le hlt hratio_ge
    have hratio_pos : 0 < (GoodSet.card : ℝ) / (2 : ℝ) ^ N :=
      lt_of_le_of_lt ENNReal.toReal_nonneg ha_lt_ratio
    have hofReal_lt : a < ENNReal.ofReal ((GoodSet.card : ℝ) / (2 : ℝ) ^ N) := by
      rw [← ENNReal.ofReal_toReal ha_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hratio_pos).mpr ha_lt_ratio
    have hofReal_eq : ENNReal.ofReal ((GoodSet.card : ℝ) / (2 : ℝ) ^ N) =
        Green91.prob (2 * m) Good := by
      rw [green91_prob_eq_card_div (2 * m) Good, ENNReal.ofReal_div_of_pos hD_pos,
        ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat]
      apply congrArg (fun k : ℕ => (k : ENNReal) / (2 : ENNReal) ^ N)
      apply congrArg Finset.card
      ext G
      simp [GoodSet]
    exact hofReal_lt.trans_eq hofReal_eq
  · intro b hb
    refine Filter.Eventually.of_forall fun m => ?_
    have hle : Green91.prob (2 * m) (fun G =>
        ∃ s : Finset (Fin (2 * m)), s.card = m ∧ ∀ v, 2 ≤ Green91.friendliness G s v) ≤ 1 := by
      unfold Green91.prob
      exact MeasureTheory.prob_le_one
    exact lt_of_le_of_lt hle hb

end OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R3
