import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction of `OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R1.H1` decomposing the
microcanonical conditioned second-moment stage into four self-contained components:

- `H1`: Exact Seidel balanced-switching minimum-degree gauge identity for paired balanced cuts.
- `H2`: Microcanonical edge-slice transfer bound between any two typical slices
  `|2 k_0 - choose (2m) 2| <= m^(5/4)` and `|2 k - choose (2m) 2| <= m^(5/4)` up to `a * sqrt(2m)`
  per-vertex adjacency edits.
- `H3`: First-moment growth and interior half-range (`1 <= k <= m / 2`) second-moment bound in the
  Seidel minimum-degree gauge at margin `c * sqrt(2m)` for some `c > 1 / 8`.
- `H4`: Permutation-invariant max-vertex-edit expansion on `SimpleGraph (Fin (2 * m))`.

In `main` and the private lemmas below, we prove in Lean 4:
1. Complement-symmetry folding of the full Seidel overlap sum onto `1 <= k <= m / 2` directly from `H1`.
2. Paley-Zygmund Cauchy-Schwarz positive density at margin `c * sqrt(2m)` and amplification via `H4`
   to high probability `1 - epsilon / 4` at margin `(1 / 8) * sqrt(2m)` on `G(2m, 1/2)`.
3. Exact binomial edge-count variance and Chebyshev pigeonhole extraction of a low-error anchor slice
   `k_0` inside `|2 k_0 - choose (2m) 2| <= m^(5/4)`, transferred via `H2` and `margin_loss` to every
   target microcanonical slice `k`.
-/

open scoped Classical

namespace OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R1_H1_R1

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
  ∀ (ε a : ℝ), 0 < ε → 0 < a → ∃ m₂ : ℕ, ∀ m : ℕ, m₂ ≤ m →
    ∀ (k₀ k : ℕ) (B : Finset (SimpleGraph (Fin (2 * m)))),
      |(2 : ℝ) * (k₀ : ℝ) - ((2 * m).choose 2 : ℝ)| ≤ (m : ℝ) ^ (5 / 4 : ℝ) →
      |(2 : ℝ) * (k : ℝ) - ((2 * m).choose 2 : ℝ)| ≤ (m : ℝ) ^ (5 / 4 : ℝ) →
      ((((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
        (fun G' => G'.edgeFinset.card = k₀ ∧ G' ∉ B)).card : ℝ) ≤
        (ε / 2) * (((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
          (fun G' => G'.edgeFinset.card = k₀)).card : ℝ)) →
      ((((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
        (fun G => G.edgeFinset.card = k ∧
          ¬ ∃ G' : SimpleGraph (Fin (2 * m)),
            G'.edgeFinset.card = k₀ ∧ G' ∈ B ∧
            ∀ v : Fin (2 * m),
              (((Finset.univ : Finset (Fin (2 * m))).filter
                (fun w => ¬ (G.Adj v w ↔ G'.Adj v w))).card : ℝ) ≤
                a * Real.sqrt (2 * m))).card : ℝ) ≤
        ε * (((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
          (fun G => G.edgeFinset.card = k)).card : ℝ))

def H3 : Prop :=
  ∃ c : ℝ, 1 / 8 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    let r : ℤ := (Nat.ceil (c * Real.sqrt (2 * m)) : ℤ)
    let M : ℝ := (((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
      (fun K => ∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ))).card : ℝ)
    (2 : ℝ) ^ ((2 * m).choose 2) < C * ((2 * m).choose m : ℝ) * M ∧
    (2 : ℝ) ^ ((2 * m).choose 2) *
      (∑ k ∈ Finset.Icc 1 (m / 2),
        (m.choose k : ℝ) ^ 2 *
          (((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
            (fun K => (∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ)) ∧
              (∀ v : Fin (2 * m), r ≤ Green91.friendliness K
                (Finset.univ.filter fun u : Fin (2 * m) => u.1 < 2 * (m - k)) v +
                if v.1 < 2 * (m - k) then
                  2 * (k : ℤ) - (m : ℤ)
                else
                  (m : ℤ) - 2 * (k : ℤ)))).card : ℝ)) ≤
      C * ((2 * m).choose m : ℝ) * M ^ 2

def H4 : Prop :=
  ∀ (δ ε a : ℝ), 0 < δ → 0 < ε → 0 < a → ∃ m₁ : ℕ,
    ∀ (m : ℕ), m₁ ≤ m → ∀ (A : Finset (SimpleGraph (Fin (2 * m)))),
      (∀ (e : Equiv.Perm (Fin (2 * m))) (G : SimpleGraph (Fin (2 * m))),
        G ∈ A ↔ G.comap e ∈ A) →
      δ * (2 : ℝ) ^ ((2 * m).choose 2) ≤ (A.card : ℝ) →
      (1 - ε) * (2 : ℝ) ^ ((2 * m).choose 2) ≤
        (((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
          (fun G => ∃ G' ∈ A, ∀ v : Fin (2 * m),
            (((Finset.univ : Finset (Fin (2 * m))).filter
              (fun w => ¬ (G.Adj v w ↔ G'.Adj v w))).card : ℝ) ≤
              a * Real.sqrt (2 * m))).card : ℝ)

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

private lemma card_simpleGraph_fin (n : ℕ) :
    Fintype.card (SimpleGraph (Fin n)) = 2 ^ (n.choose 2) := by
  rw [Fintype.card_congr (graphEquivFinsetEdges n), Fintype.card_finset, card_nonDiag_sym2]

private lemma edgeFinset_card_le_choose (n : ℕ) (G : SimpleGraph (Fin n)) :
    G.edgeFinset.card ≤ n.choose 2 := by
  rw [← card_graphEquivFinsetEdges n G, ← card_nonDiag_sym2 n]
  exact Finset.card_le_univ _

private noncomputable def finsetSuccEquiv (N : ℕ) :
    Finset (Fin N) × Bool ≃ Finset (Fin (N + 1)) where
  toFun p :=
    if p.2 then insert (Fin.last N) (p.1.map Fin.castSuccEmb)
    else p.1.map Fin.castSuccEmb
  invFun S :=
    (Finset.univ.filter fun i : Fin N => i.castSucc ∈ S, decide (Fin.last N ∈ S))
  left_inv := by
    rintro ⟨T, b⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · ext i
        simp [Finset.mem_map]
      · simp [Finset.mem_map, Fin.castSucc_ne_last]
    · simp only [↓reduceIte, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · ext i
        simp [Finset.mem_map, Fin.castSucc_ne_last]
      · simp
  right_inv S := by
    by_cases h : Fin.last N ∈ S
    · simp only [decide_eq_true_eq.mpr h, ↓reduceIte]
      ext x
      induction x using Fin.lastCases with
      | last => simp [h]
      | cast i => simp [Finset.mem_map, Fin.castSucc_ne_last]
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      ext x
      induction x using Fin.lastCases with
      | last => simp [Finset.mem_map, Fin.castSucc_ne_last, h]
      | cast i => simp [Finset.mem_map]

private lemma sum_finset_card_variance (N : ℕ) :
    ∑ S : Finset (Fin N), ((2 : ℝ) * (S.card : ℝ) - (N : ℝ)) ^ 2 = (N : ℝ) * (2 : ℝ) ^ N := by
  induction N with
  | zero =>
    have hcard0 : ∀ S : Finset (Fin 0), S.card = 0 := fun S => by
      rw [Finset.eq_empty_of_isEmpty S]
      rfl
    simp [hcard0]
  | succ N ih =>
    rw [← Fintype.sum_equiv (finsetSuccEquiv N)
      (fun p => ((2 : ℝ) * ((finsetSuccEquiv N p).card : ℝ) - ((N + 1 : ℕ) : ℝ)) ^ 2)
      (fun S => ((2 : ℝ) * (S.card : ℝ) - ((N + 1 : ℕ) : ℝ)) ^ 2)
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hpair : ∀ T : Finset (Fin N),
        ∑ b : Bool, ((2 : ℝ) * ((finsetSuccEquiv N (T, b)).card : ℝ) - ((N + 1 : ℕ) : ℝ)) ^ 2 =
          2 * ((2 : ℝ) * (T.card : ℝ) - (N : ℝ)) ^ 2 + 2 := by
      intro T
      rw [Fintype.sum_bool]
      have hnotmem : Fin.last N ∉ T.map Fin.castSuccEmb := by
        simp [Finset.mem_map, Fin.castSucc_ne_last]
      have hcard_t : (finsetSuccEquiv N (T, true)).card = T.card + 1 := by
        simp [finsetSuccEquiv, Finset.card_insert_of_notMem hnotmem]
      have hcard_f : (finsetSuccEquiv N (T, false)).card = T.card := by
        simp [finsetSuccEquiv]
      rw [hcard_t, hcard_f]
      push_cast
      ring
    simp_rw [hpair]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const, Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

private lemma sum_graph_edge_variance (n : ℕ) :
    ∑ G : SimpleGraph (Fin n),
        ((2 : ℝ) * (G.edgeFinset.card : ℝ) - (n.choose 2 : ℝ)) ^ 2 =
      (n.choose 2 : ℝ) * (2 : ℝ) ^ (n.choose 2) := by
  let α := {e : Sym2 (Fin n) // e ∈ Sym2.diagSetᶜ}
  let eα : α ≃ Fin (n.choose 2) := Fintype.equivFinOfCardEq (card_nonDiag_sym2 n)
  let eAll : SimpleGraph (Fin n) ≃ Finset (Fin (n.choose 2)) :=
    (graphEquivFinsetEdges n).trans (Equiv.finsetCongr eα)
  have hcard : ∀ G : SimpleGraph (Fin n), (eAll G).card = G.edgeFinset.card := by
    intro G
    dsimp only [eAll]
    rw [Equiv.trans_apply, Equiv.finsetCongr_apply, Finset.card_map, card_graphEquivFinsetEdges]
  rw [← sum_finset_card_variance (n.choose 2)]
  exact Fintype.sum_equiv eAll _ _ (fun G => by rw [hcard G])

private lemma choose_two_mul_le (m : ℕ) : ((2 * m).choose 2 : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
  have hnat : (2 * m).choose 2 ≤ 2 * m ^ 2 := by
    rw [Nat.choose_two_right]
    have hmul : 2 * m * (2 * m - 1) ≤ 4 * m ^ 2 := by
      have hsub : 2 * m - 1 ≤ 2 * m := Nat.sub_le _ _
      calc 2 * m * (2 * m - 1) ≤ 2 * m * (2 * m) := Nat.mul_le_mul_left _ hsub
        _ = 4 * m ^ 2 := by ring
    omega
  exact_mod_cast hnat

private lemma atypical_edge_count_le (m : ℕ) (hm : 1 ≤ m) :
    ((((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
      (fun G => (m : ℝ) ^ (5 / 4 : ℝ) <
        |(2 : ℝ) * (G.edgeFinset.card : ℝ) - ((2 * m).choose 2 : ℝ)|)).card : ℝ) ≤
      (2 / Real.sqrt (m : ℝ)) * (2 : ℝ) ^ ((2 * m).choose 2)) := by
  let N := (2 * m).choose 2
  let bad := (Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
    (fun G => (m : ℝ) ^ (5 / 4 : ℝ) < |(2 : ℝ) * (G.edgeFinset.card : ℝ) - (N : ℝ)|)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := le_of_lt hm_pos
  have hsq_pow : ((m : ℝ) ^ (5 / 4 : ℝ)) ^ 2 = (m : ℝ) ^ 2 * Real.sqrt (m : ℝ) := by
    rw [← Real.rpow_natCast ((m : ℝ) ^ (5 / 4 : ℝ)) 2, ← Real.rpow_mul hm_nn]
    have hexp : (5 / 4 : ℝ) * (2 : ℕ) = (2 : ℝ) + (1 / 2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_add hm_pos, Real.rpow_two, Real.sqrt_eq_rpow]
  have hmarkov : (bad.card : ℝ) * ((m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) ≤
      (N : ℝ) * (2 : ℝ) ^ N := by
    calc (bad.card : ℝ) * ((m : ℝ) ^ 2 * Real.sqrt (m : ℝ))
        = ∑ _G ∈ bad, ((m : ℝ) ^ (5 / 4 : ℝ)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hsq_pow]
      _ ≤ ∑ G ∈ bad, ((2 : ℝ) * (G.edgeFinset.card : ℝ) - (N : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun G hG => ?_
            have hlt : (m : ℝ) ^ (5 / 4 : ℝ) < |(2 : ℝ) * (G.edgeFinset.card : ℝ) - (N : ℝ)| :=
              (Finset.mem_filter.mp hG).2
            have h0 : (0 : ℝ) ≤ (m : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_nonneg hm_nn _
            rw [sq_le_sq, abs_of_nonneg h0]
            exact le_of_lt hlt
      _ ≤ ∑ G : SimpleGraph (Fin (2 * m)),
            ((2 : ℝ) * (G.edgeFinset.card : ℝ) - (N : ℝ)) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = (N : ℝ) * (2 : ℝ) ^ N := sum_graph_edge_variance (2 * m)
  have hden_pos : (0 : ℝ) < (m : ℝ) ^ 2 * Real.sqrt (m : ℝ) :=
    mul_pos (pow_pos hm_pos 2) (Real.sqrt_pos.mpr hm_pos)
  have hN_le : (N : ℝ) * (2 : ℝ) ^ N ≤ (2 * (m : ℝ) ^ 2) * (2 : ℝ) ^ N :=
    mul_le_mul_of_nonneg_right (choose_two_mul_le m) (by positivity)
  have hcomb : (bad.card : ℝ) * ((m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) ≤
      (2 * (m : ℝ) ^ 2) * (2 : ℝ) ^ N := hmarkov.trans hN_le
  have hdiv : (bad.card : ℝ) ≤
      ((2 * (m : ℝ) ^ 2) * (2 : ℝ) ^ N) / ((m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) :=
    (le_div_iff₀ hden_pos).mpr hcomb
  have hsimp : ((2 * (m : ℝ) ^ 2) * (2 : ℝ) ^ N) / ((m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) =
      (2 / Real.sqrt (m : ℝ)) * (2 : ℝ) ^ N := by
    have hm2_ne : (m : ℝ) ^ 2 ≠ 0 := ne_of_gt (pow_pos hm_pos 2)
    have hsq_ne : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm_pos)
    field_simp [hm2_ne, hsq_ne]
  exact hdiv.trans_eq hsimp

private lemma friendliness_empty {n : ℕ} (K : SimpleGraph (Fin n)) (v : Fin n) :
    Green91.friendliness K ∅ v = (K.degree v : ℤ) := by
  unfold Green91.friendliness
  have hsame : (Finset.univ.filter fun w : Fin n =>
      K.Adj v w ∧ (w ∈ (∅ : Finset (Fin n)) ↔ v ∈ (∅ : Finset (Fin n)))).card =
      K.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply congrArg Finset.card
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  have hdiff : (Finset.univ.filter fun w : Fin n =>
      K.Adj v w ∧ ¬ (w ∈ (∅ : Finset (Fin n)) ↔ v ∈ (∅ : Finset (Fin n)))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _
    simp
  rw [hsame, hdiff]
  ring

private lemma friendliness_compl {n : ℕ} (K : SimpleGraph (Fin n))
    (s : Finset (Fin n)) (v : Fin n) :
    Green91.friendliness K sᶜ v = Green91.friendliness K s v := by
  have hsame (w : Fin n) : ((w ∈ sᶜ ↔ v ∈ sᶜ) ↔ (w ∈ s ↔ v ∈ s)) := by
    simp only [Finset.mem_compl]
    tauto
  simp only [Green91.friendliness, hsame]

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

private noncomputable def mCount (m : ℕ) (r : ℤ) : ℕ :=
  ((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
    (fun K => ∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ))).card

private noncomputable def jCount (m : ℕ) (r : ℤ) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
    (fun K => (∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ)) ∧
      (∀ v : Fin (2 * m), r ≤ Green91.friendliness K
        (Finset.univ.filter fun u : Fin (2 * m) => u.1 < 2 * (m - k)) v +
        if v.1 < 2 * (m - k) then
          2 * (k : ℤ) - (m : ℤ)
        else
          (m : ℤ) - 2 * (k : ℤ)))).card

private lemma jCount_top (m : ℕ) (r : ℤ) : jCount m r m = mCount m r := by
  unfold jCount mCount
  have hempty : (Finset.univ.filter fun u : Fin (2 * m) => u.1 < 2 * (m - m)) = ∅ := by
    rw [Nat.sub_self, Nat.mul_zero]
    ext u
    simp
  apply congrArg Finset.card
  ext K
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  intro hdeg v
  rw [hempty, friendliness_empty]
  simp only [Nat.sub_self, Nat.mul_zero, Nat.not_lt_zero, ↓reduceIte]
  have hv := hdeg v
  linarith

private lemma card_firstHalf (m : ℕ) :
    ((Finset.univ : Finset (Fin (2 * m))).filter fun u : Fin (2 * m) => u.1 < m).card = m := by
  let emb : Fin m ↪ Fin (2 * m) :=
    ⟨fun i => ⟨i.1, by omega⟩,
     fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hmap : (Finset.univ : Finset (Fin m)).map emb =
      ((Finset.univ : Finset (Fin (2 * m))).filter fun u : Fin (2 * m) => u.1 < m) := by
    ext u
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      exact i.2
    · intro hu
      exact ⟨⟨u.1, hu⟩, Fin.ext rfl⟩
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma jCount_symm_of_h1 (h1 : H1) (m : ℕ) (r : ℤ) {k : ℕ} (hk : k ≤ m) :
    jCount m r k = jCount m r (m - k) := by
  let s₀ : Finset (Fin (2 * m)) := Finset.univ.filter fun u : Fin (2 * m) => u.1 < m
  have hs₀ : s₀.card = m := card_firstHalf m
  have hpos : 0 < (((Finset.univ : Finset (Fin (2 * m))).powersetCard m).filter
      fun t => (t ∩ s₀).card = k).card := by
    rw [overlap_count s₀ hs₀ k]
    exact pow_pos (Nat.choose_pos hk) 2
  obtain ⟨t, ht_mem⟩ := Finset.card_pos.mp hpos
  obtain ⟨ht_pow, htk⟩ := Finset.mem_filter.mp ht_mem
  have ht : t.card = m := (Finset.mem_powersetCard.mp ht_pow).2
  have htc : tᶜ.card = m := by
    rw [Finset.card_compl, Fintype.card_fin, ht]
    omega
  have htck : (tᶜ ∩ s₀).card = m - k := by
    have heq : tᶜ ∩ s₀ = s₀ \ t := by
      ext x
      simp [Finset.mem_inter, Finset.mem_sdiff, and_comm]
    have hsum := Finset.card_sdiff_add_card_inter s₀ t
    rw [Finset.inter_comm s₀ t, htk, hs₀] at hsum
    rw [heq]
    omega
  have hpair₁ := h1 m r s₀ t hs₀ ht
  have hpair₂ := h1 m r s₀ tᶜ hs₀ htc
  change _ = jCount m r (t ∩ s₀).card at hpair₁
  change _ = jCount m r (tᶜ ∩ s₀).card at hpair₂
  rw [htk] at hpair₁
  rw [htck] at hpair₂
  rw [← hpair₁, ← hpair₂]
  apply congrArg Finset.card
  ext G
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, friendliness_compl]

private lemma fold_overlap_sum (h1 : H1) (m : ℕ) (r : ℤ) :
    (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) ^ 2 * (jCount m r k : ℝ)) ≤
      2 * (mCount m r : ℝ) +
        2 * (∑ k ∈ Finset.Icc 1 (m / 2), (m.choose k : ℝ) ^ 2 * (jCount m r k : ℝ)) := by
  let term : ℕ → ℝ := fun k => (m.choose k : ℝ) ^ 2 * (jCount m r k : ℝ)
  change (∑ k ∈ Finset.range (m + 1), term k) ≤
    2 * (mCount m r : ℝ) + 2 * (∑ k ∈ Finset.Icc 1 (m / 2), term k)
  have hterm_nonneg (k : ℕ) : 0 ≤ term k := by dsimp [term]; positivity
  have hterm_top : term m = (mCount m r : ℝ) := by
    dsimp [term]
    rw [Nat.choose_self, jCount_top]
    ring
  have hterm_symm {k : ℕ} (hk : k ≤ m) : term k = term (m - k) := by
    dsimp [term]
    rw [Nat.choose_symm hk, jCount_symm_of_h1 h1 m r hk]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hIcc_empty : Finset.Icc 1 (0 / 2) = ∅ := by decide
    rw [Finset.sum_range_one, hIcc_empty, Finset.sum_empty, hterm_top]
    have hm_nn : (0 : ℝ) ≤ (mCount 0 r : ℝ) := Nat.cast_nonneg _
    linarith
  · rw [Finset.sum_range_succ, hterm_top]
    have hrange_eq : Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0_not_mem : (0 : ℕ) ∉ Finset.Icc 1 (m - 1) := by simp
    rw [hrange_eq, Finset.sum_insert h0_not_mem]
    have hterm_zero : term 0 = (mCount m r : ℝ) := by
      rw [hterm_symm (Nat.zero_le m), Nat.sub_zero, hterm_top]
    rw [hterm_zero]
    have hsplit : Finset.Icc 1 (m - 1) =
        Finset.Icc 1 (m / 2) ∪ Finset.Icc (m / 2 + 1) (m - 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (m / 2)) (Finset.Icc (m / 2 + 1) (m - 1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    let S₂ := Finset.Icc (m / 2 + 1) (m - 1)
    have hinj : Set.InjOn (fun k : ℕ => m - k) (S₂ : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h₁ : k₁ ∈ S₂ := hk₁
      have h₂ : k₂ ∈ S₂ := hk₂
      dsimp only at heq
      simp only [S₂, Finset.mem_Icc] at h₁ h₂
      omega
    have himg_eq : (∑ j ∈ S₂.image (fun k => m - k), term j) = ∑ k ∈ S₂, term k := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [S₂, Finset.mem_Icc] at hk
      exact (hterm_symm (by omega : k ≤ m)).symm
    have himg_sub : S₂.image (fun k => m - k) ⊆ Finset.Icc 1 (m / 2) := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      simp only [S₂, Finset.mem_Icc] at hk ⊢
      omega
    have hupper_le : (∑ k ∈ S₂, term k) ≤ ∑ j ∈ Finset.Icc 1 (m / 2), term j := by
      rw [← himg_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun j _ _ => hterm_nonneg j)
    linarith

private lemma paley_zygmund_seidel (h1 : H1) (m : ℕ) (r : ℤ) :
    let W := (Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
      (fun G => ∃ s : Finset (Fin (2 * m)), s.card = m ∧
        ∀ v : Fin (2 * m), r ≤ Green91.friendliness G s v)
    ((2 * m).choose m : ℝ) * (mCount m r : ℝ) ^ 2 ≤
      (W.card : ℝ) * (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) ^ 2 * (jCount m r k : ℝ)) := by
  intro W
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
  have hfirst : (∑ G : SimpleGraph (Fin (2 * m)), (cnt G : ℝ)) =
      ((2 * m).choose m : ℝ) * (mCount m r : ℝ) := by
    simp_rw [hcnt_sum]
    rw [Finset.sum_comm]
    have hsame : ∀ s ∈ cuts, (∑ G : SimpleGraph (Fin (2 * m)), wt G s) = (mCount m r : ℝ) := by
      intro s hs
      have hsc : s.card = m := (Finset.mem_powersetCard.mp hs).2
      have hsq : (∑ G : SimpleGraph (Fin (2 * m)), wt G s) =
          (((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter (qual · s)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro G _
        by_cases hq : qual G s <;> simp [wt, hq]
      rw [hsq]
      dsimp [mCount, qual]
      exact_mod_cast single_cut_eq_minDegree h1 m r s hsc
    rw [Finset.sum_congr rfl hsame, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  have hsecond : (∑ G : SimpleGraph (Fin (2 * m)), (cnt G : ℝ) ^ 2) =
      ((2 * m).choose m : ℝ) * (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) ^ 2 * (jCount m r k : ℝ)) := by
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
          ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) ^ 2 * (jCount m r k : ℝ) := by
      intro s hs
      have hsc : s.card = m := (Finset.mem_powersetCard.mp hs).2
      rw [Finset.sum_comm]
      simp_rw [hwt_joint]
      have hpair_eq : ∀ t ∈ cuts,
          ((((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
            (fun G => qual G s ∧ qual G t)).card : ℕ) : ℝ) = (jCount m r (t ∩ s).card : ℝ) := by
        intro t ht
        have htc : t.card = m := (Finset.mem_powersetCard.mp ht).2
        dsimp [jCount, qual]
        exact_mod_cast h1 m r s t hsc htc
      rw [Finset.sum_congr rfl hpair_eq]
      exact sum_overlap s hsc (fun k => (jCount m r k : ℝ))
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
  calc B * (B * (mCount m r : ℝ) ^ 2) = (B * (mCount m r : ℝ)) ^ 2 := by ring
    _ ≤ (W.card : ℝ) * (B * ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) ^ 2 * (jCount m r k : ℝ)) := hcs
    _ = B * ((W.card : ℝ) * ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) ^ 2 * (jCount m r k : ℝ)) := by ring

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

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨c, hc_gt, C, hC_pos, m₀, hm₀⟩ := h3
  rw [OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R1.H1]
  intro ε hε_pos
  have hδ_pos : 0 < (4 * C)⁻¹ := inv_pos.mpr (by positivity)
  have hε4_pos : 0 < ε / 4 := by linarith
  have ha1_pos : 0 < c - 1 / 8 := by linarith
  obtain ⟨m₁, hm₁⟩ := h4 (4 * C)⁻¹ (ε / 4) (c - 1 / 8) hδ_pos hε4_pos ha1_pos
  obtain ⟨m₂, hm₂⟩ := h2 ε (1 / 40) hε_pos (by norm_num : (0 : ℝ) < 1 / 40)
  let M_cut : ℕ := max (max (max m₀ m₁) m₂) 16
  refine ⟨M_cut, fun m hm k hk_typ => ?_⟩
  have hm_ge0 : m₀ ≤ m :=
    le_trans (le_trans (le_trans (le_max_left m₀ m₁) (le_max_left _ m₂)) (le_max_left _ 16)) hm
  have hm_ge1 : m₁ ≤ m :=
    le_trans (le_trans (le_trans (le_max_right m₀ m₁) (le_max_left _ m₂)) (le_max_left _ 16)) hm
  have hm_ge2 : m₂ ≤ m :=
    le_trans (le_trans (le_max_right _ m₂) (le_max_left _ 16)) hm
  have hm_ge16 : 16 ≤ m := le_trans (le_max_right _ 16) hm
  let N : ℕ := (2 * m).choose 2
  let r : ℤ := (Nat.ceil (c * Real.sqrt (2 * m)) : ℤ)
  let M : ℝ := (mCount m r : ℝ)
  let 𝒜 := (Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
    (fun G => ∃ s : Finset (Fin (2 * m)), s.card = m ∧
      ∀ v : Fin (2 * m), r ≤ Green91.friendliness G s v)
  obtain ⟨hfirst_lt, hint_le⟩ := hm₀ m hm_ge0
  have hmCount_eq :
      ((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
        (fun K => ∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ))).card = mCount m r := by
    unfold mCount
    apply congrArg Finset.card
    ext K
    simp
  have hjCount_eq : ∀ j : ℕ,
      ((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
        (fun K => (∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ)) ∧
          (∀ v : Fin (2 * m), r ≤ Green91.friendliness K
            (Finset.univ.filter fun u : Fin (2 * m) => u.1 < 2 * (m - j)) v +
            if v.1 < 2 * (m - j) then
              2 * (j : ℤ) - (m : ℤ)
            else
              (m : ℤ) - 2 * (j : ℤ)))).card = jCount m r j := by
    intro j
    unfold jCount
    apply congrArg Finset.card
    ext K
    simp
  have hsum_j_eq :
      (∑ k ∈ Finset.Icc 1 (m / 2),
        (m.choose k : ℝ) ^ 2 *
          (((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
            (fun K => (∀ v : Fin (2 * m), (m : ℤ) + r ≤ (K.degree v : ℤ)) ∧
              (∀ v : Fin (2 * m), r ≤ Green91.friendliness K
                (Finset.univ.filter fun u : Fin (2 * m) => u.1 < 2 * (m - k)) v +
                if v.1 < 2 * (m - k) then
                  2 * (k : ℤ) - (m : ℤ)
                else
                  (m : ℤ) - 2 * (k : ℤ)))).card : ℝ)) =
      (∑ j ∈ Finset.Icc 1 (m / 2), (m.choose j : ℝ) ^ 2 * (jCount m r j : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hjCount_eq j]
  rw [hmCount_eq] at hfirst_lt hint_le
  rw [hsum_j_eq] at hint_le
  have hD_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hB_pos : (0 : ℝ) < ((2 * m).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (show m ≤ 2 * m by omega)
  have hM_pos : 0 < M := by
    by_contra hnot
    have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
    have hM_zero : M = 0 := le_antisymm (le_of_not_gt hnot) hM_nonneg
    dsimp [M] at hM_zero
    rw [hM_zero, mul_zero] at hfirst_lt
    linarith
  have hfold : (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) ^ 2 * (jCount m r j : ℝ)) ≤
      2 * M + 2 * (∑ j ∈ Finset.Icc 1 (m / 2), (m.choose j : ℝ) ^ 2 * (jCount m r j : ℝ)) :=
    fold_overlap_sum h1 m r
  have htot_overlap : (2 : ℝ) ^ N *
      (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) ^ 2 * (jCount m r j : ℝ)) ≤
      (4 * C) * ((2 * m).choose m : ℝ) * M ^ 2 := by
    have h1_part : (2 : ℝ) ^ N * (2 * M) ≤ (2 * C) * ((2 * m).choose m : ℝ) * M ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right (le_of_lt hfirst_lt) (by positivity : 0 ≤ 2 * M)
      nlinarith
    have h2_part : (2 : ℝ) ^ N *
        (2 * ∑ j ∈ Finset.Icc 1 (m / 2), (m.choose j : ℝ) ^ 2 * (jCount m r j : ℝ)) ≤
        (2 * C) * ((2 * m).choose m : ℝ) * M ^ 2 := by
      nlinarith [hint_le]
    calc (2 : ℝ) ^ N * (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) ^ 2 * (jCount m r j : ℝ))
        ≤ (2 : ℝ) ^ N *
            (2 * M + 2 * ∑ j ∈ Finset.Icc 1 (m / 2), (m.choose j : ℝ) ^ 2 * (jCount m r j : ℝ)) :=
          mul_le_mul_of_nonneg_left hfold (le_of_lt hD_pos)
      _ = (2 : ℝ) ^ N * (2 * M) +
            (2 : ℝ) ^ N * (2 * ∑ j ∈ Finset.Icc 1 (m / 2), (m.choose j : ℝ) ^ 2 * (jCount m r j : ℝ)) := by ring
      _ ≤ (4 * C) * ((2 * m).choose m : ℝ) * M ^ 2 := by linarith
  have hpz := paley_zygmund_seidel h1 m r
  have h𝒜_dens : (4 * C)⁻¹ * (2 : ℝ) ^ N ≤ (𝒜.card : ℝ) := by
    have hA_pos : 0 < ((2 * m).choose m : ℝ) * M ^ 2 := mul_pos hB_pos (pow_pos hM_pos 2)
    have hscaled := mul_le_mul_of_nonneg_left htot_overlap (Nat.cast_nonneg 𝒜.card)
    have hout : (2 : ℝ) ^ N ≤ (𝒜.card : ℝ) * (4 * C) := by
      apply le_of_mul_le_mul_right (a := ((2 * m).choose m : ℝ) * M ^ 2) _ hA_pos
      calc (2 : ℝ) ^ N * (((2 * m).choose m : ℝ) * M ^ 2)
          ≤ (2 : ℝ) ^ N * ((𝒜.card : ℝ) *
              ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) ^ 2 * (jCount m r j : ℝ)) :=
            mul_le_mul_of_nonneg_left hpz (le_of_lt hD_pos)
        _ = (𝒜.card : ℝ) * ((2 : ℝ) ^ N *
              ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) ^ 2 * (jCount m r j : ℝ)) := by ring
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
  let Good₈ (G : SimpleGraph (Fin (2 * m))) : Prop :=
    ∃ s₀ : Finset (Fin (2 * m)), s₀.card = m ∧
      ∀ v : Fin (2 * m), (1 / 8 : ℝ) * Real.sqrt (2 * m) ≤ (Green91.friendliness G s₀ v : ℝ)
  let Good₈Set := (Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter Good₈
  let Bad₈Set := (Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter (fun G => ¬ Good₈ G)
  have hr_ge : c * Real.sqrt (2 * m) ≤ (r : ℝ) := by
    dsimp [r]
    exact_mod_cast Nat.le_ceil (c * Real.sqrt (2 * m))
  have hGood₈_ge : (1 - ε / 4) * (2 : ℝ) ^ N ≤ (Good₈Set.card : ℝ) := by
    refine le_trans hexp_card (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro G hG
    obtain ⟨_, G', hG', hedits⟩ := Finset.mem_filter.mp hG
    obtain ⟨_, s₀, hs₀, hfr'⟩ := Finset.mem_filter.mp hG'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, s₀, hs₀, fun v => ?_⟩
    have hloss : (Green91.friendliness G' s₀ v : ℝ) - (Green91.friendliness G s₀ v : ℝ) ≤
        (((Finset.univ : Finset (Fin (2 * m))).filter
          (fun w => ¬ (G.Adj v w ↔ G'.Adj v w))).card : ℝ) := by
      exact_mod_cast margin_loss G G' s₀ v
    have hloss_ed : (Green91.friendliness G' s₀ v : ℝ) - (Green91.friendliness G s₀ v : ℝ) ≤
        (c - 1 / 8) * Real.sqrt (2 * m) := by
      refine le_trans hloss (le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hedits v))
      intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩
    have hfr'_real : (r : ℝ) ≤ (Green91.friendliness G' s₀ v : ℝ) := by
      exact_mod_cast hfr' v
    linarith [hloss_ed, hr_ge, hfr'_real]
  have hcompl₈ : (Good₈Set.card : ℝ) + (Bad₈Set.card : ℝ) = (2 : ℝ) ^ N := by
    have hdisj : Disjoint Good₈Set Bad₈Set :=
      Finset.disjoint_filter.mpr fun _ _ hpos hneg => hneg hpos
    have hunion : Good₈Set ∪ Bad₈Set = Finset.univ := by
      ext G
      simp [Good₈Set, Bad₈Set, em]
    have hnat : Good₈Set.card + Bad₈Set.card = 2 ^ N := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_simpleGraph_fin]
    exact_mod_cast hnat
  have hBad₈_le : (Bad₈Set.card : ℝ) ≤ (ε / 4) * (2 : ℝ) ^ N := by linarith
  let Typ (j : ℕ) : Prop := |(2 : ℝ) * (j : ℝ) - (N : ℝ)| ≤ (m : ℝ) ^ (5 / 4 : ℝ)
  let K_typ : Finset ℕ := (Finset.range (N + 1)).filter Typ
  let Slice (j : ℕ) : Finset (SimpleGraph (Fin (2 * m))) :=
    (Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter (fun G => G.edgeFinset.card = j)
  let BadSlice (j : ℕ) : Finset (SimpleGraph (Fin (2 * m))) :=
    (Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
      (fun G => G.edgeFinset.card = j ∧ G ∉ Good₈Set)
  let TypGraphs := (Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
    (fun G => Typ G.edgeFinset.card)
  let AtypGraphs := (Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
    (fun G => ¬ Typ G.edgeFinset.card)
  have hcompl_typ : (TypGraphs.card : ℝ) + (AtypGraphs.card : ℝ) = (2 : ℝ) ^ N := by
    have hdisj : Disjoint TypGraphs AtypGraphs :=
      Finset.disjoint_filter.mpr fun _ _ hpos hneg => hneg hpos
    have hunion : TypGraphs ∪ AtypGraphs = Finset.univ := by
      ext G
      simp [TypGraphs, AtypGraphs, em]
    have hnat : TypGraphs.card + AtypGraphs.card = 2 ^ N := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_simpleGraph_fin]
    exact_mod_cast hnat
  have hAtyp_le : (AtypGraphs.card : ℝ) ≤ (1 / 2) * (2 : ℝ) ^ N := by
    have hEq : AtypGraphs = (Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
        (fun G => (m : ℝ) ^ (5 / 4 : ℝ) < |(2 : ℝ) * (G.edgeFinset.card : ℝ) - (N : ℝ)|) := by
      ext G
      simp only [AtypGraphs, Typ, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    rw [hEq]
    have hcheb := atypical_edge_count_le m (by omega : 1 ≤ m)
    have h16_le : (4 : ℝ) ^ 2 ≤ (m : ℝ) := by
      have h16 : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge16
      linarith
    have hsq_ge : (4 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt h16_le
    have hsq_pos : 0 < Real.sqrt (m : ℝ) := lt_of_lt_of_le (by norm_num) hsq_ge
    have hfrac : 2 / Real.sqrt (m : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hsq_pos]
      linarith
    exact hcheb.trans (mul_le_mul_of_nonneg_right hfrac (le_of_lt hD_pos))
  have hTyp_ge : (1 / 2) * (2 : ℝ) ^ N ≤ (TypGraphs.card : ℝ) := by linarith
  have hTyp_sum : TypGraphs.card = ∑ j ∈ K_typ, (Slice j).card := by
    have hmaps : ∀ G ∈ TypGraphs, G.edgeFinset.card ∈ K_typ := by
      intro G hG
      have hT : Typ G.edgeFinset.card := (Finset.mem_filter.mp hG).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (edgeFinset_card_le_choose (2 * m) G)), hT⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro j hj
    have hjT : Typ j := (Finset.mem_filter.mp hj).2
    apply congrArg Finset.card
    ext G
    simp only [TypGraphs, Slice, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, heq⟩ => heq, fun heq => ⟨heq.symm ▸ hjT, heq⟩⟩
  have hSlice_sum_ge : (1 / 2) * (2 : ℝ) ^ N ≤ ∑ j ∈ K_typ, ((Slice j).card : ℝ) := by
    have hcast : (TypGraphs.card : ℝ) = ∑ j ∈ K_typ, ((Slice j).card : ℝ) := by
      exact_mod_cast hTyp_sum
    linarith
  have hK_ne : K_typ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hSlice_sum_ge
    linarith
  have hBadSlice_sum_le : (∑ j ∈ K_typ, ((BadSlice j).card : ℝ)) ≤ (Bad₈Set.card : ℝ) := by
    have hdisj : (K_typ : Set ℕ).PairwiseDisjoint BadSlice := by
      intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.mpr fun G hG₁ hG₂ => hne ?_
      have he₁ := (Finset.mem_filter.mp hG₁).2.1
      have he₂ := (Finset.mem_filter.mp hG₂).2.1
      exact he₁.symm.trans he₂
    have hsub : K_typ.biUnion BadSlice ⊆ Bad₈Set := by
      intro G hG
      obtain ⟨j, _, hjG⟩ := Finset.mem_biUnion.mp hG
      have hnotMem : G ∉ Good₈Set := (Finset.mem_filter.mp hjG).2.2
      have hnotG : ¬ Good₈ G := fun hg => hnotMem (Finset.mem_filter.mpr ⟨Finset.mem_univ G, hg⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ G, hnotG⟩
    have hnat : ∑ j ∈ K_typ, (BadSlice j).card ≤ Bad₈Set.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    exact_mod_cast hnat
  have hsum_cmp : ∑ j ∈ K_typ, ((BadSlice j).card : ℝ) ≤
      ∑ j ∈ K_typ, (ε / 2) * ((Slice j).card : ℝ) := by
    rw [← Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left hSlice_sum_ge (by positivity : (0 : ℝ) ≤ ε / 2)
    linarith
  obtain ⟨k₀, hk₀_mem, hk₀_bad⟩ :
      ∃ k₀ ∈ K_typ, ((BadSlice k₀).card : ℝ) ≤ (ε / 2) * ((Slice k₀).card : ℝ) := by
    by_contra hnone
    push_neg at hnone
    have hlt := Finset.sum_lt_sum_of_nonempty hK_ne hnone
    linarith
  have hk₀_typ : |(2 : ℝ) * (k₀ : ℝ) - (N : ℝ)| ≤ (m : ℝ) ^ (5 / 4 : ℝ) :=
    (Finset.mem_filter.mp hk₀_mem).2
  have htransfer := hm₂ m hm_ge2 k₀ k Good₈Set hk₀_typ hk_typ hk₀_bad
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) htransfer
  intro G hG
  obtain ⟨_, hcardG, hnotEx⟩ := Finset.mem_filter.mp hG
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ G, hcardG, ?_⟩
  rintro ⟨G', _, hG'Good, hedits⟩
  obtain ⟨_, s₀, hs₀, hfr₈⟩ := Finset.mem_filter.mp hG'Good
  apply hnotEx
  refine ⟨s₀, ∅, hs₀, ?_, ?_⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg m) _
  · intro v _
    have hloss : (Green91.friendliness G' s₀ v : ℝ) - (Green91.friendliness G s₀ v : ℝ) ≤
        (((Finset.univ : Finset (Fin (2 * m))).filter
          (fun w => ¬ (G.Adj v w ↔ G'.Adj v w))).card : ℝ) := by
      exact_mod_cast margin_loss G G' s₀ v
    have hloss_ed : (Green91.friendliness G' s₀ v : ℝ) - (Green91.friendliness G s₀ v : ℝ) ≤
        (1 / 40 : ℝ) * Real.sqrt (2 * m) := by
      refine le_trans hloss (le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hedits v))
      intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩
    linarith [hfr₈ v, hloss_ed]

end OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R1_H1_R1
