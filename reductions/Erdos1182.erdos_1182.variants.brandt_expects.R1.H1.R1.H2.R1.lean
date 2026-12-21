import OMAReductions.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hall
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

-- Reduction Erdos1182.erdos_1182.variants.brandt_expects.R1.H1.R1.H2.R1 of step Erdos1182.erdos_1182.variants.brandt_expects.R1.H1.R1.H2
-- Credit: @laurencedeclan

/-!
Reduction of `Erdos1182.erdos_1182.variants.brandt_expects.R1.H1.R1.H2` into two
tighter cores (`H1`: no 2-neighborhood cover, `H2`: 2-neighborhood cover exists),
proving all of the following unconditionally in Lean 4:

1. **Maximal triangle-free reduction**: WLOG every non-edge of `C` has a common neighbor
   (hence `diam(C) ≤ 2` and `C` is connected).
2. **Independence number top band**: WLOG every independent set `I` of `C` satisfies
   `I.card + 1 < n` (discharging both `α(C) ≥ n` and `α(C) = n - 1`).
3. **No-2-cover high-degree band (`H1`)**: whenever `∀ u v, |N_C(u) ∪ N_C(v)| < n`,
   deterministic greedy embedding discharges `25 * Δ(C) > 19 * n` (i.e. `Δ(C) > 0.76 n`).
4. **Universal Two-Clique Half-Graph Hall Lemma (`H2`)**: proved via weighted spanning-tree
   shattering, greedy bucketing of the right wing, an elementary finite-product Efron–Stein
   variance bound, Chebyshev's inequality, a calculus-free discrete secant bound, and Hall's
   marriage theorem. This discharges every host admitting a two-clique half-graph template
   with slack `1/10000`.
5. **All-`k` Andrásfai Theorem (`H2`)**: for every `k ≥ 2` (uniformly in `k` and `n`), any
   host `C` with `α(C) ≤ 99 n / 100` admitting a homomorphism to the Andrásfai graph `A_k`
   on `3k - 1` vertices satisfies the two-clique half-graph template with slack `1/10000`
   via the 3-arc inequality `α_{≤ i} + β_{≥ i} ≤ 2q - 1 + 1/n`, hence contains `G` in `Cᶜ`.
-/

namespace OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1_H2_R1

open SimpleGraph Filter BigOperators

-- ============================================================================
-- Section 1: Basic graph reductions (indep sets, maximality, α = n-1, Δ > 0.76n)
-- ============================================================================

private lemma isContained_of_le_graph {n m : ℕ} {G : SimpleGraph (Fin n)}
    {C C' : SimpleGraph (Fin m)} (hle : C ≤ C') (h : G.IsContained C'ᶜ) :
    G.IsContained Cᶜ := by
  obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.mp h
  refine isContained_iff_exists_le_comap.mpr ⟨f, fun u v huv => ?_⟩
  have h' : C'ᶜ.Adj (f u) (f v) := hf huv
  change Cᶜ.Adj (f u) (f v)
  rw [compl_adj] at h' ⊢
  exact ⟨h'.1, fun had => h'.2 (hle had)⟩

private lemma exists_maximal_cliqueFree {m : ℕ} (C : SimpleGraph (Fin m))
    (hc : C.CliqueFree 3) :
    ∃ C' : SimpleGraph (Fin m), C ≤ C' ∧ C'.CliqueFree 3 ∧
      ∀ u v : Fin m, u ≠ v → ¬ C'.Adj u v → ∃ w : Fin m, C'.Adj u w ∧ C'.Adj v w := by
  classical
  -- Induct on the number of missing pairs (non-edges)
  let nonEdges : SimpleGraph (Fin m) → ℕ := fun H =>
    (Finset.univ.filter fun p : Fin m × Fin m => p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2).card
  have main : ∀ k : ℕ, ∀ H : SimpleGraph (Fin m), H.CliqueFree 3 → nonEdges H ≤ k →
      ∃ C' : SimpleGraph (Fin m), H ≤ C' ∧ C'.CliqueFree 3 ∧
        ∀ u v : Fin m, u ≠ v → ¬ C'.Adj u v → ∃ w : Fin m, C'.Adj u w ∧ C'.Adj v w := by
    intro k
    induction k with
    | zero =>
      intro H hH hk
      refine ⟨H, le_rfl, hH, fun u v huv hna => ?_⟩
      have h0 : nonEdges H = 0 := Nat.eq_zero_of_le_zero hk
      have hmem : (u, v) ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2) := by
        simp [huv, hna]
      have hpos : 0 < nonEdges H := Finset.card_pos.mpr ⟨(u, v), hmem⟩
      omega
    | succ k ih =>
      intro H hH hk
      by_cases hmax : ∀ u v : Fin m, u ≠ v → ¬ H.Adj u v → ∃ w : Fin m, H.Adj u w ∧ H.Adj v w
      · exact ⟨H, le_rfl, hH, hmax⟩
      · push_neg at hmax
        obtain ⟨u, v, huv, hna, hnocommon⟩ := hmax
        let H' : SimpleGraph (Fin m) := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
        have hle : H ≤ H' := le_sup_left
        have hH'_adj : ∀ a b, H'.Adj a b ↔ H.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
          intro a b
          simp only [H', sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
          constructor
          · rintro (h | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨h1, h2⟩)
            · exact Or.inr (Or.inr ⟨h1, h2⟩)
          · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact Or.inl h
            · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
            · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩
        have hcf' : H'.CliqueFree 3 := by
          intro t ht
          rw [is3Clique_iff] at ht
          obtain ⟨a, b, c, hab, hbc, hca, _⟩ := ht
          rw [hH'_adj] at hab hbc hca
          have check : ∀ x y z : Fin m, H.Adj x y → H.Adj y z → H.Adj z x → False :=
            fun x y z h1 h2 h3 => hH _ (is3Clique_triple_iff.mpr ⟨h1, h3.symm, h2⟩)
          have hne_ab : a ≠ b := fun e => by subst e; exact H'.loopless.irrefl _ ((hH'_adj a a).mpr hab)
          have hne_ac : a ≠ c := fun e => by subst e; exact H'.loopless.irrefl _ ((hH'_adj a a).mpr hbc)
          have hne_bc : b ≠ c := fun e => by subst e; exact H'.loopless.irrefl _ ((hH'_adj b b).mpr hca)
          rcases hab with hab' | ⟨hau, hbv⟩ | ⟨hav, hbu⟩ <;>
          rcases hbc with hac' | ⟨hau', hcv⟩ | ⟨hav', hcu⟩ <;>
          rcases hca with hbc' | ⟨hbu', hcv'⟩ | ⟨hbv', hcu'⟩
          · exact check a b c hab' hbc' hac'.symm
          · exact hnocommon a (hbu' ▸ hab'.symm) (hcv' ▸ hac'.symm)
          · exact hnocommon a (hcu' ▸ hac'.symm) (hbv' ▸ hab'.symm)
          · exact hnocommon b (hau' ▸ hab') (hcv ▸ hbc'.symm)
          · exact hne_ab (hau'.trans hbu'.symm)
          · exact hne_ac (hau'.trans hcu'.symm)
          · exact hnocommon b (hcu ▸ hbc'.symm) (hav' ▸ hab')
          · exact hne_ac (hav'.trans hcv'.symm)
          · exact hne_ab (hav'.trans hbv'.symm)
          · exact hnocommon c (hau ▸ hac') (hbv ▸ hbc')
          · exact hne_ab (hau.trans hbu'.symm)
          · exact hne_ac (hau.trans hcu'.symm)
          · exact hne_bc (hbv.trans hcv.symm)
          · exact hne_ab (hau.trans hbu'.symm)
          · exact hne_bc (hbv.trans hcv.symm)
          · exact hne_ac (hau.trans hcu.symm)
          · exact hne_ab (hau.trans hbu'.symm)
          · exact hne_ac (hau.trans hcu.symm)
          · exact hnocommon c (hbu ▸ hbc') (hav ▸ hac')
          · exact hne_ac (hav.trans hcv'.symm)
          · exact hne_ab (hav.trans hbv'.symm)
          · exact hne_ac (hav.trans hcv.symm)
          · exact hne_ac (hav.trans hcv.symm)
          · exact hne_bc (hbu.trans hcu'.symm)
          · exact hne_bc (hbu.trans hcu.symm)
          · exact hne_bc (hbu.trans hcu.symm)
          · exact hne_bc (hbu.trans hcu.symm)
        have hlt : nonEdges H' < nonEdges H := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun p hp => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact ⟨hp.1, fun had => hp.2 (hle had)⟩
          · have hmem : (u, v) ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2) := by
              simp [huv, hna]
            rw [← heq] at hmem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            exact hmem.2 ((hH'_adj u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        obtain ⟨C', hle', hcfC', hmaxC'⟩ := ih H' hcf' (by omega)
        exact ⟨C', le_trans hle hle', hcfC', hmaxC'⟩
  exact main (nonEdges C) C hc le_rfl

private lemma embed_of_indepSet {n m : ℕ} (G : SimpleGraph (Fin n))
    (C : SimpleGraph (Fin m)) (I : Finset (Fin m))
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ C.Adj u v) (hcard : n ≤ I.card) :
    G.IsContained Cᶜ := by
  classical
  let f := I.orderEmbOfCardLe hcard
  refine isContained_iff_exists_le_comap.mpr ⟨f.toEmbedding, fun x y hxy => ?_⟩
  change Cᶜ.Adj (f x) (f y)
  rw [compl_adj]
  exact ⟨f.injective.ne (G.ne_of_adj hxy),
    hI _ (I.orderEmbOfCardLe_mem hcard x) _ (I.orderEmbOfCardLe_mem hcard y)⟩

private lemma exists_deg_le_four {n : ℕ} (G : SimpleGraph (Fin n))
    (he : G.edgeSet.ncard ≤ 2 * n + 1) (hn : 3 ≤ n) :
    ∃ v : Fin n, (G.neighborSet v).ncard ≤ 4 := by
  classical
  by_contra h
  push_neg at h
  have hsum : ∑ v : Fin n, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hcard : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset]; simp
  have hlow : 5 * n ≤ ∑ v : Fin n, G.degree v := by
    calc 5 * n = ∑ _v : Fin n, 5 := by simp [mul_comm]
      _ ≤ ∑ v : Fin n, G.degree v := Finset.sum_le_sum fun v _ => by
          have hv := h v
          have heq : (G.neighborSet v).ncard = G.degree v := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree G v, ← Set.ncard_coe_finset]
            congr 1; ext w; simp
          omega
  omega

private lemma embed_of_indepSet_pred {n : ℕ} (G : SimpleGraph (Fin n))
    (he : G.edgeSet.ncard ≤ 2 * n + 1) (hn : 8 ≤ n)
    (C : SimpleGraph (Fin (2 * n - 1))) (hc : C.CliqueFree 3)
    (I : Finset (Fin (2 * n - 1))) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ C.Adj u v)
    (hcard : I.card = n - 1) : G.IsContained Cᶜ := by
  classical
  let R : Finset (Fin (2 * n - 1)) := Iᶜ
  have hRcard : R.card = n := by
    dsimp only [R]
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  by_cases hall : ∀ r ∈ R, n - 4 ≤ (C.neighborFinset r ∩ I).card
  · have hRind : ∀ u ∈ R, ∀ v ∈ R, ¬ C.Adj u v := by
      intro u hu v hv had
      have hne : u ≠ v := C.ne_of_adj had
      have h1 := hall u hu
      have h2 := hall v hv
      have hun : (C.neighborFinset u ∩ I ∪ C.neighborFinset v ∩ I).card ≤ I.card :=
        Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
      have hinc := Finset.card_union_add_card_inter (C.neighborFinset u ∩ I) (C.neighborFinset v ∩ I)
      have hpos : 0 < ((C.neighborFinset u ∩ I) ∩ (C.neighborFinset v ∩ I)).card := by omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_inter, mem_neighborFinset] at hw
      exact hc _ (is3Clique_triple_iff.mpr ⟨had, hw.1.1, hw.2.1⟩)
    exact embed_of_indepSet G C R hRind (by omega)
  · push_neg at hall
    obtain ⟨r₀, hr₀R, hr₀lt⟩ := hall
    obtain ⟨v₀, hv₀'⟩ := exists_deg_le_four G he (by omega)
    have hv₀ : (G.neighborFinset v₀).card ≤ 4 := by
      have heq : (G.neighborFinset v₀).card = (G.neighborSet v₀).ncard := by
        rw [← Set.ncard_coe_finset]; congr 1; ext w; simp
      omega
    let avail : Finset (Fin (2 * n - 1)) := I \ C.neighborFinset r₀
    have havail : (G.neighborFinset v₀).card ≤ avail.card := by
      have hsub : avail.card = I.card - (C.neighborFinset r₀ ∩ I).card := by
        dsimp only [avail]
        rw [Finset.card_sdiff]
      omega
    obtain ⟨S₁, hS₁sub, hS₁card⟩ := Finset.exists_subset_card_eq havail
    have hrest_card : (Finset.univ \ insert v₀ (G.neighborFinset v₀)).card = (I \ S₁).card := by
      have h1 : (insert v₀ (G.neighborFinset v₀)).card = (G.neighborFinset v₀).card + 1 :=
        Finset.card_insert_of_notMem (by simp)
      rw [Finset.card_sdiff, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.inter_eq_left.mpr (le_trans hS₁sub Finset.sdiff_subset)]
      simp only [Finset.card_fin]
      omega
    let e₁ : {x : Fin n // x ∈ G.neighborFinset v₀} ≃ {y : Fin (2 * n - 1) // y ∈ S₁} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hS₁card])
    let e₂ : {x : Fin n // x ∉ insert v₀ (G.neighborFinset v₀)} ≃ {y : Fin (2 * n - 1) // y ∈ I \ S₁} :=
      Fintype.equivOfCardEq (by
        have h1 : Fintype.card {x : Fin n // x ∉ insert v₀ (G.neighborFinset v₀)} =
            (Finset.univ \ insert v₀ (G.neighborFinset v₀)).card := by
          rw [Fintype.card_subtype_compl, Finset.card_sdiff,
            Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe]
        rw [h1, hrest_card, Fintype.card_coe])
    let f : Fin n → Fin (2 * n - 1) := fun x =>
      if hx : x = v₀ then r₀
      else if hnx : x ∈ G.neighborFinset v₀ then (e₁ ⟨x, hnx⟩).val
      else (e₂ ⟨x, by simp [hx, hnx]⟩).val
    have hr₀_not_I : r₀ ∉ I := by simpa [R] using hr₀R
    have hS₁_sub_I : S₁ ⊆ I := le_trans hS₁sub Finset.sdiff_subset
    have hf_inj : Function.Injective f := by
      intro x y hxy
      dsimp only [f] at hxy
      by_cases hx : x = v₀ <;> by_cases hy : y = v₀
      · exact hx.trans hy.symm
      · simp only [hx, ↓reduceDIte, hy] at hxy
        by_cases hny : y ∈ G.neighborFinset v₀
        · simp only [hny, ↓reduceDIte] at hxy
          exact absurd (hS₁_sub_I (hxy ▸ (e₁ ⟨y, hny⟩).property)) hr₀_not_I
        · simp only [hny, ↓reduceDIte] at hxy
          exact absurd (Finset.sdiff_subset (hxy ▸ (e₂ ⟨y, by simp [hy, hny]⟩).property)) hr₀_not_I
      · simp only [hx, ↓reduceDIte, hy] at hxy
        by_cases hnx : x ∈ G.neighborFinset v₀
        · simp only [hnx, ↓reduceDIte] at hxy
          exact absurd (hS₁_sub_I (hxy.symm ▸ (e₁ ⟨x, hnx⟩).property)) hr₀_not_I
        · simp only [hnx, ↓reduceDIte] at hxy
          exact absurd (Finset.sdiff_subset (hxy.symm ▸ (e₂ ⟨x, by simp [hx, hnx]⟩).property)) hr₀_not_I
      · simp only [hx, ↓reduceDIte, hy] at hxy
        by_cases hnx : x ∈ G.neighborFinset v₀ <;> by_cases hny : y ∈ G.neighborFinset v₀
        · simp only [hnx, hny, ↓reduceDIte] at hxy
          exact congrArg Subtype.val (e₁.injective (Subtype.ext hxy))
        · simp only [hnx, hny, ↓reduceDIte] at hxy
          have hmem1 : (e₁ ⟨x, hnx⟩).val ∈ S₁ := (e₁ ⟨x, hnx⟩).property
          have hmem2 : (e₂ ⟨y, by simp [hy, hny]⟩).val ∈ I \ S₁ := (e₂ ⟨y, by simp [hy, hny]⟩).property
          exact absurd (hxy ▸ hmem1) (Finset.mem_sdiff.mp hmem2).2
        · simp only [hnx, hny, ↓reduceDIte] at hxy
          have hmem1 : (e₁ ⟨y, hny⟩).val ∈ S₁ := (e₁ ⟨y, hny⟩).property
          have hmem2 : (e₂ ⟨x, by simp [hx, hnx]⟩).val ∈ I \ S₁ := (e₂ ⟨x, by simp [hx, hnx]⟩).property
          exact absurd (hxy.symm ▸ hmem1) (Finset.mem_sdiff.mp hmem2).2
        · simp only [hnx, hny, ↓reduceDIte] at hxy
          exact congrArg Subtype.val (e₂.injective (Subtype.ext hxy))
    refine isContained_iff_exists_le_comap.mpr ⟨⟨f, hf_inj⟩, fun x y hxy => ?_⟩
    change Cᶜ.Adj (f x) (f y)
    rw [compl_adj]
    refine ⟨hf_inj.ne (G.ne_of_adj hxy), ?_⟩
    dsimp only [f]
    by_cases hx : x = v₀
    · have hy : y ≠ v₀ := hx ▸ (G.ne_of_adj hxy).symm
      have hny : y ∈ G.neighborFinset v₀ := (mem_neighborFinset G v₀ y).mpr (hx ▸ hxy)
      rw [dif_pos hx, dif_neg hy, dif_pos hny]
      have hmem := hS₁sub (e₁ ⟨y, hny⟩).property
      exact fun had => (Finset.mem_sdiff.mp hmem).2 ((mem_neighborFinset C r₀ _).mpr had)
    · by_cases hy : y = v₀
      · have hnx : x ∈ G.neighborFinset v₀ := (mem_neighborFinset G v₀ x).mpr (hy ▸ hxy.symm)
        rw [dif_neg hx, dif_pos hnx, dif_pos hy]
        have hmem := hS₁sub (e₁ ⟨x, hnx⟩).property
        exact fun had => (Finset.mem_sdiff.mp hmem).2 ((mem_neighborFinset C r₀ _).mpr had.symm)
      · simp only [hx, hy, ↓reduceDIte]
        have hxI : (if hnx : x ∈ G.neighborFinset v₀ then (e₁ ⟨x, hnx⟩).val
            else (e₂ ⟨x, by simp [hx, hnx]⟩).val) ∈ I := by
          split_ifs with hnx
          · exact hS₁_sub_I (e₁ ⟨x, hnx⟩).property
          · exact Finset.sdiff_subset (e₂ ⟨x, by simp [hx, hnx]⟩).property
        have hyI : (if hny : y ∈ G.neighborFinset v₀ then (e₁ ⟨y, hny⟩).val
            else (e₂ ⟨y, by simp [hy, hny]⟩).val) ∈ I := by
          split_ifs with hny
          · exact hS₁_sub_I (e₁ ⟨y, hny⟩).property
          · exact Finset.sdiff_subset (e₂ ⟨y, by simp [hy, hny]⟩).property
        exact hI _ hxI _ hyI

private lemma embed_no2cov_high_delta {n : ℕ} (G : SimpleGraph (Fin n))
    (he : G.edgeSet.ncard ≤ 2 * n + 1) (hn : 100 ≤ n)
    (C : SimpleGraph (Fin (2 * n - 1))) (hc : C.CliqueFree 3)
    (hno2 : ∀ u v : Fin (2 * n - 1), (C.neighborSet u ∪ C.neighborSet v).ncard < n)
    (u₀ : Fin (2 * n - 1)) (hd : 19 * n < 25 * (C.neighborSet u₀).ncard) :
    G.IsContained Cᶜ := by
  classical
  let I : Finset (Fin (2 * n - 1)) := C.neighborFinset u₀
  let R : Finset (Fin (2 * n - 1)) := Iᶜ
  have hIcard : I.card = (C.neighborSet u₀).ncard := by
    rw [← Set.ncard_coe_finset]; simp [I]
  by_cases hbig : n ≤ I.card
  · exact embed_of_indepSet G C I (fun a ha b hb had =>
      hc _ (is3Clique_triple_iff.mpr ⟨(mem_neighborFinset C u₀ a).mp ha,
        (mem_neighborFinset C u₀ b).mp hb, had⟩)) hbig
  push_neg at hbig
  have hdegR : ∀ x : Fin (2 * n - 1), (C.neighborFinset x ∩ R).card ≤ n - 1 - I.card := by
    intro x
    have hdisj : Disjoint (C.neighborFinset x ∩ R) I :=
      Disjoint.mono_left Finset.inter_subset_right disjoint_compl_left
    have hsub : (C.neighborFinset x ∩ R) ∪ I ⊆ C.neighborFinset u₀ ∪ C.neighborFinset x := by
      intro w hw
      simp only [Finset.mem_union, Finset.mem_inter, I] at hw ⊢
      rcases hw with ⟨hx, _⟩ | hu
      · exact Or.inr hx
      · exact Or.inl hu
    have hcard_un : (C.neighborFinset u₀ ∪ C.neighborFinset x).card < n := by
      have := hno2 u₀ x
      rw [← Set.ncard_coe_finset]
      simpa using this
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega
  -- Order Fin n by decreasing degree in G
  let ord : List (Fin n) := (Finset.univ.toList).mergeSort (fun a b => G.degree b ≤ G.degree a)
  have hperm : ord.Perm (Finset.univ.toList) := List.mergeSort_perm _ _
  have hnodup : ord.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hlen : ord.length = n := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ, Fintype.card_fin]
  have hsorted : ord.Pairwise (fun a b => G.degree b ≤ G.degree a) := by
    have hp := List.pairwise_mergeSort (le := fun a b => decide (G.degree b ≤ G.degree a))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact le_trans h2 h1)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      (Finset.univ.toList)
    exact hp.imp fun h => of_decide_eq_true h
  let v : Fin n → Fin n := fun i => ord.get (i.cast hlen.symm)
  have hv_inj : Function.Injective v := fun i j hij => by
    have := hnodup.get_inj_iff.mp hij
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hv_anti : ∀ i j : Fin n, i ≤ j → G.degree (v j) ≤ G.degree (v i) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_get.mp hsorted) _ _ hlt
  have hsum_deg : ∑ i : Fin n, G.degree (v i) ≤ 4 * n + 2 := by
    have hbij : Function.Bijective v := (Fintype.bijective_iff_injective_and_card v).mpr ⟨hv_inj, rfl⟩
    calc ∑ i : Fin n, G.degree (v i)
        = ∑ x : Fin n, G.degree x := Fintype.sum_equiv (Equiv.ofBijective v hbij) _ _ (fun _ => rfl)
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
      _ = 2 * G.edgeSet.ncard := by rw [← Set.ncard_coe_finset]; simp
      _ ≤ 4 * n + 2 := by omega
  have hdeg_bound : ∀ k : Fin n, (k.val + 1) * G.degree (v k) ≤ 4 * n + 2 := by
    intro k
    calc (k.val + 1) * G.degree (v k)
        = ∑ _i ∈ Finset.univ.filter (· ≤ k), G.degree (v k) := by
          rw [Finset.sum_const, smul_eq_mul]
          congr 1
          have : (Finset.univ.filter (fun i : Fin n => i ≤ k)) = Finset.Iic k := by
            ext i; simp
          rw [this, Fin.card_Iic]
      _ ≤ ∑ i ∈ Finset.univ.filter (· ≤ k), G.degree (v i) :=
          Finset.sum_le_sum fun i hi => hv_anti i k (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin n, G.degree (v i) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ ≤ 4 * n + 2 := hsum_deg
  -- Map first I.card vertices injectively into I
  let eI : Fin I.card ≃ {y : Fin (2 * n - 1) // y ∈ I} :=
    Fintype.equivOfCardEq (by simp)
  -- Build greedy embedding on first t vertices for all t with I.card ≤ t ≤ n
  have greedy : ∀ t : ℕ, I.card ≤ t → ∀ (hhi : t ≤ n),
      ∃ f : Fin t → Fin (2 * n - 1), Function.Injective f ∧
        (∀ i : Fin t, i.val < I.card → f i ∈ I) ∧
        (∀ i : Fin t, I.card ≤ i.val → f i ∈ R) ∧
        (∀ i j : Fin t, G.Adj (v ⟨i.val, lt_of_lt_of_le i.isLt hhi⟩) (v ⟨j.val, lt_of_lt_of_le j.isLt hhi⟩) → ¬ C.Adj (f i) (f j)) := by
    intro t hlo hhi
    induction t with
    | zero =>
      exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ t ih =>
      by_cases hbase : t < I.card
      · have hleI : t + 1 ≤ I.card := hbase
        refine ⟨fun i => (eI ⟨i.val, lt_of_lt_of_le i.isLt hleI⟩).val, ?_, ?_, ?_, ?_⟩
        · intro i j hij
          exact Fin.ext (by simpa using congrArg Fin.val (eI.injective (Subtype.ext hij)))
        · intro i _; exact (eI ⟨i.val, lt_of_lt_of_le i.isLt hleI⟩).property
        · intro i hi; omega
        · intro i j _ had
          exact hc _ (is3Clique_triple_iff.mpr
            ⟨(mem_neighborFinset C u₀ _).mp (eI ⟨i.val, lt_of_lt_of_le i.isLt hleI⟩).property,
             (mem_neighborFinset C u₀ _).mp (eI ⟨j.val, lt_of_lt_of_le j.isLt hleI⟩).property, had⟩)
      · push_neg at hbase
        obtain ⟨f, hfinj, hfI, hfR, hfadj⟩ := ih hbase (by omega)
        let usedR : Finset (Fin (2 * n - 1)) :=
          (Finset.univ.filter fun i : Fin t => I.card ≤ i.val).image f
        let tk : Fin n := ⟨t, by omega⟩
        let vk : Fin n := v tk
        let forb : Finset (Fin (2 * n - 1)) :=
          (Finset.univ.filter fun i : Fin t => G.Adj (v ⟨i.val, by omega⟩) vk).biUnion
            (fun i => C.neighborFinset (f i) ∩ R)
        have husedR_card : usedR.card ≤ t - I.card := by
          calc usedR.card
              ≤ (Finset.univ.filter fun i : Fin t => I.card ≤ i.val).card := Finset.card_image_le
            _ ≤ t - I.card := by
                have hbij : (Finset.univ.filter fun i : Fin t => I.card ≤ i.val) =
                    (Finset.Ico I.card t).attach.image (fun x => ⟨x.val, (Finset.mem_Ico.mp x.property).2⟩) := by
                  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                    Finset.mem_attach, Finset.mem_Ico, Subtype.exists]
                  constructor
                  · intro hi; exact ⟨i.val, ⟨hi, i.isLt⟩, rfl⟩
                  · rintro ⟨a, ⟨ha, _⟩, rfl⟩; exact ha
                rw [hbij]
                calc _ ≤ (Finset.Ico I.card t).attach.card := Finset.card_image_le
                  _ = (Finset.Ico I.card t).card := Finset.card_attach
                  _ = t - I.card := Nat.card_Ico I.card t
        have hforb_deg : (Finset.univ.filter fun i : Fin t => G.Adj (v ⟨i.val, by omega⟩) vk).card ≤
            G.degree vk := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hinj : Function.Injective (fun i : Fin t => v ⟨i.val, by omega⟩) :=
            fun i j hij => Fin.ext (by simpa using congrArg Fin.val (hv_inj hij))
          calc (Finset.univ.filter fun i : Fin t => G.Adj (v ⟨i.val, by omega⟩) vk).card
              = ((Finset.univ.filter fun i : Fin t => G.Adj (v ⟨i.val, by omega⟩) vk).image
                  (fun i : Fin t => v ⟨i.val, by omega⟩)).card :=
                (Finset.card_image_of_injective _ hinj).symm
            _ ≤ (G.neighborFinset vk).card := Finset.card_le_card fun w hw => by
                simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hw
                obtain ⟨i, hi, rfl⟩ := hw
                exact (mem_neighborFinset G vk _).mpr hi.symm
        have hforb_card : forb.card ≤ G.degree vk * (n - 1 - I.card) := by
          calc forb.card
              ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin t => G.Adj (v ⟨i.val, by omega⟩) vk),
                  (C.neighborFinset (f i) ∩ R).card := Finset.card_biUnion_le
            _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin t => G.Adj (v ⟨i.val, by omega⟩) vk),
                  (n - 1 - I.card) := Finset.sum_le_sum fun i _ => hdegR (f i)
            _ = (Finset.univ.filter fun i : Fin t => G.Adj (v ⟨i.val, by omega⟩) vk).card *
                  (n - 1 - I.card) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ G.degree vk * (n - 1 - I.card) := Nat.mul_le_mul_right _ hforb_deg
        have hdb := hdeg_bound tk
        have hroom : usedR.card + forb.card < R.card := by
          have hRcard : R.card = 2 * n - 1 - I.card := by
            have := Finset.card_compl I; simp only [Fintype.card_fin] at this; exact this
          have hI_lo : 19 * n < 25 * I.card := by simpa [hIcard] using hd
          have hd5 : G.degree vk ≤ 5 := by
            have hdb' : (t + 1) * G.degree vk ≤ 4 * n + 2 := hdb
            nlinarith
          by_cases h5 : G.degree vk = 5
          · have hk5 : 5 * (t + 1) ≤ 4 * n + 2 := by
              have hdb' : (t + 1) * G.degree vk ≤ 4 * n + 2 := hdb
              rw [h5, mul_comm] at hdb'; exact hdb'
            have hm5 : forb.card ≤ 5 * (n - 1 - I.card) := by simpa [h5] using hforb_card
            omega
          · have hd4 : G.degree vk ≤ 4 := by omega
            have hm4 : forb.card ≤ 4 * (n - 1 - I.card) := le_trans hforb_card (Nat.mul_le_mul_right _ hd4)
            omega
        have hne : (R \ (usedR ∪ forb)).Nonempty := by
          apply Finset.card_pos.mp
          have hle := Finset.card_union_le usedR forb
          have hsubR : usedR ∪ forb ⊆ R := by
            intro w hw
            simp only [Finset.mem_union] at hw
            rcases hw with hw | hw
            · simp only [usedR, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hw
              obtain ⟨i, hi, rfl⟩ := hw; exact hfR i hi
            · simp only [forb, Finset.mem_biUnion, Finset.mem_inter] at hw
              obtain ⟨_, _, _, hR⟩ := hw; exact hR
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsubR]
          omega
        obtain ⟨w, hw⟩ := hne
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hw
        obtain ⟨hwR, hw_not_used, hw_not_forb⟩ := hw
        let f' : Fin (t + 1) → Fin (2 * n - 1) := Fin.snoc f w
        have hf'_inj : Function.Injective f' := by
          intro i j hij
          revert hij
          refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
          · intro _; rfl
          · intro hij; exfalso
            simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at hij
            by_cases hj : j'.val < I.card
            · exact (Finset.mem_compl.mp hwR) (hij.symm ▸ hfI j' hj)
            · push_neg at hj
              exact hw_not_used (Finset.mem_image.mpr ⟨j', by simp [hj], hij.symm⟩)
          · intro hij; exfalso
            simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at hij
            by_cases hi : i'.val < I.card
            · exact (Finset.mem_compl.mp hwR) (hij ▸ hfI i' hi)
            · push_neg at hi
              exact hw_not_used (Finset.mem_image.mpr ⟨i', by simp [hi], hij⟩)
          · intro hij
            simp only [f', Fin.snoc_castSucc] at hij
            exact congrArg Fin.castSucc (hfinj hij)
        refine ⟨f', hf'_inj, ?_, ?_, ?_⟩
        · intro i hi
          revert hi
          refine Fin.lastCases (fun h => by simp at h; omega) (fun i' h => ?_) i
          simp only [f', Fin.snoc_castSucc]; exact hfI i' h
        · intro i hi
          revert hi
          refine Fin.lastCases (fun _ => by simpa [f'] using hwR) (fun i' h => ?_) i
          simp only [f', Fin.snoc_castSucc]; exact hfR i' h
        · intro i j hadj
          revert hadj
          refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
          · intro _; exact fun h => C.loopless.irrefl _ h
          · intro hadj; simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at hadj ⊢
            intro hC
            exact hw_not_forb (Finset.mem_biUnion.mpr ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩,
              Finset.mem_inter.mpr ⟨(mem_neighborFinset C _ _).mpr hC.symm, hwR⟩⟩)
          · intro hadj; simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at hadj ⊢
            intro hC
            exact hw_not_forb (Finset.mem_biUnion.mpr ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩,
              Finset.mem_inter.mpr ⟨(mem_neighborFinset C _ _).mpr hC, hwR⟩⟩)
          · intro hadj; simp only [f', Fin.snoc_castSucc] at hadj ⊢
            exact hfadj i' j' hadj
  obtain ⟨f, hfinj, _, _, hfadj⟩ := greedy n (le_of_lt hbig) le_rfl
  have hbij : Function.Bijective v := (Fintype.bijective_iff_injective_and_card v).mpr ⟨hv_inj, rfl⟩
  let ve : Fin n ≃ Fin n := Equiv.ofBijective v hbij
  refine isContained_iff_exists_le_comap.mpr
    ⟨⟨fun x => f (ve.symm x), hfinj.comp ve.symm.injective⟩, fun x y hxy => ?_⟩
  change Cᶜ.Adj (f (ve.symm x)) (f (ve.symm y))
  rw [compl_adj]
  refine ⟨(hfinj.comp ve.symm.injective).ne (G.ne_of_adj hxy), hfadj (ve.symm x) (ve.symm y) ?_⟩
  change G.Adj (ve (ve.symm x)) (ve (ve.symm y))
  simpa using hxy

-- ============================================================================
-- Section 2: Discrete secant bound & finite-product Efron–Stein / Chebyshev
-- ============================================================================

private lemma discrete_secant (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (d : ℕ) :
    1 - (1 - β) ^ d ≤ (1 - (1 - β) ^ 2) + (1 - β) ^ 2 * β * ((d : ℝ) - 2) := by
  have h1m : 0 ≤ 1 - β := by linarith
  have h1m_le : 1 - β ≤ 1 := by linarith
  match d with
  | 0 => simp only [pow_zero, Nat.cast_zero]; nlinarith [sq_nonneg β]
  | 1 => simp only [pow_one, Nat.cast_one]; nlinarith [sq_nonneg β]
  | 2 => push_cast; ring_nf; exact le_rfl
  | d + 3 =>
    have ih := discrete_secant β hβ0 hβ1 (d + 2)
    have hpow : (1 - β) ^ (d + 2) ≤ (1 - β) ^ 2 :=
      pow_le_pow_of_le_one h1m h1m_le (by omega)
    have hstep : (1 - (1 - β) ^ (d + 3)) - (1 - (1 - β) ^ (d + 2)) = (1 - β) ^ (d + 2) * β := by ring
    push_cast at ih ⊢
    nlinarith

private lemma prod_weight_sum_one {α : Type*} [Fintype α] (p : α → ℝ) (hp_sum : ∑ a : α, p a = 1) :
    ∀ r : ℕ, ∑ c : Fin r → α, ∏ j : Fin r, p (c j) = 1
  | 0 => by simp
  | r + 1 => by
    let e : (α × (Fin r → α)) ≃ (Fin (r + 1) → α) :=
      { toFun := fun ⟨a, c⟩ => Fin.cons a c
        invFun := fun c => (c 0, fun j => c j.succ)
        left_inv := fun ⟨a, c⟩ => by ext <;> simp
        right_inv := fun c => by ext i; exact Fin.cases (by simp) (by simp) i }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type]
    have hsplit : ∀ a : α, ∑ c : Fin r → α, ∏ j : Fin (r + 1), p ((Fin.cons a c : Fin (r + 1) → α) j) =
        p a * ∑ c : Fin r → α, ∏ j : Fin r, p (c j) := by
      intro a
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Fin.prod_univ_succ]; simp
    simp_rw [hsplit, prod_weight_sum_one p hp_sum r, mul_one, hp_sum]

private lemma efron_stein_var {α : Type*} [Fintype α] (p : α → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp_sum : ∑ a : α, p a = 1) :
    ∀ (r : ℕ) (f : (Fin r → α) → ℝ) (w : Fin r → ℝ),
      (∀ j, 0 ≤ w j) →
      (∀ c j a, |f (Function.update c j a) - f c| ≤ w j) →
      (∑ c : Fin r → α, (∏ j : Fin r, p (c j)) *
        (f c - ∑ c' : Fin r → α, (∏ j : Fin r, p (c' j)) * f c') ^ 2) ≤
      ∑ j : Fin r, (w j) ^ 2
  | 0, f, w, _, _ => by
    have hconst : ∀ c : Fin 0 → α, f c = f Fin.elim0 := fun c => congrArg f (Subsingleton.elim _ _)
    simp [hconst]
  | r + 1, f, w, hw0, hdiff => by
    let e : (α × (Fin r → α)) ≃ (Fin (r + 1) → α) :=
      { toFun := fun ⟨a, c⟩ => Fin.cons a c
        invFun := fun c => (c 0, fun j => c j.succ)
        left_inv := fun ⟨a, c⟩ => by ext <;> simp
        right_inv := fun c => by ext i; exact Fin.cases (by simp) (by simp) i }
    let μ' : (Fin r → α) → ℝ := fun c => ∏ j : Fin r, p (c j)
    have hμ'0 : ∀ c, 0 ≤ μ' c := fun c => Finset.prod_nonneg fun j _ => hp0 (c j)
    have hμ'_sum : ∑ c : Fin r → α, μ' c = 1 := prod_weight_sum_one p hp_sum r
    let g : α → ℝ := fun a => ∑ c : Fin r → α, μ' c * f (Fin.cons a c)
    let E : ℝ := ∑ a : α, p a * g a
    have hE_eq : ∑ c : Fin (r + 1) → α, (∏ j : Fin (r + 1), p (c j)) * f c = E := by
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
      simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type, E, g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, μ']; ring
    have hvar_split :
        ∑ c : Fin (r + 1) → α, (∏ j : Fin (r + 1), p (c j)) * (f c - E) ^ 2 =
        (∑ a : α, p a * ∑ c : Fin r → α, μ' c * (f (Fin.cons a c) - g a) ^ 2) +
        (∑ a : α, p a * (g a - E) ^ 2) := by
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
      simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_add]
      congr 1
      have hinner : ∑ c : Fin r → α, μ' c * (f (Fin.cons a c) - E) ^ 2 =
          (∑ c : Fin r → α, μ' c * (f (Fin.cons a c) - g a) ^ 2) + (g a - E) ^ 2 := by
        have hcross : ∑ c : Fin r → α, μ' c * (f (Fin.cons a c) - g a) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ'_sum, one_mul, g, sub_self]
        calc ∑ c : Fin r → α, μ' c * (f (Fin.cons a c) - E) ^ 2
            = ∑ c : Fin r → α, (μ' c * (f (Fin.cons a c) - g a) ^ 2 +
                2 * (g a - E) * (μ' c * (f (Fin.cons a c) - g a)) +
                μ' c * (g a - E) ^ 2) :=
              Finset.sum_congr rfl fun c _ => by ring
          _ = (∑ c : Fin r → α, μ' c * (f (Fin.cons a c) - g a) ^ 2) +
                2 * (g a - E) * (∑ c : Fin r → α, μ' c * (f (Fin.cons a c) - g a)) +
                (∑ c : Fin r → α, μ' c) * (g a - E) ^ 2 := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          _ = (∑ c : Fin r → α, μ' c * (f (Fin.cons a c) - g a) ^ 2) + (g a - E) ^ 2 := by
              rw [hcross, hμ'_sum]; ring
      have hpart : ∑ c : Fin r → α, (∏ j : Fin (r + 1), p ((Fin.cons a c : Fin (r + 1) → α) j)) *
            (f (Fin.cons a c) - E) ^ 2 =
          p a * ∑ c : Fin r → α, μ' c * (f (Fin.cons a c) - E) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, μ']; ring
      change (∑ c : Fin r → α, (∏ j : Fin (r + 1), p ((Fin.cons a c : Fin (r + 1) → α) j)) *
            (f (Fin.cons a c) - E) ^ 2) = _
      rw [hpart, hinner]
    rw [hE_eq, hvar_split, Fin.sum_univ_succ]
    have h1 : ∑ a : α, p a * ∑ c : Fin r → α, μ' c * (f (Fin.cons a c) - g a) ^ 2 ≤
        ∑ j : Fin r, (w j.succ) ^ 2 := by
      calc ∑ a : α, p a * ∑ c : Fin r → α, μ' c * (f (Fin.cons a c) - g a) ^ 2
          ≤ ∑ a : α, p a * ∑ j : Fin r, (w j.succ) ^ 2 :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
              (efron_stein_var p hp0 hp_sum r (fun c => f (Fin.cons a c)) (fun j => w j.succ)
                (fun j => hw0 j.succ)
                (fun c j b => by
                  have hupd : (Fin.cons a (Function.update c j b) : Fin (r + 1) → α) =
                      Function.update (Fin.cons a c : Fin (r + 1) → α) j.succ b := by
                    ext i; refine Fin.cases ?_ (fun i' => ?_) i
                    · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
                    · by_cases hi : i' = j <;> simp [hi, Fin.succ_inj]
                  rw [hupd]; exact hdiff (Fin.cons a c) j.succ b)) (hp0 a)
        _ = (∑ a : α, p a) * ∑ j : Fin r, (w j.succ) ^ 2 := by rw [← Finset.sum_mul]
        _ = ∑ j : Fin r, (w j.succ) ^ 2 := by rw [hp_sum, one_mul]
    have hg_diff : ∀ a b : α, |g a - g b| ≤ w 0 := by
      intro a b
      have hsub : g a - g b = ∑ c : Fin r → α, μ' c * (f (Fin.cons a c) - f (Fin.cons b c)) := by
        simp_rw [g, mul_sub, Finset.sum_sub_distrib]
      rw [hsub]
      calc |∑ c : Fin r → α, μ' c * (f (Fin.cons a c) - f (Fin.cons b c))|
          ≤ ∑ c : Fin r → α, |μ' c * (f (Fin.cons a c) - f (Fin.cons b c))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ c : Fin r → α, μ' c * |f (Fin.cons a c) - f (Fin.cons b c)| :=
            Finset.sum_congr rfl fun c _ => by rw [abs_mul, abs_of_nonneg (hμ'0 c)]
        _ ≤ ∑ c : Fin r → α, μ' c * w 0 :=
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (by
              have hupd : (Fin.cons a c : Fin (r + 1) → α) =
                  Function.update (Fin.cons b c : Fin (r + 1) → α) 0 a := by
                ext i; exact Fin.cases (by simp) (by simp) i
              rw [hupd]; exact hdiff (Fin.cons b c) 0 a) (hμ'0 c)
        _ = (∑ c : Fin r → α, μ' c) * w 0 := by rw [← Finset.sum_mul]
        _ = w 0 := by rw [hμ'_sum, one_mul]
    have h2 : ∑ a : α, p a * (g a - E) ^ 2 ≤ (w 0) ^ 2 := by
      have hbd : ∀ a : α, |g a - E| ≤ w 0 := fun a => by
        have hsub : g a - E = ∑ b : α, p b * (g a - g b) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul, E]
        rw [hsub]
        calc |∑ b : α, p b * (g a - g b)|
            ≤ ∑ b : α, |p b * (g a - g b)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ b : α, p b * |g a - g b| :=
              Finset.sum_congr rfl fun b _ => by rw [abs_mul, abs_of_nonneg (hp0 b)]
          _ ≤ ∑ b : α, p b * w 0 :=
              Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hg_diff a b) (hp0 b)
          _ = w 0 := by rw [← Finset.sum_mul, hp_sum, one_mul]
      calc ∑ a : α, p a * (g a - E) ^ 2
          ≤ ∑ a : α, p a * (w 0) ^ 2 :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
              (by rw [← sq_abs (g a - E)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd a) 2) (hp0 a)
        _ = (w 0) ^ 2 := by rw [← Finset.sum_mul, hp_sum, one_mul]
    linarith

private lemma chebyshev_prod_upper {α : Type*} [Fintype α] {r : ℕ} (p : α → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp_sum : ∑ a : α, p a = 1)
    (f : (Fin r → α) → ℝ) (w : Fin r → ℝ) (hw0 : ∀ j, 0 ≤ w j)
    (hdiff : ∀ c j a, |f (Function.update c j a) - f c| ≤ w j)
    (t : ℝ) (ht : 0 < t) :
    t ^ 2 * ∑ c ∈ Finset.univ.filter (fun c =>
      (∑ c' : Fin r → α, (∏ j : Fin r, p (c' j)) * f c') + t ≤ f c),
      (∏ j : Fin r, p (c j)) ≤ ∑ j : Fin r, (w j) ^ 2 := by
  set E := ∑ c' : Fin r → α, (∏ j : Fin r, p (c' j)) * f c'
  calc t ^ 2 * ∑ c ∈ Finset.univ.filter (fun c => E + t ≤ f c), (∏ j : Fin r, p (c j))
      = ∑ c ∈ Finset.univ.filter (fun c => E + t ≤ f c), (∏ j : Fin r, p (c j)) * t ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
    _ ≤ ∑ c ∈ Finset.univ.filter (fun c => E + t ≤ f c), (∏ j : Fin r, p (c j)) * (f c - E) ^ 2 :=
        Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
          (by have := (Finset.mem_filter.mp hc).2; nlinarith)
          (Finset.prod_nonneg fun j _ => hp0 (c j))
    _ ≤ ∑ c : Fin r → α, (∏ j : Fin r, p (c j)) * (f c - E) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun c =>
          mul_nonneg (Finset.prod_nonneg fun j _ => hp0 (c j)) (sq_nonneg _)
    _ ≤ ∑ j : Fin r, (w j) ^ 2 := efron_stein_var p hp0 hp_sum r f w hw0 hdiff

private lemma chebyshev_prod_lower {α : Type*} [Fintype α] {r : ℕ} (p : α → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp_sum : ∑ a : α, p a = 1)
    (f : (Fin r → α) → ℝ) (w : Fin r → ℝ) (hw0 : ∀ j, 0 ≤ w j)
    (hdiff : ∀ c j a, |f (Function.update c j a) - f c| ≤ w j)
    (t : ℝ) (ht : 0 < t) :
    t ^ 2 * ∑ c ∈ Finset.univ.filter (fun c =>
      f c ≤ (∑ c' : Fin r → α, (∏ j : Fin r, p (c' j)) * f c') - t),
      (∏ j : Fin r, p (c j)) ≤ ∑ j : Fin r, (w j) ^ 2 := by
  have h := chebyshev_prod_upper p hp0 hp_sum (fun c => -f c) w hw0
    (fun c j a => by rw [show -f (Function.update c j a) - -f c = -(f (Function.update c j a) - f c) by ring, abs_neg]; exact hdiff c j a) t ht
  have heq : Finset.univ.filter (fun c =>
      (∑ c' : Fin r → α, (∏ j : Fin r, p (c' j)) * -f c') + t ≤ -f c) =
      Finset.univ.filter (fun c =>
      f c ≤ (∑ c' : Fin r → α, (∏ j : Fin r, p (c' j)) * f c') - t) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_neg, Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  rwa [heq] at h

private lemma sum_prod_indicator_eq {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (r : ℕ) (p : α → ℝ) (hsum : ∑ a : α, p a = 1)
      (mask : Fin r → Finset α),
      ∑ c : Fin r → α, (∏ j : Fin r, p (c j)) *
        (if ∀ j : Fin r, c j ∈ mask j then (1 : ℝ) else 0) =
      ∏ j : Fin r, ∑ a ∈ mask j, p a
  | 0, _, _, _ => by simp
  | r + 1, p, hsum, mask => by
    let e : (α × (Fin r → α)) ≃ (Fin (r + 1) → α) :=
      { toFun := fun ⟨a, c⟩ => Fin.cons a c
        invFun := fun c => (c 0, fun j => c j.succ)
        left_inv := fun ⟨a, c⟩ => by ext <;> simp
        right_inv := fun c => by ext i; exact Fin.cases (by simp) (by simp) i }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type]
    rw [Fin.prod_univ_succ]
    have hsplit : ∀ a : α,
        ∑ c : Fin r → α, (∏ j : Fin (r + 1), p ((Fin.cons a c : Fin (r + 1) → α) j)) *
          (if ∀ j : Fin (r + 1), (Fin.cons a c : Fin (r + 1) → α) j ∈ mask j then (1 : ℝ) else 0) =
        (if a ∈ mask 0 then p a else 0) * ∏ j : Fin r, ∑ b ∈ mask j.succ, p b := by
      intro a
      by_cases ha : a ∈ mask 0
      · rw [if_pos ha, ← sum_prod_indicator_eq r p hsum (fun j => mask j.succ), Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
        have hcond : (∀ j : Fin (r + 1), (Fin.cons a c : Fin (r + 1) → α) j ∈ mask j) ↔
            ∀ j : Fin r, c j ∈ mask j.succ :=
          ⟨fun h j => h j.succ, fun h j => Fin.cases ha h j⟩
        rw [if_congr hcond rfl rfl]; ring
      · rw [if_neg ha, zero_mul]
        refine Finset.sum_eq_zero fun c _ => ?_
        have hcond : ¬ ∀ j : Fin (r + 1), (Fin.cons a c : Fin (r + 1) → α) j ∈ mask j := fun h => ha (h 0)
        rw [if_neg hcond, mul_zero]
    calc ∑ a : α, ∑ c : Fin r → α,
            (∏ j : Fin (r + 1), p ((Fin.cons a c : Fin (r + 1) → α) j)) *
              (if ∀ j : Fin (r + 1), (Fin.cons a c : Fin (r + 1) → α) j ∈ mask j then (1 : ℝ) else 0)
        = ∑ a : α, (if a ∈ mask 0 then p a else 0) * ∏ j : Fin r, ∑ b ∈ mask j.succ, p b :=
          Finset.sum_congr rfl fun a _ => hsplit a
      _ = (∑ a : α, if a ∈ mask 0 then p a else 0) * ∏ j : Fin r, ∑ b ∈ mask j.succ, p b :=
          (Finset.sum_mul ..).symm
      _ = (∑ a ∈ mask 0, p a) * ∏ j : Fin r, ∑ b ∈ mask j.succ, p b := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]

private lemma indep_hit_expectation {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (p : α → ℝ) (hsum : ∑ a : α, p a = 1)
    (j₀ : Fin r) (yVal : α) (S : Finset (Fin r)) (hj₀ : j₀ ∉ S) (T : Finset α) :
    ∑ c : Fin r → α, (∏ j : Fin r, p (c j)) *
      (if c j₀ = yVal ∧ ∃ j ∈ S, c j ∈ T then (1 : ℝ) else 0) =
    p yVal * (1 - (1 - ∑ a ∈ T, p a) ^ S.card) := by
  let mAll : Fin r → Finset α := fun j => if j = j₀ then {yVal} else Finset.univ
  let mMiss : Fin r → Finset α := fun j =>
    if j = j₀ then {yVal} else if j ∈ S then Tᶜ else Finset.univ
  have hpoint : ∀ c : Fin r → α,
      (if c j₀ = yVal ∧ ∃ j ∈ S, c j ∈ T then (1 : ℝ) else 0) =
      (if ∀ j, c j ∈ mAll j then (1 : ℝ) else 0) -
      (if ∀ j, c j ∈ mMiss j then (1 : ℝ) else 0) := by
    intro c
    have h1 : (∀ j, c j ∈ mAll j) ↔ c j₀ = yVal := by
      constructor
      · intro h; simpa [mAll] using h j₀
      · intro h j; by_cases hj : j = j₀ <;> simp [mAll, hj, h]
    have h2 : (∀ j, c j ∈ mMiss j) ↔ c j₀ = yVal ∧ ∀ j ∈ S, c j ∉ T := by
      constructor
      · intro h
        refine ⟨by simpa [mMiss] using h j₀, fun j hj => ?_⟩
        have hne : j ≠ j₀ := fun e => hj₀ (e ▸ hj)
        simpa [mMiss, hne, hj] using h j
      · rintro ⟨hc0, hmiss⟩ j
        by_cases hj : j = j₀
        · simp [mMiss, hj, hc0]
        · by_cases hS : j ∈ S <;> simp [mMiss, hj, hS, hmiss]
    by_cases hc0 : c j₀ = yVal
    · by_cases hex : ∃ j ∈ S, c j ∈ T
      · have hnm : ¬ ∀ j ∈ S, c j ∉ T := fun h => by
          obtain ⟨j, hj, hT⟩ := hex; exact h j hj hT
        rw [if_pos ⟨hc0, hex⟩, if_pos (h1.mpr hc0), if_neg (fun h => hnm (h2.mp h).2)]; ring
      · have hm : ∀ j ∈ S, c j ∉ T := fun j hj hT => hex ⟨j, hj, hT⟩
        rw [if_neg (fun h => hex h.2), if_pos (h1.mpr hc0), if_pos (h2.mpr ⟨hc0, hm⟩)]; ring
    · simp [h1, h2, hc0]
  simp_rw [hpoint, mul_sub, Finset.sum_sub_distrib, sum_prod_indicator_eq r p hsum]
  have hp1 : ∏ j : Fin r, ∑ a ∈ mAll j, p a = p yVal := by
    rw [Finset.prod_eq_single j₀]
    · simp [mAll]
    · intro j _ hne; simp [mAll, hne, hsum]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have hp2 : ∏ j : Fin r, ∑ a ∈ mMiss j, p a = p yVal * (1 - ∑ a ∈ T, p a) ^ S.card := by
    have hf : ∀ j : Fin r, ∑ a ∈ mMiss j, p a =
        (if j = j₀ then p yVal else 1) * (if j ∈ S then 1 - ∑ a ∈ T, p a else 1) := by
      intro j
      by_cases hj : j = j₀
      · subst hj; simp [mMiss, hj₀]
      · by_cases hS : j ∈ S
        · have hcompl : ∑ a ∈ Tᶜ, p a = 1 - ∑ a ∈ T, p a := by
            have := Finset.sum_add_sum_compl T p; linarith
          simp [mMiss, hj, hS, hcompl]
        · simp [mMiss, hj, hS, hsum]
    simp_rw [hf, Finset.prod_mul_distrib]
    congr 1
    · simp
    · simp [Finset.filter_mem_eq_inter]
  rw [hp1, hp2]; ring

-- ============================================================================
-- Section 3: Weighted tree shattering
-- ============================================================================

open scoped Classical in
private lemma tree_shatter {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (wt : V → ℕ) (hwt : ∀ v, 1 ≤ wt v)
    (M : ℕ) (hM : 1 ≤ M) :
    ∃ W : Finset V, W.card * (M + 1) ≤ ∑ v : V, wt v ∧
      ∀ K : (T.induce (Wᶜ : Set V)).ConnectedComponent,
        ∑ v ∈ Finset.univ.filter (fun v : V => ∃ hv : v ∈ (Wᶜ : Set V),
          (T.induce (Wᶜ : Set V)).connectedComponentMk ⟨v, hv⟩ = K), wt v ≤ M := by
  classical
  -- Induct on Fintype.card V
  have main : ∀ k : ℕ, ∀ {U : Type} [Fintype U] [DecidableEq U],
      Fintype.card U ≤ k →
      ∀ (H : SimpleGraph U) (hH : H.IsTree) (w : U → ℕ), (∀ u, 1 ≤ w u) →
      ∃ W : Finset U, W.card * (M + 1) ≤ ∑ u : U, w u ∧
        ∀ K : (H.induce (Wᶜ : Set U)).ConnectedComponent,
          ∑ u ∈ Finset.univ.filter (fun u : U => ∃ hu : u ∈ (Wᶜ : Set U),
            (H.induce (Wᶜ : Set U)).connectedComponentMk ⟨u, hu⟩ = K), w u ≤ M := by
    intro k
    induction k with
    | zero =>
      intro U _ _ hk H hH _ _
      exact absurd (Fintype.card_pos_iff.mpr hH.isConnected.nonempty) (by omega)
    | succ k ih =>
      intro U _ _ hk H hH w hw
      by_cases hsmall : ∑ u : U, w u ≤ M
      · refine ⟨∅, by simp, fun K => ?_⟩
        calc _ ≤ ∑ u : U, w u := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ ≤ M := hsmall
      push_neg at hsmall
      obtain ⟨r⟩ := hH.isConnected.nonempty
      -- Unique path from r to each u
      let pathOf : ∀ u : U, H.Walk r u := fun u => (hH.existsUnique_path r u).choose
      have hpath_is : ∀ u : U, (pathOf u).IsPath := fun u => (hH.existsUnique_path r u).choose_spec.1
      have hpath_uniq : ∀ u (p : H.Walk r u), p.IsPath → p = pathOf u :=
        fun u p hp => (hH.existsUnique_path r u).choose_spec.2 p hp
      let desc : U → Finset U := fun x => Finset.univ.filter (fun y => x ∈ (pathOf y).support)
      let wSub : U → ℕ := fun x => ∑ y ∈ desc x, w y
      have hr_heavy : M + 1 ≤ wSub r := by
        have hdesc_r : desc r = Finset.univ := by
          ext y; simp [desc, SimpleGraph.Walk.start_mem_support]
        simpa [wSub, hdesc_r] using hsmall
      -- Pick heavy vertex x maximizing path length from r
      let heavy : Finset U := Finset.univ.filter (fun x => M + 1 ≤ wSub x)
      have hheavy_ne : heavy.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_heavy⟩⟩
      obtain ⟨x, hx_heavy, hx_max⟩ := Finset.exists_max_image heavy (fun z => (pathOf z).length) hheavy_ne
      have hx_w : M + 1 ≤ wSub x := (Finset.mem_filter.mp hx_heavy).2
      -- Key fact: if x ∈ (pathOf y).support, then takeUntil x = pathOf x
      have hprefix : ∀ y : U, x ∈ (pathOf y).support →
          ∀ z ∈ (pathOf x).support, z ∈ (pathOf y).support := by
        intro y hxy z hzx
        have heq : (pathOf y).takeUntil x hxy = pathOf x :=
          hpath_uniq x _ ((hpath_is y).takeUntil hxy)
        rw [← heq] at hzx
        exact SimpleGraph.Walk.support_takeUntil_subset (pathOf y) hxy hzx
      -- Key fact: if y ∈ desc x and H.Adj y z and z ∉ desc x, then y = x
      have hdesc_edge : ∀ y z : U, y ∈ desc x → H.Adj y z → z ∉ desc x → y = x := by
        intro y z hy had hz
        simp only [desc, Finset.mem_filter, Finset.mem_univ, true_and] at hy hz
        by_contra hyne
        by_cases hzm : z ∈ (pathOf y).support
        · have heq := hpath_uniq z _ ((hpath_is y).takeUntil hzm)
          -- Split pathOf y at z: x cannot be in dropUntil (else length contradiction? no, y-z is an edge!)
          have hlen_drop : ((pathOf y).dropUntil z hzm).length = 1 := by
            have hd := (hpath_is y).dropUntil hzm
            have h1 := hH.isAcyclic.path_unique ⟨(pathOf y).dropUntil z hzm, hd⟩
              ⟨SimpleGraph.Walk.cons had.symm .nil, SimpleGraph.Walk.IsPath.cons (by simp) (by simp [had.ne.symm])⟩
            simpa using congrArg (fun p => p.val.length) h1
          have hx_in : x ∈ ((pathOf y).takeUntil z hzm).support ∨
              x ∈ ((pathOf y).dropUntil z hzm).support := by
            rw [← SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.take_spec (pathOf y) hzm]
            exact hy
          rcases hx_in with h1 | h2
          · rw [heq] at h1; exact hz h1
          · have hdp := hH.isAcyclic.path_unique ⟨(pathOf y).dropUntil z hzm, (hpath_is y).dropUntil hzm⟩
              ⟨SimpleGraph.Walk.cons had.symm .nil, by simp [had.ne.symm]⟩
            have hdp_eq : (pathOf y).dropUntil z hzm = SimpleGraph.Walk.cons had.symm .nil :=
              congrArg Subtype.val hdp
            have : x ∈ (SimpleGraph.Walk.cons had.symm .nil).support := hdp_eq ▸ h2
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at this
            rcases this with rfl | rfl
            · exact hz (SimpleGraph.Walk.end_mem_support _)
            · exact hyne rfl
        · have hnew : ((pathOf y).concat had).IsPath := (hpath_is y).concat hzm had
          have heq := hpath_uniq z _ hnew
          apply hz
          rw [← heq, SimpleGraph.Walk.support_concat]
          exact List.mem_append_left _ hy
      -- Every vertex in desc x \ {x} belongs to a child subtree of weight ≤ M
      have hchild_bound : ∀ K : (H.induce (({x} : Finset U)ᶜ : Set U)).ConnectedComponent,
          ∀ y₀ : U, ∀ hy₀ : y₀ ∈ (({x} : Finset U)ᶜ : Set U), y₀ ∈ desc x →
          (H.induce (({x} : Finset U)ᶜ : Set U)).connectedComponentMk ⟨y₀, hy₀⟩ = K →
          ∑ u ∈ Finset.univ.filter (fun u : U => ∃ hu : u ∈ (({x} : Finset U)ᶜ : Set U),
            (H.induce (({x} : Finset U)ᶜ : Set U)).connectedComponentMk ⟨u, hu⟩ = K), w u ≤ M := by
        intro K y₀ hy₀ hy₀_desc hK₀
        simp only [desc, Finset.mem_filter, Finset.mem_univ, true_and] at hy₀_desc
        have hy₀_ne : y₀ ≠ x := by simpa using hy₀
        let dp := (pathOf y₀).dropUntil x hy₀_desc
        cases hdp : dp with
        | nil => exact absurd rfl hy₀_ne.symm
        | @cons _ c _ had_xc rest =>
          have hhc : c ∈ (pathOf y₀).support := by
            have := SimpleGraph.Walk.support_dropUntil_subset (pathOf y₀) hy₀_desc
            apply this; simp [dp, hdp]
          have hc_desc : c ∈ desc x := by
            simp only [desc, Finset.mem_filter, Finset.mem_univ, true_and]
            have h1 := SimpleGraph.Walk.take_spec (pathOf y₀) hy₀_desc
            have hsub := hpath_uniq c _ ((hpath_is y₀).takeUntil hhc)
            have hlen_c : (pathOf c).length = (pathOf x).length + 1 := by
              have hcat : ((pathOf x).concat had_xc).IsPath := by
                have hpx := hpath_uniq x _ ((hpath_is y₀).takeUntil hy₀_desc)
                have hno : c ∉ (pathOf x).support := by
                  intro hcx
                  have hnd := ((hpath_is y₀).support_nodup)
                  have heq_y : pathOf y₀ = ((pathOf y₀).takeUntil x hy₀_desc).append dp :=
                    (SimpleGraph.Walk.take_spec _ _).symm
                  rw [hpx, hdp] at heq_y
                  rw [heq_y, SimpleGraph.Walk.support_append] at hnd
                  have hc_mem_tail : c ∈ rest.support := SimpleGraph.Walk.start_mem_support _
                  have := List.nodup_append.mp hnd
                  exact this.2.2 c hcx c (by simpa [SimpleGraph.Walk.support_cons] using hc_mem_tail) rfl
                exact (hpath_is x).concat hno had_xc
              have hpc := hpath_uniq c _ hcat
              rw [← hpc, SimpleGraph.Walk.length_concat]
            have hcx_in : x ∈ ((pathOf x).concat had_xc).support := by
              rw [SimpleGraph.Walk.support_concat]
              exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
            have hcat_p : ((pathOf x).concat had_xc).IsPath := by
              have hpx := hpath_uniq x _ ((hpath_is y₀).takeUntil hy₀_desc)
              have hno : c ∉ (pathOf x).support := by
                intro hcx
                have hnd := (hpath_is y₀).support_nodup
                have heq_y : pathOf y₀ = ((pathOf y₀).takeUntil x hy₀_desc).append dp :=
                  (SimpleGraph.Walk.take_spec _ _).symm
                rw [hpx, hdp] at heq_y
                rw [heq_y, SimpleGraph.Walk.support_append] at hnd
                exact (List.nodup_append.mp hnd).2.2 c hcx c
                  (by simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.start_mem_support]) rfl
              exact (hpath_is x).concat hno had_xc
            rw [← hpath_uniq c _ hcat_p]
            exact hcx_in
          have hc_len : (pathOf x).length < (pathOf c).length := by
            have hpx := hpath_uniq x _ ((hpath_is y₀).takeUntil hy₀_desc)
            have hno : c ∉ (pathOf x).support := by
              intro hcx
              have hnd := (hpath_is y₀).support_nodup
              have heq_y : pathOf y₀ = ((pathOf y₀).takeUntil x hy₀_desc).append dp :=
                (SimpleGraph.Walk.take_spec _ _).symm
              rw [hpx, hdp] at heq_y
              rw [heq_y, SimpleGraph.Walk.support_append] at hnd
              exact (List.nodup_append.mp hnd).2.2 c hcx c
                (by simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.start_mem_support]) rfl
            have hpc := hpath_uniq c _ ((hpath_is x).concat hno had_xc)
            rw [← hpc, SimpleGraph.Walk.length_concat]; omega
          have hc_light : wSub c ≤ M := by
            by_contra hgt; push_neg at hgt
            have hmem : c ∈ heavy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            have hle := hx_max c hmem
            omega
          -- Every vertex in component K lies in desc c!
          have hy₀_c : y₀ ∈ desc c := by
            simp only [desc, Finset.mem_filter, Finset.mem_univ, true_and]; exact hhc
          have hsub_c : Finset.univ.filter (fun u : U => ∃ hu : u ∈ (({x} : Finset U)ᶜ : Set U),
              (H.induce (({x} : Finset U)ᶜ : Set U)).connectedComponentMk ⟨u, hu⟩ = K) ⊆ desc c := by
            intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            obtain ⟨hu_in, hKu⟩ := hu
            have hreach : (H.induce (({x} : Finset U)ᶜ : Set U)).Reachable ⟨y₀, hy₀⟩ ⟨u, hu_in⟩ :=
              SimpleGraph.ConnectedComponent.exact (hK₀.trans hKu.symm)
            obtain ⟨q⟩ := hreach
            have hwalk_desc : ∀ {a b : (({x} : Finset U)ᶜ : Set U)},
                (H.induce (({x} : Finset U)ᶜ : Set U)).Walk a b → a.val ∈ desc c → b.val ∈ desc c := by
              intro a b q' ha
              induction q' with
              | nil => exact ha
              | @cons a₁ a₂ b₁ had' _ ihq =>
                apply ihq
                have hne_a1 : a₁.val ≠ x := by simpa using a₁.property
                have hne_a2 : a₂.val ≠ x := by simpa using a₂.property
                -- Check a₂.val ∈ desc c using same edge lemma applied to c!
                by_contra hnotc
                simp only [desc, Finset.mem_filter, Finset.mem_univ, true_and] at ha hnotc
                have hadH : H.Adj a₁.val a₂.val := had'
                have hsame : a₁.val = c := by
                  -- Apply hdesc_edge logic to c
                  by_contra ha1_ne
                  by_cases hm : a₂.val ∈ (pathOf a₁.val).support
                  · have hdp' := hH.isAcyclic.path_unique ⟨(pathOf a₁.val).dropUntil a₂.val hm,
                      (hpath_is a₁.val).dropUntil hm⟩
                      ⟨SimpleGraph.Walk.cons hadH.symm .nil, by simp [hadH.ne.symm]⟩
                    have hdp'_eq : (pathOf a₁.val).dropUntil a₂.val hm = SimpleGraph.Walk.cons hadH.symm .nil :=
                      congrArg Subtype.val hdp'
                    have hcx_in : c ∈ ((pathOf a₁.val).takeUntil a₂.val hm).support ∨
                        c ∈ ((pathOf a₁.val).dropUntil a₂.val hm).support := by
                      rw [← SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.take_spec (pathOf a₁.val) hm]
                      exact ha
                    rcases hcx_in with hL | hR
                    · rw [hpath_uniq a₂.val _ ((hpath_is a₁.val).takeUntil hm)] at hL
                      exact hnotc hL
                    · have : c ∈ (SimpleGraph.Walk.cons hadH.symm .nil).support := hdp'_eq ▸ hR
                      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                        List.mem_cons, List.not_mem_nil, or_false] at this
                      rcases this with rfl | rfl
                      · exact hnotc (SimpleGraph.Walk.end_mem_support _)
                      · exact ha1_ne rfl
                  · have heq' := hpath_uniq a₂.val _ ((hpath_is a₁.val).concat hm hadH)
                    apply hnotc; rw [← heq', SimpleGraph.Walk.support_concat]
                    exact List.mem_append_left _ ha
                -- If a₁ = c and a₂ ≠ x, a₂ cannot escape desc x since a₁ ≠ x, and can't drop to x since a₂ ≠ x
                rw [hsame] at hadH
                have hpx_c : x ∈ (pathOf c).support := (Finset.mem_filter.mp hc_desc).2
                have hdp_c : (pathOf c).dropUntil x hpx_c = SimpleGraph.Walk.cons had_xc .nil := by
                  have h1' := hH.isAcyclic.path_unique ⟨(pathOf c).dropUntil x hpx_c, (hpath_is c).dropUntil hpx_c⟩
                    ⟨SimpleGraph.Walk.cons had_xc .nil, by simp [had_xc.ne]⟩
                  exact congrArg Subtype.val h1'
                by_cases hm : a₂.val ∈ (pathOf c).support
                · have hdp' := hH.isAcyclic.path_unique ⟨(pathOf c).dropUntil a₂.val hm, (hpath_is c).dropUntil hm⟩
                    ⟨SimpleGraph.Walk.cons hadH.symm .nil, by simp [hadH.ne.symm]⟩
                  have hlen1 : ((pathOf c).takeUntil a₂.val hm).length + 1 = (pathOf c).length := by
                    have h := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec (pathOf c) hm)
                    rw [SimpleGraph.Walk.length_append, congrArg (fun p => p.val.length) hdp'] at h
                    simpa using h
                  have hlen2 : ((pathOf c).takeUntil x hpx_c).length + 1 = (pathOf c).length := by
                    have h := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec (pathOf c) hpx_c)
                    rw [SimpleGraph.Walk.length_append, hdp_c] at h
                    simpa using h
                  have hgv : ∀ {u v w : U} (p : H.Walk u v) (q : H.Walk v w), (p.append q).getVert p.length = v := by
                    intro u v w p q; induction p with | nil => simp | cons _ _ ih => exact ih q
                  have hgx : (pathOf c).getVert ((pathOf c).length - 1) = x := by
                    have hlen_eq : (pathOf c).length - 1 = ((pathOf c).takeUntil x hpx_c).length := by omega
                    rw [hlen_eq]
                    exact (congrArg (fun w : H.Walk r c => w.getVert ((pathOf c).takeUntil x hpx_c).length)
                      (SimpleGraph.Walk.take_spec (pathOf c) hpx_c).symm).trans (hgv _ _)
                  have hga : (pathOf c).getVert ((pathOf c).length - 1) = a₂.val := by
                    have hlen_eq : (pathOf c).length - 1 = ((pathOf c).takeUntil a₂.val hm).length := by omega
                    rw [hlen_eq]
                    exact (congrArg (fun w : H.Walk r c => w.getVert ((pathOf c).takeUntil a₂.val hm).length)
                      (SimpleGraph.Walk.take_spec (pathOf c) hm).symm).trans (hgv _ _)
                  exact absurd (hga.symm.trans hgx) hne_a2
                · have heq' := hpath_uniq a₂.val _ ((hpath_is c).concat hm hadH)
                  apply hnotc; rw [← heq', SimpleGraph.Walk.support_concat]
                  exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
            exact hwalk_desc q hy₀_c
          exact le_trans (Finset.sum_le_sum_of_subset hsub_c) hc_light
      -- Case split on whether x = r
      by_cases hxr : x = r
      · subst hxr
        refine ⟨{x}, by simpa [wSub, show desc x = Finset.univ by ext y; simp [desc, SimpleGraph.Walk.start_mem_support]] using hsmall,
          fun K => ?_⟩
        obtain ⟨⟨y₀, hy₀⟩, hK₀⟩ := K.nonempty_supp
        have hy₀_d : y₀ ∈ desc x := by simp [desc, SimpleGraph.Walk.start_mem_support]
        exact hchild_bound K y₀ hy₀ hy₀_d hK₀
      · -- Recurse on the induced tree U' := (desc x)ᶜ
        let S : Set U := (desc x : Set U)ᶜ
        have hrS : r ∈ S := by
          simp only [S, Set.mem_compl_iff, Finset.mem_coe, desc, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hxr'
          have hpr : pathOf r = .nil := (hpath_uniq r .nil (by simp)).symm
          rw [hpr] at hxr'
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hxr'
          exact hxr hxr'
        have hS_conn : (H.induce S).Connected := by
          haveI : Nonempty S := ⟨⟨r, hrS⟩⟩
          refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
          have reach_r : ∀ y (hy : y ∈ S), (H.induce S).Reachable ⟨r, hrS⟩ ⟨y, hy⟩ := by
            intro y hy
            have hall_S : ∀ z ∈ (pathOf y).support, z ∈ S := by
              intro z hz hz_d
              simp only [S, Set.mem_compl_iff, Finset.mem_coe, desc, Finset.mem_filter,
                Finset.mem_univ, true_and] at hy hz_d
              have heq := hpath_uniq z _ ((hpath_is y).takeUntil hz)
              rw [← heq] at hz_d
              exact hy (SimpleGraph.Walk.support_takeUntil_subset _ hz hz_d)
            exact ⟨(pathOf y).induce S hall_S⟩
          exact (reach_r u hu).symm.trans (reach_r v hv)
        have hS_tree : (H.induce S).IsTree := ⟨hS_conn, hH.isAcyclic.induce S⟩
        have hcard_lt : Fintype.card S ≤ k := by
          have hx_not_S : x ∉ S := by simp [S, desc, SimpleGraph.Walk.end_mem_support]
          have hlt : Fintype.card S < Fintype.card U := by
            have hcS : Fintype.card S = Fintype.card U - (desc x).card := by
              rw [show Fintype.card S = Fintype.card {u : U // u ∉ desc x} from
                  Fintype.card_congr (Equiv.subtypeEquivRight fun u => by simp [S]),
                Fintype.card_subtype_compl,
                show Fintype.card {u : U // u ∈ desc x} = (desc x).card from Fintype.card_coe _]
            have hx_in : x ∈ desc x := by simp [desc, SimpleGraph.Walk.end_mem_support]
            have hpos : 0 < (desc x).card := Finset.card_pos.mpr ⟨x, hx_in⟩
            rw [hcS]; exact Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨r⟩) hpos
          omega
        obtain ⟨W', hW'_card, hW'_comp⟩ := ih hcard_lt (H.induce S) hS_tree (fun u => w u.val) (fun u => hw u.val)
        let W : Finset U := insert x (W'.image Subtype.val)
        have hx_not_img : x ∉ W'.image Subtype.val := by
          simp only [Finset.mem_image, not_exists, not_and]
          intro u _ hu; exact u.property (hu ▸ by simp [desc, SimpleGraph.Walk.end_mem_support])
        have hW_card : W.card = W'.card + 1 := by
          rw [Finset.card_insert_of_notMem hx_not_img, Finset.card_image_of_injective _ Subtype.val_injective]
        have hsum_split : (∑ u : S, w u.val) + wSub x = ∑ u : U, w u := by
          have h1 : ∑ u : S, w u.val = ∑ u ∈ (desc x)ᶜ, w u := by
            rw [← Finset.sum_coe_sort ((desc x)ᶜ) w]
            exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun u => by simp [S]) _ _ (fun _ => rfl)
          simpa [wSub, h1] using Finset.sum_compl_add_sum (desc x) w
        refine ⟨W, ?_, ?_⟩
        · rw [hW_card]; nlinarith
        · intro K
          obtain ⟨⟨y₀, hy₀⟩, hK₀⟩ := K.nonempty_supp
          by_cases hy₀_d : y₀ ∈ desc x
          · -- Whole component K lies inside desc x \ {x}, hence inside a single component of H - x
            have hy₀_x : y₀ ∈ (({x} : Finset U)ᶜ : Set U) := by
              simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_singleton]
              exact fun e => hy₀ (by simp [W, e])
            let Kx := (H.induce (({x} : Finset U)ᶜ : Set U)).connectedComponentMk ⟨y₀, hy₀_x⟩
            have hsub : Finset.univ.filter (fun u : U => ∃ hu : u ∈ (Wᶜ : Set U),
                (H.induce (Wᶜ : Set U)).connectedComponentMk ⟨u, hu⟩ = K) ⊆
                Finset.univ.filter (fun u : U => ∃ hu : u ∈ (({x} : Finset U)ᶜ : Set U),
                (H.induce (({x} : Finset U)ᶜ : Set U)).connectedComponentMk ⟨u, hu⟩ = Kx) := by
              intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
              obtain ⟨hu_in, hKu⟩ := hu
              have hu_x : u ∈ (({x} : Finset U)ᶜ : Set U) := by
                simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_singleton]
                exact fun e => hu_in (by simp [W, e])
              refine ⟨hu_x, ?_⟩
              obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact (hK₀.trans hKu.symm)
              refine SimpleGraph.ConnectedComponent.sound ?_
              let ι : (H.induce (Wᶜ : Set U)) →g (H.induce (({x} : Finset U)ᶜ : Set U)) :=
                ⟨fun z => ⟨z.val, by
                  have hz := z.property
                  simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_singleton]
                  exact fun e => hz (by simp [W, e])⟩, fun h => h⟩
              have hqmap : (H.induce (({x} : Finset U)ᶜ : Set U)).Walk ⟨u, hu_x⟩ ⟨y₀, hy₀_x⟩ :=
                q.reverse.map ι
              exact ⟨hqmap⟩
            exact le_trans (Finset.sum_le_sum_of_subset hsub) (hchild_bound Kx y₀ hy₀_x hy₀_d rfl)
          · -- Whole component K lies inside S \ W'
            have hy₀_S : y₀ ∈ S := hy₀_d
            have hy₀_W' : (⟨y₀, hy₀_S⟩ : S) ∈ (W'ᶜ : Set S) := by
              intro hm; apply hy₀; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨y₀, hy₀_S⟩, hm, rfl⟩)
            let KS := ((H.induce S).induce (W'ᶜ : Set S)).connectedComponentMk ⟨⟨y₀, hy₀_S⟩, hy₀_W'⟩
            have hsub : Finset.univ.filter (fun u : U => ∃ hu : u ∈ (Wᶜ : Set U),
                (H.induce (Wᶜ : Set U)).connectedComponentMk ⟨u, hu⟩ = K) ⊆
                (Finset.univ.filter (fun v : S => ∃ hv : v ∈ (W'ᶜ : Set S),
                  ((H.induce S).induce (W'ᶜ : Set S)).connectedComponentMk ⟨v, hv⟩ = KS)).image Subtype.val := by
              intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
              obtain ⟨hu_in, hKu⟩ := hu
              obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact (hK₀.trans hKu.symm)
              have hstay : ∀ {a b : (Wᶜ : Set U)}, (H.induce (Wᶜ : Set U)).Walk a b →
                  a.val ∈ S → b.val ∈ S ∧
                  ∀ (hb : b.val ∈ S), (⟨b.val, hb⟩ : S) ∈ (W'ᶜ : Set S) := by
                intro a b q' ha
                induction q' with
                | nil =>
                  rename_i v₀
                  refine ⟨ha, fun hb hm => ?_⟩
                  exact v₀.property
                    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨v₀.val, hb⟩, hm, rfl⟩))
                | @cons a₁ a₂ b₁ had' _ ihq =>
                  have ha₂_S : a₂.val ∈ S := by
                    intro hm
                    have h1 : a₂.val = x := hdesc_edge a₂.val a₁.val hm had'.symm ha
                    exact a₂.property (by simp [W, h1])
                  exact ihq ha₂_S
              have ⟨hu_S, hu_W'⟩ := hstay q hy₀_S
              have hu_w' := hu_W' hu_S
              refine Finset.mem_image.mpr ⟨⟨u, hu_S⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨hu_w', ?_⟩
              -- Convert walk q to walk in (H.induce S).induce W'ᶜ
              have hmap : ∀ {a b : (Wᶜ : Set U)} (q' : (H.induce (Wᶜ : Set U)).Walk a b)
                  (ha : a.val ∈ S) (hb : b.val ∈ S),
                  ((H.induce S).induce (W'ᶜ : Set S)).Reachable
                    ⟨⟨a.val, ha⟩, fun hm => a.property (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨a.val, ha⟩, hm, rfl⟩))⟩
                    ⟨⟨b.val, hb⟩, fun hm => b.property (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨b.val, hb⟩, hm, rfl⟩))⟩ := by
                intro a b q'
                induction q' with
                | nil => intro ha hb; exact Reachable.refl _
                | @cons a₁ a₂ b₁ had' _ ihq =>
                  intro ha hb
                  have ha₂_S : a₂.val ∈ S := fun hm =>
                    a₂.property (by simp [W, hdesc_edge a₂.val a₁.val hm had'.symm ha])
                  have hstep : ((H.induce S).induce (W'ᶜ : Set S)).Adj
                      ⟨⟨a₁.val, ha⟩, fun hm => a₁.property (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨a₁.val, ha⟩, hm, rfl⟩))⟩
                      ⟨⟨a₂.val, ha₂_S⟩, fun hm => a₂.property (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨a₂.val, ha₂_S⟩, hm, rfl⟩))⟩ := had'
                  exact hstep.reachable.trans (ihq ha₂_S hb)
              exact (SimpleGraph.ConnectedComponent.sound (hmap q hy₀_S hu_S)).symm
            calc ∑ u ∈ Finset.univ.filter (fun u : U => ∃ hu : u ∈ (Wᶜ : Set U),
                    (H.induce (Wᶜ : Set U)).connectedComponentMk ⟨u, hu⟩ = K), w u
                ≤ ∑ u ∈ (Finset.univ.filter (fun v : S => ∃ hv : v ∈ (W'ᶜ : Set S),
                    ((H.induce S).induce (W'ᶜ : Set S)).connectedComponentMk ⟨v, hv⟩ = KS)).image Subtype.val, w u :=
                  Finset.sum_le_sum_of_subset hsub
              _ = ∑ v ∈ Finset.univ.filter (fun v : S => ∃ hv : v ∈ (W'ᶜ : Set S),
                    ((H.induce S).induce (W'ᶜ : Set S)).connectedComponentMk ⟨v, hv⟩ = KS), w v.val :=
                  Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)
              _ ≤ M := hW'_comp KS
  exact main (Fintype.card V) le_rfl T hT wt hwt

-- ============================================================================
-- Section 4: Greedy bucketing & Universal Two-Clique Half-Graph Hall Lemma
-- ============================================================================

private lemma greedy_buckets {d : ℕ} (hd : 0 < d) (b : Fin d → ℝ) (hb0 : ∀ j, 0 ≤ b j)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ (B : ℕ) (lo hi : Fin B → Fin d),
      0 < B ∧
      (∀ m : Fin B, lo m ≤ hi m) ∧
      (∀ j : Fin d, ∃! m : Fin B, lo m ≤ j ∧ j ≤ hi m) ∧
      (∀ m : Fin B, lo m = hi m ∨ ∑ j ∈ Finset.univ.filter (fun j => lo m ≤ j ∧ j ≤ hi m), b j ≤ cap) ∧
      (∀ m₁ m₂ : Fin B, m₁ < m₂ → hi m₁ < lo m₂) ∧
      (B : ℝ) * cap ≤ 2 * (∑ j : Fin d, b j) + cap := by
  classical
  let wI : ℕ × ℕ → ℝ := fun p =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin d => p.1 ≤ j.val ∧ j.val ≤ p.2), b j
  have hwI_nn : ∀ p, 0 ≤ wI p := fun p => Finset.sum_nonneg fun j _ => hb0 j
  have hbuild : ∀ k : ℕ, 1 ≤ k → k ≤ d →
      ∃ rev : List (ℕ × ℕ),
        rev ≠ [] ∧
        rev.Pairwise (fun p q => q.2 < p.1) ∧
        (∀ p ∈ rev, p.1 ≤ p.2 ∧ p.2 < k) ∧
        (∀ cur rest, rev = cur :: rest → cur.2 + 1 = k) ∧
        (∀ p ∈ rev, p.1 = p.2 ∨ wI p ≤ cap) ∧
        (∀ j : Fin d, j.val < k → ∃! p ∈ rev, p.1 ≤ j.val ∧ j.val ≤ p.2) ∧
        rev.IsChain (fun q p => cap < wI p + wI q) := by
    intro k hk1 hkd
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h0 : k = 0
      · subst h0
        refine ⟨[(0, 0)], by simp, by simp, by simp, ?_, by simp, ?_, by simp⟩
        · intro cur rest h; simp only [List.cons.injEq] at h; rw [← h.1]
        · intro j hj
          refine ⟨(0, 0), ⟨by simp, by omega⟩, fun p ⟨hp, _⟩ => by simpa using hp⟩
      · have hk_ge1 : 1 ≤ k := by omega
        obtain ⟨rev, hne, hpw, hbd, hhead, hsm, hcov, hch⟩ := ih hk_ge1 (by omega)
        cases rev with
        | nil => exact absurd rfl hne
        | cons cur rest =>
          have hcur_eq : cur.2 + 1 = k := hhead cur rest rfl
          have hcur_le : cur.1 ≤ cur.2 := (hbd cur (List.mem_cons_self ..)).1
          have hpw_c := List.pairwise_cons.mp hpw
          have hrest_lt : ∀ p ∈ rest, p.1 ≤ p.2 ∧ p.2 < cur.1 := fun p hp =>
            ⟨(hbd p (List.mem_cons_of_mem _ hp)).1, hpw_c.1 p hp⟩
          have hrest_cov : ∀ j : Fin d, j.val < cur.1 → ∃! p ∈ rest, p.1 ≤ j.val ∧ j.val ≤ p.2 := by
            intro j hj
            obtain ⟨p, ⟨hp, hpb⟩, huniq⟩ := hcov j (by omega)
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · omega
            · refine ⟨p, ⟨hp, hpb⟩, fun q ⟨hq, hqb⟩ => huniq q ⟨List.mem_cons_of_mem _ hq, hqb⟩⟩
          have hlt_k : k < d := by omega
          by_cases hfit : wI cur + b ⟨k, hlt_k⟩ ≤ cap
          · have hset : Finset.univ.filter (fun j : Fin d => cur.1 ≤ j.val ∧ j.val ≤ k) =
                insert ⟨k, hlt_k⟩ (Finset.univ.filter (fun j : Fin d => cur.1 ≤ j.val ∧ j.val ≤ cur.2)) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
              omega
            have hw_new : wI (cur.1, k) = wI cur + b ⟨k, hlt_k⟩ := by
              dsimp only [wI]
              rw [hset, Finset.sum_insert (by simp; omega), add_comm]
            refine ⟨(cur.1, k) :: rest, by simp,
              List.pairwise_cons.mpr ⟨fun p hp => (hrest_lt p hp).2, hpw_c.2⟩,
              ?_, ?_, ?_, ?_, ?_⟩
            · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
              · exact ⟨by omega, by omega⟩
              · have := hrest_lt p hp; exact ⟨this.1, by omega⟩
            · intro c r h; simp only [List.cons.injEq] at h; rw [← h.1]
            · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
              · exact Or.inr (hw_new ▸ hfit)
              · exact hsm p (List.mem_cons_of_mem _ hp)
            · intro j hj
              by_cases hj' : j.val < cur.1
              · obtain ⟨p, ⟨hp, hpb⟩, hu⟩ := hrest_cov j hj'
                refine ⟨p, ⟨List.mem_cons_of_mem _ hp, hpb⟩, fun q ⟨hq, hqb⟩ => ?_⟩
                rcases List.mem_cons.mp hq with rfl | hq
                · omega
                · exact hu q ⟨hq, hqb⟩
              · refine ⟨(cur.1, k), ⟨List.mem_cons_self .., by omega⟩, fun q ⟨hq, hqb⟩ => ?_⟩
                rcases List.mem_cons.mp hq with rfl | hq
                · rfl
                · have := hrest_lt q hq; omega
            · cases rest with
              | nil => simp
              | cons p ps =>
                simp only [List.isChain_cons_cons] at hch ⊢
                exact ⟨by linarith [hch.1, hw_new, hb0 ⟨k, hlt_k⟩], hch.2⟩
          · push_neg at hfit
            have hset_new : Finset.univ.filter (fun j : Fin d => k ≤ j.val ∧ j.val ≤ k) = {⟨k, hlt_k⟩} := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
              omega
            have hw_new : wI (k, k) = b ⟨k, hlt_k⟩ := by
              dsimp only [wI]; rw [hset_new, Finset.sum_singleton]
            refine ⟨(k, k) :: cur :: rest, by simp,
              List.pairwise_cons.mpr ⟨fun p hp => by
                rcases List.mem_cons.mp hp with rfl | hp
                · omega
                · have := hrest_lt p hp; omega, hpw⟩,
              ?_, ?_, ?_, ?_, ?_⟩
            · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
              · exact ⟨le_rfl, by omega⟩
              · have := hbd p hp; exact ⟨this.1, by omega⟩
            · intro c r h; simp only [List.cons.injEq] at h; rw [← h.1]
            · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
              · exact Or.inl rfl
              · exact hsm p hp
            · intro j hj
              by_cases hj' : j.val < k
              · obtain ⟨p, ⟨hp, hpb⟩, hu⟩ := hcov j hj'
                refine ⟨p, ⟨List.mem_cons_of_mem _ hp, hpb⟩, fun q ⟨hq, hqb⟩ => ?_⟩
                rcases List.mem_cons.mp hq with rfl | hq
                · omega
                · exact hu q ⟨hq, hqb⟩
              · refine ⟨(k, k), ⟨List.mem_cons_self .., by omega⟩, fun q ⟨hq, hqb⟩ => ?_⟩
                rcases List.mem_cons.mp hq with rfl | hq
                · rfl
                · have := hbd q hq; omega
            · exact List.isChain_cons_cons.mpr ⟨by linarith [hfit, hw_new], hch⟩
  obtain ⟨rev, hrev_ne, hrev_pw, hrev_bd, _, hrev_sm, hrev_cov, hrev_ch⟩ := hbuild d hd le_rfl
  let out : List (ℕ × ℕ) := rev.reverse
  have hout_ne : out ≠ [] := by simpa [out] using hrev_ne
  have hout_pw : out.Pairwise (fun p q => p.2 < q.1) := by
    rw [show out = rev.reverse from rfl, List.pairwise_reverse]; exact hrev_pw
  have hout_bd : ∀ p ∈ out, p.1 ≤ p.2 ∧ p.2 < d := fun p hp => hrev_bd p (List.mem_reverse.mp hp)
  have hout_sm : ∀ p ∈ out, p.1 = p.2 ∨ wI p ≤ cap := fun p hp => hrev_sm p (List.mem_reverse.mp hp)
  have hout_cov : ∀ j : Fin d, ∃! p ∈ out, p.1 ≤ j.val ∧ j.val ≤ p.2 := fun j => by
    obtain ⟨p, ⟨hp, hpb⟩, hu⟩ := hrev_cov j j.isLt
    exact ⟨p, ⟨List.mem_reverse.mpr hp, hpb⟩, fun q ⟨hq, hqb⟩ => hu q ⟨List.mem_reverse.mp hq, hqb⟩⟩
  have hout_ch : out.IsChain (fun p q => cap < wI p + wI q) := by
    rw [show out = rev.reverse from rfl, List.isChain_reverse]
    simpa [add_comm] using hrev_ch
  have hBpos : 0 < out.length := List.length_pos_of_ne_nil hout_ne
  let lo : Fin out.length → Fin d := fun m => ⟨(out.get m).1, by have := hout_bd (out.get m) (List.get_mem _ _); omega⟩
  let hi : Fin out.length → Fin d := fun m => ⟨(out.get m).2, (hout_bd (out.get m) (List.get_mem _ _)).2⟩
  have hnodup : out.Nodup := by
    refine List.nodup_iff_injective_get.mpr fun m₁ m₂ heq => ?_
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := (List.pairwise_iff_get.mp hout_pw) m₁ m₂ h
      have h2 := (hout_bd (out.get m₁) (List.get_mem _ _)).1
      have hf := congrArg Prod.fst heq; have hs := congrArg Prod.snd heq; omega
    · have h1 := (List.pairwise_iff_get.mp hout_pw) m₂ m₁ h
      have h2 := (hout_bd (out.get m₂) (List.get_mem _ _)).1
      have hf := congrArg Prod.fst heq; have hs := congrArg Prod.snd heq; omega
  refine ⟨out.length, lo, hi, hBpos, fun m => (hout_bd (out.get m) (List.get_mem _ _)).1, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨p, ⟨hp, hpb⟩, huniq⟩ := hout_cov j
    obtain ⟨m, rfl⟩ := List.mem_iff_get.mp hp
    refine ⟨m, hpb, fun m' hm' => ?_⟩
    exact hnodup.get_inj_iff.mp (huniq (out.get m') ⟨List.get_mem _ _, hm'⟩)
  · intro m
    exact (hout_sm (out.get m) (List.get_mem _ _)).imp (fun h => Fin.ext h) id
  · intro m₁ m₂ hlt
    exact (List.pairwise_iff_get.mp hout_pw) m₁ m₂ hlt
  · have hchain_bd : ∀ k : ℕ, ∀ l : List (ℕ × ℕ), l.length ≤ k →
        l.IsChain (fun p q => cap < wI p + wI q) →
        (l.length : ℝ) * cap ≤ 2 * (l.map wI).sum + cap := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro l hl hc
        match l with
        | [] => simp; linarith
        | [p] => simp; linarith [hwI_nn p]
        | p :: q :: rest =>
          simp only [List.isChain_cons_cons] at hc
          have hrest_ch : rest.IsChain (fun a b => cap < wI a + wI b) := by
            cases rest with
            | nil => simp
            | cons r rs => exact (List.isChain_cons_cons.mp hc.2).2
          have hlt : rest.length < k := by simp only [List.length_cons] at hl; omega
          have hih := ih rest.length hlt rest le_rfl hrest_ch
          simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one] at hih ⊢
          linarith only [hc.1, hih]
    have hsum_get : ∀ l : List (ℕ × ℕ), ∑ m : Fin l.length, wI (l.get m) = (l.map wI).sum := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        change ∑ m : Fin (t.length + 1), wI ((a :: t).get m) = _
        rw [Fin.sum_univ_succ]
        simpa [List.map_cons, List.sum_cons] using congrArg (wI a + ·) ih
    have hsum_out : (out.map wI).sum = ∑ j : Fin d, b j := by
      rw [← hsum_get out]
      have heq_f : ∀ m : Fin out.length, wI (out.get m) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin d => lo m ≤ j ∧ j ≤ hi m), b j :=
        fun _ => rfl
      simp_rw [heq_f]
      rw [← Finset.sum_biUnion]
      · congr 1; ext j; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        obtain ⟨p, ⟨hp, hpb⟩, _⟩ := hout_cov j
        obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hp
        exact ⟨k, hpb⟩
      · intro m₁ _ m₂ _ hne
        refine Finset.disjoint_filter.mpr fun j _ h1 h2 => ?_
        obtain ⟨_, _, hu⟩ := hout_cov j
        have := hnodup.get_inj_iff.mp (hu (out.get m₁) ⟨List.get_mem _ _, h1⟩ |>.trans
          (hu (out.get m₂) ⟨List.get_mem _ _, h2⟩).symm)
        exact hne this
    rw [← hsum_out]
    exact hchain_bd out.length out le_rfl hout_ch

set_option maxHeartbeats 3200000 in
private lemma universal_half_graph_hall {n : ℕ} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (he : G.edgeSet.ncard ≤ 2 * n + 1)
    (C : SimpleGraph (Fin (2 * n - 1)))
    (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ 1)
    (hn : (1 : ℝ) * n > 48 * ((16 * (Nat.ceil (16 / δ) : ℝ) / (δ / 20)) + 1) *
      ((Nat.ceil (16 / δ) : ℝ) ^ 3) / ((δ / 20) ^ 2) + 32 / δ + 10)
    (A S B : Finset (Fin (2 * n - 1)))
    (hAS : Disjoint A S) (hAB : Disjoint A B) (hSB : Disjoint S B)
    (hI1 : ∀ u ∈ A ∪ S, ∀ v ∈ A ∪ S, ¬ C.Adj u v)
    (hI2 : ∀ u ∈ S ∪ B, ∀ v ∈ S ∪ B, ¬ C.Adj u v)
    (htot : A.card + S.card + B.card = n)
    (d : ℕ) (hd : 0 < d)
    (aP bP : Fin d → Finset (Fin (2 * n - 1)))
    (ha_disj : ∀ i j, i ≠ j → Disjoint (aP i) (aP j))
    (ha_union : Finset.univ.biUnion aP = A)
    (hb_disj : ∀ i j, i ≠ j → Disjoint (bP i) (bP j))
    (hb_union : Finset.univ.biUnion bP = B)
    (hhalf : ∀ i j : Fin d, j < i → ∀ u ∈ aP i, ∀ v ∈ bP j, ¬ C.Adj u v)
    (hslack : ∀ i : Fin d,
      (((Finset.univ.filter (· ≤ i)).biUnion aP).card : ℝ) / n + δ ≤
      (1 - (B.card : ℝ) / n) *
        (1 - (((Finset.univ.filter (i ≤ ·)).biUnion bP).card : ℝ) / n) ^ 2) :
    G.IsContained Cᶜ := by
  classical
  have hn_pos : (0 : ℝ) < n := by
    have : (0 : ℝ) < 32 / δ := by positivity
    have : (0 : ℝ) < 48 * ((16 * (Nat.ceil (16 / δ) : ℝ) / (δ / 20)) + 1) *
        ((Nat.ceil (16 / δ) : ℝ) ^ 3) / ((δ / 20) ^ 2) := by positivity
    linarith
  have hn_nat_pos : 0 < n := by exact_mod_cast hn_pos
  set δ₀ : ℝ := δ / 20 with hδ₀_def
  have hδ₀_pos : 0 < δ₀ := by positivity
  -- Bucket B's parts with cap δ / 4
  let bWeight : Fin d → ℝ := fun j => ((bP j).card : ℝ) / n
  have hbWeight_nn : ∀ j, 0 ≤ bWeight j := fun j => by positivity
  have hbWeight_sum : ∑ j : Fin d, bWeight j = (B.card : ℝ) / n := by
    simp only [bWeight, ← Finset.sum_div]
    congr 1
    rw [← hb_union, Finset.card_biUnion (fun i _ j _ h => hb_disj i j h)]
    push_cast; rfl
  have hB_le_n : (B.card : ℝ) / n ≤ 1 := by
    rw [div_le_one hn_pos]; exact_mod_cast (by omega : B.card ≤ n)
  obtain ⟨numB, lo, hi, hnumB_pos, hlohi, hcov, hsm_or_one, hord, hnumB_bd⟩ :=
    greedy_buckets hd bWeight hbWeight_nn (δ / 4) (by positivity)
  have hnumB_le : (numB : ℝ) ≤ (Nat.ceil (16 / δ) : ℝ) := by
    have h1 : (numB : ℝ) * (δ / 4) ≤ 2 * 1 + δ / 4 := by
      rw [hbWeight_sum] at hnumB_bd; linarith
    have h2 : (numB : ℝ) ≤ 8 / δ + 1 := by
      have hmul : (numB : ℝ) * δ ≤ (8 / δ + 1) * δ := by
        have hδne : δ ≠ 0 := ne_of_gt hδ
        have : (8 / δ + 1) * δ = 8 + δ := by field_simp
        linarith only [h1, this]
      exact le_of_mul_le_mul_right hmul hδ
    have h3 : 8 / δ + 1 ≤ 16 / δ := by
      have h1 : (1 : ℝ) ≤ 8 / δ := (one_le_div hδ).mpr (by linarith only [hδ_le])
      have hsp : 16 / δ = 8 / δ + 8 / δ := by ring
      linarith only [h1, hsp]
    exact le_trans (le_trans h2 h3) (Nat.le_ceil _)
  set sMax : ℝ := (Nat.ceil (16 / δ) : ℝ)
  have hsMax_pos : 1 ≤ sMax := by
    have : (1 : ℝ) ≤ 16 / δ := (one_le_div hδ).mpr (by linarith only [hδ_le])
    exact le_trans this (Nat.le_ceil _)
  -- Define bucket sets Bset m and check partition of B
  let Bset : Fin numB → Finset (Fin (2 * n - 1)) :=
    fun m => (Finset.univ.filter fun j : Fin d => lo m ≤ j ∧ j ≤ hi m).biUnion bP
  have hBset_disj : ∀ m₁ m₂ : Fin numB, m₁ ≠ m₂ → Disjoint (Bset m₁) (Bset m₂) := by
    intro m₁ m₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Bset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    obtain ⟨j₁, hj₁, hvj1⟩ := hv1
    obtain ⟨j₂, hj₂, hvj2⟩ := hv2
    have hjeq : j₁ = j₂ := by
      by_contra hjne
      exact Finset.disjoint_left.mp (hb_disj j₁ j₂ hjne) hvj1 hvj2
    subst hjeq
    exact hne ((hcov j₁).unique hj₁ hj₂)
  have hBset_union : Finset.univ.biUnion Bset = B := by
    ext v
    simp only [Bset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hb_union, Finset.mem_biUnion]
    constructor
    · rintro ⟨_, j, _, hv⟩; exact ⟨j, Finset.mem_univ _, hv⟩
    · rintro ⟨j, _, hv⟩; obtain ⟨m, hm, _⟩ := hcov j; exact ⟨m, j, hm, hv⟩
  have hBset_card_sum : ∑ m : Fin numB, (Bset m).card = B.card := by
    rw [← Finset.card_biUnion (fun m₁ _ m₂ _ h => hBset_disj m₁ m₂ h), hBset_union]
  -- Check slack of S: S.card ≥ δ * n > 3 * δ₀ * n
  have hS_big : δ * n ≤ (S.card : ℝ) := by
    let hi_last : Fin d := ⟨d - 1, by omega⟩
    have hsl := hslack hi_last
    have hA_eq : ((Finset.univ.filter (· ≤ hi_last)).biUnion aP).card = A.card := by
      congr 1; rw [← ha_union]; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, hi_last, iff_true]
      have := j.isLt; omega
    rw [hA_eq] at hsl
    have hq_le : (1 - (B.card : ℝ) / n) *
        (1 - (((Finset.univ.filter (hi_last ≤ ·)).biUnion bP).card : ℝ) / n) ^ 2 ≤
        1 - (B.card : ℝ) / n := by
      have h1 : 0 ≤ 1 - (B.card : ℝ) / n := by linarith
      have h2 : 0 ≤ 1 - (((Finset.univ.filter (hi_last ≤ ·)).biUnion bP).card : ℝ) / n := by
        rw [sub_nonneg, div_le_one hn_pos]
        exact_mod_cast le_trans (Finset.card_le_card (by
          rw [← hb_union]; exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _)))
          (by omega : B.card ≤ n)
      have h3 : 1 - (((Finset.univ.filter (hi_last ≤ ·)).biUnion bP).card : ℝ) / n ≤ 1 := by
        have hnn : 0 ≤ (((Finset.univ.filter (hi_last ≤ ·)).biUnion bP).card : ℝ) / n := by positivity
        linarith only [hnn]
      have hsq : (1 - (((Finset.univ.filter (hi_last ≤ ·)).biUnion bP).card : ℝ) / n) ^ 2 ≤ 1 := by
        nlinarith only [h2, h3]
      nlinarith only [h1, hsq]
    have htotR : (A.card : ℝ) + (S.card : ℝ) + (B.card : ℝ) = n := by exact_mod_cast htot
    have h1 : (A.card : ℝ) / n + δ ≤ 1 - (B.card : ℝ) / n := le_trans hsl hq_le
    have hmul : ((A.card : ℝ) / n + δ) * n ≤ (1 - (B.card : ℝ) / n) * n :=
      mul_le_mul_of_nonneg_right h1 hn_pos.le
    have hL : ((A.card : ℝ) / n + δ) * n = (A.card : ℝ) + δ * n := by field_simp
    have hR : (1 - (B.card : ℝ) / n) * n = (n : ℝ) - (B.card : ℝ) := by field_simp
    rw [hL, hR] at hmul
    linarith only [hmul, htotR]
  -- Choose spanning tree T ≤ G and shatter T \ W with threshold M
  obtain ⟨T, hTG, hTtree⟩ := hconn.exists_isTree_le
  let NT : SimpleGraph (Fin n) := G \ T
  let wt : Fin n → ℕ := fun v => 1 + NT.degree v
  have hwt_pos : ∀ v : Fin n, 1 ≤ wt v := fun v => by simp [wt]
  have hT_edges : T.edgeSet.ncard + 1 = n := by
    have h := hTtree.card_edgeFinset
    have hTeq : T.edgeSet.ncard = T.edgeFinset.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
    rw [hTeq]; simpa [Fintype.card_fin] using h
  have hNT_edges : NT.edgeSet.ncard ≤ n + 2 := by
    have hsub : T.edgeSet ⊆ G.edgeSet := SimpleGraph.edgeSet_mono hTG
    have hdiff : NT.edgeSet = G.edgeSet \ T.edgeSet := SimpleGraph.edgeSet_sdiff G T
    have hnc : (G.edgeSet \ T.edgeSet).ncard + T.edgeSet.ncard = G.edgeSet.ncard :=
      Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
    rw [hdiff]; omega
  have hsum_NT_deg : ∑ v : Fin n, NT.degree v ≤ 2 * n + 4 := by
    have hsum : ∑ v : Fin n, NT.degree v = 2 * NT.edgeSet.ncard := by
      rw [NT.sum_degrees_eq_twice_card_edges]
      congr 1; rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
    omega
  have hsum_wt : ∑ v : Fin n, wt v ≤ 3 * n + 4 := by
    simp only [wt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  let M : ℕ := Nat.ceil (16 * sMax / δ₀)
  have hM_ge : 16 * sMax / δ₀ ≤ (M : ℝ) := Nat.le_ceil _
  have hM_pos : 1 ≤ M := by
    have : (1 : ℝ) ≤ 16 * sMax / δ₀ := by
      rw [one_le_div hδ₀_pos, hδ₀_def]; linarith only [hsMax_pos, hδ_le]
    exact_mod_cast le_trans this hM_ge
  obtain ⟨W, hW_bd, hW_comp⟩ := tree_shatter T hTtree wt hwt_pos M hM_pos
  have hW_le : (W.card : ℝ) ≤ (δ₀ / (4 * sMax)) * n := by
    have h1 : (W.card : ℝ) * ((M : ℝ) + 1) ≤ 3 * n + 4 := by
      have := le_trans hW_bd hsum_wt; exact_mod_cast this
    have h2 : 3 * (n : ℝ) + 4 ≤ 4 * n := by
      have hterm1 : (0 : ℝ) ≤ 48 * (16 * sMax / δ₀ + 1) * sMax ^ 3 / δ₀ ^ 2 := by positivity
      have hterm2 : (0 : ℝ) ≤ 32 / δ := by positivity
      have hn' := hn; rw [one_mul] at hn'
      have hn10 : (10 : ℝ) ≤ n := by linarith only [hn', hterm1, hterm2]
      linarith only [hn10]
    have h3 : 16 * sMax / δ₀ ≤ (M : ℝ) + 1 := by linarith only [hM_ge]
    have h4 : (W.card : ℝ) * (16 * sMax / δ₀) ≤ 4 * n :=
      le_trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)) (le_trans h1 h2)
    have h5 : (W.card : ℝ) * (4 * sMax) ≤ δ₀ * n := by
      have := mul_le_mul_of_nonneg_right h4 hδ₀_pos.le
      field_simp at this; linarith
    have h4s_pos : 0 < 4 * sMax := by positivity
    rw [show (δ₀ / (4 * sMax)) * n = (δ₀ * n) / (4 * sMax) by ring, le_div_iff₀ h4s_pos]
    exact h5
  -- Index connected components of T - W by Fin r
  let CC := (T.induce (Wᶜ : Set (Fin n))).ConnectedComponent
  let r : ℕ := Fintype.card CC
  let eCC : Fin r ≃ CC := Fintype.equivFin CC |>.symm
  let compOf : Fin r → Finset (Fin n) := fun j =>
    Finset.univ.filter (fun v : Fin n => ∃ hv : v ∈ (Wᶜ : Set (Fin n)),
      (T.induce (Wᶜ : Set (Fin n))).connectedComponentMk ⟨v, hv⟩ = eCC j)
  have hcomp_wt : ∀ j : Fin r, ∑ v ∈ compOf j, wt v ≤ M := fun j => hW_comp (eCC j)
  have hcomp_disj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (compOf j₁) (compOf j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]; intro v hv1 hv2
    simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    obtain ⟨h1, hc1⟩ := hv1; obtain ⟨_, hc2⟩ := hv2
    exact hne (eCC.injective (hc1.symm.trans hc2))
  have hcomp_union : Finset.univ.biUnion compOf = Wᶜ := by
    ext v; simp only [compOf, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl]
    constructor
    · rintro ⟨_, hv, _⟩; exact hv
    · intro hv
      refine ⟨eCC.symm ((T.induce (Wᶜ : Set (Fin n))).connectedComponentMk ⟨v, hv⟩), hv, ?_⟩
      simp
  let compIdx : ∀ v : Fin n, v ∉ W → Fin r := fun v hv =>
    eCC.symm ((T.induce (Wᶜ : Set (Fin n))).connectedComponentMk ⟨v, hv⟩)
  have hcompIdx_mem : ∀ v (hv : v ∉ W), v ∈ compOf (compIdx v hv) := by
    intro v hv; simp [compOf, compIdx, hv]
  have hcompIdx_eq : ∀ j v (hv : v ∉ W), v ∈ compOf j → compIdx v hv = j := by
    intro j v hv hm
    simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨_, hmk⟩ := hm; simp [compIdx, hmk]
  -- Product distribution over Fin (numB + 1): 0..numB-1 = buckets, numB = Y
  let p : Fin (numB + 1) → ℝ := fun a =>
    if h : a.val < numB then
      ((Bset ⟨a.val, h⟩).card : ℝ) / n + δ₀ / numB
    else
      1 - (B.card : ℝ) / n - δ₀
  have hnumB_Rpos : (0 : ℝ) < numB := by exact_mod_cast hnumB_pos
  have hp0 : ∀ a : Fin (numB + 1), 0 ≤ p a := by
    intro a; dsimp only [p]
    split_ifs with h
    · positivity
    · have : (1 : ℝ) - (B.card : ℝ) / n ≥ δ := by
        have hi_last : Fin d := ⟨d - 1, by omega⟩
        have hsl := hslack hi_last
        have hA_nn : 0 ≤ (((Finset.univ.filter (· ≤ hi_last)).biUnion aP).card : ℝ) / n := by positivity
        have h1 : (1 - (((Finset.univ.filter (hi_last ≤ ·)).biUnion bP).card : ℝ) / n) ^ 2 ≤ 1 := by
          have h2 : 0 ≤ 1 - (((Finset.univ.filter (hi_last ≤ ·)).biUnion bP).card : ℝ) / n := by
            rw [sub_nonneg, div_le_one hn_pos]
            exact_mod_cast le_trans (Finset.card_le_card (by
              rw [← hb_union]; exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _)))
              (by omega : B.card ≤ n)
          have h3 : 1 - (((Finset.univ.filter (hi_last ≤ ·)).biUnion bP).card : ℝ) / n ≤ 1 := by
            have : 0 ≤ (((Finset.univ.filter (hi_last ≤ ·)).biUnion bP).card : ℝ) / n := by positivity
            linarith
          nlinarith
        have h4 : 0 ≤ 1 - (B.card : ℝ) / n := by linarith
        nlinarith
      linarith
  have hp_sum : ∑ a : Fin (numB + 1), p a = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [p, Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.val_last, lt_irrefl,
      Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hsB : ∑ x : Fin numB, ((Bset x).card : ℝ) = B.card := by
      exact_mod_cast hBset_card_sum
    rw [hsB]; field_simp; ring
  let μ : (Fin r → Fin (numB + 1)) → ℝ := fun c => ∏ j : Fin r, p (c j)
  have hμ0 : ∀ c, 0 ≤ μ c := fun c => Finset.prod_nonneg fun j _ => hp0 (c j)
  have hμ_sum : ∑ c : Fin r → Fin (numB + 1), μ c = 1 := prod_weight_sum_one p hp_sum r
  -- Define component weight sum for variance bound
  let cw : Fin r → ℝ := fun j => ∑ v ∈ compOf j, (wt v : ℝ)
  have hcw_nn : ∀ j, 0 ≤ cw j := fun j => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hcw_sq_sum : ∑ j : Fin r, (cw j) ^ 2 ≤ (M : ℝ) * (3 * n + 4) := by
    have hleM : ∀ j, cw j ≤ M := fun j => by
      dsimp only [cw]; exact_mod_cast hcomp_wt j
    have htot_cw : ∑ j : Fin r, cw j ≤ 3 * n + 4 := by
      have : ∑ j : Fin r, cw j = ∑ v ∈ Wᶜ, (wt v : ℝ) := by
        simp only [cw, ← hcomp_union]
        exact (Finset.sum_biUnion (fun j₁ _ j₂ _ h => hcomp_disj j₁ j₂ h)).symm
      rw [this]
      exact le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _) (by exact_mod_cast hsum_wt)
    calc ∑ j : Fin r, (cw j) ^ 2
        ≤ ∑ j : Fin r, (M : ℝ) * cw j := Finset.sum_le_sum fun j _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hleM j) (hcw_nn j)
      _ = (M : ℝ) * ∑ j : Fin r, cw j := by rw [← Finset.mul_sum]
      _ ≤ (M : ℝ) * (3 * n + 4) := mul_le_mul_of_nonneg_left htot_cw (Nat.cast_nonneg _)
  -- Define Xsize m c and Zcount m c
  let Xsize : Fin numB → (Fin r → Fin (numB + 1)) → ℝ :=
    fun m c => ∑ j ∈ Finset.univ.filter (fun j => c j = m.castSucc), ((compOf j).card : ℝ)
  let Yval : Fin (numB + 1) := Fin.last numB
  let Zcount : Fin numB → (Fin r → Fin (numB + 1)) → ℝ :=
    fun m c => (Finset.univ.filter (fun v : Fin n =>
      ∃ hv : v ∉ W, c (compIdx v hv) = Yval ∧
        ∃ u ∈ NT.neighborFinset v, ∃ hu : u ∉ W,
          m.val ≤ (c (compIdx u hu)).val ∧ (c (compIdx u hu)).val < numB)).card
  -- Bounded differences for Xsize and Zcount
  have hX_diff : ∀ m c j a, |Xsize m (Function.update c j a) - Xsize m c| ≤ cw j := by
    intro m c j a
    have hsplit : ∀ c' : Fin r → Fin (numB + 1),
        Xsize m c' = ∑ k : Fin r, (if c' k = m.castSucc then ((compOf k).card : ℝ) else 0) :=
      fun c' => by simp [Xsize, Finset.sum_filter]
    rw [hsplit, hsplit, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp only [Function.update_self]
      have hcard_le : ((compOf j).card : ℝ) ≤ cw j := by
        simp only [cw]
        calc ((compOf j).card : ℝ) = ∑ _v ∈ compOf j, (1 : ℝ) := by simp
          _ ≤ ∑ v ∈ compOf j, (wt v : ℝ) :=
              Finset.sum_le_sum fun v _ => by exact_mod_cast hwt_pos v
      split_ifs <;> simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ _), hcard_le, hcw_nn j]
    · intro k _ hne; simp [Function.update_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hZ_diff : ∀ m c j a, |Zcount m (Function.update c j a) - Zcount m c| ≤ cw j := by
    intro m c j a
    let pred : (Fin r → Fin (numB + 1)) → Fin n → Prop := fun c' v =>
      ∃ hv : v ∉ W, c' (compIdx v hv) = Yval ∧
        ∃ u ∈ NT.neighborFinset v, ∃ hu : u ∉ W,
          m.val ≤ (c' (compIdx u hu)).val ∧ (c' (compIdx u hu)).val < numB
    let affected : Finset (Fin n) := compOf j ∪ (compOf j).biUnion (fun x => NT.neighborFinset x)
    have hcard_aff : (affected.card : ℝ) ≤ cw j := by
      have hnat : affected.card ≤ ∑ v ∈ compOf j, wt v := by
        calc affected.card
            ≤ (compOf j).card + ((compOf j).biUnion (fun x => NT.neighborFinset x)).card :=
              Finset.card_union_le _ _
          _ ≤ (compOf j).card + ∑ x ∈ compOf j, (NT.neighborFinset x).card :=
              Nat.add_le_add_left Finset.card_biUnion_le _
          _ = ∑ x ∈ compOf j, (1 + NT.degree x) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
              simp only [SimpleGraph.card_neighborFinset_eq_degree]
      dsimp only [cw]; exact_mod_cast hnat
    have heq_out : ∀ v ∉ affected, (pred (Function.update c j a) v ↔ pred c v) := by
      intro v hv
      simp only [affected, Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hv
      obtain ⟨hv_not_j, hv_no_nbr⟩ := hv
      have hcj : ∀ (hvv : v ∉ W), compIdx v hvv ≠ j := fun hvv e =>
        hv_not_j (e ▸ hcompIdx_mem v hvv)
      have hcu : ∀ u ∈ NT.neighborFinset v, ∀ (huu : u ∉ W), compIdx u huu ≠ j := by
        intro u hu huu e
        have hxu : u ∈ compOf j := e ▸ hcompIdx_mem u huu
        exact hv_no_nbr u hxu ((mem_neighborFinset NT u v).mpr ((mem_neighborFinset NT v u).mp hu).symm)
      constructor
      · rintro ⟨hvW, hcY, u, hu, huW, h1, h2⟩
        refine ⟨hvW, by rwa [Function.update_of_ne (hcj hvW)] at hcY, u, hu, huW, ?_, ?_⟩
        · rwa [Function.update_of_ne (hcu u hu huW)] at h1
        · rwa [Function.update_of_ne (hcu u hu huW)] at h2
      · rintro ⟨hvW, hcY, u, hu, huW, h1, h2⟩
        refine ⟨hvW, by rwa [Function.update_of_ne (hcj hvW)], u, hu, huW, ?_, ?_⟩
        · rwa [Function.update_of_ne (hcu u hu huW)]
        · rwa [Function.update_of_ne (hcu u hu huW)]
    have hdiff_le : ∀ (c1 c2 : Fin r → Fin (numB + 1)),
        (∀ v ∉ affected, pred c1 v ↔ pred c2 v) →
        ((Finset.univ.filter (pred c1)).card : ℝ) - ((Finset.univ.filter (pred c2)).card : ℝ) ≤ affected.card := by
      intro c1 c2 hiff
      have hsub : Finset.univ.filter (pred c1) ⊆ Finset.univ.filter (pred c2) ∪ affected := by
        intro v hv
        by_cases ha : v ∈ affected
        · exact Finset.mem_union_right _ ha
        · exact Finset.mem_union_left _ (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact (hiff v ha).mp hv)
      have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have : ((Finset.univ.filter (pred c1)).card : ℝ) ≤
          ((Finset.univ.filter (pred c2)).card : ℝ) + affected.card := by exact_mod_cast this
      linarith
    have hup := hdiff_le (Function.update c j a) c heq_out
    have hlo := hdiff_le c (Function.update c j a) (fun v hv => (heq_out v hv).symm)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  -- Expectations of Xsize m and Zcount m
  have hEX : ∀ m : Fin numB,
      ∑ c : Fin r → Fin (numB + 1), μ c * Xsize m c =
      p m.castSucc * (n - W.card : ℝ) := by
    intro m
    have hswap : ∑ c, μ c * Xsize m c =
        ∑ j : Fin r, ((compOf j).card : ℝ) *
          ∑ c, μ c * (if c j = m.castSucc then (1 : ℝ) else 0) := by
      have : ∀ c, μ c * Xsize m c = ∑ j : Fin r, ((compOf j).card : ℝ) *
          (μ c * (if c j = m.castSucc then (1 : ℝ) else 0)) := by
        intro c; simp only [Xsize, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      simp_rw [this]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
    rw [hswap]
    have hone : ∀ j : Fin r, ∑ c, μ c * (if c j = m.castSucc then (1 : ℝ) else 0) = p m.castSucc := by
      intro j
      have h := sum_prod_indicator_eq r p hp_sum (fun k => if k = j then {m.castSucc} else Finset.univ)
      have heq : ∀ c : Fin r → Fin (numB + 1),
          (∀ k, c k ∈ if k = j then {m.castSucc} else Finset.univ) ↔ c j = m.castSucc := by
        intro c; constructor
        · intro hh; simpa using hh j
        · intro hh k; by_cases hk : k = j <;> simp [hk, hh]
      simp_rw [show ∀ c, (if c j = m.castSucc then (1 : ℝ) else 0) =
          (if ∀ k, c k ∈ if k = j then {m.castSucc} else Finset.univ then (1 : ℝ) else 0)
        from fun c => if_congr (heq c).symm rfl rfl]
      rw [h, Finset.prod_eq_single j]
      · simp
      · intro k _ hne; simp [hne, hp_sum]
      · intro hh; exact absurd (Finset.mem_univ j) hh
    simp_rw [hone, ← Finset.sum_mul]
    rw [mul_comm]
    have hcard_sum : ∑ j : Fin r, (compOf j).card = n - W.card := by
      calc ∑ j : Fin r, (compOf j).card
          = (Finset.univ.biUnion compOf).card :=
            (Finset.card_biUnion (fun j₁ _ j₂ _ h => hcomp_disj j₁ j₂ h)).symm
        _ = Wᶜ.card := congrArg Finset.card hcomp_union
        _ = n - W.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hWle : W.card ≤ n := by simpa using Finset.card_le_univ W
    have hsumR : (∑ j : Fin r, ((compOf j).card : ℝ)) = (n : ℝ) - (W.card : ℝ) := by
      rw [← Nat.cast_sum, hcard_sum, Nat.cast_sub hWle]
    exact congrArg (p m.castSucc * ·) hsumR
  have hEZ : ∀ m : Fin numB,
      ∑ c : Fin r → Fin (numB + 1), μ c * Zcount m c ≤
      n * (1 - (B.card : ℝ) / n) *
        (1 - (1 - ((((Finset.univ.filter (lo m ≤ ·)).biUnion bP).card : ℝ) / n + δ₀)) ^ 2) + 4 := by
    intro m
    let Ttail : Finset (Fin (numB + 1)) := Finset.univ.filter (fun a => m.val ≤ a.val ∧ a.val < numB)
    have hTtail_prob : ∑ a ∈ Ttail, p a ≤
        (((Finset.univ.filter (lo m ≤ ·)).biUnion bP).card : ℝ) / n + δ₀ := by
      have hcard_T : Ttail.card = numB - m.val := by
        have hbij : Ttail = (Finset.Ico m.val numB).attach.image
            (fun x => ⟨x.val, by have := (Finset.mem_Ico.mp x.property).2; omega⟩) := by
          ext a; simp only [Ttail, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image, Finset.mem_attach, Finset.mem_Ico, Subtype.exists]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨a.val, ⟨h1, h2⟩, rfl⟩
          · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
        rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Nat.card_Ico]
      have hsum_T : ∑ a ∈ Ttail, p a =
          (∑ a ∈ Ttail, if h : a.val < numB then ((Bset ⟨a.val, h⟩).card : ℝ) / n else 0) +
          (Ttail.card : ℝ) * (δ₀ / numB) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hlt : a.val < numB := (Finset.mem_filter.mp ha).2.2
        simp [p, hlt]
      have hB_sub : ∑ a ∈ Ttail, (if h : a.val < numB then (Bset ⟨a.val, h⟩).card else 0) ≤
          ((Finset.univ.filter (lo m ≤ ·)).biUnion bP).card := by
        have heq_s : ∑ a ∈ Ttail, (if h : a.val < numB then (Bset ⟨a.val, h⟩).card else 0) =
            ∑ m' ∈ Finset.univ.filter (fun m' : Fin numB => m ≤ m'), (Bset m').card := by
          refine Finset.sum_bij (fun a ha => ⟨a.val, (Finset.mem_filter.mp ha).2.2⟩) ?_ ?_ ?_ ?_
          · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
            exact (Finset.mem_filter.mp ha).2.1
          · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro m' hm'; refine ⟨m'.castSucc, by
              simp only [Ttail, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
              exact ⟨(Finset.mem_filter.mp hm').2, m'.isLt⟩, rfl⟩
          · intro a ha; simp [(Finset.mem_filter.mp ha).2.2]
        rw [heq_s, ← Finset.card_biUnion (fun m₁ _ m₂ _ h => hBset_disj m₁ m₂ h)]
        refine Finset.card_le_card fun v hv => ?_
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Bset] at hv ⊢
        obtain ⟨m', hm', j, ⟨hjlo, _⟩, hvj⟩ := hv
        refine ⟨j, ?_, hvj⟩
        rcases eq_or_lt_of_le hm' with rfl | hlt
        · exact hjlo
        · exact le_trans (hlohi m) (le_trans (le_of_lt (hord m m' hlt)) hjlo)
      rw [hsum_T]
      have h1 : (∑ a ∈ Ttail, if h : a.val < numB then ((Bset ⟨a.val, h⟩).card : ℝ) / n else 0) ≤
          ((Finset.univ.filter (lo m ≤ ·)).biUnion bP).card / n := by
        have hcast : (∑ a ∈ Ttail, if h : a.val < numB then ((Bset ⟨a.val, h⟩).card : ℝ) / n else 0) =
            ((∑ a ∈ Ttail, if h : a.val < numB then (Bset ⟨a.val, h⟩).card else 0 : ℕ) : ℝ) / n := by
          rw [Nat.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => by by_cases h : a.val < numB <;> simp [h]
        rw [hcast]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hB_sub) hn_pos.le
      have h2 : (Ttail.card : ℝ) * (δ₀ / numB) ≤ δ₀ := by
        have : (Ttail.card : ℝ) ≤ numB := by exact_mod_cast (by omega : Ttail.card ≤ numB)
        calc (Ttail.card : ℝ) * (δ₀ / numB) ≤ (numB : ℝ) * (δ₀ / numB) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = δ₀ := by field_simp
      linarith
    set βtilde : ℝ := min 1 (((Finset.univ.filter (lo m ≤ ·)).biUnion bP).card / n + δ₀)
    have hβ_prob : ∑ a ∈ Ttail, p a ≤ βtilde := by
      refine le_min ?_ hTtail_prob
      calc ∑ a ∈ Ttail, p a ≤ ∑ a : Fin (numB + 1), p a :=
            Finset.sum_le_univ_sum_of_nonneg hp0
        _ = 1 := hp_sum
    have hβ0 : 0 ≤ βtilde := le_min zero_le_one (add_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le) hδ₀_pos.le)
    have hβ1 : βtilde ≤ 1 := min_le_left _ _
    have hZ_swap : ∑ c, μ c * Zcount m c =
        ∑ v : Fin n, ∑ c, μ c *
          (if ∃ hv : v ∉ W, c (compIdx v hv) = Yval ∧
            ∃ u ∈ NT.neighborFinset v, ∃ hu : u ∉ W,
              m.val ≤ (c (compIdx u hu)).val ∧ (c (compIdx u hu)).val < numB
           then (1 : ℝ) else 0) := by
      have : ∀ c, μ c * Zcount m c = ∑ v : Fin n, μ c *
          (if ∃ hv : v ∉ W, c (compIdx v hv) = Yval ∧
            ∃ u ∈ NT.neighborFinset v, ∃ hu : u ∉ W,
              m.val ≤ (c (compIdx u hu)).val ∧ (c (compIdx u hu)).val < numB
           then (1 : ℝ) else 0) := by
        intro c; simp only [Zcount, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
      simp_rw [this]; exact Finset.sum_comm
    rw [hZ_swap]
    have hper_v : ∀ v : Fin n,
        ∑ c, μ c * (if ∃ hv : v ∉ W, c (compIdx v hv) = Yval ∧
            ∃ u ∈ NT.neighborFinset v, ∃ hu : u ∉ W,
              m.val ≤ (c (compIdx u hu)).val ∧ (c (compIdx u hu)).val < numB
          then (1 : ℝ) else 0) ≤
        (1 - (B.card : ℝ) / n) *
          ((1 - (1 - βtilde) ^ 2) + (1 - βtilde) ^ 2 * βtilde * ((NT.degree v : ℝ) - 2)) := by
      intro v
      have hpY_nn : 0 ≤ 1 - (B.card : ℝ) / n := by linarith
      have hrhs_nn : 0 ≤ (1 - (1 - βtilde) ^ 2) + (1 - βtilde) ^ 2 * βtilde * ((NT.degree v : ℝ) - 2) := by
        have := discrete_secant βtilde hβ0 hβ1 (NT.degree v)
        have h1 : 0 ≤ 1 - (1 - βtilde) ^ (NT.degree v) := by
          have := pow_le_one₀ (show 0 ≤ 1 - βtilde by linarith) (show 1 - βtilde ≤ 1 by linarith) (n := NT.degree v)
          linarith
        linarith
      by_cases hvW : v ∈ W
      · have hzero : ∀ c : Fin r → Fin (numB + 1), (if ∃ hv : v ∉ W, c (compIdx v hv) = Yval ∧
            ∃ u ∈ NT.neighborFinset v, ∃ hu : u ∉ W,
              m.val ≤ (c (compIdx u hu)).val ∧ (c (compIdx u hu)).val < numB
          then (1 : ℝ) else 0) = 0 := fun c => if_neg (fun ⟨hv, _⟩ => hv hvW)
        simp_rw [hzero, mul_zero, Finset.sum_const_zero]
        exact mul_nonneg hpY_nn hrhs_nn
      · let j₀ : Fin r := compIdx v hvW
        let Nv : Finset (Fin n) := (NT.neighborFinset v).filter (fun u => u ∉ W)
        let Sv : Finset (Fin r) :=
          Nv.attach.image (fun u : {x : Fin n // x ∈ Nv} =>
            compIdx u.val (Finset.mem_filter.mp u.property).2) |>.erase j₀
        have hSv_not : j₀ ∉ Sv := Finset.notMem_erase j₀ _
        have hSv_card : Sv.card ≤ NT.degree v := by
          calc Sv.card
              ≤ (((NT.neighborFinset v).filter (fun u => u ∉ W)).attach.image _).card :=
                Finset.card_erase_le
            _ ≤ ((NT.neighborFinset v).filter (fun u => u ∉ W)).attach.card := Finset.card_image_le
            _ = ((NT.neighborFinset v).filter (fun u => u ∉ W)).card := Finset.card_attach
            _ ≤ (NT.neighborFinset v).card := Finset.card_filter_le _ _
            _ = NT.degree v := SimpleGraph.card_neighborFinset_eq_degree NT v
        have hle_ind : ∀ c : Fin r → Fin (numB + 1),
            (if ∃ hv : v ∉ W, c (compIdx v hv) = Yval ∧
              ∃ u ∈ NT.neighborFinset v, ∃ hu : u ∉ W,
                m.val ≤ (c (compIdx u hu)).val ∧ (c (compIdx u hu)).val < numB
            then (1 : ℝ) else 0) ≤
            (if c j₀ = Yval ∧ ∃ j ∈ Sv, c j ∈ Ttail then (1 : ℝ) else 0) := by
          intro c
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            obtain ⟨_, hcY, u, hu, huW, hm1, hm2⟩ := h1
            refine ⟨hcY, compIdx u huW, ?_, by simp [Ttail, hm1, hm2]⟩
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr
              ⟨⟨u, Finset.mem_filter.mpr ⟨hu, huW⟩⟩, Finset.mem_attach _ _, rfl⟩⟩
            intro heq
            have hcu : (c (compIdx u huW)).val = Yval.val :=
              congrArg Fin.val (by simpa [heq, j₀] using hcY)
            simp only [Yval, Fin.val_last] at hcu
            omega
          · exact zero_le_one
          · exact le_rfl
        have hexp := indep_hit_expectation p hp_sum j₀ Yval Sv hSv_not Ttail
        have hpY_eq : p Yval = 1 - (B.card : ℝ) / n - δ₀ := by simp [p, Yval]
        calc ∑ c, μ c * (if ∃ hv : v ∉ W, c (compIdx v hv) = Yval ∧
                ∃ u ∈ NT.neighborFinset v, ∃ hu : u ∉ W,
                  m.val ≤ (c (compIdx u hu)).val ∧ (c (compIdx u hu)).val < numB
              then (1 : ℝ) else 0)
            ≤ ∑ c, μ c * (if c j₀ = Yval ∧ ∃ j ∈ Sv, c j ∈ Ttail then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hle_ind c) (hμ0 c)
          _ = p Yval * (1 - (1 - ∑ a ∈ Ttail, p a) ^ Sv.card) := hexp
          _ ≤ (1 - (B.card : ℝ) / n) * (1 - (1 - βtilde) ^ Sv.card) := by
              refine mul_le_mul (by rw [hpY_eq]; linarith) ?_ ?_ hpY_nn
              · have := pow_le_pow_left₀ (show 0 ≤ 1 - βtilde by linarith)
                  (show 1 - βtilde ≤ 1 - ∑ a ∈ Ttail, p a by linarith) Sv.card
                linarith
              · have hsum_le1 : ∑ a ∈ Ttail, p a ≤ 1 := by
                  calc ∑ a ∈ Ttail, p a ≤ ∑ a, p a := Finset.sum_le_univ_sum_of_nonneg hp0
                    _ = 1 := hp_sum
                have hsum_nn : 0 ≤ ∑ a ∈ Ttail, p a := Finset.sum_nonneg fun a _ => hp0 a
                have := pow_le_one₀ (show 0 ≤ 1 - ∑ a ∈ Ttail, p a by linarith)
                  (show 1 - ∑ a ∈ Ttail, p a ≤ 1 by linarith) (n := Sv.card)
                linarith
          _ ≤ (1 - (B.card : ℝ) / n) * (1 - (1 - βtilde) ^ NT.degree v) := by
              refine mul_le_mul_of_nonneg_left ?_ hpY_nn
              have := pow_le_pow_of_le_one (show 0 ≤ 1 - βtilde by linarith)
                (show 1 - βtilde ≤ 1 by linarith) hSv_card
              linarith
          _ ≤ (1 - (B.card : ℝ) / n) *
                ((1 - (1 - βtilde) ^ 2) + (1 - βtilde) ^ 2 * βtilde * ((NT.degree v : ℝ) - 2)) :=
              mul_le_mul_of_nonneg_left (discrete_secant βtilde hβ0 hβ1 (NT.degree v)) hpY_nn
    calc ∑ v : Fin n, ∑ c, μ c * _
        ≤ ∑ v : Fin n, (1 - (B.card : ℝ) / n) *
            ((1 - (1 - βtilde) ^ 2) + (1 - βtilde) ^ 2 * βtilde * ((NT.degree v : ℝ) - 2)) :=
          Finset.sum_le_sum fun v _ => hper_v v
      _ = (1 - (B.card : ℝ) / n) * (n * (1 - (1 - βtilde) ^ 2) +
            (1 - βtilde) ^ 2 * βtilde * ((∑ v : Fin n, (NT.degree v : ℝ)) - 2 * n)) := by
          rw [← Finset.mul_sum]
          refine congrArg ((1 - (B.card : ℝ) / n) * ·) ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (1 - (B.card : ℝ) / n) * (n * (1 - (1 - βtilde) ^ 2) + 4) := by
          have h1 : (∑ v : Fin n, (NT.degree v : ℝ)) - 2 * n ≤ 4 := by
            have hsd : (∑ v : Fin n, (NT.degree v : ℝ)) ≤ 2 * (n : ℝ) + 4 := by exact_mod_cast hsum_NT_deg
            linarith only [hsd]
          have h2 : (1 - βtilde) ^ 2 * βtilde ≤ 1 := by
            have hsq : (1 - βtilde) ^ 2 ≤ 1 := by nlinarith only [hβ0, hβ1]
            nlinarith only [hsq, hβ0, hβ1]
          have h3 : (1 - βtilde) ^ 2 * βtilde * ((∑ v : Fin n, (NT.degree v : ℝ)) - 2 * n) ≤ 4 := by
            by_cases hs : 0 ≤ (∑ v : Fin n, (NT.degree v : ℝ)) - 2 * n
            · nlinarith only [h1, h2, hs]
            · have hc_nn : 0 ≤ (1 - βtilde) ^ 2 * βtilde := mul_nonneg (sq_nonneg _) hβ0
              nlinarith only [hc_nn, hs]
          exact mul_le_mul_of_nonneg_left (by linarith only [h3]) (by linarith only [hB_le_n])
      _ ≤ n * (1 - (B.card : ℝ) / n) *
            (1 - (1 - (((Finset.univ.filter (lo m ≤ ·)).biUnion bP).card / n + δ₀)) ^ 2) + 4 := by
          have hsubB : ((Finset.univ.filter (lo m ≤ ·)).biUnion bP).card ≤ B.card :=
            Finset.card_le_card (by
              rw [← hb_union]; exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _))
          have htotR : (A.card : ℝ) + (S.card : ℝ) + (B.card : ℝ) = n := by exact_mod_cast htot
          have hB_le_1mδ : (B.card : ℝ) / n ≤ 1 - δ := by
            rw [div_le_iff₀ hn_pos]
            have hAnn : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
            linarith only [htotR, hS_big, hAnn]
          have hb_le_1 : (((Finset.univ.filter (lo m ≤ ·)).biUnion bP).card : ℝ) / n + δ₀ ≤ 1 := by
            have h1 : (((Finset.univ.filter (lo m ≤ ·)).biUnion bP).card : ℝ) / n ≤ (B.card : ℝ) / n :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr hsubB) hn_pos.le
            have hδ0_lt : δ₀ ≤ δ := by rw [hδ₀_def]; linarith only [hδ]
            linarith only [h1, hB_le_1mδ, hδ0_lt]
          have hβ_eq : βtilde = ((Finset.univ.filter (lo m ≤ ·)).biUnion bP).card / n + δ₀ :=
            min_eq_right hb_le_1
          rw [hβ_eq]
          have h2 : 1 - (B.card : ℝ) / n ≤ 1 := by
            have hbn : 0 ≤ (B.card : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hn_pos.le
            linarith only [hbn]
          have hring : (1 - (B.card : ℝ) / n) *
              ((n : ℝ) * (1 - (1 - (((Finset.univ.filter (lo m ≤ ·)).biUnion bP).card : ℝ) / n - δ₀)) ^ 2) =
              (1 - (B.card : ℝ) / n) *
              ((n : ℝ) * (1 - (1 - (((Finset.univ.filter (lo m ≤ ·)).biUnion bP).card : ℝ) / n - δ₀)) ^ 2) := rfl
          have : (1 - (B.card : ℝ) / n) *
              ((n : ℝ) * (1 - (1 - ((((Finset.univ.filter (lo m ≤ ·)).biUnion bP).card : ℝ) / n + δ₀)) ^ 2) + 4) =
              (n : ℝ) * (1 - (B.card : ℝ) / n) *
                (1 - (1 - ((((Finset.univ.filter (lo m ≤ ·)).biUnion bP).card : ℝ) / n + δ₀)) ^ 2) +
              (1 - (B.card : ℝ) / n) * 4 := by ring
          rw [this]
          linarith only [h2]
  -- Union bound over 3 * numB bad events using Chebyshev
  let tX : ℝ := (δ₀ / (2 * sMax)) * n
  let tZ : ℝ := (δ / 8) * n
  have htX_pos : 0 < tX := by positivity
  have htZ_pos : 0 < tZ := by positivity
  let badXlo : Fin numB → Finset (Fin r → Fin (numB + 1)) := fun m =>
    Finset.univ.filter (fun c => Xsize m c ≤ (∑ c', μ c' * Xsize m c') - tX)
  let badXhi : Fin numB → Finset (Fin r → Fin (numB + 1)) := fun m =>
    Finset.univ.filter (fun c => (∑ c', μ c' * Xsize m c') + tX ≤ Xsize m c)
  let badZ : Fin numB → Finset (Fin r → Fin (numB + 1)) := fun m =>
    Finset.univ.filter (fun c => (∑ c', μ c' * Zcount m c') + tZ ≤ Zcount m c)
  let badAll : Finset (Fin r → Fin (numB + 1)) :=
    Finset.univ.biUnion badXlo ∪ Finset.univ.biUnion badXhi ∪ Finset.univ.biUnion badZ
  have hbad_lt : ∑ c ∈ badAll, μ c < 1 := by
    have hV : ∑ j : Fin r, (cw j) ^ 2 ≤ (M : ℝ) * 4 * n := by
      have hterm1 : (0 : ℝ) ≤ 48 * (16 * sMax / δ₀ + 1) * sMax ^ 3 / δ₀ ^ 2 := by positivity
      have hterm2 : (0 : ℝ) ≤ 32 / δ := by positivity
      have hn' := hn; rw [one_mul] at hn'
      have hn10 : (10 : ℝ) ≤ n := by linarith only [hn', hterm1, hterm2]
      have h34 : 3 * (n : ℝ) + 4 ≤ 4 * n := by linarith only [hn10]
      have hMnn : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      nlinarith only [hcw_sq_sum, h34, hMnn]
    have hM_up : (M : ℝ) ≤ 16 * sMax / δ₀ + 1 := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ 16 * sMax / δ₀ by positivity)
      exact hc.le
    have hp_Xlo : ∀ m : Fin numB, ∑ c ∈ badXlo m, μ c ≤ (4 * M * (4 * sMax ^ 2)) / (δ₀ ^ 2 * n) := by
      intro m
      have h := chebyshev_prod_lower p hp0 hp_sum (Xsize m) cw hcw_nn (hX_diff m) tX htX_pos
      have ht2 : tX ^ 2 = (δ₀ ^ 2 * n ^ 2) / (4 * sMax ^ 2) := by simp only [tX]; ring
      rw [le_div_iff₀ (by positivity)]
      have h1 := le_trans h hV
      rw [ht2] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 4 * sMax ^ 2 by positivity)
      field_simp at h2 ⊢; nlinarith
    have hp_Xhi : ∀ m : Fin numB, ∑ c ∈ badXhi m, μ c ≤ (4 * M * (4 * sMax ^ 2)) / (δ₀ ^ 2 * n) := by
      intro m
      have h := chebyshev_prod_upper p hp0 hp_sum (Xsize m) cw hcw_nn (hX_diff m) tX htX_pos
      have ht2 : tX ^ 2 = (δ₀ ^ 2 * n ^ 2) / (4 * sMax ^ 2) := by simp only [tX]; ring
      rw [le_div_iff₀ (by positivity)]
      have h1 := le_trans h hV
      rw [ht2] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 4 * sMax ^ 2 by positivity)
      field_simp at h2 ⊢; nlinarith
    have hp_Z : ∀ m : Fin numB, ∑ c ∈ badZ m, μ c ≤ (4 * M * (4 * sMax ^ 2)) / (δ₀ ^ 2 * n) := by
      intro m
      have h := chebyshev_prod_upper p hp0 hp_sum (Zcount m) cw hcw_nn (hZ_diff m) tZ htZ_pos
      have htX_le_tZ : tX ≤ tZ := by
        simp only [tX, tZ, hδ₀_def]
        have : δ / 20 / (2 * sMax) ≤ δ / 8 := by
          have h1 : (8 : ℝ) ≤ 40 * sMax := by linarith
          rw [show δ / 20 / (2 * sMax) = δ / (40 * sMax) by ring]
          exact div_le_div_of_nonneg_left hδ.le (by positivity) h1
        exact mul_le_mul_of_nonneg_right this hn_pos.le
      have h1 : ∑ c ∈ badZ m, μ c ≤ ((M : ℝ) * 4 * n) / tZ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; rw [mul_comm]; exact le_trans h hV
      have h2 : ((M : ℝ) * 4 * n) / tZ ^ 2 ≤ ((M : ℝ) * 4 * n) / tX ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ htX_pos.le htX_le_tZ 2)
      refine le_trans h1 (le_trans h2 ?_)
      simp only [tX]; field_simp; ring_nf; exact le_rfl
    have hsum_le : ∑ c ∈ badAll, μ c ≤
        (∑ m : Fin numB, ∑ c ∈ badXlo m, μ c) +
        (∑ m : Fin numB, ∑ c ∈ badXhi m, μ c) +
        (∑ m : Fin numB, ∑ c ∈ badZ m, μ c) := by
      have h1 : ∀ (U V : Finset (Fin r → Fin (numB + 1))),
          ∑ c ∈ U ∪ V, μ c ≤ ∑ c ∈ U, μ c + ∑ c ∈ V, μ c := fun U V => by
        have := Finset.sum_union_inter (s₁ := U) (s₂ := V) (f := μ)
        have hnn : 0 ≤ ∑ c ∈ U ∩ V, μ c := Finset.sum_nonneg fun c _ => hμ0 c
        linarith
      have h2 : ∀ (F : Fin numB → Finset (Fin r → Fin (numB + 1))),
          ∑ c ∈ Finset.univ.biUnion F, μ c ≤ ∑ m : Fin numB, ∑ c ∈ F m, μ c := fun F => by
        have hgen : ∀ s : Finset (Fin numB), ∑ c ∈ s.biUnion F, μ c ≤ ∑ m ∈ s, ∑ c ∈ F m, μ c := fun s =>
          Finset.induction_on s (by simp) fun a s ha ih => by
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            linarith only [h1 (F a) (s.biUnion F), ih]
        exact hgen Finset.univ
      linarith only [h1 (Finset.univ.biUnion badXlo ∪ Finset.univ.biUnion badXhi) (Finset.univ.biUnion badZ),
                h1 (Finset.univ.biUnion badXlo) (Finset.univ.biUnion badXhi),
                h2 badXlo, h2 badXhi, h2 badZ]
    have hbound : ∑ c ∈ badAll, μ c ≤ 3 * sMax * ((4 * M * (4 * sMax ^ 2)) / (δ₀ ^ 2 * n)) := by
      calc ∑ c ∈ badAll, μ c
          ≤ 3 * (numB : ℝ) * ((4 * M * (4 * sMax ^ 2)) / (δ₀ ^ 2 * n)) := by
            have s1 : ∑ m : Fin numB, ∑ c ∈ badXlo m, μ c ≤ (numB : ℝ) * ((4 * M * (4 * sMax ^ 2)) / (δ₀ ^ 2 * n)) := by
              simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
                Finset.sum_le_sum (s := Finset.univ) fun m _ => hp_Xlo m
            have s2 : ∑ m : Fin numB, ∑ c ∈ badXhi m, μ c ≤ (numB : ℝ) * ((4 * M * (4 * sMax ^ 2)) / (δ₀ ^ 2 * n)) := by
              simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
                Finset.sum_le_sum (s := Finset.univ) fun m _ => hp_Xhi m
            have s3 : ∑ m : Fin numB, ∑ c ∈ badZ m, μ c ≤ (numB : ℝ) * ((4 * M * (4 * sMax ^ 2)) / (δ₀ ^ 2 * n)) := by
              simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
                Finset.sum_le_sum (s := Finset.univ) fun m _ => hp_Z m
            linarith only [hsum_le, s1, s2, s3]
        _ ≤ 3 * sMax * ((4 * M * (4 * sMax ^ 2)) / (δ₀ ^ 2 * n)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hnumB_le]) (by positivity)
    refine lt_of_le_of_lt hbound ?_
    have hnum_lt : 48 * ((M : ℝ) * sMax ^ 3) < δ₀ ^ 2 * n := by
      have hn1 : 48 * (16 * sMax / δ₀ + 1) * sMax ^ 3 / δ₀ ^ 2 < n := by
        have h32 : 0 < 32 / δ := by positivity
        have hn' := hn; rw [one_mul] at hn'
        linarith only [hn', h32]
      have hδ0sq : 0 < δ₀ ^ 2 := by positivity
      have hn2 := mul_lt_mul_of_pos_left hn1 hδ0sq
      have hL : δ₀ ^ 2 * (48 * (16 * sMax / δ₀ + 1) * sMax ^ 3 / δ₀ ^ 2) =
          48 * (16 * sMax / δ₀ + 1) * sMax ^ 3 := by field_simp [hδ0sq.ne']
      rw [hL] at hn2
      have hs3_nn : 0 ≤ sMax ^ 3 := pow_nonneg (by linarith only [hsMax_pos]) 3
      nlinarith only [hn2, hM_up, hs3_nn]
    rw [show 3 * sMax * ((4 * M * (4 * sMax ^ 2)) / (δ₀ ^ 2 * n)) =
        (48 * ((M : ℝ) * sMax ^ 3)) / (δ₀ ^ 2 * n) by ring, div_lt_one (by positivity)]
    exact hnum_lt
  -- Pick a good assignment c ∉ badAll
  have hgood_ne : (Finset.univ \ badAll).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have : 1 ≤ ∑ c ∈ badAll, μ c := by
      rw [← hμ_sum]; exact Finset.sum_le_sum_of_subset_of_nonneg hemp fun c _ _ => hμ0 c
    linarith
  obtain ⟨c, hc_mem⟩ := hgood_ne
  have hc_not_bad : c ∉ badAll := (Finset.mem_sdiff.mp hc_mem).2
  have hc_Xlo : ∀ m : Fin numB, (∑ c', μ c' * Xsize m c') - tX < Xsize m c := fun m => by
    by_contra hle; push_neg at hle
    exact hc_not_bad (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩)))
  have hc_Xhi : ∀ m : Fin numB, Xsize m c < (∑ c', μ c' * Xsize m c') + tX := fun m => by
    by_contra hle; push_neg at hle
    exact hc_not_bad (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩)))
  have hc_Z : ∀ m : Fin numB, Zcount m c < (∑ c', μ c' * Zcount m c') + tZ := fun m => by
    by_contra hle; push_neg at hle
    exact hc_not_bad (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩))
  -- Define buckets X_m and confirm |Bset m| ≤ |X_m| ≤ |Bset m| + 2 * δ₀ * n / numB
  let Xm : Fin numB → Finset (Fin n) := fun m =>
    (Finset.univ.filter (fun j : Fin r => c j = m.castSucc)).biUnion compOf
  have hXm_disj : ∀ m₁ m₂ : Fin numB, m₁ ≠ m₂ → Disjoint (Xm m₁) (Xm m₂) := by
    intro m₁ m₂ hne
    rw [Finset.disjoint_left]; intro v hv1 hv2
    simp only [Xm, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    obtain ⟨j₁, hj1, hvj1⟩ := hv1; obtain ⟨j₂, hj2, hvj2⟩ := hv2
    have hjeq : j₁ = j₂ := by
      by_contra hjne; exact Finset.disjoint_left.mp (hcomp_disj j₁ j₂ hjne) hvj1 hvj2
    subst hjeq
    exact hne (Fin.ext (by have := hj1.symm.trans hj2; simpa using congrArg Fin.val this))
  have hXm_card_eq : ∀ m : Fin numB, ((Xm m).card : ℝ) = Xsize m c := fun m => by
    simp only [Xm, Xsize]
    rw [Finset.card_biUnion (fun j₁ _ j₂ _ h => hcomp_disj j₁ j₂ h), Nat.cast_sum]
  have hXm_ge_B : ∀ m : Fin numB, (Bset m).card ≤ (Xm m).card := by
    intro m
    have hlo := hc_Xlo m
    rw [hEX m, ← hXm_card_eq m] at hlo
    have hpm : p m.castSucc = ((Bset m).card : ℝ) / n + δ₀ / numB := by simp [p]
    rw [hpm] at hlo
    have hW1 : (W.card : ℝ) ≤ δ₀ * n / (4 * sMax) := by
      simpa [div_mul_eq_mul_div] using hW_le
    have hBm_le : ((Bset m).card : ℝ) / n ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast le_trans (Finset.card_le_card (by
        rw [← hBset_union]; exact Finset.subset_biUnion_of_mem Bset (Finset.mem_univ m)))
        (by omega : B.card ≤ n)
    have hW2 : (δ₀ / numB) * (W.card : ℝ) ≤ δ₀ * n / (4 * numB) := by
      have hW_lt : (W.card : ℝ) ≤ n / 4 := by
        calc (W.card : ℝ) ≤ δ₀ * n / (4 * sMax) := hW1
          _ ≤ 1 * n / (4 * 1) := by
              refine div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by linarith)
          _ = n / 4 := by ring
      calc (δ₀ / numB) * (W.card : ℝ) ≤ (δ₀ / numB) * (n / 4) :=
            mul_le_mul_of_nonneg_left hW_lt (by positivity)
        _ = δ₀ * n / (4 * numB) := by ring
    have hW3 : (W.card : ℝ) ≤ δ₀ * n / (4 * numB) := by
      refine le_trans hW1 ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have htX_le : tX ≤ δ₀ * n / (2 * numB) := by
      simp only [tX]
      rw [show δ₀ / (2 * sMax) * n = δ₀ * n / (2 * sMax) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hfin : ((Bset m).card : ℝ) ≤ ((Xm m).card : ℝ) := by
      have hmul : (((Bset m).card : ℝ) / n + δ₀ / numB) * (n - W.card) =
          (Bset m).card - (((Bset m).card : ℝ) / n) * W.card + (δ₀ / numB) * n - (δ₀ / numB) * W.card := by
        field_simp; ring
      rw [hmul] at hlo
      have hp_le1 : ((Bset m).card : ℝ) / n + δ₀ / numB ≤ 1 := by
        have hpm : p m.castSucc = ((Bset m).card : ℝ) / n + δ₀ / numB := by
          simp only [p, Fin.val_castSucc, dif_pos m.isLt]
        rw [← hpm, ← hp_sum]
        exact Finset.single_le_sum (fun a _ => hp0 a) (Finset.mem_univ m.castSucc)
      have hWnn : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
      have hpW : (((Bset m).card : ℝ) / n + δ₀ / numB) * W.card ≤ (δ₀ / (4 * sMax)) * n := by
        have h1' : (((Bset m).card : ℝ) / n + δ₀ / numB) * W.card ≤ W.card := by
          nlinarith only [hp_le1, hWnn]
        linarith only [h1', hW_le]
      have hgap : (δ₀ / (4 * sMax)) * n + tX ≤ (δ₀ / numB) * n := by
        have hinv : 1 / sMax ≤ 1 / numB := one_div_le_one_div_of_le hnumB_Rpos hnumB_le
        have hnn : 0 ≤ δ₀ * n := mul_nonneg hδ₀_pos.le hn_pos.le
        have hs_nn : 0 ≤ 1 / sMax := div_nonneg zero_le_one (by linarith only [hsMax_pos])
        have hmul' : (3 / 4 : ℝ) * δ₀ * n * (1 / sMax) ≤ δ₀ * n * (1 / numB) := by
          nlinarith only [hinv, hnn, hs_nn]
        have hL : (δ₀ / (4 * sMax)) * n + tX = (3 / 4 : ℝ) * δ₀ * n * (1 / sMax) := by
          dsimp only [tX]; ring
        have hR : (δ₀ / numB) * n = δ₀ * n * (1 / numB) := by ring
        rw [hL, hR]; exact hmul'
      linarith only [hlo, hpW, hgap]
    exact_mod_cast hfin
  have hXm_le_B : ∀ m : Fin numB, ((Xm m).card : ℝ) ≤ (Bset m).card + 2 * δ₀ * n / numB := by
    intro m
    have hhi := hc_Xhi m
    rw [hEX m, ← hXm_card_eq m] at hhi
    have hpm : p m.castSucc = ((Bset m).card : ℝ) / n + δ₀ / numB := by
      simp only [p, Fin.val_castSucc, dif_pos m.isLt]
    rw [hpm] at hhi
    have htX_le : tX ≤ δ₀ * n / numB := by
      dsimp only [tX]
      rw [show δ₀ / (2 * sMax) * n = δ₀ * n / (2 * sMax) by ring]
      exact div_le_div_of_nonneg_left (mul_nonneg hδ₀_pos.le hn_pos.le) hnumB_Rpos
        (by linarith only [hnumB_le, hsMax_pos])
    have h1 : (((Bset m).card : ℝ) / n + δ₀ / numB) * (n - W.card) ≤
        ((Bset m).card : ℝ) + δ₀ * n / numB := by
      have hnn : 0 ≤ ((Bset m).card : ℝ) / n + δ₀ / numB :=
        add_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le) (div_nonneg hδ₀_pos.le hnumB_Rpos.le)
      have hWnn : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left (show (n : ℝ) - W.card ≤ n by linarith only [hWnn]) hnn
      calc _ ≤ (((Bset m).card : ℝ) / n + δ₀ / numB) * n := this
        _ = (Bset m).card + δ₀ * n / numB := by field_simp [hn_pos.ne']
    have h2 : ((Bset m).card : ℝ) + δ₀ * n / numB + δ₀ * n / numB =
        (Bset m).card + 2 * δ₀ * n / numB := by ring
    linarith only [hhi, htX_le, h1, h2]
  -- Choose exact subsets Xuse m ⊆ Xm m of card (Bset m).card; excess goes to W2 ⊆ S!
  have hex_use : ∀ m : Fin numB, ∃ U ⊆ Xm m, U.card = (Bset m).card :=
    fun m => Finset.exists_subset_card_eq (hXm_ge_B m)
  let Xuse : Fin numB → Finset (Fin n) := fun m => (hex_use m).choose
  have hXuse_sub : ∀ m, Xuse m ⊆ Xm m := fun m => (hex_use m).choose_spec.1
  have hXuse_card : ∀ m, (Xuse m).card = (Bset m).card := fun m => (hex_use m).choose_spec.2
  let Xall : Finset (Fin n) := Finset.univ.biUnion Xuse
  let Xexc : Finset (Fin n) := (Finset.univ.biUnion Xm) \ Xall
  let Yset : Finset (Fin n) :=
    (Finset.univ.filter (fun j : Fin r => c j = Yval)).biUnion compOf
  have hXexc_card : (Xexc.card : ℝ) ≤ 2 * δ₀ * n := by
    have hsub : Xall ⊆ Finset.univ.biUnion Xm :=
      Finset.biUnion_subset.mpr fun m _ => le_trans (hXuse_sub m) (Finset.subset_biUnion_of_mem Xm (Finset.mem_univ m))
    have hcard_Xm : (Finset.univ.biUnion Xm).card = ∑ m : Fin numB, (Xm m).card :=
      Finset.card_biUnion (fun m₁ _ m₂ _ h => hXm_disj m₁ m₂ h)
    have hcard_Xall : Xall.card = B.card := by
      rw [Finset.card_biUnion (fun m₁ _ m₂ _ h =>
        Disjoint.mono (hXuse_sub m₁) (hXuse_sub m₂) (hXm_disj m₁ m₂ h))]
      simp_rw [hXuse_card]; exact hBset_card_sum
    have hcard_exc : (Xexc.card : ℝ) = (∑ m : Fin numB, ((Xm m).card : ℝ)) - B.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard_Xm, hcard_Xall, Nat.cast_sub (by
        rw [← hcard_Xm, ← hcard_Xall]; exact Finset.card_le_card hsub), Nat.cast_sum]
    rw [hcard_exc]
    have hsum_le : ∑ m : Fin numB, ((Xm m).card : ℝ) ≤
        ∑ m : Fin numB, (((Bset m).card : ℝ) + 2 * δ₀ * n / numB) :=
      Finset.sum_le_sum fun m _ => hXm_le_B m
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_le
    have hsB : ∑ m : Fin numB, ((Bset m).card : ℝ) = B.card := by exact_mod_cast hBset_card_sum
    rw [hsB] at hsum_le
    have : (numB : ℝ) * (2 * δ₀ * n / numB) = 2 * δ₀ * n := by field_simp
    linarith
  have hW_Xexc_le : (W.card + Xexc.card : ℝ) ≤ 3 * δ₀ * n := by
    have : (W.card : ℝ) ≤ δ₀ * n := by
      calc (W.card : ℝ) ≤ (δ₀ / (4 * sMax)) * n := hW_le
        _ ≤ δ₀ * n := mul_le_mul_of_nonneg_right
            (div_le_self hδ₀_pos.le (by linarith only [hsMax_pos])) hn_pos.le
    linarith only [this, hXexc_card]
  have hW_Xexc_le_S : W.card + Xexc.card ≤ S.card := by
    have : (W.card + Xexc.card : ℝ) ≤ S.card := by
      have hδ0_le : 3 * δ₀ ≤ δ := by rw [hδ₀_def]; linarith only [hδ]
      have hmul' : 3 * δ₀ * n ≤ δ * n := mul_le_mul_of_nonneg_right hδ0_le hn_pos.le
      linarith only [hW_Xexc_le, hS_big, hmul']
    exact_mod_cast this
  -- Partition Fin n into W, Xexc, Xall, Yset
  have hpart_W_Xm : Disjoint W (Finset.univ.biUnion Xm) := by
    rw [Finset.disjoint_left]; intro v hvW hvX
    simp only [Xm, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hvX
    obtain ⟨_, j, _, hvj⟩ := hvX
    simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and] at hvj
    exact hvj.1 hvW
  have hpart_W_Y : Disjoint W Yset := by
    rw [Finset.disjoint_left]; intro v hvW hvY
    simp only [Yset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hvY
    obtain ⟨_, _, hvj⟩ := hvY
    simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and] at hvj
    exact hvj.1 hvW
  have hpart_Xm_Y : Disjoint (Finset.univ.biUnion Xm) Yset := by
    rw [Finset.disjoint_left]; intro v hvX hvY
    simp only [Xm, Yset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hvX hvY
    obtain ⟨m, j₁, hj1, hv1⟩ := hvX; obtain ⟨j₂, hj2, hv2⟩ := hvY
    have hjeq : j₁ = j₂ := by
      by_contra hjne; exact Finset.disjoint_left.mp (hcomp_disj j₁ j₂ hjne) hv1 hv2
    subst hjeq
    have := hj1.symm.trans hj2
    simp only [Yval, Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at this
    omega
  have hpart_union : W ∪ Xexc ∪ Xall ∪ Yset = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hvW : v ∈ W
    · exact Or.inl (Or.inl (Or.inl hvW))
    · let j := compIdx v hvW
      have hvj : v ∈ compOf j := hcompIdx_mem v hvW
      by_cases hcY : c j = Yval
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcY⟩, hvj⟩)
      · have hlt : (c j).val < numB := by
          have := (c j).isLt; have hne : (c j).val ≠ numB := fun e => hcY (Fin.ext e); omega
        have hvXm : v ∈ Finset.univ.biUnion Xm :=
          Finset.mem_biUnion.mpr ⟨⟨(c j).val, hlt⟩, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Fin.ext rfl⟩, hvj⟩⟩
        by_cases hvA : v ∈ Xall
        · exact Or.inl (Or.inr hvA)
        · exact Or.inl (Or.inl (Or.inr (Finset.mem_sdiff.mpr ⟨hvXm, hvA⟩)))
  -- Reserve Sres ⊆ S of size W.card + Xexc.card; set Srem := (S \ Sres) ∪ A
  obtain ⟨Sres, hSres_sub, hSres_card⟩ := Finset.exists_subset_card_eq hW_Xexc_le_S
  let Srem : Finset (Fin (2 * n - 1)) := (S \ Sres) ∪ A
  have hSrem_card : Srem.card = Yset.card := by
    have hd1 : Disjoint (S \ Sres) A := Disjoint.mono_left Finset.sdiff_subset hAS.symm
    have hd2 : Disjoint (W ∪ Xexc) (Xall ∪ Yset) := by
      have hsub_all : Xall ⊆ Finset.univ.biUnion Xm :=
        Finset.biUnion_subset.mpr fun m _ => le_trans (hXuse_sub m) (Finset.subset_biUnion_of_mem Xm (Finset.mem_univ m))
      have hdisj_exc : Disjoint Xexc Xall := disjoint_sdiff_self_left
      have hdisj_exc_Y : Disjoint Xexc Yset :=
        Disjoint.mono_left (Finset.sdiff_subset : Xexc ⊆ Finset.univ.biUnion Xm) hpart_Xm_Y
      exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨Disjoint.mono_right hsub_all hpart_W_Xm, hpart_W_Y⟩,
         Finset.disjoint_union_right.mpr ⟨hdisj_exc, hdisj_exc_Y⟩⟩
    have hdisj_WE : Disjoint W Xexc := Disjoint.mono_right Finset.sdiff_subset hpart_W_Xm
    have hdisj_AY : Disjoint Xall Yset :=
      Disjoint.mono_left (Finset.biUnion_subset.mpr fun m _ => le_trans (hXuse_sub m) (Finset.subset_biUnion_of_mem Xm (Finset.mem_univ m))) hpart_Xm_Y
    have hcard_univ : W.card + Xexc.card + Xall.card + Yset.card = n := by
      have h1 := Finset.card_union_of_disjoint hd2
      rw [Finset.card_union_of_disjoint hdisj_WE, Finset.card_union_of_disjoint hdisj_AY] at h1
      have h2 : ((W ∪ Xexc) ∪ (Xall ∪ Yset)).card = n := by
        rw [show (W ∪ Xexc) ∪ (Xall ∪ Yset) = W ∪ Xexc ∪ Xall ∪ Yset by ext x; simp [or_assoc],
          hpart_union, Finset.card_fin]
      omega
    have hcard_Xall : Xall.card = B.card := by
      rw [Finset.card_biUnion (fun m₁ _ m₂ _ h =>
        Disjoint.mono (hXuse_sub m₁) (hXuse_sub m₂) (hXm_disj m₁ m₂ h))]
      simp_rw [hXuse_card]; exact hBset_card_sum
    rw [Finset.card_union_of_disjoint hd1, Finset.card_sdiff, Finset.inter_eq_left.mpr hSres_sub]
    omega
  -- Bijections: W ∪ Xexc ≃ Sres, and each Xuse m ≃ Bset m
  let eWE : {v : Fin n // v ∈ W ∪ Xexc} ≃ {w : Fin (2 * n - 1) // w ∈ Sres} :=
    Fintype.equivOfCardEq (by
      have hdisj : Disjoint W Xexc := Disjoint.mono_right Finset.sdiff_subset hpart_W_Xm
      rw [Fintype.card_coe, Fintype.card_coe, Finset.card_union_of_disjoint hdisj, hSres_card])
  let eX : ∀ m : Fin numB, {v : Fin n // v ∈ Xuse m} ≃ {w : Fin (2 * n - 1) // w ∈ Bset m} :=
    fun m => Fintype.equivOfCardEq (by simp [hXuse_card m])
  -- Candidate lists for Yset in Srem
  let L : Fin n → Finset (Fin (2 * n - 1)) := fun y =>
    Srem.filter (fun w => ∀ m : Fin numB, ∀ x : {v : Fin n // v ∈ Xuse m},
      NT.Adj y x.val → ¬ C.Adj w (eX m x).val)
  -- Verify Hall's condition for Yset → Srem
  have hHall : ∀ U : Finset {y : Fin n // y ∈ Yset},
      U.card ≤ (U.biUnion (fun y => L y.val)).card := by
    intro U
    let Tset : Finset (Fin (2 * n - 1)) := Srem \ U.biUnion (fun y => L y.val)
    have hU_sub : U.biUnion (fun y => L y.val) ⊆ Srem := by
      intro w hw; simp only [Finset.mem_biUnion, L, Finset.mem_filter] at hw
      obtain ⟨_, _, hwS, _⟩ := hw; exact hwS
    have hT_card : (U.biUnion (fun y => L y.val)).card = Srem.card - Tset.card := by
      have hts : Tset.card = Srem.card - (U.biUnion (fun y => L y.val)).card := by
        dsimp only [Tset]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU_sub]
      have hle := Finset.card_le_card hU_sub; omega
    -- Show U.card + Tset.card ≤ Srem.card
    suffices hgoal : U.card + Tset.card ≤ Srem.card by omega
    by_cases hT_empty : Tset = ∅
    · rw [hT_empty, Finset.card_empty, add_zero, hSrem_card]
      exact le_trans (Finset.card_le_univ U) (by simp)
    by_cases hT_hits_S : (Tset ∩ (S \ Sres)).Nonempty
    · obtain ⟨w, hw⟩ := hT_hits_S
      simp only [Finset.mem_inter, Tset, Finset.mem_sdiff] at hw
      have hU_empty : U = ∅ := by
        by_contra hne
        obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        apply hw.1.2
        refine Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr hw.2), fun m x _ => ?_⟩⟩
        exact hI2 w (Finset.mem_union_left _ hw.2.1)
          (eX m x).val (Finset.mem_union_right _ (by
            rw [← hBset_union]; exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, (eX m x).property⟩))
      rw [hU_empty, Finset.card_empty, zero_add]
      exact Finset.card_le_card Finset.sdiff_subset
    · -- Tset is a nonempty subset of A
      have hT_sub_A : Tset ⊆ A := by
        intro w hw
        have hwS : w ∈ Srem := Finset.sdiff_subset hw
        simp only [Srem, Finset.mem_union] at hwS
        rcases hwS with hS | hA
        · exact absurd ⟨w, Finset.mem_inter.mpr ⟨hw, hS⟩⟩ hT_hits_S
        · exact hA
      -- Pick max index i : Fin d such that Tset meets aP i
      let idxSet : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => (Tset ∩ aP i).Nonempty)
      have hidx_ne : idxSet.Nonempty := by
        obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hT_empty
        have hwA := hT_sub_A hw
        rw [← ha_union, Finset.mem_biUnion] at hwA
        obtain ⟨i, _, hwi⟩ := hwA
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, Finset.mem_inter.mpr ⟨hw, hwi⟩⟩⟩
      let imax : Fin d := idxSet.max' hidx_ne
      have himax_mem : (Tset ∩ aP imax).Nonempty := (Finset.mem_filter.mp (Finset.max'_mem idxSet hidx_ne)).2
      obtain ⟨w₀, hw₀⟩ := himax_mem
      have hw₀T : w₀ ∈ Tset := (Finset.mem_inter.mp hw₀).1
      have hw₀A : w₀ ∈ aP imax := (Finset.mem_inter.mp hw₀).2
      -- Find bucket m containing imax
      obtain ⟨m, hm_in, _⟩ := hcov imax
      -- Tset ⊆ biUnion (· ≤ hi m) aP
      have hT_sub_le : Tset ⊆ (Finset.univ.filter (· ≤ hi m)).biUnion aP := by
        intro w hw
        have hwA := hT_sub_A hw
        rw [← ha_union, Finset.mem_biUnion] at hwA
        obtain ⟨i, _, hwi⟩ := hwA
        have hi_le : i ≤ imax := Finset.le_max' idxSet i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, Finset.mem_inter.mpr ⟨hw, hwi⟩⟩)
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hi_le hm_in.2⟩, hwi⟩
      -- Every y ∈ U is counted in Zcount m c
      have hU_le_Z : (U.card : ℝ) ≤ Zcount m c := by
        have hsub : U.image Subtype.val ⊆ Finset.univ.filter (fun v : Fin n =>
            ∃ hv : v ∉ W, c (compIdx v hv) = Yval ∧
              ∃ u ∈ NT.neighborFinset v, ∃ hu : u ∉ W,
                m.val ≤ (c (compIdx u hu)).val ∧ (c (compIdx u hu)).val < numB) := by
          intro v hv
          simp only [Finset.mem_image] at hv
          obtain ⟨⟨y, hyY⟩, hyU, rfl⟩ := hv
          have hy_not_W : y ∉ W := fun hw => Finset.disjoint_left.mp hpart_W_Y hw hyY
          have hy_cY : c (compIdx y hy_not_W) = Yval := by
            simp only [Yset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hyY
            obtain ⟨j, hcj, hyj⟩ := hyY
            rw [hcompIdx_eq j y hy_not_W hyj]; exact hcj
          have hw₀_not_L : w₀ ∉ L y := fun hL =>
            (Finset.mem_sdiff.mp hw₀T).2 (Finset.mem_biUnion.mpr ⟨⟨y, hyY⟩, hyU, hL⟩)
          have hw₀_Srem : w₀ ∈ Srem := Finset.sdiff_subset hw₀T
          simp only [L, Finset.mem_filter, hw₀_Srem, true_and, not_forall, not_not] at hw₀_not_L
          obtain ⟨m', x, hNTadj, hCadj⟩ := hw₀_not_L
          have hxm_mem : x.val ∈ Xm m' := hXuse_sub m' x.property
          have hxu_not_W : x.val ∉ W := fun hw =>
            Finset.disjoint_left.mp hpart_W_Xm hw (Finset.mem_biUnion.mpr ⟨m', Finset.mem_univ _, hxm_mem⟩)
          have hcx_eq : c (compIdx x.val hxu_not_W) = m'.castSucc := by
            simp only [Xm, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hxm_mem
            obtain ⟨j, hcj, hxj⟩ := hxm_mem
            rw [hcompIdx_eq j x.val hxu_not_W hxj]; exact hcj
          -- By half-graph property, eX m' x ∈ bP j with imax ≤ j, hence m ≤ m'
          have hbx_mem : (eX m' x).val ∈ Bset m' := (eX m' x).property
          simp only [Bset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hbx_mem
          obtain ⟨jb, hjb_in, hjb_mem⟩ := hbx_mem
          have hle_j : imax ≤ jb := by
            by_contra hlt; push_neg at hlt
            exact hhalf imax jb hlt w₀ hw₀A (eX m' x).val hjb_mem hCadj
          have hm_le_m' : m ≤ m' := by
            by_contra hlt; push_neg at hlt
            have := hord m' m hlt
            exact absurd (le_trans hm_in.1 hle_j) (not_le_of_gt (lt_of_le_of_lt hjb_in.2 this))
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hy_not_W, hy_cY, x.val, (mem_neighborFinset NT y x.val).mpr hNTadj, hxu_not_W, ?_, ?_⟩
          · simp [hcx_eq]; exact hm_le_m'
          · simp [hcx_eq]
        have := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Subtype.val_injective] at this
        dsimp only [Zcount]; exact_mod_cast this
      -- Compare U.card + Tset.card ≤ Srem.card using hslack (hi m) and bucketing!
      have hβ_diff :
          (((Finset.univ.filter (lo m ≤ ·)).biUnion bP).card : ℝ) / n ≤
          (((Finset.univ.filter (hi m ≤ ·)).biUnion bP).card : ℝ) / n + δ / 4 := by
        rcases hsm_or_one m with hsing | hsmall_b
        · rw [hsing]; linarith
        · have hsub : (Finset.univ.filter (lo m ≤ ·)).biUnion bP ⊆
              (Finset.univ.filter (hi m ≤ ·)).biUnion bP ∪
              (Finset.univ.filter (fun j => lo m ≤ j ∧ j ≤ hi m)).biUnion bP := by
            intro v hv
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            obtain ⟨j, hj, hvj⟩ := hv
            by_cases hhi : hi m ≤ j
            · exact Or.inl ⟨j, hhi, hvj⟩
            · exact Or.inr ⟨j, ⟨hj, le_of_not_ge hhi⟩, hvj⟩
          have hc_le : ((Finset.univ.filter (lo m ≤ ·)).biUnion bP).card ≤
              ((Finset.univ.filter (hi m ≤ ·)).biUnion bP).card +
              ∑ j ∈ Finset.univ.filter (fun j => lo m ≤ j ∧ j ≤ hi m), (bP j).card :=
            le_trans (Finset.card_le_card hsub)
              (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
          have hR : (((Finset.univ.filter (lo m ≤ ·)).biUnion bP).card : ℝ) / n ≤
              (((Finset.univ.filter (hi m ≤ ·)).biUnion bP).card : ℝ) / n +
              ∑ j ∈ Finset.univ.filter (fun j => lo m ≤ j ∧ j ≤ hi m), bWeight j := by
            simp only [bWeight, ← Finset.sum_div]
            rw [← add_div]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hc_le) hn_pos.le
          linarith
      set β₁ : ℝ := (((Finset.univ.filter (hi m ≤ ·)).biUnion bP).card : ℝ) / n
      set β₂ : ℝ := (((Finset.univ.filter (lo m ≤ ·)).biUnion bP).card : ℝ) / n
      set q : ℝ := 1 - (B.card : ℝ) / n
      have hq_nn : 0 ≤ q := by dsimp only [q]; linarith only [hB_le_n]
      have hq_le1 : q ≤ 1 := by
        have hbn : 0 ≤ (B.card : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hn_pos.le
        dsimp only [q]; linarith only [hbn]
      have hβ1_nn : 0 ≤ β₁ := div_nonneg (Nat.cast_nonneg _) hn_pos.le
      have hβ1_le1 : β₁ ≤ 1 := by
        rw [div_le_one hn_pos]
        exact Nat.cast_le.mpr (le_trans (Finset.card_le_card (by
          rw [← hb_union]; exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _)))
          (by omega : B.card ≤ n))
      have hlip : (1 - (1 - (β₂ + δ₀)) ^ 2) ≤ (1 - (1 - β₁) ^ 2) + δ / 2 + 2 * δ₀ := by
        have hstep : β₂ + δ₀ ≤ β₁ + δ / 4 + δ₀ := by linarith only [hβ_diff]
        have hf : ∀ x y : ℝ, 0 ≤ x → x ≤ y → (1 - (1 - y) ^ 2) - (1 - (1 - x) ^ 2) ≤ 2 * (y - x) := by
          intro x y hx hxy; nlinarith [sq_nonneg (y - x)]
        have h12 : β₁ ≤ β₂ := by
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          exact_mod_cast Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact le_trans (hlohi m) hj)
        have := hf β₁ (β₂ + δ₀) hβ1_nn (by linarith only [h12, hδ₀_pos])
        linarith only [this, hstep]
      have hfin_R : (U.card : ℝ) + (Tset.card : ℝ) ≤ (Srem.card : ℝ) := by
        have hSrem_ge : q * n - 3 * δ₀ * n ≤ (Srem.card : ℝ) := by
          have hd1 : Disjoint (S \ Sres) A := Disjoint.mono_left Finset.sdiff_subset hAS.symm
          have h1 : Srem.card = S.card + A.card - Sres.card := by
            rw [Finset.card_union_of_disjoint hd1, Finset.card_sdiff, Finset.inter_eq_left.mpr hSres_sub]
            have := Finset.card_le_card hSres_sub; omega
          have h2 : (S.card : ℝ) + A.card = q * n := by
            have htotR : (A.card : ℝ) + S.card + B.card = n := by exact_mod_cast htot
            have hqn : q * n = (n : ℝ) - B.card := by dsimp only [q]; field_simp [hn_pos.ne']
            linarith only [htotR, hqn]
          have h3 : (Sres.card : ℝ) ≤ 3 * δ₀ * n := by rw [hSres_card]; push_cast; exact hW_Xexc_le
          have h4 : (Srem.card : ℝ) = (S.card : ℝ) + A.card - Sres.card := by
            rw [h1, Nat.cast_sub (by have := Finset.card_le_card hSres_sub; omega), Nat.cast_add]
          linarith only [h2, h3, h4]
        have hsl := hslack (hi m)
        have hT_le : (Tset.card : ℝ) ≤ ((Finset.univ.filter (· ≤ hi m)).biUnion aP).card :=
          Nat.cast_le.mpr (Finset.card_le_card hT_sub_le)
        have hZ_up : (U.card : ℝ) ≤ n * q * (1 - (1 - β₁) ^ 2) + n * (δ / 2 + 2 * δ₀) + 4 + tZ := by
          have hU_lt := lt_of_le_of_lt hU_le_Z (hc_Z m)
          have hEZ' := hEZ m
          have hnq_nn : 0 ≤ (n : ℝ) * q := mul_nonneg hn_pos.le hq_nn
          have hmul : (n : ℝ) * q * (1 - (1 - (β₂ + δ₀)) ^ 2) ≤ (n : ℝ) * q * ((1 - (1 - β₁) ^ 2) + δ / 2 + 2 * δ₀) :=
            mul_le_mul_of_nonneg_left hlip hnq_nn
          have hd_nn : 0 ≤ δ / 2 + 2 * δ₀ := by linarith only [hδ, hδ₀_pos]
          have hq_step : (n : ℝ) * q * (δ / 2 + 2 * δ₀) ≤ (n : ℝ) * (δ / 2 + 2 * δ₀) := by
            have hnq : (n : ℝ) * q ≤ n := by nlinarith only [hq_le1, hn_pos]
            nlinarith only [hnq, hd_nn]
          nlinarith only [hU_lt, hEZ', hmul, hq_step]
        have hsl_n : ((Finset.univ.filter (· ≤ hi m)).biUnion aP).card + δ * n ≤
            n * q * (1 - β₁) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_right hsl hn_pos.le
          have hL : (((Finset.univ.filter (· ≤ hi m)).biUnion aP).card / (n : ℝ) + δ) * n =
              ((Finset.univ.filter (· ≤ hi m)).biUnion aP).card + δ * n := by
            rw [add_mul, div_mul_cancel₀ _ hn_pos.ne']
          have hR : q * (1 - β₁) ^ 2 * n = n * q * (1 - β₁) ^ 2 := by ring
          rw [hL, hR] at hmul; exact hmul
        have hn_big : (32 : ℝ) / δ < n := by
          have hpos_t : 0 < 48 * ((16 * sMax / δ₀) + 1) * sMax ^ 3 / δ₀ ^ 2 := by positivity
          have hn' := hn; rw [one_mul] at hn'
          linarith only [hn', hpos_t]
        have h4_lt : (4 : ℝ) < (δ / 8) * n := by
          have hmul := mul_lt_mul_of_pos_left hn_big (show (0 : ℝ) < δ / 8 from div_pos hδ (by norm_num))
          have hL : (δ / 8) * ((32 : ℝ) / δ) = 4 := by
            calc (δ / 8) * ((32 : ℝ) / δ) = (δ * 32) / (8 * δ) := by rw [div_mul_div_comm]
              _ = (4 * (8 * δ)) / (8 * δ) := by congr 1; ring
              _ = 4 := mul_div_cancel_right₀ 4 (mul_ne_zero (by norm_num) hδ.ne')
          rw [hL] at hmul; exact hmul
        have hlin_id : (n : ℝ) * (δ / 2 + 2 * δ₀) + tZ + 3 * δ₀ * n + (δ / 8) * n =
            δ * n := by dsimp only [tZ]; rw [hδ₀_def]; ring
        have hq_id : (n : ℝ) * q * (1 - (1 - β₁) ^ 2) + (n : ℝ) * q * (1 - β₁) ^ 2 = q * n := by ring
        linarith only [hSrem_ge, hT_le, hZ_up, hsl_n, h4_lt, hlin_id, hq_id]
      exact_mod_cast hfin_R
  -- Apply Hall's marriage theorem to get an injective embedding g : Yset → Srem
  obtain ⟨g, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun y : {v : Fin n // v ∈ Yset} => L y.val)).mp hHall
  -- Assemble the full embedding f : Fin n → Fin (2 * n - 1)
  let f : Fin n → Fin (2 * n - 1) := fun v =>
    if h1 : v ∈ W ∪ Xexc then (eWE ⟨v, h1⟩).val
    else if h2 : v ∈ Yset then g ⟨v, h2⟩
    else
      have hm : ∃ m : Fin numB, v ∈ Xuse m := by
        have hv : v ∈ W ∪ Xexc ∪ Xall ∪ Yset := by rw [hpart_union]; exact Finset.mem_univ v
        simp only [Finset.mem_union] at hv
        rcases hv with (h | h) | h
        · exact absurd (Finset.mem_union.mpr h) h1
        · exact Finset.mem_biUnion.mp h |> fun ⟨m, _, hm⟩ => ⟨m, hm⟩
        · exact absurd h h2
      (eX hm.choose ⟨v, hm.choose_spec⟩).val
  have hf_in_Sres : ∀ v (h : v ∈ W ∪ Xexc), f v ∈ Sres := fun v h => by
    dsimp only [f]; rw [dif_pos h]; exact (eWE ⟨v, h⟩).property
  have hf_in_Srem : ∀ v (h : v ∈ Yset), f v ∈ Srem := fun v h => by
    have h1 : v ∉ W ∪ Xexc := fun hwe => by
      rcases Finset.mem_union.mp hwe with hw | he
      · exact Finset.disjoint_left.mp hpart_W_Y hw h
      · exact Finset.disjoint_left.mp (Disjoint.mono_left (Finset.sdiff_subset : Xexc ⊆ Finset.univ.biUnion Xm) hpart_Xm_Y) he h
    dsimp only [f]; rw [dif_neg h1, dif_pos h]
    exact (Finset.mem_filter.mp (hgmem ⟨v, h⟩)).1
  have hf_in_B : ∀ m v (h : v ∈ Xuse m), f v = (eX m ⟨v, h⟩).val := by
    intro m v h
    have hvXm : v ∈ Finset.univ.biUnion Xm :=
      Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, hXuse_sub m h⟩
    have h1 : v ∉ W ∪ Xexc := fun hwe => by
      rcases Finset.mem_union.mp hwe with hw | he
      · exact Finset.disjoint_left.mp hpart_W_Xm hw hvXm
      · exact (Finset.mem_sdiff.mp he).2 (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, h⟩)
    have h2 : v ∉ Yset := fun hy => Finset.disjoint_left.mp hpart_Xm_Y hvXm hy
    dsimp only [f]; rw [dif_neg h1, dif_neg h2]
    have hm_uniq : ∀ m' : Fin numB, v ∈ Xuse m' → m' = m := fun m' h' => by
      by_contra hne
      exact Finset.disjoint_left.mp (hXm_disj m' m hne) (hXuse_sub m' h') (hXuse_sub m h)
    have h_eq : ∀ (m₁ : Fin numB) (h₁ : v ∈ Xuse m₁), (eX m₁ ⟨v, h₁⟩).val = (eX m ⟨v, h⟩).val :=
      fun m₁ h₁ => by obtain rfl := hm_uniq m₁ h₁; rfl
    exact h_eq _ _
  have hSres_disj_Srem : Disjoint Sres Srem :=
    Finset.disjoint_union_right.mpr ⟨disjoint_sdiff_self_right, Disjoint.mono_left hSres_sub hAS.symm⟩
  have hSres_disj_B : Disjoint Sres B := Disjoint.mono_left hSres_sub hSB
  have hSrem_disj_B : Disjoint Srem B :=
    Finset.disjoint_union_left.mpr ⟨Disjoint.mono_left (Finset.sdiff_subset : S \ Sres ⊆ S) hSB, hAB⟩
  have hf_inj : Function.Injective f := by
    intro u v huv
    have hclass : ∀ x, x ∈ W ∪ Xexc ∨ x ∈ Yset ∨ ∃ m, x ∈ Xuse m := fun x => by
      have hx : x ∈ W ∪ Xexc ∪ Xall ∪ Yset := by rw [hpart_union]; exact Finset.mem_univ x
      simp only [Finset.mem_union] at hx
      rcases hx with (h | h) | h
      · exact Or.inl (Finset.mem_union.mpr h)
      · exact Or.inr (Or.inr (Finset.mem_biUnion.mp h |> fun ⟨m, _, hm⟩ => ⟨m, hm⟩))
      · exact Or.inr (Or.inl h)
    rcases hclass u with hu | hu | ⟨mu, hu⟩ <;> rcases hclass v with hv | hv | ⟨mv, hv⟩
    · simp only [f, hu, hv, ↓reduceDIte] at huv
      exact congrArg Subtype.val (eWE.injective (Subtype.ext huv))
    · exact absurd (huv ▸ hf_in_Sres u hu) (Finset.disjoint_left.mp hSres_disj_Srem · (hf_in_Srem v hv))
    · have hB : f v ∈ B := by rw [hf_in_B mv v hv, ← hBset_union]; exact Finset.mem_biUnion.mpr ⟨mv, Finset.mem_univ _, (eX mv ⟨v, hv⟩).property⟩
      exact absurd hB (Finset.disjoint_left.mp hSres_disj_B (huv ▸ hf_in_Sres u hu))
    · exact absurd (huv.symm ▸ hf_in_Sres v hv) (Finset.disjoint_left.mp hSres_disj_Srem · (hf_in_Srem u hu))
    · have h1 : u ∉ W ∪ Xexc := fun h => absurd (hf_in_Sres u h) (Finset.disjoint_left.mp hSres_disj_Srem · (hf_in_Srem u hu))
      have h2 : v ∉ W ∪ Xexc := fun h => absurd (hf_in_Sres v h) (Finset.disjoint_left.mp hSres_disj_Srem · (hf_in_Srem v hv))
      simp only [f, h1, h2, hu, hv, ↓reduceDIte] at huv
      exact congrArg Subtype.val (hginj huv)
    · have hB : f v ∈ B := by rw [hf_in_B mv v hv, ← hBset_union]; exact Finset.mem_biUnion.mpr ⟨mv, Finset.mem_univ _, (eX mv ⟨v, hv⟩).property⟩
      exact absurd hB (Finset.disjoint_left.mp hSrem_disj_B (huv ▸ hf_in_Srem u hu))
    · have hB : f u ∈ B := by rw [hf_in_B mu u hu, ← hBset_union]; exact Finset.mem_biUnion.mpr ⟨mu, Finset.mem_univ _, (eX mu ⟨u, hu⟩).property⟩
      exact absurd hB (Finset.disjoint_left.mp hSres_disj_B (huv.symm ▸ hf_in_Sres v hv))
    · have hB : f u ∈ B := by rw [hf_in_B mu u hu, ← hBset_union]; exact Finset.mem_biUnion.mpr ⟨mu, Finset.mem_univ _, (eX mu ⟨u, hu⟩).property⟩
      exact absurd hB (Finset.disjoint_left.mp hSrem_disj_B (huv.symm ▸ hf_in_Srem v hv))
    · rw [hf_in_B mu u hu, hf_in_B mv v hv] at huv
      have hmeq : mu = mv := by
        by_contra hne
        exact Finset.disjoint_left.mp (hBset_disj mu mv hne) (eX mu ⟨u, hu⟩).property (huv ▸ (eX mv ⟨v, hv⟩).property)
      subst hmeq
      exact congrArg Subtype.val ((eX mu).injective (Subtype.ext huv))
  -- Verify every edge of G maps to a non-edge of C
  have hf_I1 : ∀ v, v ∈ W ∪ Xexc ∨ v ∈ Yset → f v ∈ A ∪ S := by
    intro v hv
    rcases hv with h | h
    · exact Finset.mem_union_right _ (hSres_sub (hf_in_Sres v h))
    · have := hf_in_Srem v h; simp only [Srem, Finset.mem_union] at this
      rcases this with hs | ha
      · exact Finset.mem_union_right _ (Finset.sdiff_subset hs)
      · exact Finset.mem_union_left _ ha
  have hf_I2 : ∀ v, v ∈ W ∪ Xexc ∨ (∃ m, v ∈ Xuse m) → f v ∈ S ∪ B := by
    intro v hv
    rcases hv with h | ⟨m, h⟩
    · exact Finset.mem_union_left _ (hSres_sub (hf_in_Sres v h))
    · rw [hf_in_B m v h]
      exact Finset.mem_union_right _ (by rw [← hBset_union]; exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, (eX m ⟨v, h⟩).property⟩)
  refine isContained_iff_exists_le_comap.mpr ⟨⟨f, hf_inj⟩, fun u v huv => ?_⟩
  change Cᶜ.Adj (f u) (f v)
  rw [compl_adj]
  refine ⟨hf_inj.ne (G.ne_of_adj huv), ?_⟩
  have hclass : ∀ x, x ∈ W ∪ Xexc ∨ x ∈ Yset ∨ ∃ m, x ∈ Xuse m := fun x => by
    have hx : x ∈ W ∪ Xexc ∪ Xall ∪ Yset := by rw [hpart_union]; exact Finset.mem_univ x
    simp only [Finset.mem_union] at hx
    rcases hx with (h | h) | h
    · exact Or.inl (Finset.mem_union.mpr h)
    · exact Or.inr (Or.inr (Finset.mem_biUnion.mp h |> fun ⟨m, _, hm⟩ => ⟨m, hm⟩))
    · exact Or.inr (Or.inl h)
  -- Helper: no T-edge between Yset and Xuse m!
  have hno_T_YX : ∀ y ∈ Yset, ∀ m x, x ∈ Xuse m → ¬ T.Adj y x := by
    intro y hy m x hx hTadj
    have hyW : y ∉ W := fun h => Finset.disjoint_left.mp hpart_W_Y h hy
    have hxW : x ∉ W := fun h => Finset.disjoint_left.mp hpart_W_Xm h
      (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, hXuse_sub m hx⟩)
    have hsame : compIdx y hyW = compIdx x hxW := by
      simp only [compIdx]
      congr 1; exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hTadj)
    have hcy : c (compIdx y hyW) = Yval := by
      simp only [Yset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨j, hcj, hyj⟩ := hy; rw [hcompIdx_eq j y hyW hyj]; exact hcj
    have hcx : c (compIdx x hxW) = m.castSucc := by
      have hxm := hXuse_sub m hx
      simp only [Xm, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hxm
      obtain ⟨j, hcj, hxj⟩ := hxm; rw [hcompIdx_eq j x hxW hxj]; exact hcj
    have := hcy.symm.trans (hsame ▸ hcx)
    simp only [Yval, Fin.ext_iff, Fin.val_last, Fin.val_castSucc] at this
    omega
  rcases hclass u with hu | hu | ⟨mu, hu⟩ <;> rcases hclass v with hv | hv | ⟨mv, hv⟩
  · exact hI1 _ (hf_I1 u (Or.inl hu)) _ (hf_I1 v (Or.inl hv))
  · exact hI1 _ (hf_I1 u (Or.inl hu)) _ (hf_I1 v (Or.inr hv))
  · exact hI2 _ (hf_I2 u (Or.inl hu)) _ (hf_I2 v (Or.inr ⟨mv, hv⟩))
  · exact hI1 _ (hf_I1 u (Or.inr hu)) _ (hf_I1 v (Or.inl hv))
  · exact hI1 _ (hf_I1 u (Or.inr hu)) _ (hf_I1 v (Or.inr hv))
  · have hNT : NT.Adj u v := ⟨huv, hno_T_YX u hu mv v hv⟩
    have h1 : u ∉ W ∪ Xexc := fun h => absurd (hf_in_Sres u h) (Finset.disjoint_left.mp hSres_disj_Srem · (hf_in_Srem u hu))
    rw [show f u = g ⟨u, hu⟩ by dsimp only [f]; rw [dif_neg h1, dif_pos hu], hf_in_B mv v hv]
    exact (Finset.mem_filter.mp (hgmem ⟨u, hu⟩)).2 mv ⟨v, hv⟩ hNT
  · exact hI2 _ (hf_I2 u (Or.inr ⟨mu, hu⟩)) _ (hf_I2 v (Or.inl hv))
  · have hNT : NT.Adj v u := ⟨huv.symm, hno_T_YX v hv mu u hu⟩
    have h1 : v ∉ W ∪ Xexc := fun h => absurd (hf_in_Sres v h) (Finset.disjoint_left.mp hSres_disj_Srem · (hf_in_Srem v hv))
    rw [show f v = g ⟨v, hv⟩ by dsimp only [f]; rw [dif_neg h1, dif_pos hv], hf_in_B mu u hu]
    exact fun hC => (Finset.mem_filter.mp (hgmem ⟨v, hv⟩)).2 mu ⟨u, hu⟩ hNT hC.symm
  · exact hI2 _ (hf_I2 u (Or.inr ⟨mu, hu⟩)) _ (hf_I2 v (Or.inr ⟨mv, hv⟩))

-- ============================================================================
-- Section 5: All-k Andrásfai Theorem via 3-arc inequality + quadratic bound
-- ============================================================================

private lemma andrasfai_quad {q x : ℝ} (hq_lo : 1 / 2 ≤ q) (hq_hi : q < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 - q) :
    min (1 / 6) (2 * (1 - q) ^ 2) ≤ q * x ^ 2 + (1 - 2 * q) * x + (1 - q) := by
  by_cases hq : q ≤ 3 / 4
  · refine le_trans (min_le_left _ _) ?_
    have hcomp : q * x ^ 2 + (1 - 2 * q) * x + (1 - q) =
        q * (x - (2 * q - 1) / (2 * q)) ^ 2 + (-8 * q ^ 2 + 8 * q - 1) / (4 * q) := by
      field_simp; ring
    rw [hcomp]
    have hsq : 0 ≤ q * (x - (2 * q - 1) / (2 * q)) ^ 2 := by positivity
    have hnum : (1 : ℝ) / 2 ≤ -8 * q ^ 2 + 8 * q - 1 := by nlinarith
    have hfrac : (1 : ℝ) / 6 ≤ (-8 * q ^ 2 + 8 * q - 1) / (4 * q) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    linarith
  · push_neg at hq
    refine le_trans (min_le_right _ _) ?_
    have h1 : 0 ≤ 1 - q - x := by linarith
    have hfactor : q * x ^ 2 + (1 - 2 * q) * x + (1 - q) - (1 - q) ^ 2 * (2 + q) =
        (1 - q - x) * ((2 * q - 1) - q * x - q * (1 - q)) := by ring
    have hpos2 : 0 ≤ (2 * q - 1) - q * x - q * (1 - q) := by nlinarith
    nlinarith [mul_nonneg h1 hpos2, sq_nonneg (1 - q)]

set_option maxHeartbeats 800000 in
private lemma andrasfai_to_half_graph {n k : ℕ} (hk : 2 ≤ k) (hn : 10000 ≤ n)
    (C : SimpleGraph (Fin (2 * n - 1)))
    (hα : ∀ I : Finset (Fin (2 * n - 1)), (∀ u ∈ I, ∀ v ∈ I, ¬ C.Adj u v) → 100 * I.card ≤ 99 * n)
    (φ : Fin (2 * n - 1) → Fin (3 * k - 1))
    (hφ : ∀ u v, C.Adj u v →
      k ≤ ((φ v).val + (3 * k - 1) - (φ u).val) % (3 * k - 1) ∧
      ((φ v).val + (3 * k - 1) - (φ u).val) % (3 * k - 1) ≤ 2 * k - 1) :
    ∃ (A S B : Finset (Fin (2 * n - 1))) (d : ℕ)
      (aP bP : Fin d → Finset (Fin (2 * n - 1))),
      0 < d ∧ Disjoint A S ∧ Disjoint A B ∧ Disjoint S B ∧
      (∀ u ∈ A ∪ S, ∀ v ∈ A ∪ S, ¬ C.Adj u v) ∧
      (∀ u ∈ S ∪ B, ∀ v ∈ S ∪ B, ¬ C.Adj u v) ∧
      A.card + S.card + B.card = n ∧
      (∀ i j, i ≠ j → Disjoint (aP i) (aP j)) ∧
      Finset.univ.biUnion aP = A ∧
      (∀ i j, i ≠ j → Disjoint (bP i) (bP j)) ∧
      Finset.univ.biUnion bP = B ∧
      (∀ i j : Fin d, j < i → ∀ u ∈ aP i, ∀ v ∈ bP j, ¬ C.Adj u v) ∧
      (∀ i : Fin d,
        ((Finset.univ.filter (· ≤ i)).biUnion aP).card * (10000 * n ^ 2) + n ^ 3 ≤
        10000 * (n - B.card) * (n - ((Finset.univ.filter (i ≤ ·)).biUnion bP).card) ^ 2) := by
  classical
  let m : ℕ := 3 * k - 1
  have hm_pos : 0 < m := by omega
  have hmod_cancel : ∀ x y : ℕ, ((x + y) % m + m - x % m) % m = y % m := by
    intro x y
    have hx : x % m < m := Nat.mod_lt x hm_pos
    have hy : y % m < m := Nat.mod_lt y hm_pos
    rw [Nat.add_mod]
    by_cases hlt : x % m + y % m < m
    · rw [Nat.mod_eq_of_lt hlt, show x % m + y % m + m - x % m = y % m + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    · have hge : m ≤ x % m + y % m := le_of_not_gt hlt
      rw [show (x % m + y % m) % m = x % m + y % m - m by
            conv_lhs => rw [show x % m + y % m = (x % m + y % m - m) + m by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
          show x % m + y % m - m + m - x % m = y % m by omega,
          Nat.mod_eq_of_lt hy]
  have hne_mod_lt : ∀ x y : ℕ, x < y → y - x < m → x % m ≠ y % m := by
    intro x y hxy hlt heq
    have hx := Nat.div_add_mod x m
    have hy := Nat.div_add_mod y m
    have hsub : y - x = m * (y / m - x / m) := by rw [Nat.mul_sub_left_distrib]; omega
    by_cases h0 : y / m - x / m = 0
    · rw [h0, mul_zero] at hsub; omega
    · have h1 : m ≤ y - x := by rw [hsub]; exact Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero h0)
      omega
  have hne_mod : ∀ a b : ℕ, a < m → b < m → a ≠ b → ∀ θ : ℕ, (θ + a) % m ≠ (θ + b) % m := by
    intro a b ha hb hne θ
    rcases lt_or_gt_of_ne hne with h | h
    · exact hne_mod_lt _ _ (by omega) (by omega)
    · exact (hne_mod_lt _ _ (by omega) (by omega)).symm
  let fiber : ℕ → Finset (Fin (2 * n - 1)) := fun t =>
    Finset.univ.filter (fun v => (φ v).val = t % m)
  let arc : ℕ → Finset (Fin (2 * n - 1)) := fun θ =>
    (Finset.range k).biUnion (fun r => fiber (θ + r))
  have hfiber_disj : ∀ a b : ℕ, a % m ≠ b % m → Disjoint (fiber a) (fiber b) := by
    intro a b hne; rw [Finset.disjoint_left]; intro v h1 h2
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  have harc_indep : ∀ θ : ℕ, ∀ u ∈ arc θ, ∀ v ∈ arc θ, ¬ C.Adj u v := by
    intro θ u hu v hv had
    simp only [arc, Finset.mem_biUnion, Finset.mem_range, fiber, Finset.mem_filter,
      Finset.mem_univ, true_and] at hu hv
    obtain ⟨r₁, hr₁, hfu⟩ := hu; obtain ⟨r₂, hr₂, hfv⟩ := hv
    have hdiff := hφ u v had
    rw [hfu, hfv] at hdiff
    by_cases hle : r₁ ≤ r₂
    · have hmod : ((θ + r₂) % m + m - (θ + r₁) % m) % m = r₂ - r₁ := by
        rw [show θ + r₂ = (θ + r₁) + (r₂ - r₁) by omega, hmod_cancel, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hdiff; omega
    · have hmod : ((θ + r₂) % m + m - (θ + r₁) % m) % m = m - (r₁ - r₂) := by
        have h1 : (θ + r₂) % m = ((θ + r₁) + (m - (r₁ - r₂))) % m := by
          rw [show (θ + r₁) + (m - (r₁ - r₂)) = (θ + r₂) + m by omega, Nat.add_mod_right]
        rw [h1, hmod_cancel, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hdiff; omega
  have harc_card : ∀ θ : ℕ, (arc θ).card = ∑ r ∈ Finset.range k, (fiber (θ + r)).card := by
    intro θ
    refine Finset.card_biUnion fun r₁ hr₁ r₂ hr₂ hne => hfiber_disj _ _ ?_
    simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    exact hne_mod r₁ r₂ (by omega) (by omega) hne θ
  have hsum_all : ∑ t ∈ Finset.range m, (fiber t).card = 2 * n - 1 := by
    have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) fiber := fun a ha b hb hne =>
      hfiber_disj a b (by
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb])
    rw [← Finset.card_biUnion hdisj]
    have hu : (Finset.range m).biUnion fiber = Finset.univ := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_range, fiber, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      exact ⟨(φ v).val, (φ v).isLt, (Nat.mod_eq_of_lt (φ v).isLt).symm⟩
    rw [hu, Finset.card_fin]
  -- Pick θ₀ maximizing (arc θ).card
  obtain ⟨θ₀, _, hθ₀_max⟩ := Finset.exists_max_image (Finset.range m) (fun θ => (arc θ).card)
    ⟨0, Finset.mem_range.mpr hm_pos⟩
  have hθ₀_ge : ∀ θ : ℕ, (arc θ).card ≤ (arc θ₀).card := fun θ => by
    have heq : arc θ = arc (θ % m) := by
      simp only [arc]; refine Finset.biUnion_congr rfl fun r _ => ?_
      ext v; simp [fiber, Nat.add_mod]
    rw [heq]; exact hθ₀_max (θ % m) (Finset.mem_range.mpr (Nat.mod_lt _ hm_pos))
  -- Double counting gives m * (arc θ₀).card ≥ k * (2n - 1), hence q ≥ 1/2
  have hsum_arcs : ∑ θ ∈ Finset.range m, (arc θ).card = k * (2 * n - 1) := by
    simp_rw [harc_card]; rw [Finset.sum_comm]
    have hrot : ∀ r : ℕ, ∑ θ ∈ Finset.range m, (fiber (θ + r)).card = 2 * n - 1 := by
      intro r
      trans ∑ t ∈ Finset.range m, (fiber t).card
      · refine Finset.sum_bij (fun θ _ => (θ + r) % m) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_range.mpr (Nat.mod_lt _ hm_pos)
        · intro a ha b hb h
          simp only [Finset.mem_range] at ha hb
          by_contra hne
          exact hne_mod a b ha hb hne r (by rwa [Nat.add_comm r a, Nat.add_comm r b])
        · intro t ht; simp only [Finset.mem_range] at ht
          refine ⟨(t + m - r % m) % m, Finset.mem_range.mpr (Nat.mod_lt _ hm_pos), ?_⟩
          have hr : r % m < m := Nat.mod_lt r hm_pos
          have hr_le : r % m ≤ r := Nat.mod_le r m
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show t + m - r % m + r = (t + (r - r % m)) + m by omega,
            Nat.add_mod_right, Nat.add_mod,
            show r - r % m = m * (r / m) from Nat.sub_eq_of_eq_add (by linarith [Nat.div_add_mod r m]),
            Nat.mul_mod_right, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ht]
        · intro θ _; simp [fiber]
      · exact hsum_all
    simp_rw [hrot, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hq_lo_nat : n ≤ 2 * (arc θ₀).card := by
    have hle : ∑ θ ∈ Finset.range m, (arc θ).card ≤ m * (arc θ₀).card := by
      calc ∑ θ ∈ Finset.range m, (arc θ).card ≤ ∑ _θ ∈ Finset.range m, (arc θ₀).card :=
            Finset.sum_le_sum fun θ _ => hθ₀_ge θ
        _ = m * (arc θ₀).card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hsum_arcs] at hle
    have hz : (k : ℤ) * (2 * (n : ℤ) - 1) ≤ (3 * (k : ℤ) - 1) * ((arc θ₀).card : ℤ) := by
      have := hle
      dsimp only [m] at this
      zify [show 1 ≤ 2 * n by omega, show 1 ≤ 3 * k by omega] at this
      exact this
    have hk_z : (2 : ℤ) ≤ k := by exact_mod_cast hk
    have hn_z : (10000 : ℤ) ≤ n := by exact_mod_cast hn
    have : (n : ℤ) ≤ 2 * (arc θ₀).card := by nlinarith
    exact_mod_cast this
  have hq_hi_nat : 100 * (arc θ₀).card ≤ 99 * n := hα (arc θ₀) (harc_indep θ₀)
  set Q : ℕ := (arc θ₀).card
  set E : ℕ := n - Q
  have hE_pos : 0 < E := by omega
  have hE_ge : n ≤ 100 * E := by omega
  -- Find minimal d ∈ [1, k - 1] such that ∑_{j < d} |fiber (θ₀ + k + j)| ≥ E
  have hfull_ge : E ≤ ∑ j ∈ Finset.range (k - 1), (fiber (θ₀ + k + j)).card := by
    have hrot : (arc θ₀).card + (∑ j ∈ Finset.range (k - 1), (fiber (θ₀ + k + j)).card) +
        (arc (θ₀ + 2 * k - 1)).card = 2 * n - 1 := by
      rw [harc_card, harc_card]
      have hshift : ∑ r ∈ Finset.range m, (fiber (θ₀ + r)).card = 2 * n - 1 := by
        trans ∑ t ∈ Finset.range m, (fiber t).card
        · refine Finset.sum_bij (fun r _ => (θ₀ + r) % m) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_range.mpr (Nat.mod_lt _ hm_pos)
          · intro a ha b hb h
            simp only [Finset.mem_range] at ha hb
            by_contra hne; exact hne_mod a b ha hb hne θ₀ h
          · intro t ht; simp only [Finset.mem_range] at ht
            refine ⟨(t + m - θ₀ % m) % m, Finset.mem_range.mpr (Nat.mod_lt _ hm_pos), ?_⟩
            have hθ : θ₀ % m < m := Nat.mod_lt θ₀ hm_pos
            have hθ_le : θ₀ % m ≤ θ₀ := Nat.mod_le θ₀ m
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show θ₀ + (t + m - θ₀ % m) = (t + (θ₀ - θ₀ % m)) + m by omega,
              Nat.add_mod_right, Nat.add_mod,
              show θ₀ - θ₀ % m = m * (θ₀ / m) from Nat.sub_eq_of_eq_add (by linarith [Nat.div_add_mod θ₀ m]),
              Nat.mul_mod_right, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ht]
          · intro r _; simp [fiber]
        · exact hsum_all
      have hd1 : Disjoint (Finset.range k) ((Finset.range (k - 1)).image (k + ·)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_image] at hx1 hx2
        obtain ⟨j, hj, rfl⟩ := hx2; omega
      have hd2 : Disjoint (Finset.range k ∪ (Finset.range (k - 1)).image (k + ·))
          ((Finset.range k).image (2 * k - 1 + ·)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image] at hx1 hx2
        obtain ⟨j, hj, rfl⟩ := hx2
        rcases hx1 with h1 | ⟨j', hj', hje⟩ <;> omega
      have hun : Finset.range k ∪ (Finset.range (k - 1)).image (k + ·) ∪
          (Finset.range k).image (2 * k - 1 + ·) = Finset.range m := by
        ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ((h | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) <;> omega
        · intro hx
          by_cases h1 : x < k
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : x < 2 * k - 1
            · exact Or.inl (Or.inr ⟨x - k, by omega, by omega⟩)
            · exact Or.inr ⟨x - (2 * k - 1), by omega, by omega⟩
      have heq_tot : ∑ r ∈ Finset.range m, (fiber (θ₀ + r)).card =
          ∑ r ∈ Finset.range k, (fiber (θ₀ + r)).card +
          ∑ j ∈ Finset.range (k - 1), (fiber (θ₀ + k + j)).card +
          ∑ j ∈ Finset.range k, (fiber (θ₀ + 2 * k - 1 + j)).card := by
        rw [← hun, Finset.sum_union hd2, Finset.sum_union hd1,
          Finset.sum_image (fun _ _ _ _ h => by omega), Finset.sum_image (fun _ _ _ _ h => by omega)]
        have heq1 : ∑ j ∈ Finset.range (k - 1), (fiber (θ₀ + (k + j))).card =
            ∑ j ∈ Finset.range (k - 1), (fiber (θ₀ + k + j)).card :=
          Finset.sum_congr rfl fun j _ => by congr 2; omega
        have heq2 : ∑ j ∈ Finset.range k, (fiber (θ₀ + (2 * k - 1 + j))).card =
            ∑ j ∈ Finset.range k, (fiber (θ₀ + 2 * k - 1 + j)).card :=
          Finset.sum_congr rfl fun j _ => by congr 2; omega
        rw [heq1, heq2]
      exact heq_tot.symm.trans hshift
    have hle := hθ₀_ge (θ₀ + 2 * k - 1)
    omega
  let goodD : Finset ℕ := (Finset.Icc 1 (k - 1)).filter
    (fun d => E ≤ ∑ j ∈ Finset.range d, (fiber (θ₀ + k + j)).card)
  have hgoodD_ne : goodD.Nonempty := ⟨k - 1, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hfull_ge⟩⟩
  let d : ℕ := goodD.min' hgoodD_ne
  have hd_mem : d ∈ goodD := Finset.min'_mem goodD hgoodD_ne
  have hd_ge1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_mem).1).1
  have hd_lek : d ≤ k - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_mem).1).2
  have hd_sum : E ≤ ∑ j ∈ Finset.range d, (fiber (θ₀ + k + j)).card := (Finset.mem_filter.mp hd_mem).2
  have hd_min : ∑ j ∈ Finset.range (d - 1), (fiber (θ₀ + k + j)).card < E := by
    by_cases h1 : d = 1
    · rw [h1]; simp [hE_pos]
    · by_contra hge; push_neg at hge
      have hmem : d - 1 ∈ goodD := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩
      have := Finset.min'_le goodD (d - 1) hmem
      omega
  -- Trim fiber (θ₀ + k + (d - 1)) to hit exact total E
  let remB : ℕ := E - ∑ j ∈ Finset.range (d - 1), (fiber (θ₀ + k + j)).card
  have hremB_le : remB ≤ (fiber (θ₀ + k + (d - 1))).card := by
    rw [show d = (d - 1) + 1 by omega, Finset.sum_range_succ] at hd_sum
    omega
  obtain ⟨lastB, hlastB_sub, hlastB_card⟩ := Finset.exists_subset_card_eq hremB_le
  -- Define A, S, B, aP, bP
  let aP : Fin d → Finset (Fin (2 * n - 1)) := fun i => fiber (θ₀ + i.val)
  let bP : Fin d → Finset (Fin (2 * n - 1)) := fun j =>
    if j.val = d - 1 then lastB else fiber (θ₀ + k + j.val)
  let A : Finset (Fin (2 * n - 1)) := Finset.univ.biUnion aP
  let B : Finset (Fin (2 * n - 1)) := Finset.univ.biUnion bP
  let S : Finset (Fin (2 * n - 1)) := (arc θ₀) \ A
  have ha_disj : ∀ i j : Fin d, i ≠ j → Disjoint (aP i) (aP j) := fun i j hne =>
    hfiber_disj _ _ (hne_mod i.val j.val (by have := i.isLt; omega) (by have := j.isLt; omega)
      (fun e => hne (Fin.ext e)) θ₀)
  have hb_disj : ∀ i j : Fin d, i ≠ j → Disjoint (bP i) (bP j) := by
    intro i j hne
    have hsub : ∀ l : Fin d, bP l ⊆ fiber (θ₀ + k + l.val) := fun l => by
      dsimp only [bP]; split_ifs with h
      · rw [h]; exact hlastB_sub
      · exact le_rfl
    exact Disjoint.mono (hsub i) (hsub j) (hfiber_disj _ _ (by
      rw [Nat.add_assoc, Nat.add_assoc]
      exact hne_mod (k + i.val) (k + j.val) (by have := i.isLt; omega) (by have := j.isLt; omega)
        (fun e => hne (Fin.ext (by omega))) θ₀))
  have hA_sub : A ⊆ arc θ₀ := by
    intro v hv; simp only [A, aP, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
    obtain ⟨i, hvi⟩ := hv
    exact Finset.mem_biUnion.mpr ⟨i.val, Finset.mem_range.mpr (by omega), hvi⟩
  have hAS : Disjoint A S := disjoint_sdiff_self_right
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro v hvA hvB
    simp only [A, B, aP, Finset.mem_biUnion, Finset.mem_univ, true_and] at hvA hvB
    obtain ⟨i, hvi⟩ := hvA; obtain ⟨j, hvj⟩ := hvB
    have hvj' : v ∈ fiber (θ₀ + k + j.val) := by
      dsimp only [bP] at hvj; split_ifs at hvj with h
      · rw [h]; exact hlastB_sub hvj
      · exact hvj
    exact Finset.disjoint_left.mp (hfiber_disj (θ₀ + i.val) (θ₀ + k + j.val)
      (by rw [Nat.add_assoc]
          exact hne_mod i.val (k + j.val) (by have := i.isLt; omega) (by have := j.isLt; omega)
            (by have := i.isLt; omega) θ₀)) hvi hvj'
  have hSB : Disjoint S B := by
    rw [Finset.disjoint_left]; intro v hvS hvB
    have hv_arc : v ∈ arc θ₀ := Finset.sdiff_subset hvS
    simp only [arc, Finset.mem_biUnion, Finset.mem_range] at hv_arc
    obtain ⟨r, hr, hvr⟩ := hv_arc
    simp only [B, Finset.mem_biUnion, Finset.mem_univ, true_and] at hvB
    obtain ⟨j, hvj⟩ := hvB
    have hvj' : v ∈ fiber (θ₀ + k + j.val) := by
      dsimp only [bP] at hvj; split_ifs at hvj with h
      · rw [h]; exact hlastB_sub hvj
      · exact hvj
    exact Finset.disjoint_left.mp (hfiber_disj (θ₀ + r) (θ₀ + k + j.val)
      (by rw [Nat.add_assoc]
          exact hne_mod r (k + j.val) (by omega) (by have := j.isLt; omega) (by omega) θ₀)) hvr hvj'
  have hI1 : ∀ u ∈ A ∪ S, ∀ v ∈ A ∪ S, ¬ C.Adj u v := by
    have heq : A ∪ S = arc θ₀ := Finset.union_sdiff_of_subset hA_sub
    rw [heq]; exact harc_indep θ₀
  have hI2 : ∀ u ∈ S ∪ B, ∀ v ∈ S ∪ B, ¬ C.Adj u v := by
    have hsub : S ∪ B ⊆ arc (θ₀ + d) := by
      intro v hv
      simp only [Finset.mem_union] at hv
      rcases hv with hvS | hvB
      · have hv_arc : v ∈ arc θ₀ := Finset.sdiff_subset hvS
        have hv_nA : v ∉ A := (Finset.mem_sdiff.mp hvS).2
        simp only [arc, Finset.mem_biUnion, Finset.mem_range] at hv_arc ⊢
        obtain ⟨r, hr, hvr⟩ := hv_arc
        have hr_ge : d ≤ r := by
          by_contra hlt; push_neg at hlt
          exact hv_nA (Finset.mem_biUnion.mpr ⟨⟨r, hlt⟩, Finset.mem_univ _, hvr⟩)
        exact ⟨r - d, by omega, by rwa [show θ₀ + d + (r - d) = θ₀ + r by omega]⟩
      · simp only [B, Finset.mem_biUnion, Finset.mem_univ, true_and] at hvB
        obtain ⟨j, hvj⟩ := hvB
        have hvj' : v ∈ fiber (θ₀ + k + j.val) := by
          dsimp only [bP] at hvj; split_ifs at hvj with h
          · rw [h]; exact hlastB_sub hvj
          · exact hvj
        exact Finset.mem_biUnion.mpr ⟨k - d + j.val, Finset.mem_range.mpr (by have := j.isLt; omega),
          by rwa [show θ₀ + d + (k - d + j.val) = θ₀ + k + j.val by omega]⟩
    exact fun u hu v hv => harc_indep (θ₀ + d) u (hsub hu) v (hsub hv)
  have hB_card : B.card = E := by
    rw [Finset.card_biUnion (fun i _ j _ h => hb_disj i j h)]
    have hsplit : ∑ j : Fin d, (bP j).card =
        (∑ j ∈ Finset.range (d - 1), (fiber (θ₀ + k + j)).card) + remB := by
      have h1 : ∑ j : Fin d, (bP j).card = ∑ j ∈ Finset.range d,
          (if j = d - 1 then lastB.card else (fiber (θ₀ + k + j)).card) := by
        refine Finset.sum_bij (fun j _ => j.val) (fun j _ => Finset.mem_range.mpr j.isLt)
          (fun _ _ _ _ h => Fin.ext h)
          (fun j hj => ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
          (fun j _ => by dsimp only [bP]; split_ifs <;> rfl)
      have h2 : ∑ j ∈ Finset.range d,
          (if j = d - 1 then lastB.card else (fiber (θ₀ + k + j)).card) =
          (∑ j ∈ Finset.range (d - 1), (if j = d - 1 then lastB.card else (fiber (θ₀ + k + j)).card)) +
          (if d - 1 = d - 1 then lastB.card else (fiber (θ₀ + k + (d - 1))).card) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega]
        exact Finset.sum_range_succ _ _
      rw [h1, h2, if_pos rfl, hlastB_card]
      congr 1
      exact Finset.sum_congr rfl fun j hj => if_neg (by simp only [Finset.mem_range] at hj; omega)
    rw [hsplit]; omega
  have htot : A.card + S.card + B.card = n := by
    have : A.card + S.card = Q := by
      have hsc : S.card = Q - A.card := by
        dsimp only [S]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA_sub]
      have hle := Finset.card_le_card hA_sub; omega
    omega
  have hhalf : ∀ i j : Fin d, j < i → ∀ u ∈ aP i, ∀ v ∈ bP j, ¬ C.Adj u v := by
    intro i j hji u hu v hv had
    have hv' : v ∈ fiber (θ₀ + k + j.val) := by
      dsimp only [bP] at hv; split_ifs at hv with h
      · rw [h]; exact hlastB_sub hv
      · exact hv
    simp only [aP, fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv'
    have hdiff := hφ u v had
    rw [hu, hv'] at hdiff
    have hmod : ((θ₀ + k + j.val) % m + m - (θ₀ + i.val) % m) % m = k + j.val - i.val := by
      rw [show θ₀ + k + j.val = (θ₀ + i.val) + (k + j.val - i.val) by have := i.isLt; omega,
        hmod_cancel, Nat.mod_eq_of_lt (by have := i.isLt; have := j.isLt; omega)]
    rw [hmod] at hdiff
    omega
  -- Verify the 3-arc inequality & quadratic slack ≥ 1/10000 for every i : Fin d
  have hslack : ∀ i : Fin d,
      ((Finset.univ.filter (· ≤ i)).biUnion aP).card * (10000 * n ^ 2) + n ^ 3 ≤
      10000 * (n - B.card) * (n - ((Finset.univ.filter (i ≤ ·)).biUnion bP).card) ^ 2 := by
    intro i
    set aLe : ℕ := ((Finset.univ.filter (· ≤ i)).biUnion aP).card
    set bGe : ℕ := ((Finset.univ.filter (i ≤ ·)).biUnion bP).card
    have hbLt_eq : ((Finset.univ.filter (· < i)).biUnion bP).card =
        ∑ j ∈ Finset.range i.val, (fiber (θ₀ + k + j)).card := by
      rw [Finset.card_biUnion (fun j₁ _ j₂ _ h => hb_disj j₁ j₂ h)]
      refine Finset.sum_bij (fun j _ => j.val)
        (fun j hj => Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hj).2))
        (fun _ _ _ _ h => Fin.ext h)
        (fun j hj => ⟨⟨j, lt_trans (Finset.mem_range.mp hj) i.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
        (fun j hj => by
          have hlt : j.val < i.val := (Finset.mem_filter.mp hj).2
          have hne : j.val ≠ d - 1 := by have := i.isLt; omega
          simp [bP, hne])
    have hb_split : ((Finset.univ.filter (· < i)).biUnion bP).card + bGe = E := by
      have hd_b : Disjoint ((Finset.univ.filter (· < i)).biUnion bP)
          ((Finset.univ.filter (i ≤ ·)).biUnion bP) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        obtain ⟨j₁, hj1, hv1⟩ := h1; obtain ⟨j₂, hj2, hv2⟩ := h2
        have hne : j₁ ≠ j₂ := fun e => by subst e; exact not_le_of_gt hj1 hj2
        exact Finset.disjoint_left.mp (hb_disj j₁ j₂ hne) hv1 hv2
      have hu_b : (Finset.univ.filter (· < i)).biUnion bP ∪
          (Finset.univ.filter (i ≤ ·)).biUnion bP = B := by
        ext v; simp only [B, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨j, _, h⟩ | ⟨j, _, h⟩) <;> exact ⟨j, h⟩
        · rintro ⟨j, h⟩; by_cases hj : j < i; exact Or.inl ⟨j, hj, h⟩; exact Or.inr ⟨j, le_of_not_gt hj, h⟩
      rw [← Finset.card_union_of_disjoint hd_b, hu_b, hB_card]
    have haLe_eq : aLe = ∑ r ∈ Finset.range (i.val + 1), (fiber (θ₀ + r)).card := by
      dsimp only [aLe]
      rw [Finset.card_biUnion (fun r₁ _ r₂ _ h => ha_disj r₁ r₂ h)]
      refine Finset.sum_bij (fun r _ => r.val)
        (fun r hr => Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_filter.mp hr).2)))
        (fun _ _ _ _ h => Fin.ext h)
        (fun r hr => ⟨⟨r, by have := Finset.mem_range.mp hr; have := i.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hr))⟩, rfl⟩)
        (fun _ _ => rfl)
    -- 3-arc identity: |arc θ₀| + |arc (θ₀ + k + i)| + |arc (θ₀ + 2k + i)| + bLt = (2n - 1) + aLe
    have h3arc : (arc θ₀).card + (arc (θ₀ + k + i.val)).card + (arc (θ₀ + 2 * k + i.val)).card +
        ((Finset.univ.filter (· < i)).biUnion bP).card = (2 * n - 1) + aLe := by
      rw [harc_card, harc_card, harc_card, hbLt_eq, haLe_eq]
      have hshift : ∑ r ∈ Finset.range m, (fiber (θ₀ + r)).card = 2 * n - 1 := by
        trans ∑ t ∈ Finset.range m, (fiber t).card
        · refine Finset.sum_bij (fun r _ => (θ₀ + r) % m) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_range.mpr (Nat.mod_lt _ hm_pos)
          · intro a ha b hb h
            simp only [Finset.mem_range] at ha hb
            by_contra hne; exact hne_mod a b ha hb hne θ₀ h
          · intro t ht; simp only [Finset.mem_range] at ht
            refine ⟨(t + m - θ₀ % m) % m, Finset.mem_range.mpr (Nat.mod_lt _ hm_pos), ?_⟩
            have hθ : θ₀ % m < m := Nat.mod_lt θ₀ hm_pos
            have hθ_le : θ₀ % m ≤ θ₀ := Nat.mod_le θ₀ m
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show θ₀ + (t + m - θ₀ % m) = (t + (θ₀ - θ₀ % m)) + m by omega,
              Nat.add_mod_right, Nat.add_mod,
              show θ₀ - θ₀ % m = m * (θ₀ / m) from Nat.sub_eq_of_eq_add (by linarith [Nat.div_add_mod θ₀ m]),
              Nat.mul_mod_right, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ht]
          · intro r _; simp [fiber]
        · exact hsum_all
      -- Partition [0, m) into [0, i], [i+1, k-1], [k, k+i-1], [k+i, 2k+i-1], [2k+i, 3k-2]
      have hI1' : ∑ r ∈ Finset.range k, (fiber (θ₀ + r)).card =
          (∑ r ∈ Finset.range (i.val + 1), (fiber (θ₀ + r)).card) +
          (∑ r ∈ Finset.Ico (i.val + 1) k, (fiber (θ₀ + r)).card) := by
        have := Finset.sum_range_add_sum_Ico (fun r => (fiber (θ₀ + r)).card) (show i.val + 1 ≤ k by have := i.isLt; omega)
        exact this.symm
      have hI2' : ∑ r ∈ Finset.range k, (fiber (θ₀ + k + i.val + r)).card =
          ∑ r ∈ Finset.Ico (k + i.val) (2 * k + i.val), (fiber (θ₀ + r)).card := by
        refine Finset.sum_bij (fun r _ => k + i.val + r)
          (fun r hr => by simp only [Finset.mem_range, Finset.mem_Ico] at hr ⊢; omega)
          (fun _ _ _ _ h => by omega)
          (fun r hr => by simp only [Finset.mem_Ico] at hr; exact ⟨r - (k + i.val), Finset.mem_range.mpr (by omega), by omega⟩)
          (fun r _ => by congr 2; omega)
      have hI3' : ∑ r ∈ Finset.range k, (fiber (θ₀ + 2 * k + i.val + r)).card =
          (∑ r ∈ Finset.Ico (2 * k + i.val) m, (fiber (θ₀ + r)).card) +
          (∑ r ∈ Finset.range (i.val + 1), (fiber (θ₀ + r)).card) := by
        have hsp := Finset.sum_range_add_sum_Ico (fun r => (fiber (θ₀ + 2 * k + i.val + r)).card)
          (show k - 1 - i.val ≤ k by have := i.isLt; omega)
        rw [← hsp]; congr 1
        · refine Finset.sum_bij (fun r _ => 2 * k + i.val + r)
            (fun r hr => by simp only [Finset.mem_range, Finset.mem_Ico] at hr ⊢; have := i.isLt; omega)
            (fun _ _ _ _ h => by omega)
            (fun r hr => by simp only [Finset.mem_Ico] at hr; exact ⟨r - (2 * k + i.val), Finset.mem_range.mpr (by have := i.isLt; omega), by omega⟩)
            (fun r _ => by congr 2; omega)
        · refine Finset.sum_bij (fun r _ => r - (k - 1 - i.val))
            (fun r hr => by simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; have := i.isLt; omega)
            (fun a ha b hb h => by simp only [Finset.mem_Ico] at ha hb; omega)
            (fun r hr => by simp only [Finset.mem_range] at hr; exact ⟨k - 1 - i.val + r, Finset.mem_Ico.mpr ⟨by omega, by have := i.isLt; omega⟩, by omega⟩)
            (fun r hr => by
              simp only [Finset.mem_Ico] at hr
              have hmod : (θ₀ + 2 * k + i.val + r) % m = (θ₀ + (r - (k - 1 - i.val))) % m := by
                have h1 : θ₀ + 2 * k + i.val + r = m + (θ₀ + (r - (k - 1 - i.val))) := by have := i.isLt; omega
                rw [h1, Nat.add_mod_left]
              exact congrArg (fun t => (Finset.univ.filter (fun v : Fin (2 * n - 1) => (φ v).val = t)).card) hmod)
      have hb_Ico : ∑ j ∈ Finset.range i.val, (fiber (θ₀ + k + j)).card =
          ∑ r ∈ Finset.Ico k (k + i.val), (fiber (θ₀ + r)).card := by
        refine Finset.sum_bij (fun j _ => k + j)
          (fun j hj => by simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega)
          (fun _ _ _ _ h => by omega)
          (fun r hr => by simp only [Finset.mem_Ico] at hr; exact ⟨r - k, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun j _ => by ring_nf)
      have hall_Ico : ∑ r ∈ Finset.range m, (fiber (θ₀ + r)).card =
          (∑ r ∈ Finset.range (i.val + 1), (fiber (θ₀ + r)).card) +
          (∑ r ∈ Finset.Ico (i.val + 1) k, (fiber (θ₀ + r)).card) +
          (∑ r ∈ Finset.Ico k (k + i.val), (fiber (θ₀ + r)).card) +
          (∑ r ∈ Finset.Ico (k + i.val) (2 * k + i.val), (fiber (θ₀ + r)).card) +
          (∑ r ∈ Finset.Ico (2 * k + i.val) m, (fiber (θ₀ + r)).card) := by
        have h1 := Finset.sum_range_add_sum_Ico (fun r => (fiber (θ₀ + r)).card) (show i.val + 1 ≤ k by have := i.isLt; omega)
        have h2 := Finset.sum_range_add_sum_Ico (fun r => (fiber (θ₀ + r)).card) (show k ≤ k + i.val by omega)
        have h3 := Finset.sum_range_add_sum_Ico (fun r => (fiber (θ₀ + r)).card) (show k + i.val ≤ 2 * k + i.val by omega)
        have h4 := Finset.sum_range_add_sum_Ico (fun r => (fiber (θ₀ + r)).card) (show 2 * k + i.val ≤ m by have := i.isLt; omega)
        omega
      omega
    -- Translate to reals and apply andrasfai_quad!
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hq_loR : (n : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hq_lo_nat
    have hq_hiR : 100 * (Q : ℝ) ≤ 99 * (n : ℝ) := by exact_mod_cast hq_hi_nat
    have hq_bounds : (1 : ℝ) / 2 ≤ (Q : ℝ) / n ∧ (Q : ℝ) / n ≤ 99 / 100 := by
      constructor
      · rw [div_le_div_iff₀ (by norm_num) hn_pos]; linarith
      · rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    set qR : ℝ := (Q : ℝ) / n with hqR_def
    set xR : ℝ := (bGe : ℝ) / n with hxR_def
    have hQ_le_n : Q ≤ n := by omega
    have hbGe_le_E : bGe ≤ E := by omega
    have hx_bounds : 0 ≤ xR ∧ xR ≤ 1 - qR := by
      refine ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, ?_⟩
      have h1 : (bGe : ℝ) ≤ (E : ℝ) := Nat.cast_le.mpr hbGe_le_E
      have hER : (E : ℝ) = (n : ℝ) - (Q : ℝ) := Nat.cast_sub hQ_le_n
      have h2 : xR ≤ ((n : ℝ) - (Q : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hn_pos.le
      calc xR ≤ ((n : ℝ) - (Q : ℝ)) / (n : ℝ) := h2
        _ = 1 - qR := by rw [hqR_def]; field_simp
    have haLe_up : (aLe : ℝ) / n ≤ 2 * qR - 1 - xR + 1 / n := by
      have hnat : aLe + (2 * n - 1) ≤ 3 * Q + ((Finset.univ.filter (· < i)).biUnion bP).card := by
        have h1 := hθ₀_ge (θ₀ + k + i.val)
        have h2 := hθ₀_ge (θ₀ + 2 * k + i.val)
        omega
      have hR : (aLe : ℝ) + (2 * (n : ℝ) - 1) ≤ 3 * (Q : ℝ) + ((E : ℝ) - (bGe : ℝ)) := by
        have hbl : ((Finset.univ.filter (· < i)).biUnion bP).card = E - bGe := by omega
        rw [hbl] at hnat
        have hcast : (aLe : ℝ) + ((2 * n - 1 : ℕ) : ℝ) ≤ 3 * (Q : ℝ) + ((E - bGe : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_sub hbGe_le_E] at hcast
        push_cast at hcast; linarith
      have hER : (E : ℝ) = (n : ℝ) - (Q : ℝ) := Nat.cast_sub hQ_le_n
      rw [div_le_iff₀ hn_pos]
      have : (2 * qR - 1 - xR + 1 / n) * n = 2 * Q - n - bGe + 1 := by
        rw [hqR_def, hxR_def]; field_simp
      rw [this]; linarith only [hR, hER]
    have hq_lt1 : qR < 1 := by linarith only [hq_bounds.2]
    have hquad := andrasfai_quad hq_bounds.1 hq_lt1 hx_bounds.1 hx_bounds.2
    have hmin_ge : (1 : ℝ) / 5000 ≤ min (1 / 6) (2 * (1 - qR) ^ 2) := by
      refine le_min (by norm_num) ?_
      have h1 : (1 : ℝ) / 100 ≤ 1 - qR := by linarith only [hq_bounds.2]
      nlinarith only [h1]
    have h1n_le : (1 : ℝ) / n ≤ 1 / 10000 := by
      have hnR : (10000 : ℝ) ≤ n := Nat.cast_le.mpr hn
      rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith only [hnR]
    have hineq : (aLe : ℝ) / n + 1 / 10000 ≤ qR * (1 - xR) ^ 2 := by
      have hid : qR * (1 - xR) ^ 2 - (2 * qR - 1 - xR) = qR * xR ^ 2 + (1 - 2 * qR) * xR + (1 - qR) := by ring
      linarith only [haLe_up, hquad, hmin_ge, h1n_le, hid]
    have hmul : ((aLe : ℝ) / n + 1 / 10000) * (10000 * (n : ℝ) ^ 3) ≤
        (qR * (1 - xR) ^ 2) * (10000 * (n : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right hineq (by positivity)
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hB_le_n : B.card ≤ n := by omega
    have hbGe_le_n : bGe ≤ n := by omega
    have hER : ((n - B.card : ℕ) : ℝ) = (Q : ℝ) :=
      congrArg (Nat.cast (R := ℝ)) (by omega : n - B.card = Q)
    have halgL : ∀ (a x : ℝ), x ≠ 0 → (a / x + 1 / 10000) * (10000 * x ^ 3) = a * (10000 * x ^ 2) + x ^ 3 := by
      intro a x hx; field_simp [hx]
    have halgR : ∀ (q b x : ℝ), x ≠ 0 → ((q / x) * (1 - b / x) ^ 2) * (10000 * x ^ 3) = 10000 * q * (x - b) ^ 2 := by
      intro q b x hx; field_simp [hx]
    have hLHS := halgL (aLe : ℝ) (n : ℝ) hn_ne
    have hRHS : (qR * (1 - xR) ^ 2) * (10000 * (n : ℝ) ^ 3) =
        10000 * ((n - B.card : ℕ) : ℝ) * ((n - bGe : ℕ) : ℝ) ^ 2 := by
      rw [hER, Nat.cast_sub hbGe_le_n, hqR_def, hxR_def]
      exact halgR (Q : ℝ) (bGe : ℝ) (n : ℝ) hn_ne
    rw [hLHS, hRHS] at hmul
    have hcast_back : ∀ (a b c d : ℕ),
        (a : ℝ) * (10000 * (b : ℝ) ^ 2) + (b : ℝ) ^ 3 ≤ 10000 * (c : ℝ) * (d : ℝ) ^ 2 →
        a * (10000 * b ^ 2) + b ^ 3 ≤ 10000 * c * d ^ 2 := fun a b c d h => by exact_mod_cast h
    exact hcast_back aLe n (n - B.card) (n - bGe) hmul
  exact ⟨A, S, B, d, aP, bP, by omega, hAS, hAB, hSB, hI1, hI2, htot,
    ha_disj, rfl, hb_disj, rfl, hhalf, hslack⟩

-- ============================================================================
-- Section 6: The two reduced hypotheses H1 (no 2-cover) and H2 (2-cover)
-- ============================================================================

def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.Connected →
  G.edgeSet.ncard ≤ 2 * n + 1 →
  ∀ C : SimpleGraph (Fin (2 * n - 1)), C.CliqueFree 3 →
  ¬ Nonempty (C →g cycleGraph 5) →
  (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
  (∀ I : Finset (Fin (2 * n - 1)), (∀ u ∈ I, ∀ v ∈ I, ¬ C.Adj u v) → I.card + 1 < n) →
  (∀ u v, (C.neighborSet u ∪ C.neighborSet v).ncard < n) →
  (∀ v, 25 * (C.neighborSet v).ncard ≤ 19 * n) →
  (∀ D : ℕ, (∀ v, (C.neighborSet v).ncard ≤ D) → n < (D + 2) ^ 2) →
  G.IsContained Cᶜ

def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.Connected →
  G.edgeSet.ncard ≤ 2 * n + 1 →
  ∀ C : SimpleGraph (Fin (2 * n - 1)), C.CliqueFree 3 →
  ¬ Nonempty (C →g cycleGraph 5) →
  (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
  (∀ I : Finset (Fin (2 * n - 1)), (∀ u ∈ I, ∀ v ∈ I, ¬ C.Adj u v) → I.card + 1 < n) →
  (∃ u v, n ≤ (C.neighborSet u ∪ C.neighborSet v).ncard) →
  (∀ D : ℕ, (∀ v, (C.neighborSet v).ncard ≤ D) → n < (D + 2) ^ 2) →
  ((∀ I : Finset (Fin (2 * n - 1)), (∀ u ∈ I, ∀ v ∈ I, ¬ C.Adj u v) → 100 * I.card ≤ 99 * n) →
    ∀ k : ℕ, 2 ≤ k → ¬ ∃ φ : Fin (2 * n - 1) → Fin (3 * k - 1),
      ∀ u v, C.Adj u v →
        k ≤ ((φ v).val + (3 * k - 1) - (φ u).val) % (3 * k - 1) ∧
        ((φ v).val + (3 * k - 1) - (φ u).val) % (3 * k - 1) ≤ 2 * k - 1) →
  (∀ (A S B : Finset (Fin (2 * n - 1))) (d : ℕ)
      (aP bP : Fin d → Finset (Fin (2 * n - 1))),
      0 < d → Disjoint A S → Disjoint A B → Disjoint S B →
      (∀ u ∈ A ∪ S, ∀ v ∈ A ∪ S, ¬ C.Adj u v) →
      (∀ u ∈ S ∪ B, ∀ v ∈ S ∪ B, ¬ C.Adj u v) →
      A.card + S.card + B.card = n →
      (∀ i j, i ≠ j → Disjoint (aP i) (aP j)) →
      Finset.univ.biUnion aP = A →
      (∀ i j, i ≠ j → Disjoint (bP i) (bP j)) →
      Finset.univ.biUnion bP = B →
      (∀ i j : Fin d, j < i → ∀ u ∈ aP i, ∀ v ∈ bP j, ¬ C.Adj u v) →
      ∃ i : Fin d,
        ((Finset.univ.filter (· ≤ i)).biUnion aP).card * (10000 * n ^ 2) + n ^ 3 >
        10000 * (n - B.card) * (n - ((Finset.univ.filter (i ≤ ·)).biUnion bP).card) ^ 2) →
  G.IsContained Cᶜ

theorem main : H1 → H2 →
    OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1.H2 := by
  intro h1 h2
  let δ : ℝ := 1 / 10000
  let N₀ : ℕ := Nat.ceil (48 * ((16 * (Nat.ceil (16 / δ) : ℝ) / (δ / 20)) + 1) *
      ((Nat.ceil (16 / δ) : ℝ) ^ 3) / ((δ / 20) ^ 2) + 32 / δ + 10) + 10001
  filter_upwards [h1, h2, eventually_ge_atTop N₀] with n hn1 hn2 hnN
  intro G hconn he C hc hnc5 _ hD
  -- Step 1: extend C to a maximal triangle-free supergraph C'
  obtain ⟨C', hle, hc', hmax'⟩ := exists_maximal_cliqueFree C hc
  -- Step 2: check C' →g cycleGraph 5 (if so, C →g cycleGraph 5 too!)
  have hnc5' : ¬ Nonempty (C' →g cycleGraph 5) := fun ⟨φ⟩ =>
    hnc5 ⟨⟨φ.toFun, fun had => φ.map_rel' (hle had)⟩⟩
  -- Step 3: check D bound transfers to C' (since C ≤ C', max degree only increases!)
  have hD' : ∀ D : ℕ, (∀ v, (C'.neighborSet v).ncard ≤ D) → n < (D + 2) ^ 2 := fun D h =>
    hD D fun v => le_trans (Set.ncard_le_ncard (fun w hw => hle hw) (Set.toFinite _)) (h v)
  -- Step 4: embed G in C'ᶜ, then pull back to Cᶜ
  suffices hC' : G.IsContained C'ᶜ from isContained_of_le_graph hle hC'
  -- Step 5: discharge α(C') ≥ n - 1
  by_cases hα : ∀ I : Finset (Fin (2 * n - 1)), (∀ u ∈ I, ∀ v ∈ I, ¬ C'.Adj u v) → I.card + 1 < n
  · -- Step 6: split on 2-neighborhood cover
    by_cases hcov : ∃ u v : Fin (2 * n - 1), n ≤ (C'.neighborSet u ∪ C'.neighborSet v).ncard
    · -- Case H2 (2-cover): discharge Universal Half-Graph Hall and All-k Andrásfai!
      have hn_hall : (1 : ℝ) * n > 48 * ((16 * (Nat.ceil (16 / δ) : ℝ) / (δ / 20)) + 1) *
          ((Nat.ceil (16 / δ) : ℝ) ^ 3) / ((δ / 20) ^ 2) + 32 / δ + 10 := by
        have h1' : (N₀ : ℝ) ≤ n := by exact_mod_cast hnN
        have h2' : 48 * ((16 * (Nat.ceil (16 / δ) : ℝ) / (δ / 20)) + 1) *
            ((Nat.ceil (16 / δ) : ℝ) ^ 3) / ((δ / 20) ^ 2) + 32 / δ + 10 ≤
            (Nat.ceil (48 * ((16 * (Nat.ceil (16 / δ) : ℝ) / (δ / 20)) + 1) *
            ((Nat.ceil (16 / δ) : ℝ) ^ 3) / ((δ / 20) ^ 2) + 32 / δ + 10) : ℝ) := Nat.le_ceil _
        have h3' : (N₀ : ℝ) = (Nat.ceil (48 * ((16 * (Nat.ceil (16 / δ) : ℝ) / (δ / 20)) + 1) *
            ((Nat.ceil (16 / δ) : ℝ) ^ 3) / ((δ / 20) ^ 2) + 32 / δ + 10) : ℝ) + 10001 := by
          simp [N₀]
        rw [one_mul]
        exact lt_of_le_of_lt (by convert h2')
          (lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num : (0 : ℝ) < 10001)) (h3'.symm.le.trans h1'))
      by_cases hno_hg : ∀ (A S B : Finset (Fin (2 * n - 1))) (d : ℕ)
          (aP bP : Fin d → Finset (Fin (2 * n - 1))),
          0 < d → Disjoint A S → Disjoint A B → Disjoint S B →
          (∀ u ∈ A ∪ S, ∀ v ∈ A ∪ S, ¬ C'.Adj u v) →
          (∀ u ∈ S ∪ B, ∀ v ∈ S ∪ B, ¬ C'.Adj u v) →
          A.card + S.card + B.card = n →
          (∀ i j, i ≠ j → Disjoint (aP i) (aP j)) →
          Finset.univ.biUnion aP = A →
          (∀ i j, i ≠ j → Disjoint (bP i) (bP j)) →
          Finset.univ.biUnion bP = B →
          (∀ i j : Fin d, j < i → ∀ u ∈ aP i, ∀ v ∈ bP j, ¬ C'.Adj u v) →
          ∃ i : Fin d,
            ((Finset.univ.filter (· ≤ i)).biUnion aP).card * (10000 * n ^ 2) + n ^ 3 >
            10000 * (n - B.card) * (n - ((Finset.univ.filter (i ≤ ·)).biUnion bP).card) ^ 2
      · exact hn2 G hconn he C' hc' hnc5' hmax' hα hcov hD'
          (fun hα99 k hk ⟨φ, hφ⟩ => by
            obtain ⟨A, S, B, d, aP, bP, hd, hAS, hAB, hSB, hI1, hI2, htot, ha_d, ha_u, hb_d, hb_u, hhg, hsl⟩ :=
              andrasfai_to_half_graph hk (by omega) C' hα99 φ hφ
            obtain ⟨i, hi⟩ := hno_hg A S B d aP bP hd hAS hAB hSB hI1 hI2 htot ha_d ha_u hb_d hb_u hhg
            exact not_le_of_gt hi (hsl i))
          hno_hg
      · push_neg at hno_hg
        obtain ⟨A, S, B, d, aP, bP, hd, hAS, hAB, hSB, hI1, hI2, htot, ha_d, ha_u, hb_d, hb_u, hhg, hnone⟩ := hno_hg
        have hslack : ∀ i : Fin d,
            (((Finset.univ.filter (· ≤ i)).biUnion aP).card : ℝ) / n + δ ≤
            (1 - (B.card : ℝ) / n) *
              (1 - (((Finset.univ.filter (i ≤ ·)).biUnion bP).card : ℝ) / n) ^ 2 := by
          intro i
          have hiR : (((Finset.univ.filter (· ≤ i)).biUnion aP).card : ℝ) * (10000 * (n : ℝ) ^ 2) + (n : ℝ) ^ 3 ≤
              10000 * ((n - B.card : ℕ) : ℝ) * ((n - ((Finset.univ.filter (i ≤ ·)).biUnion bP).card : ℕ) : ℝ) ^ 2 := by
            exact_mod_cast hnone i
          have hb_le : ((Finset.univ.filter (i ≤ ·)).biUnion bP).card ≤ n := by
            have := Finset.card_le_card (show (Finset.univ.filter (i ≤ ·)).biUnion bP ⊆ B by
              rw [← hb_u]; exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _))
            omega
          rw [Nat.cast_sub (by omega : B.card ≤ n), Nat.cast_sub hb_le] at hiR
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
          have hden_pos : (0 : ℝ) < 10000 * (n : ℝ) ^ 3 := by positivity
          have hdiv := div_le_div_of_nonneg_right hiR hden_pos.le
          have hL : (((Finset.univ.filter (· ≤ i)).biUnion aP).card : ℝ) * (10000 * (n : ℝ) ^ 2) + (n : ℝ) ^ 3 =
              ((((Finset.univ.filter (· ≤ i)).biUnion aP).card : ℝ) / n + δ) * (10000 * (n : ℝ) ^ 3) := by
            simp only [δ]; field_simp
          have hR : 10000 * ((n : ℝ) - B.card) * ((n : ℝ) - ((Finset.univ.filter (i ≤ ·)).biUnion bP).card) ^ 2 =
              ((1 - (B.card : ℝ) / n) * (1 - (((Finset.univ.filter (i ≤ ·)).biUnion bP).card : ℝ) / n) ^ 2) *
                (10000 * (n : ℝ) ^ 3) := by
            field_simp
          rw [hL, hR, mul_div_cancel_right₀ _ hden_pos.ne', mul_div_cancel_right₀ _ hden_pos.ne'] at hdiv
          exact hdiv
        exact universal_half_graph_hall G hconn he C' δ (by norm_num [δ]) (by norm_num [δ])
          hn_hall A S B hAS hAB hSB hI1 hI2 htot d hd aP bP ha_d ha_u hb_d hb_u hhg hslack
    · -- Case H1 (no 2-cover): discharge Δ(C') > 0.76 n!
      push_neg at hcov
      by_cases hd_hi : ∀ v, 25 * (C'.neighborSet v).ncard ≤ 19 * n
      · exact hn1 G hconn he C' hc' hnc5' hmax' hα hcov hd_hi hD'
      · push_neg at hd_hi
        obtain ⟨u₀, hu₀⟩ := hd_hi
        exact embed_no2cov_high_delta G he (by omega) C' hc' hcov u₀ hu₀
  · push_neg at hα
    obtain ⟨I, hI, hIcard⟩ := hα
    by_cases hbig : n ≤ I.card
    · exact embed_of_indepSet G C' I hI hbig
    · exact embed_of_indepSet_pred G he (by omega) C' hc' I hI (by omega)

end OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1_H2_R1
