import OMAStatements.S_arxiv_2611_07082
import Mathlib

/-!
# Reduction of arxiv-2611.07082: bipartite graphs (1/16 < 425/6498) and triangle-free split

Proves `OMA.S_arxiv_2611_07082.main` unconditionally for all bipartite graphs (`G.Colorable 2`):
taking `A` to be a size-`n / 2` subset of the larger color class `X` gives `edgesIn G A = 0` and
`edgesIn G Aᶜ ≤ (X \ A).card * Y.card ≤ ⌈n / 2⌉² / 4 ≤ (425 / 6498 + ε) * n²` for large `n`.
Splits the remaining non-bipartite `K₄`-free graphs into `G.CliqueFree 3` (`H1`) and
`¬ G.CliqueFree 3` (`H2`).
-/

namespace OMA.R_arxiv_2611_07082_R1

open OMA.S_arxiv_2611_07082

private lemma edgesIn_subset_indep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A X : Finset (Fin n)} (hAX : A ⊆ X) (hX : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) :
    edgesIn G A = 0 := by
  unfold edgesIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs hmem
  rcases s with ⟨u, v⟩
  have huv : G.Adj u v := (SimpleGraph.mem_edgeFinset.mp hs)
  have hu : u ∈ A := hmem u (by simp)
  have hv : v ∈ A := hmem v (by simp)
  exact hX u (hAX hu) v (hAX hv) huv

private lemma edgesIn_bipartite_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {P Q : Finset (Fin n)} (hPQ : ∀ u ∈ P ∪ Q, ∀ v ∈ P ∪ Q, G.Adj u v → (u ∈ P ∧ v ∈ Q) ∨ (u ∈ Q ∧ v ∈ P)) :
    edgesIn G (P ∪ Q) ≤ P.card * Q.card := by
  unfold edgesIn
  let f : Fin n × Fin n → Sym2 (Fin n) := fun p => s(p.1, p.2)
  have hsub : G.edgeFinset.filter (fun s => ∀ v ∈ s, v ∈ P ∪ Q) ⊆ (P ×ˢ Q).image f := by
    intro s hs
    rw [Finset.mem_filter] at hs
    rcases s with ⟨u, v⟩
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp hs.1
    have hu : u ∈ P ∪ Q := hs.2 u (by simp)
    have hv : v ∈ P ∪ Q := hs.2 v (by simp)
    rw [Finset.mem_image]
    rcases hPQ u hu v hv huv with ⟨huP, hvQ⟩ | ⟨huQ, hvP⟩
    · exact ⟨(u, v), Finset.mem_product.mpr ⟨huP, hvQ⟩, rfl⟩
    · exact ⟨(v, u), Finset.mem_product.mpr ⟨hvP, huQ⟩, Sym2.eq_swap⟩
  calc (G.edgeFinset.filter (fun s => ∀ v ∈ s, v ∈ P ∪ Q)).card
      ≤ ((P ×ˢ Q).image f).card := Finset.card_le_card hsub
    _ ≤ (P ×ˢ Q).card := Finset.card_image_le
    _ = P.card * Q.card := Finset.card_product P Q

private lemma bipartite_case (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Colorable 2 →
      ∃ A : Finset (Fin n), A.card ≤ Aᶜ.card + 1 ∧ Aᶜ.card ≤ A.card + 1 ∧
        (edgesIn G A : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 ∧
        (edgesIn G Aᶜ : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 := by
  refine ⟨44, fun n hn G _ hcol => ?_⟩
  obtain ⟨col⟩ := hcol
  let C0 : Finset (Fin n) := Finset.univ.filter (fun v => col v = 0)
  let C1 : Finset (Fin n) := Finset.univ.filter (fun v => col v = 1)
  have hdisj : Disjoint C0 C1 := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    have h0 : col v = 0 := (Finset.mem_filter.mp hv0).2
    have h1 : col v = 1 := (Finset.mem_filter.mp hv1).2
    rw [h0] at h1
    exact absurd h1 (by decide)
  have huniv : C0 ∪ C1 = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, C0, C1]
    have h01 : col v = 0 ∨ col v = 1 := by
      have hlt := (col v).isLt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr (Fin.ext (by omega))
    exact h01
  have hsum : C0.card + C1.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_fin]
  have hchoose : ∃ X Y : Finset (Fin n), Disjoint X Y ∧ X ∪ Y = Finset.univ ∧
      n / 2 ≤ X.card ∧ (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) ∧
      (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) := by
    have hX0 : ∀ u ∈ C0, ∀ v ∈ C0, ¬ G.Adj u v := by
      intro u hu v hv hadj
      have h0u : col u = 0 := (Finset.mem_filter.mp hu).2
      have h0v : col v = 0 := (Finset.mem_filter.mp hv).2
      exact col.valid hadj (h0u.trans h0v.symm)
    have hX1 : ∀ u ∈ C1, ∀ v ∈ C1, ¬ G.Adj u v := by
      intro u hu v hv hadj
      have h1u : col u = 1 := (Finset.mem_filter.mp hu).2
      have h1v : col v = 1 := (Finset.mem_filter.mp hv).2
      exact col.valid hadj (h1u.trans h1v.symm)
    by_cases h01 : C1.card ≤ C0.card
    · exact ⟨C0, C1, hdisj, huniv, by omega, hX0, hX1⟩
    · exact ⟨C1, C0, hdisj.symm, by rw [Finset.union_comm, huniv], by omega, hX1, hX0⟩
  obtain ⟨X, Y, hXY_disj, hXY_univ, hX_ge, hX_ind, hY_ind⟩ := hchoose
  obtain ⟨A, hAX, hA_card⟩ := Finset.exists_subset_card_eq hX_ge
  have hAc_card : Aᶜ.card = n - n / 2 := by
    have h := Finset.card_add_card_compl A
    rw [Fintype.card_fin, hA_card] at h
    omega
  refine ⟨A, by omega, by omega, ?_, ?_⟩
  · rw [edgesIn_subset_indep G hAX hX_ind]
    simp only [Nat.cast_zero]
    positivity
  · have hAc_eq : Aᶜ = (X \ A) ∪ Y := by
      ext v
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
      have hv : v ∈ X ∪ Y := hXY_univ ▸ Finset.mem_univ v
      rw [Finset.mem_union] at hv
      constructor
      · intro hvA
        rcases hv with hvX | hvY
        · exact Or.inl ⟨hvX, hvA⟩
        · exact Or.inr hvY
      · rintro (⟨_, hvA⟩ | hvY)
        · exact hvA
        · intro hvA
          exact Finset.disjoint_left.mp hXY_disj (hAX hvA) hvY
    have hAc_bip : ∀ u ∈ (X \ A) ∪ Y, ∀ v ∈ (X \ A) ∪ Y, G.Adj u v →
        (u ∈ X \ A ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X \ A) := by
      intro u hu v hv huv
      rw [Finset.mem_union] at hu hv
      rcases hu with huXA | huY <;> rcases hv with hvXA | hvY
      · exact absurd huv (hX_ind u (Finset.sdiff_subset huXA) v (Finset.sdiff_subset hvXA))
      · exact Or.inl ⟨huXA, hvY⟩
      · exact Or.inr ⟨huY, hvXA⟩
      · exact absurd huv (hY_ind u huY v hvY)
    have hAc_le : edgesIn G Aᶜ ≤ (X \ A).card * Y.card := by
      rw [hAc_eq]
      exact edgesIn_bipartite_bound G hAc_bip
    have hdisj_Ac : Disjoint (X \ A) Y :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset hXY_disj
    have hsum_Ac : (X \ A).card + Y.card = Aᶜ.card := by
      rw [← Finset.card_union_of_disjoint hdisj_Ac, ← hAc_eq]
    have hprod_le : 4 * ((X \ A).card * Y.card) ≤ Aᶜ.card ^ 2 := by
      rw [← hsum_Ac]
      zify
      nlinarith [sq_nonneg (((X \ A).card : ℤ) - (Y.card : ℤ))]
    have hAc_le_half : 2 * Aᶜ.card ≤ n + 1 := by omega
    have h4_edges : 16 * edgesIn G Aᶜ ≤ (n + 1) ^ 2 := by
      calc 16 * edgesIn G Aᶜ
          ≤ 4 * (4 * ((X \ A).card * Y.card)) := by omega
        _ ≤ 4 * Aᶜ.card ^ 2 := by omega
        _ = (2 * Aᶜ.card) ^ 2 := by ring
        _ ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left hAc_le_half 2
    have hnat : 6498 * edgesIn G Aᶜ ≤ 425 * n ^ 2 := by
      have h6498 : 6498 * (n + 1) ^ 2 ≤ 425 * 16 * n ^ 2 := by
        nlinarith
      nlinarith
    have hreal : (edgesIn G Aᶜ : ℝ) ≤ (425 / 6498 : ℝ) * (n : ℝ) ^ 2 := by
      have hreal_nat : (6498 : ℝ) * (edgesIn G Aᶜ : ℝ) ≤ (425 : ℝ) * (n : ℝ) ^ 2 := by
        exact_mod_cast hnat
      linarith
    have hnonneg : (0 : ℝ) ≤ ε * (n : ℝ) ^ 2 := by positivity
    linarith

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj], G.CliqueFree 4 → ¬ G.Colorable 2 → G.CliqueFree 3 →
      ∃ A : Finset (Fin n), A.card ≤ Aᶜ.card + 1 ∧ Aᶜ.card ≤ A.card + 1 ∧
        (edgesIn G A : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 ∧
        (edgesIn G Aᶜ : ℝ) ≤ (425 / 6498 + ε) * n ^ 2

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj], G.CliqueFree 4 → ¬ G.Colorable 2 → ¬ G.CliqueFree 3 →
      ∃ A : Finset (Fin n), A.card ≤ Aᶜ.card + 1 ∧ Aᶜ.card ≤ A.card + 1 ∧
        (edgesIn G A : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 ∧
        (edgesIn G Aᶜ : ℝ) ≤ (425 / 6498 + ε) * n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_07082.main := by
  intro h1 h2 ε hε
  obtain ⟨N0, hN0⟩ := bipartite_case ε hε
  obtain ⟨N1, hN1⟩ := h1 ε hε
  obtain ⟨N2, hN2⟩ := h2 ε hε
  refine ⟨max N0 (max N1 N2), fun n hn G _ hK4 => ?_⟩
  by_cases hcol : G.Colorable 2
  · exact hN0 n (le_trans (le_max_left _ _) hn) G hcol
  · by_cases hK3 : G.CliqueFree 3
    · exact hN1 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) G hK4 hcol hK3
    · exact hN2 n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn) G hK4 hcol hK3

end OMA.R_arxiv_2611_07082_R1
