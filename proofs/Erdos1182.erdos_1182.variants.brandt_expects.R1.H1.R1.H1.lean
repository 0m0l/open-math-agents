import OMAReductions.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1

/-!
# Proof of Erdos1182.erdos_1182.variants.brandt_expects.R1.H1.R1.H1

For sufficiently large `n`, every connected graph `G` on `Fin n` with at most `2 * n + 1` edges
embeds into the complement `Cᶜ` of any graph `C` on `Fin (2 * n - 1)` admitting a graph
homomorphism to `cycleGraph 5`.

## Proof outline
1. Reindex the five fibers of `φ : C →g cycleGraph 5` as `U k = φ⁻¹(2 * k)` (`k : Fin 5`), so
   every `U k` is a clique in `Cᶜ` and every pair `(U k, U (k + 1))` is completely joined in `Cᶜ`.
2. If some adjacent pair satisfies `n ≤ (U k).card + (U (k + 1)).card`, then `U k ∪ U (k + 1)`
   is a clique of size at least `n` in `Cᶜ`, into which `G` embeds immediately.
3. Otherwise `x k := (U k).card + (U (k + 1)).card ≤ n - 1` for all `k : Fin 5`. By Cauchy-Schwarz
   on `∑ k, x k = 4 * n - 2`, there exists `j : Fin 5` with
   `2 * x j * (n - x j) / n ≤ (U j).card - (2 / 25) * n + O(1)`, and
   `(U (j - 1)).card + (U j).card + (U (j + 1)).card ≥ n`.
4. Take a spanning tree `T ≤ G` (`T.edgeFinset.card = n - 1`, leaving at most `n + 2` non-tree
   edges) and shatter `T` by deleting a vertex set `W` of size `≤ n / (M + 1)` (`M = n / 100000`)
   so that all remaining tree components have size at most `M`.
5. Assign each component independently to `X` with probability `p = (n - x j) / n' + 1 / 100`
   and to `Y` with probability `1 - p`, formalized via exact finite weighted sums (`Fintype.prod_sum`).
   Combining the exact variance bound for `|X|` and the expected number of crossing non-tree edges
   produces a partition `(X, Y)` of `V \ W` with `n - x j ≤ |X| ≤ (U (j - 1)).card + (U j).card - |W|`
   and at most `(U j).card - |W|` crossing edges.
6. A greedy vertex cover of the crossing edges turns `(W, X, Y)` into a three-part partition
   `(A, S, B)` with no edges between `A` and `B` and sizes bounded by
   `((U (j - 1)).card, (U j).card, (U (j + 1)).card)`, giving an embedding of `G` into `Cᶜ`.
-/

namespace Erdos1182C5H1

open SimpleGraph Filter

/- ### Section 1: Fibers of a homomorphism to `cycleGraph 5` and 3-part embeddings -/

/-- Reindexed fibers `U k = {v | φ v = 2 * k}` of a homomorphism `φ : C →g cycleGraph 5`. -/
def fiberU {m : ℕ} {C : SimpleGraph (Fin m)} (φ : C →g cycleGraph 5) (k : Fin 5) :
    Finset (Fin m) :=
  Finset.univ.filter fun v => φ v = 2 * k

lemma not_cycleGraph5_adj_double {k l : Fin 5} (h : l = k ∨ l = k + 1 ∨ k = l + 1) :
    ¬ (cycleGraph 5).Adj (2 * k) (2 * l) := by
  rw [cycleGraph_adj]
  fin_cases k <;> fin_cases l <;> simp_all <;> decide

lemma adj_compl_of_fiberU {m : ℕ} {C : SimpleGraph (Fin m)} (φ : C →g cycleGraph 5)
    {k l : Fin 5} {v w : Fin m} (hv : v ∈ fiberU φ k) (hw : w ∈ fiberU φ l)
    (hne : v ≠ w) (hkl : l = k ∨ l = k + 1 ∨ k = l + 1) :
    Cᶜ.Adj v w := by
  rw [compl_adj]
  refine ⟨hne, fun hadj => ?_⟩
  have h1 : φ v = 2 * k := (Finset.mem_filter.mp hv).2
  have h2 : φ w = 2 * l := (Finset.mem_filter.mp hw).2
  have hmap := φ.map_rel hadj
  rw [h1, h2] at hmap
  exact not_cycleGraph5_adj_double hkl hmap

lemma fiberU_disjoint {m : ℕ} {C : SimpleGraph (Fin m)} (φ : C →g cycleGraph 5)
    {k l : Fin 5} (hkl : k ≠ l) : Disjoint (fiberU φ k) (fiberU φ l) := by
  rw [Finset.disjoint_left]
  intro v hvk hvl
  have h1 : φ v = 2 * k := (Finset.mem_filter.mp hvk).2
  have h2 : φ v = 2 * l := (Finset.mem_filter.mp hvl).2
  have heq : (2 : Fin 5) * k = 2 * l := h1.symm.trans h2
  have hkl' : k = l := by
    fin_cases k <;> fin_cases l <;> simp_all
  exact hkl hkl'

lemma sum_card_fiberU {m : ℕ} {C : SimpleGraph (Fin m)} (φ : C →g cycleGraph 5) :
    ∑ k : Fin 5, (fiberU φ k).card = m := by
  have hbij : ∀ x : Fin 5, ∃! k : Fin 5, 2 * k = x := by
    intro x
    refine ⟨3 * x, ?_, fun k hk => ?_⟩
    · fin_cases x <;> decide
    · fin_cases x <;> fin_cases k <;> simp_all
  have hpart : (Finset.univ : Finset (Fin m)) =
      (Finset.univ : Finset (Fin 5)).biUnion (fiberU φ) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, fiberU, Finset.mem_filter, true_and, true_iff]
    obtain ⟨k, hk, _⟩ := hbij (φ v)
    exact ⟨k, hk.symm⟩
  calc
    ∑ k : Fin 5, (fiberU φ k).card
      = ((Finset.univ : Finset (Fin 5)).biUnion (fiberU φ)).card := by
          symm
          exact Finset.card_biUnion fun k _ l _ hkl => fiberU_disjoint φ hkl
    _ = (Finset.univ : Finset (Fin m)).card := by rw [← hpart]
    _ = m := by simp

lemma embed_of_clique_pair {n : ℕ} (G : SimpleGraph (Fin n)) (C : SimpleGraph (Fin (2 * n - 1)))
    (φ : C →g cycleGraph 5) (k : Fin 5)
    (hcard : n ≤ (fiberU φ k).card + (fiberU φ (k + 1)).card) :
    G.IsContained Cᶜ := by
  have hdisj : Disjoint (fiberU φ k) (fiberU φ (k + 1)) :=
    fiberU_disjoint φ (by fin_cases k <;> decide)
  let K : Finset (Fin (2 * n - 1)) := fiberU φ k ∪ fiberU φ (k + 1)
  have hK : n ≤ K.card := by
    rw [Finset.card_union_of_disjoint hdisj]
    exact hcard
  let f := K.orderEmbOfCardLe hK
  refine isContained_iff_exists_le_comap.mpr ⟨f.toEmbedding, ?_⟩
  intro x y hxy
  change Cᶜ.Adj (f x) (f y)
  have hne : f x ≠ f y := f.injective.ne (G.ne_of_adj hxy)
  have hfx : f x ∈ K := K.orderEmbOfCardLe_mem hK x
  have hfy : f y ∈ K := K.orderEmbOfCardLe_mem hK y
  rcases Finset.mem_union.mp hfx with hfx | hfx <;>
    rcases Finset.mem_union.mp hfy with hfy | hfy
  · exact adj_compl_of_fiberU φ hfx hfy hne (Or.inl rfl)
  · exact adj_compl_of_fiberU φ hfx hfy hne (Or.inr (Or.inl rfl))
  · exact adj_compl_of_fiberU φ hfx hfy hne (Or.inr (Or.inr rfl))
  · exact adj_compl_of_fiberU φ hfx hfy hne (Or.inl rfl)

lemma embed_of_three_part {n : ℕ} (G : SimpleGraph (Fin n)) (C : SimpleGraph (Fin (2 * n - 1)))
    (φ : C →g cycleGraph 5) (j : Fin 5)
    (A S B : Finset (Fin n))
    (_hAS : Disjoint A S) (_hAB : Disjoint A B) (_hSB : Disjoint S B)
    (hcov : A ∪ S ∪ B = Finset.univ)
    (hA : A.card ≤ (fiberU φ (j - 1)).card)
    (hS : S.card ≤ (fiberU φ j).card)
    (hB : B.card ≤ (fiberU φ (j + 1)).card)
    (hnoAB : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    G.IsContained Cᶜ := by
  let fA : {u // u ∈ A} ↪ Fin (2 * n - 1) :=
    A.equivFin.toEmbedding.trans ((fiberU φ (j - 1)).orderEmbOfCardLe hA).toEmbedding
  let fS : {u // u ∈ S} ↪ Fin (2 * n - 1) :=
    S.equivFin.toEmbedding.trans ((fiberU φ j).orderEmbOfCardLe hS).toEmbedding
  let fB : {u // u ∈ B} ↪ Fin (2 * n - 1) :=
    B.equivFin.toEmbedding.trans ((fiberU φ (j + 1)).orderEmbOfCardLe hB).toEmbedding
  have hfA_mem (x : {u // u ∈ A}) : fA x ∈ fiberU φ (j - 1) :=
    (fiberU φ (j - 1)).orderEmbOfCardLe_mem hA (A.equivFin x)
  have hfS_mem (x : {u // u ∈ S}) : fS x ∈ fiberU φ j :=
    (fiberU φ j).orderEmbOfCardLe_mem hS (S.equivFin x)
  have hfB_mem (x : {u // u ∈ B}) : fB x ∈ fiberU φ (j + 1) :=
    (fiberU φ (j + 1)).orderEmbOfCardLe_mem hB (B.equivFin x)
  have hmemB (u : Fin n) (huA : u ∉ A) (huS : u ∉ S) : u ∈ B := by
    have hu : u ∈ A ∪ S ∪ B := by rw [hcov]; exact Finset.mem_univ u
    rcases Finset.mem_union.mp hu with hAS' | hB'
    · rcases Finset.mem_union.mp hAS' with hA' | hS'
      · exact absurd hA' huA
      · exact absurd hS' huS
    · exact hB'
  let g (u : Fin n) : Fin (2 * n - 1) :=
    if huA : u ∈ A then fA ⟨u, huA⟩
    else if huS : u ∈ S then fS ⟨u, huS⟩
    else fB ⟨u, hmemB u huA huS⟩
  have hdj1 : Disjoint (fiberU φ (j - 1)) (fiberU φ j) :=
    fiberU_disjoint φ (by fin_cases j <;> decide)
  have hdj2 : Disjoint (fiberU φ (j - 1)) (fiberU φ (j + 1)) :=
    fiberU_disjoint φ (by fin_cases j <;> decide)
  have hdj3 : Disjoint (fiberU φ j) (fiberU φ (j + 1)) :=
    fiberU_disjoint φ (by fin_cases j <;> decide)
  have hginj : Function.Injective g := by
    intro u v huv
    dsimp only [g] at huv
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · rw [dif_pos huA, dif_pos hvA] at huv
      exact congrArg Subtype.val (fA.injective huv)
    · rw [dif_pos huA, dif_neg hvA] at huv
      by_cases hvS : v ∈ S
      · rw [dif_pos hvS] at huv
        exact False.elim (Finset.disjoint_left.mp hdj1 (hfA_mem _) (huv ▸ hfS_mem _))
      · rw [dif_neg hvS] at huv
        exact False.elim (Finset.disjoint_left.mp hdj2 (hfA_mem _) (huv ▸ hfB_mem _))
    · rw [dif_neg huA, dif_pos hvA] at huv
      by_cases huS : u ∈ S
      · rw [dif_pos huS] at huv
        exact False.elim (Finset.disjoint_left.mp hdj1 (hfA_mem _) (huv.symm ▸ hfS_mem _))
      · rw [dif_neg huS] at huv
        exact False.elim (Finset.disjoint_left.mp hdj2 (hfA_mem _) (huv.symm ▸ hfB_mem _))
    · rw [dif_neg huA, dif_neg hvA] at huv
      by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
      · rw [dif_pos huS, dif_pos hvS] at huv
        exact congrArg Subtype.val (fS.injective huv)
      · rw [dif_pos huS, dif_neg hvS] at huv
        exact False.elim (Finset.disjoint_left.mp hdj3 (hfS_mem _) (huv ▸ hfB_mem _))
      · rw [dif_neg huS, dif_pos hvS] at huv
        exact False.elim (Finset.disjoint_left.mp hdj3 (hfS_mem _) (huv.symm ▸ hfB_mem _))
      · rw [dif_neg huS, dif_neg hvS] at huv
        exact congrArg Subtype.val (fB.injective huv)
  refine isContained_iff_exists_le_comap.mpr ⟨⟨g, hginj⟩, ?_⟩
  intro u v huv
  change Cᶜ.Adj (g u) (g v)
  have hne : g u ≠ g v := hginj.ne (G.ne_of_adj huv)
  have hjm : j = (j - 1) + 1 := by fin_cases j <;> decide
  dsimp only [g] at hne ⊢
  by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
  · rw [dif_pos huA, dif_pos hvA] at hne ⊢
    exact adj_compl_of_fiberU φ (hfA_mem _) (hfA_mem _) hne (Or.inl rfl)
  · rw [dif_pos huA, dif_neg hvA] at hne ⊢
    by_cases hvS : v ∈ S
    · rw [dif_pos hvS] at hne ⊢
      exact adj_compl_of_fiberU φ (hfA_mem _) (hfS_mem _) hne (Or.inr (Or.inl hjm))
    · exact False.elim (hnoAB u huA v (hmemB v hvA hvS) huv)
  · rw [dif_neg huA, dif_pos hvA] at hne ⊢
    by_cases huS : u ∈ S
    · rw [dif_pos huS] at hne ⊢
      exact adj_compl_of_fiberU φ (hfS_mem _) (hfA_mem _) hne (Or.inr (Or.inr hjm))
    · exact False.elim (hnoAB v hvA u (hmemB u huA huS) huv.symm)
  · rw [dif_neg huA, dif_neg hvA] at hne ⊢
    by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
    · rw [dif_pos huS, dif_pos hvS] at hne ⊢
      exact adj_compl_of_fiberU φ (hfS_mem _) (hfS_mem _) hne (Or.inl rfl)
    · rw [dif_pos huS, dif_neg hvS] at hne ⊢
      exact adj_compl_of_fiberU φ (hfS_mem _) (hfB_mem _) hne (Or.inr (Or.inl rfl))
    · rw [dif_neg huS, dif_pos hvS] at hne ⊢
      exact adj_compl_of_fiberU φ (hfB_mem _) (hfS_mem _) hne (Or.inr (Or.inr rfl))
    · rw [dif_neg huS, dif_neg hvS] at hne ⊢
      exact adj_compl_of_fiberU φ (hfB_mem _) (hfB_mem _) hne (Or.inl rfl)

/- ### Section 2: Vertex-cover Cut-to-3-Part Lemma -/

/-- Directed crossing edges from `X` to `Y` in `G`. -/
noncomputable def crossEdges {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (X Y : Finset V) : Finset (V × V) := by
  classical
  exact (X.product Y).filter fun xy => G.Adj xy.1 xy.2

lemma extend_subset_card {V : Type*} [DecidableEq V] {S₀ X : Finset V} {r : ℕ}
    (hsub : S₀ ⊆ X) (hlo : S₀.card ≤ r) (hhi : r ≤ X.card) :
    ∃ S : Finset V, S₀ ⊆ S ∧ S ⊆ X ∧ S.card = r := by
  have hdiff : r - S₀.card ≤ (X \ S₀).card := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff
  refine ⟨S₀ ∪ T, Finset.subset_union_left,
    Finset.union_subset hsub (hTsub.trans Finset.sdiff_subset), ?_⟩
  have hdj : Disjoint S₀ T :=
    Disjoint.mono_right hTsub disjoint_sdiff_self_right
  rw [Finset.card_union_of_disjoint hdj, hTcard]
  omega

lemma cut_to_three_part {n : ℕ} (G : SimpleGraph (Fin n))
    (W X Y : Finset (Fin n))
    (hWX : Disjoint W X) (hWY : Disjoint W Y) (hXY : Disjoint X Y)
    (hcov : W ∪ X ∪ Y = Finset.univ)
    {a s b : ℕ} (hasb : n ≤ a + s + b) (hWs : W.card ≤ s)
    (hXlo : n - s - b ≤ X.card) (hXhi : X.card ≤ a + (s - W.card))
    (hcut : (crossEdges G X Y).card ≤ s - W.card) :
    ∃ A S B : Finset (Fin n),
      Disjoint A S ∧ Disjoint A B ∧ Disjoint S B ∧ A ∪ S ∪ B = Finset.univ ∧
      A.card ≤ a ∧ S.card ≤ s ∧ B.card ≤ b ∧
      ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
  classical
  have htot : W.card + X.card + Y.card = n := by
    have h1 : (W ∪ X ∪ Y).card = n := by rw [hcov]; simp
    have hWX_Y : Disjoint (W ∪ X) Y := Finset.disjoint_union_left.mpr ⟨hWY, hXY⟩
    rw [Finset.card_union_of_disjoint hWX_Y, Finset.card_union_of_disjoint hWX] at h1
    exact h1
  set s' : ℕ := s - W.card
  set r₁ : ℕ := X.card - a
  set r₂ : ℕ := Y.card - b
  have hr_sum : r₁ + r₂ ≤ s' := by omega
  have hr₁_le : r₁ ≤ X.card := Nat.sub_le _ _
  have hr₂_le : r₂ ≤ Y.card := Nat.sub_le _ _
  let SX : Finset (Fin n) := (crossEdges G X Y).image Prod.fst
  have hSX_sub : SX ⊆ X := by
    intro x hx
    obtain ⟨⟨x', y'⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).1
  suffices hS12 : ∃ S₁ S₂ : Finset (Fin n),
      S₁ ⊆ X ∧ S₂ ⊆ Y ∧ r₁ ≤ S₁.card ∧ r₂ ≤ S₂.card ∧ S₁.card + S₂.card ≤ s' ∧
      ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → x ∈ S₁ ∨ y ∈ S₂ by
    obtain ⟨S₁, S₂, hS₁X, hS₂Y, hS₁lo, hS₂lo, hS₁₂, hcover⟩ := hS12
    refine ⟨X \ S₁, S₁ ∪ S₂ ∪ W, Y \ S₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
      · exact disjoint_sdiff_self_left
      · exact (hXY.mono_left Finset.sdiff_subset).mono_right hS₂Y
      · exact (hWX.symm.mono_left Finset.sdiff_subset)
    · exact (hXY.mono_left Finset.sdiff_subset).mono_right Finset.sdiff_subset
    · refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
      · exact (hXY.mono_left hS₁X).mono_right Finset.sdiff_subset
      · exact disjoint_sdiff_self_right
      · exact hWY.mono_right Finset.sdiff_subset
    · ext u
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true]
      have hu : u ∈ W ∪ X ∪ Y := by rw [hcov]; exact Finset.mem_univ u
      rcases Finset.mem_union.mp hu with hWX' | hY'
      · rcases Finset.mem_union.mp hWX' with hW' | hX'
        · exact Or.inl (Or.inr (Or.inr hW'))
        · by_cases h1 : u ∈ S₁
          · exact Or.inl (Or.inr (Or.inl (Or.inl h1)))
          · exact Or.inl (Or.inl ⟨hX', h1⟩)
      · by_cases h2 : u ∈ S₂
        · exact Or.inl (Or.inr (Or.inl (Or.inr h2)))
        · exact Or.inr ⟨hY', h2⟩
    · rw [Finset.card_sdiff_of_subset hS₁X]; omega
    · have hd12 : Disjoint S₁ S₂ := (hXY.mono_left hS₁X).mono_right hS₂Y
      have hd12W : Disjoint (S₁ ∪ S₂) W :=
        Finset.disjoint_union_left.mpr ⟨hWX.symm.mono_left hS₁X, hWY.symm.mono_left hS₂Y⟩
      rw [Finset.card_union_of_disjoint hd12W, Finset.card_union_of_disjoint hd12]
      omega
    · rw [Finset.card_sdiff_of_subset hS₂Y]; omega
    · intro u hu v hv hadj
      obtain ⟨huX, huS₁⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨hvY, hvS₂⟩ := Finset.mem_sdiff.mp hv
      rcases hcover u huX v hvY hadj with h1 | h2
      · exact huS₁ h1
      · exact hvS₂ h2
  by_cases hcase : SX.card ≤ r₁
  · obtain ⟨S₁, hSXS₁, hS₁X, hS₁card⟩ := extend_subset_card hSX_sub hcase hr₁_le
    obtain ⟨S₂, hS₂Y, hS₂card⟩ := Finset.exists_subset_card_eq hr₂_le
    refine ⟨S₁, S₂, hS₁X, hS₂Y, by omega, by omega, by omega, ?_⟩
    intro x hx y hy hadj
    left
    apply hSXS₁
    exact Finset.mem_image.mpr ⟨(x, y),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hadj⟩, rfl⟩
  · push Not at hcase
    obtain ⟨S₁, hS₁SX, hS₁card⟩ := Finset.exists_subset_card_eq hcase.le
    have hS₁X : S₁ ⊆ X := hS₁SX.trans hSX_sub
    let rem : Finset (Fin n × Fin n) := (crossEdges G X Y).filter fun xy => xy.1 ∉ S₁
    let cov : Finset (Fin n × Fin n) := (crossEdges G X Y).filter fun xy => xy.1 ∈ S₁
    have hcov_card : S₁.card ≤ cov.card := by
      have hsurj : S₁ ⊆ cov.image Prod.fst := by
        intro x hx
        obtain ⟨⟨x', y'⟩, hmem, rfl⟩ := Finset.mem_image.mp (hS₁SX hx)
        exact Finset.mem_image.mpr ⟨(x', y'), Finset.mem_filter.mpr ⟨hmem, hx⟩, rfl⟩
      exact (Finset.card_le_card hsurj).trans Finset.card_image_le
    have hrem_cov : rem.card + cov.card = (crossEdges G X Y).card := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
      congr 1
      ext xy
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hrem_le : rem.card ≤ s' - r₁ := by omega
    let SY' : Finset (Fin n) := rem.image Prod.snd
    have hSY'_sub : SY' ⊆ Y := by
      intro y hy
      obtain ⟨⟨x', y'⟩, hmem, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).1).2
    have hSY'_le : SY'.card ≤ s' - r₁ := Finset.card_image_le.trans hrem_le
    by_cases hSY2 : r₂ ≤ SY'.card
    · refine ⟨S₁, SY', hS₁X, hSY'_sub, by omega, hSY2, by omega, ?_⟩
      intro x hx y hy hadj
      by_cases hxS₁ : x ∈ S₁
      · exact Or.inl hxS₁
      · right
        exact Finset.mem_image.mpr ⟨(x, y),
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hadj⟩, hxS₁⟩, rfl⟩
    · push Not at hSY2
      obtain ⟨S₂, hSY'S₂, hS₂Y, hS₂card⟩ := extend_subset_card hSY'_sub hSY2.le hr₂_le
      refine ⟨S₁, S₂, hS₁X, hS₂Y, by omega, by omega, by omega, ?_⟩
      intro x hx y hy hadj
      by_cases hxS₁ : x ∈ S₁
      · exact Or.inl hxS₁
      · right
        apply hSY'S₂
        exact Finset.mem_image.mpr ⟨(x, y),
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hadj⟩, hxS₁⟩, rfl⟩

/- ### Section 3: Tree Shattering Lemma -/

lemma tree_path_adj {V : Type*} [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {x y : V} (hxy : T.Adj x y)
    (px : T.Walk r x) (hpx : px.IsPath)
    (py : T.Walk r y) (hpy : py.IsPath) :
    py = px.concat hxy ∨ px = py.concat hxy.symm := by
  by_cases hy : y ∈ px.support
  · right
    have htake : (px.takeUntil y hy).IsPath := hpx.takeUntil hy
    have hdrop : (px.dropUntil y hy).IsPath := hpx.dropUntil hy
    have hq1 : px.takeUntil y hy = py := (hT.existsUnique_path r y).unique htake hpy
    have h1path : (Walk.cons hxy.symm Walk.nil : T.Walk y x).IsPath := by
      simp [Walk.isPath_def, hxy.ne']
    have hq2 : px.dropUntil y hy = Walk.cons hxy.symm Walk.nil :=
      (hT.existsUnique_path y x).unique hdrop h1path
    have hsp := Walk.take_spec px hy
    rw [hq1, hq2] at hsp
    simpa [Walk.concat_eq_append] using hsp.symm
  · left
    have hcat : (px.concat hxy).IsPath := hpx.concat hy hxy
    exact (hT.existsUnique_path r y).unique hpy hcat

lemma tree_shattering_aux :
    ∀ N : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V],
      Fintype.card V = N →
      ∀ (T : SimpleGraph V), T.IsTree →
      ∀ (M : ℕ), 1 ≤ M →
      ∃ (W : Finset V) (part : V → V),
        W.card * (M + 1) ≤ Fintype.card V ∧
        (∀ c : V, (Finset.univ.filter fun v => v ∉ W ∧ part v = c).card ≤ M) ∧
        (∀ u v : V, u ∉ W → v ∉ W → T.Adj u v → part u = part v) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro V _ _ hcard T hT M hM
    classical
    by_cases hsmall : Fintype.card V ≤ M
    · by_cases hne : Nonempty V
      · obtain ⟨r⟩ := hne
        refine ⟨∅, fun _ => r, by simp, fun c => ?_, fun _ _ _ _ _ => rfl⟩
        exact (Finset.card_le_univ _).trans hsmall
      · have : IsEmpty V := not_nonempty_iff.mp hne
        refine ⟨∅, id, by simp, fun c => (IsEmpty.false c).elim,
          fun u => (IsEmpty.false u).elim⟩
    push Not at hsmall
    have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨r⟩ := hneV
    let path (x : V) : T.Walk r x := (hT.existsUnique_path r x).choose
    have hpath (x : V) : (path x).IsPath := (hT.existsUnique_path r x).choose_spec.1
    have huniq (x : V) (q : T.Walk r x) (hq : q.IsPath) : q = path x :=
      (hT.existsUnique_path r x).choose_spec.2 q hq
    let desc (v : V) : Finset V := Finset.univ.filter fun x => v ∈ (path x).support
    have hmem_desc (v : V) : v ∈ desc v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, Walk.end_mem_support (path v)⟩
    have hdesc_r : desc r = Finset.univ := by
      ext x
      simp [desc, Walk.start_mem_support]
    have hdesc_trans {a b x : V} (hb : b ∈ desc a) (hx : x ∈ desc b) : x ∈ desc a := by
      have ha_pb : a ∈ (path b).support := (Finset.mem_filter.mp hb).2
      have hb_px : b ∈ (path x).support := (Finset.mem_filter.mp hx).2
      have htake : (path x).takeUntil b hb_px = path b :=
        huniq b _ ((hpath x).takeUntil hb_px)
      have hsub := Walk.support_takeUntil_subset_support (path x) hb_px
      rw [htake] at hsub
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hsub ha_pb⟩
    have hdesc_len {a x : V} (hx : x ∈ desc a) : (path a).length ≤ (path x).length := by
      have ha_px : a ∈ (path x).support := (Finset.mem_filter.mp hx).2
      have htake : (path x).takeUntil a ha_px = path a :=
        huniq a _ ((hpath x).takeUntil ha_px)
      have hsp := Walk.take_spec (path x) ha_px
      rw [htake] at hsp
      have hlen := congrArg Walk.length hsp
      rw [Walk.length_append] at hlen
      omega
    have hdesc_len_lt {a x : V} (hx : x ∈ desc a) (hne : x ≠ a) :
        (path a).length < (path x).length := by
      have ha_px : a ∈ (path x).support := (Finset.mem_filter.mp hx).2
      have htake : (path x).takeUntil a ha_px = path a :=
        huniq a _ ((hpath x).takeUntil ha_px)
      have hsp := Walk.take_spec (path x) ha_px
      rw [htake] at hsp
      have hlen := congrArg Walk.length hsp
      rw [Walk.length_append] at hlen
      have hpos : 0 < ((path x).dropUntil a ha_px).length := by
        cases hq : (path x).dropUntil a ha_px with
        | nil => exact absurd rfl hne
        | cons _ _ => simp
      omega
    have hedge_cross {v x y : V} (hxy : T.Adj x y) (hx : x ∈ desc v) (hy : y ∉ desc v) :
        x = v := by
      have hvx : v ∈ (path x).support := (Finset.mem_filter.mp hx).2
      have hvy : v ∉ (path y).support := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
      rcases tree_path_adj hT r hxy (path x) (hpath x) (path y) (hpath y) with hpy | hpx
      · rw [hpy, Walk.support_concat] at hvy
        exact absurd (List.mem_append_left _ hvx) hvy
      · rw [hpx, Walk.support_concat, List.mem_append, List.mem_singleton] at hvx
        rcases hvx with h1 | h2
        · exact absurd h1 hvy
        · exact h2.symm
    let big : Finset V := Finset.univ.filter fun v => M < (desc v).card
    have hbig_ne : big.Nonempty := by
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩⟩
      rw [hdesc_r, Finset.card_univ]
      exact hsmall
    obtain ⟨v, hv_big, hv_max⟩ := big.exists_max_image (fun x => (path x).length) hbig_ne
    have hv_card : M < (desc v).card := (Finset.mem_filter.mp hv_big).2
    let children : Finset V := Finset.univ.filter fun u => T.Adj v u ∧ u ∈ desc v
    have hchild_path {u : V} (hu : u ∈ children) :
        ∃ hvu : T.Adj v u, path u = (path v).concat hvu := by
      obtain ⟨_, hvu, hudesc⟩ := Finset.mem_filter.mp hu
      refine ⟨hvu, ?_⟩
      rcases tree_path_adj hT r hvu (path v) (hpath v) (path u) (hpath u) with h1 | h2
      · exact h1
      · have hlen := hdesc_len hudesc
        have hlen2 := congrArg Walk.length h2
        rw [Walk.length_concat] at hlen2
        omega
    have hchild_card {u : V} (hu : u ∈ children) : (desc u).card ≤ M := by
      obtain ⟨hvu, hpu⟩ := hchild_path hu
      have hlen : (path v).length < (path u).length := by
        rw [hpu, Walk.length_concat]; omega
      by_contra hgt
      push Not at hgt
      have hu_big : u ∈ big := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hgt⟩
      have hle := hv_max u hu_big
      omega
    have hchild_sub {u : V} (hu : u ∈ children) : desc u ⊆ desc v := by
      have hudesc : u ∈ desc v := (Finset.mem_filter.mp hu).2.2
      intro x hx
      exact hdesc_trans hudesc hx
    have hchild_ne_v {u : V} (hu : u ∈ children) : v ∉ desc u := by
      intro hv_in
      obtain ⟨hvu, hpu⟩ := hchild_path hu
      have hlen := hdesc_len hv_in
      have hlen2 := congrArg Walk.length hpu
      rw [Walk.length_concat] at hlen2
      omega
    have hchild_exists (x : V) (hx : x ∈ desc v) (hxne : x ≠ v) :
        ∃ u ∈ children, x ∈ desc u := by
      have hvx : v ∈ (path x).support := (Finset.mem_filter.mp hx).2
      have htake : (path x).takeUntil v hvx = path v := huniq v _ ((hpath x).takeUntil hvx)
      have hsp := Walk.take_spec (path x) hvx
      rw [htake] at hsp
      cases hq : (path x).dropUntil v hvx with
      | nil => exact absurd rfl hxne
      | @cons _ u _ hvu q' =>
        have hpx_eq : path x = (path v).append (Walk.cons hvu q') := by
          rw [← hq]; exact hsp.symm
        have hu_mem : u ∈ (path x).support := by
          rw [hpx_eq, Walk.support_append]
          simp [Walk.support_cons]
        have hu_desc_v : u ∈ desc v := by
          have hcat_path : ((path v).concat hvu).IsPath := by
            refine (hpath v).concat ?_ hvu
            intro hu_in_pv
            have htake_u : (path v).takeUntil u hu_in_pv = path u :=
              huniq u _ ((hpath v).takeUntil hu_in_pv)
            have hdrop_u : (path v).dropUntil u hu_in_pv = Walk.cons hvu.symm Walk.nil := by
              exact (hT.existsUnique_path u v).unique ((hpath v).dropUntil hu_in_pv)
                (by simp [Walk.isPath_def, hvu.ne'])
            have hspv := Walk.take_spec (path v) hu_in_pv
            rw [htake_u, hdrop_u] at hspv
            have hpx2 : path x = (path u).append (Walk.cons hvu.symm (Walk.cons hvu q')) := by
              rw [hpx_eq, ← hspv, ← Walk.append_assoc]
              rfl
            have hnd := (hpath x).support_nodup
            rw [hpx2, Walk.support_append] at hnd
            have hnd_tail : ((path u).support ++ (v :: q'.support)).Nodup := by
              simpa [Walk.support_cons] using hnd
            have hdisj := (List.nodup_append.mp hnd_tail).2.2
            exact hdisj u (Walk.end_mem_support (path u)) u
              (List.mem_cons_of_mem v (Walk.start_mem_support q')) rfl
          have hpu : path u = (path v).concat hvu := (huniq u _ hcat_path).symm
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, by
            rw [hpu, Walk.support_concat]
            exact List.mem_append_left _ (Walk.end_mem_support (path v))⟩
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu, hu_desc_v⟩, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hu_mem⟩
    have hchild_disj {u₁ u₂ : V} (hu₁ : u₁ ∈ children) (hu₂ : u₂ ∈ children) (hne : u₁ ≠ u₂) :
        Disjoint (desc u₁) (desc u₂) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨hvu₁, hpu₁⟩ := hchild_path hu₁
      obtain ⟨hvu₂, hpu₂⟩ := hchild_path hu₂
      have hu₁x : u₁ ∈ (path x).support := (Finset.mem_filter.mp hx₁).2
      have hu₂x : u₂ ∈ (path x).support := (Finset.mem_filter.mp hx₂).2
      have ht₁ : (path x).takeUntil u₁ hu₁x = path u₁ := huniq u₁ _ ((hpath x).takeUntil hu₁x)
      have ht₂ : (path x).takeUntil u₂ hu₂x = path u₂ := huniq u₂ _ ((hpath x).takeUntil hu₂x)
      have hlen1 : (path u₁).length = (path v).length + 1 := by rw [hpu₁, Walk.length_concat]
      have hlen2 : (path u₂).length = (path v).length + 1 := by rw [hpu₂, Walk.length_concat]
      -- Both `u₁` and `u₂` sit at index `(path v).length + 1` in `(path x).support`.
      have hidx (u : V) (hu : u ∈ (path x).support) (ht : (path x).takeUntil u hu = path u) :
          (path x).getVert (path u).length = u := by
        have hsp := Walk.take_spec (path x) hu
        rw [ht] at hsp
        rw [← hsp, Walk.getVert_append]
        simp
      have h1 := hidx u₁ hu₁x ht₁
      have h2 := hidx u₂ hu₂x ht₂
      rw [hlen1] at h1
      rw [hlen2] at h2
      exact hne (h1.symm.trans h2)
    have hchild_no_edge {u₁ u₂ : V} (hu₁ : u₁ ∈ children) (hu₂ : u₂ ∈ children) (hne : u₁ ≠ u₂)
        {x y : V} (hx : x ∈ desc u₁) (hy : y ∈ desc u₂) (hxy : T.Adj x y) : False := by
      have hy_not : y ∉ desc u₁ := Finset.disjoint_right.mp (hchild_disj hu₁ hu₂ hne) hy
      have hx_eq : x = u₁ := hedge_cross hxy hx hy_not
      have hx_not : x ∉ desc u₂ := Finset.disjoint_left.mp (hchild_disj hu₁ hu₂ hne) hx
      have hy_eq : y = u₂ := hedge_cross hxy.symm hy hx_not
      subst x; subst y
      obtain ⟨_, hpu₁⟩ := hchild_path hu₁
      obtain ⟨_, hpu₂⟩ := hchild_path hu₂
      have hl1 : (path u₁).length = (path v).length + 1 := by rw [hpu₁, Walk.length_concat]
      have hl2 : (path u₂).length = (path v).length + 1 := by rw [hpu₂, Walk.length_concat]
      rcases tree_path_adj hT r hxy (path u₁) (hpath u₁) (path u₂) (hpath u₂) with h1 | h2
      · have h := congrArg Walk.length h1; rw [Walk.length_concat] at h; omega
      · have h := congrArg Walk.length h2; rw [Walk.length_concat] at h; omega
    let childOf (x : V) : V :=
      if h : ∃ u ∈ children, x ∈ desc u then h.choose else v
    have hchildOf_eq {u x : V} (hu : u ∈ children) (hx : x ∈ desc u) : childOf x = u := by
      have hex : ∃ u' ∈ children, x ∈ desc u' := ⟨u, hu, hx⟩
      dsimp only [childOf]
      rw [dif_pos hex]
      by_contra hne
      exact Finset.disjoint_left.mp (hchild_disj hex.choose_spec.1 hu hne) hex.choose_spec.2 hx
    let S : Finset V := Finset.univ \ desc v
    have hS_card : S.card = Fintype.card V - (desc v).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    by_cases hS_empty : S = ∅
    · -- `desc v = univ`, so deleting `v` alone shatters `T`.
      have hdesc_all : desc v = Finset.univ := by
        ext x
        simp only [Finset.mem_univ, iff_true]
        by_contra hx
        have : x ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        rw [hS_empty] at this
        exact Finset.notMem_empty x this
      refine ⟨{v}, childOf, ?_, ?_, ?_⟩
      · rw [Finset.card_singleton, one_mul]
        rw [hdesc_all, Finset.card_univ] at hv_card
        omega
      · intro c
        by_cases hc : c ∈ children
        · have hsub : (Finset.univ.filter fun x => x ∉ ({v} : Finset V) ∧ childOf x = c) ⊆ desc c := by
            intro x hx
            obtain ⟨_, hxv, hxc⟩ := Finset.mem_filter.mp hx
            have hxv' : x ≠ v := by simpa using hxv
            obtain ⟨u, hu, hxu⟩ := hchild_exists x (by rw [hdesc_all]; exact Finset.mem_univ x) hxv'
            rw [hchildOf_eq hu hxu] at hxc
            rwa [← hxc]
          exact (Finset.card_le_card hsub).trans (hchild_card hc)
        · have hem : (Finset.univ.filter fun x => x ∉ ({v} : Finset V) ∧ childOf x = c) = ∅ := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
              not_and]
            intro hxv hxc
            have hxv' : x ≠ v := by simpa using hxv
            obtain ⟨u, hu, hxu⟩ := hchild_exists x (by rw [hdesc_all]; exact Finset.mem_univ x) hxv'
            rw [hchildOf_eq hu hxu] at hxc
            exact hc (hxc ▸ hu)
          rw [hem]; simp
      · intro x y hx hy hxy
        have hxv : x ≠ v := by simpa using hx
        have hyv : y ≠ v := by simpa using hy
        obtain ⟨u₁, hu₁, hxu₁⟩ := hchild_exists x (by rw [hdesc_all]; exact Finset.mem_univ x) hxv
        obtain ⟨u₂, hu₂, hyu₂⟩ := hchild_exists y (by rw [hdesc_all]; exact Finset.mem_univ y) hyv
        rw [hchildOf_eq hu₁ hxu₁, hchildOf_eq hu₂ hyu₂]
        by_contra hne
        exact hchild_no_edge hu₁ hu₂ hne hxu₁ hyu₂ hxy
    · -- `S` is nonempty; `T.induce (S : Set V)` is a strictly smaller tree.
      have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
      have hr_in_S : r ∈ S := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, ?_⟩
        intro hr_desc
        obtain ⟨x, hxS⟩ := hS_ne
        have hx_not : x ∉ desc v := (Finset.mem_sdiff.mp hxS).2
        have hx_in_r : x ∈ desc r := by rw [hdesc_r]; exact Finset.mem_univ x
        exact hx_not (hdesc_trans hr_desc hx_in_r)
      let T' : SimpleGraph ↥S := T.induce (S : Set V)
      have hT'_tree : T'.IsTree := by
        have : Nonempty ↥S := ⟨⟨r, hr_in_S⟩⟩
        constructor
        · constructor
          intro ⟨x, hxS⟩ ⟨y, hyS⟩
          have hlift (z : V) (hzS : z ∈ S) : T'.Reachable ⟨r, hr_in_S⟩ ⟨z, hzS⟩ := by
            have hz_not : z ∉ desc v := (Finset.mem_sdiff.mp hzS).2
            have hall : ∀ w ∈ (path z).support, w ∈ (S : Set V) := by
              intro w hw
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
              intro hw_desc
              have htake : (path z).takeUntil w hw = path w := huniq w _ ((hpath z).takeUntil hw)
              have hvw : v ∈ (path w).support := (Finset.mem_filter.mp hw_desc).2
              have hsub := Walk.support_takeUntil_subset_support (path z) hw
              rw [htake] at hsub
              exact hz_not (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hsub hvw⟩)
            exact ⟨(path z).induce (S : Set V) hall⟩
          exact (hlift x hxS).symm.trans (hlift y hyS)
        · intro ⟨u, huS⟩ p hp
          let emb : T' ↪g T := SimpleGraph.Embedding.induce (S : Set V)
          have hcyc : (p.map emb.toHom).IsCycle := hp.map emb.injective
          exact hT.isAcyclic (p.map emb.toHom) hcyc
      have hS_lt : Fintype.card ↥S < N := by
        rw [Fintype.card_coe, hS_card]
        omega
      obtain ⟨W', part', hW'card, hpart'card, hpart'adj⟩ :=
        ih (Fintype.card ↥S) hS_lt ↥S rfl T' hT'_tree M hM
      let W : Finset V := insert v (W'.map ⟨Subtype.val, Subtype.val_injective⟩)
      have hv_not_W' : v ∉ W'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        intro hv_in
        obtain ⟨⟨w, hwS⟩, _, hwv⟩ := Finset.mem_map.mp hv_in
        dsimp at hwv
        rw [hwv] at hwS
        exact (Finset.mem_sdiff.mp hwS).2 (hmem_desc v)
      have hW_card : W.card = W'.card + 1 := by
        rw [Finset.card_insert_of_notMem hv_not_W', Finset.card_map]
      let part (x : V) : V := if hx : x ∈ S then (part' ⟨x, hx⟩).1 else childOf x
      refine ⟨W, part, ?_, ?_, ?_⟩
      · rw [hW_card, Nat.add_mul, one_mul]
        have hW'card' : W'.card * (M + 1) ≤ S.card := by simpa using hW'card
        have hsum : S.card + (desc v).card = Fintype.card V := by
          rw [hS_card]
          exact Nat.sub_add_cancel (Finset.card_le_univ _)
        omega
      · intro c
        by_cases hcS : c ∈ S
        · let f : ↥S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
          have hsub : (Finset.univ.filter fun x => x ∉ W ∧ part x = c) ⊆
              (Finset.univ.filter fun z : ↥S => z ∉ W' ∧ part' z = ⟨c, hcS⟩).map f := by
            intro x hx
            obtain ⟨_, hxW, hxc⟩ := Finset.mem_filter.mp hx
            have hxS : x ∈ S := by
              by_contra hxS'
              dsimp only [part] at hxc
              rw [dif_neg hxS'] at hxc
              have hx_desc : x ∈ desc v := by
                by_contra hxd
                exact hxS' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxd⟩)
              have hxv : x ≠ v := fun h => hxW (h ▸ Finset.mem_insert_self v _)
              obtain ⟨u, hu, hxu⟩ := hchild_exists x hx_desc hxv
              rw [hchildOf_eq hu hxu] at hxc
              have hc_desc : c ∈ desc v := hxc ▸ (Finset.mem_filter.mp hu).2.2
              exact (Finset.mem_sdiff.mp hcS).2 hc_desc
            refine Finset.mem_map.mpr ⟨⟨x, hxS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
            · intro hxW'
              exact hxW (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨x, hxS⟩, hxW', rfl⟩))
            · dsimp only [part] at hxc
              rw [dif_pos hxS] at hxc
              exact Subtype.ext hxc
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_map]; exact hpart'card ⟨c, hcS⟩)
        · by_cases hc : c ∈ children
          · have hsub : (Finset.univ.filter fun x => x ∉ W ∧ part x = c) ⊆ desc c := by
              intro x hx
              obtain ⟨_, hxW, hxc⟩ := Finset.mem_filter.mp hx
              have hxS : x ∉ S := by
                intro hxS'
                dsimp only [part] at hxc
                rw [dif_pos hxS'] at hxc
                exact hcS (hxc ▸ (part' ⟨x, hxS'⟩).2)
              dsimp only [part] at hxc
              rw [dif_neg hxS] at hxc
              have hx_desc : x ∈ desc v := by
                by_contra hxd
                exact hxS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxd⟩)
              have hxv : x ≠ v := fun h => hxW (h ▸ Finset.mem_insert_self v _)
              obtain ⟨u, hu, hxu⟩ := hchild_exists x hx_desc hxv
              rw [hchildOf_eq hu hxu] at hxc
              rwa [← hxc]
            exact (Finset.card_le_card hsub).trans (hchild_card hc)
          · have hem : (Finset.univ.filter fun x => x ∉ W ∧ part x = c) = ∅ := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, not_and]
              intro hxW hxc
              have hxS : x ∉ S := by
                intro hxS'
                dsimp only [part] at hxc
                rw [dif_pos hxS'] at hxc
                exact hcS (hxc ▸ (part' ⟨x, hxS'⟩).2)
              dsimp only [part] at hxc
              rw [dif_neg hxS] at hxc
              have hx_desc : x ∈ desc v := by
                by_contra hxd
                exact hxS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxd⟩)
              have hxv : x ≠ v := fun h => hxW (h ▸ Finset.mem_insert_self v _)
              obtain ⟨u, hu, hxu⟩ := hchild_exists x hx_desc hxv
              rw [hchildOf_eq hu hxu] at hxc
              exact hc (hxc ▸ hu)
            rw [hem]; simp
      · intro x y hxW hyW hxy
        have hxv : x ≠ v := fun h => hxW (h ▸ Finset.mem_insert_self v _)
        have hyv : y ≠ v := fun h => hyW (h ▸ Finset.mem_insert_self v _)
        by_cases hxS : x ∈ S
        · have hyS : y ∈ S := by
            by_contra hyS'
            have hy_desc : y ∈ desc v := by
              by_contra hyd
              exact hyS' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyd⟩)
            have hx_not : x ∉ desc v := (Finset.mem_sdiff.mp hxS).2
            exact hyv (hedge_cross hxy.symm hy_desc hx_not)
          dsimp only [part]
          rw [dif_pos hxS, dif_pos hyS]
          have hxW' : ⟨x, hxS⟩ ∉ W' := fun h =>
            hxW (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨x, hxS⟩, h, rfl⟩))
          have hyW' : ⟨y, hyS⟩ ∉ W' := fun h =>
            hyW (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨y, hyS⟩, h, rfl⟩))
          exact congrArg Subtype.val (hpart'adj ⟨x, hxS⟩ ⟨y, hyS⟩ hxW' hyW' hxy)
        · have hyS : y ∉ S := by
            intro hyS'
            have hx_desc : x ∈ desc v := by
              by_contra hxd
              exact hxS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxd⟩)
            have hy_not : y ∉ desc v := (Finset.mem_sdiff.mp hyS').2
            exact hxv (hedge_cross hxy hx_desc hy_not)
          dsimp only [part]
          rw [dif_neg hxS, dif_neg hyS]
          have hx_desc : x ∈ desc v := by
            by_contra hxd
            exact hxS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxd⟩)
          have hy_desc : y ∈ desc v := by
            by_contra hyd
            exact hyS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyd⟩)
          obtain ⟨u₁, hu₁, hxu₁⟩ := hchild_exists x hx_desc hxv
          obtain ⟨u₂, hu₂, hyu₂⟩ := hchild_exists y hy_desc hyv
          rw [hchildOf_eq hu₁ hxu₁, hchildOf_eq hu₂ hyu₂]
          by_contra hne
          exact hchild_no_edge hu₁ hu₂ hne hxu₁ hyu₂ hxy

/- ### Section 4: Exact Finite Weighted Sums for Independent Bernoulli Assignments -/

/-- Weight of a Boolean assignment `ω : ι → Bool` with independent probability `p`. -/
def bwt {ι : Type*} [Fintype ι] (p : ℝ) (ω : ι → Bool) : ℝ :=
  ∏ i : ι, if ω i then p else 1 - p

lemma bwt_nonneg {ι : Type*} [Fintype ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : ι → Bool) :
    0 ≤ bwt p ω :=
  Finset.prod_nonneg fun i _ => by cases ω i <;> simp <;> linarith

lemma sum_bwt {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    ∑ ω : ι → Bool, bwt p ω = 1 := by
  have h := (Fintype.prod_sum (fun (_ : ι) (b : Bool) => if b then p else 1 - p)).symm
  simpa [bwt, Fintype.sum_bool] using h

lemma sum_bwt_single {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (i₀ : ι) (h : Bool → ℝ) :
    ∑ ω : ι → Bool, bwt p ω * h (ω i₀) = p * h true + (1 - p) * h false := by
  let g (i : ι) (b : Bool) : ℝ :=
    if i = i₀ then (if b then p else 1 - p) * h b else (if b then p else 1 - p)
  have hterm (ω : ι → Bool) : bwt p ω * h (ω i₀) = ∏ i : ι, g i (ω i) := by
    rw [bwt, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have herase : ∏ i ∈ Finset.univ.erase i₀, g i (ω i) =
        ∏ i ∈ Finset.univ.erase i₀, (if ω i then p else 1 - p) :=
      Finset.prod_congr rfl fun i hi => by
        simp [g, Finset.ne_of_mem_erase hi]
    rw [herase]
    simp [g]
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  have herase : ∏ i ∈ Finset.univ.erase i₀, ∑ b : Bool, g i b = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    simp [g, Finset.ne_of_mem_erase hi]
  rw [herase, mul_one]
  simp [g]

lemma sum_bwt_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    {i₀ j₀ : ι} (hij : i₀ ≠ j₀) (h₁ h₂ : Bool → ℝ) :
    ∑ ω : ι → Bool, bwt p ω * h₁ (ω i₀) * h₂ (ω j₀) =
      (p * h₁ true + (1 - p) * h₁ false) * (p * h₂ true + (1 - p) * h₂ false) := by
  let g (i : ι) (b : Bool) : ℝ :=
    if i = i₀ then (if b then p else 1 - p) * h₁ b
    else if i = j₀ then (if b then p else 1 - p) * h₂ b
    else (if b then p else 1 - p)
  have hj_mem : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩
  have hterm (ω : ι → Bool) : bwt p ω * h₁ (ω i₀) * h₂ (ω j₀) = ∏ i : ι, g i (ω i) := by
    rw [bwt, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ _ hj_mem,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ _ hj_mem]
    have herase : ∏ i ∈ (Finset.univ.erase i₀).erase j₀, g i (ω i) =
        ∏ i ∈ (Finset.univ.erase i₀).erase j₀, (if ω i then p else 1 - p) :=
      Finset.prod_congr rfl fun i hi => by
        have h1 : i ≠ j₀ := Finset.ne_of_mem_erase hi
        have h2 : i ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
        simp [g, h1, h2]
    rw [herase]
    simp [g, hij.symm]
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase _ _ hj_mem]
  have herase : ∏ i ∈ (Finset.univ.erase i₀).erase j₀, ∑ b : Bool, g i b = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have h1 : i ≠ j₀ := Finset.ne_of_mem_erase hi
    have h2 : i ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    simp [g, h1, h2]
  rw [herase, mul_one]
  simp [g, hij.symm]

lemma sum_bwt_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    {i₀ j₀ : ι} (hij : i₀ ≠ j₀) :
    ∑ ω : ι → Bool, bwt p ω * (if ω i₀ ≠ ω j₀ then (1 : ℝ) else 0) = 2 * p * (1 - p) := by
  let f1 : Bool → ℝ := fun b => if b then 1 else 0
  let f0 : Bool → ℝ := fun b => if b then 0 else 1
  have hsplit (ω : ι → Bool) :
      bwt p ω * (if ω i₀ ≠ ω j₀ then (1 : ℝ) else 0) =
        bwt p ω * f1 (ω i₀) * f0 (ω j₀) +
        bwt p ω * f0 (ω i₀) * f1 (ω j₀) := by
    cases ω i₀ <;> cases ω j₀ <;> simp [f1, f0]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [sum_bwt_pair p hij f1 f0, sum_bwt_pair p hij f0 f1]
  simp only [f1, f0, ite_true, Bool.false_eq_true, ite_false]
  ring

lemma sum_bwt_var {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (c : ι → ℝ) :
    ∑ ω : ι → Bool, bwt p ω * (∑ i : ι, c i * ((if ω i then (1 : ℝ) else 0) - p)) ^ 2 =
      p * (1 - p) * ∑ i : ι, (c i) ^ 2 := by
  let f : Bool → ℝ := fun b => (if b then (1 : ℝ) else 0) - p
  have hexp (ω : ι → Bool) :
      bwt p ω * (∑ i : ι, c i * f (ω i)) ^ 2 =
        ∑ i : ι, ∑ j : ι, (c i * c j) * (bwt p ω * f (ω i) * f (ω j)) := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change ∑ ω : ι → Bool, bwt p ω * (∑ i : ι, c i * f (ω i)) ^ 2 = _
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ i : ι,
      (∑ ω : ι → Bool, ∑ j : ι, (c i * c j) * (bwt p ω * f (ω i) * f (ω j))) =
      ∑ j : ι, (c i * c j) * (∑ ω : ι → Bool, bwt p ω * f (ω i) * f (ω j)) := by
    intro i
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum]
  simp_rw [hswap]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : ∑ ω : ι → Bool, bwt p ω * f (ω i) * f (ω i) = p * (1 - p) := by
    have h1 : ∀ ω : ι → Bool, bwt p ω * f (ω i) * f (ω i) = bwt p ω * (f (ω i) ^ 2) :=
      fun ω => by ring
    simp_rw [h1]
    rw [sum_bwt_single p i (fun b => f b ^ 2)]
    simp only [f, ite_true, Bool.false_eq_true, ite_false]
    ring
  have hoff :
      ∑ j ∈ Finset.univ.erase i, (c i * c j) *
        (∑ ω : ι → Bool, bwt p ω * f (ω i) * f (ω j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [sum_bwt_pair p hij f f]
    simp only [f, ite_true, Bool.false_eq_true, ite_false]
    ring
  rw [hdiag, hoff, add_zero]
  ring

/- ### Section 5: 5-Cycle Pigeonhole Inequality and Main Theorem -/

lemma fin5_pigeonhole {n : ℕ} (hn : 1 ≤ n) (u : Fin 5 → ℕ)
    (hsum : ∑ k : Fin 5, u k = 2 * n - 1)
    (hpair : ∀ k : Fin 5, u k + u (k + 1) ≤ n - 1) :
    ∃ j : Fin 5,
      (2 : ℝ) * ((u j + u (j + 1) : ℕ) : ℝ) * ((n - (u j + u (j + 1)) : ℕ) : ℝ) +
        ((2 : ℝ) * (n : ℝ) ^ 2 - 17 * (n : ℝ) + 8) / 25 ≤ (n : ℝ) * (u j : ℝ) := by
  have hsumR : (u 0 : ℝ) + u 1 + u 2 + u 3 + u 4 = 2 * (n : ℝ) - 1 := by
    have h1 : (∑ k : Fin 5, (u k : ℝ)) = ((2 * n - 1 : ℕ) : ℝ) := by exact_mod_cast hsum
    rw [Fin.sum_univ_five] at h1
    rw [Nat.cast_sub (by omega)] at h1
    simpa using h1
  let x : Fin 5 → ℝ := fun k => (u k : ℝ) + (u (k + 1) : ℝ)
  have hx_sum : x 0 + x 1 + x 2 + x 3 + x 4 = 4 * (n : ℝ) - 2 := by
    dsimp [x]; linarith [hsumR]
  have hcs : (4 * (n : ℝ) - 2) ^ 2 ≤
      5 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) := by
    rw [← hx_sum]
    have hsq : 0 ≤ (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2 + (x 0 - x 4) ^ 2 +
        (x 1 - x 2) ^ 2 + (x 1 - x 3) ^ 2 + (x 1 - x 4) ^ 2 +
        (x 2 - x 3) ^ 2 + (x 2 - x 4) ^ 2 + (x 3 - x 4) ^ 2 := by positivity
    linarith [show 5 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) -
        (x 0 + x 1 + x 2 + x 3 + x 4) ^ 2 =
        (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2 + (x 0 - x 4) ^ 2 +
        (x 1 - x 2) ^ 2 + (x 1 - x 3) ^ 2 + (x 1 - x 4) ^ 2 +
        (x 2 - x 3) ^ 2 + (x 2 - x 4) ^ 2 + (x 3 - x 4) ^ 2 by ring]
  have htot :
      ∑ k : Fin 5, (2 * x k * ((n : ℝ) - x k) - (n : ℝ) * (u k : ℝ)) ≤
        -((2 : ℝ) * (n : ℝ) ^ 2 - 17 * (n : ℝ) + 8) / 5 := by
    have hexp :
        ∑ k : Fin 5, (2 * x k * ((n : ℝ) - x k) - (n : ℝ) * (u k : ℝ)) =
          2 * (n : ℝ) * (x 0 + x 1 + x 2 + x 3 + x 4) -
            2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) -
            (n : ℝ) * ((u 0 : ℝ) + u 1 + u 2 + u 3 + u 4) := by
      rw [Fin.sum_univ_five]; ring
    rw [hexp, hx_sum, hsumR]
    linarith [hcs]
  by_contra hall
  push Not at hall
  have hgt : ∑ k : Fin 5, (2 * x k * ((n : ℝ) - x k) - (n : ℝ) * (u k : ℝ)) >
      -((2 : ℝ) * (n : ℝ) ^ 2 - 17 * (n : ℝ) + 8) / 5 := by
    have hterm : ∀ k : Fin 5,
        -((2 : ℝ) * (n : ℝ) ^ 2 - 17 * (n : ℝ) + 8) / 25 <
          2 * x k * ((n : ℝ) - x k) - (n : ℝ) * (u k : ℝ) := by
      intro k
      have hk := hall k
      have hle : u k + u (k + 1) ≤ n := (hpair k).trans (Nat.sub_le n 1)
      have hcast1 : ((u k + u (k + 1) : ℕ) : ℝ) = x k := by dsimp [x]; push_cast; rfl
      have hcast2 : ((n - (u k + u (k + 1)) : ℕ) : ℝ) = (n : ℝ) - x k := by
        rw [Nat.cast_sub hle, hcast1]
      rw [hcast1, hcast2] at hk
      linarith
    have hsum_lt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin 5)))
      Finset.univ_nonempty (fun k _ => hterm k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    linarith
  linarith

/-- Main theorem proving `OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1.H1`. -/
theorem proof_H1 :
    OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1.H1 := by
  classical
  filter_upwards [eventually_ge_atTop 100000000] with n hn
  intro G hG hGedges C _ hφ
  obtain ⟨φ⟩ := hφ
  -- Case 1: some adjacent pair of fibers has size at least `n`.
  by_cases hpair_ge : ∃ k : Fin 5, n ≤ (fiberU φ k).card + (fiberU φ (k + 1)).card
  · obtain ⟨k, hk⟩ := hpair_ge
    exact embed_of_clique_pair G C φ k hk
  push Not at hpair_ge
  have hpair_le : ∀ k : Fin 5, (fiberU φ k).card + (fiberU φ (k + 1)).card ≤ n - 1 := fun k => by
    have := hpair_ge k
    omega
  -- Case 2: pick the best center index `j : Fin 5` via 5-cycle Cauchy-Schwarz.
  let u : Fin 5 → ℕ := fun k => (fiberU φ k).card
  have hu_sum : ∑ k : Fin 5, u k = 2 * n - 1 := sum_card_fiberU φ
  obtain ⟨j, hj⟩ := fin5_pigeonhole (by omega) u hu_sum hpair_le
  set a : ℕ := u (j - 1)
  set s : ℕ := u j
  set b : ℕ := u (j + 1)
  have hasb : n ≤ a + s + b := by
    have h5 : u (j - 1) + u j + u (j + 1) + u (j + 2) + u (j + 3) = 2 * n - 1 := by
      have hshift : ∑ k : Fin 5, u (j + k) = 2 * n - 1 :=
        (Equiv.sum_comp (Equiv.addLeft j) u).trans hu_sum
      rw [Fin.sum_univ_five] at hshift
      have h0 : j + 0 = j := add_zero j
      have h4 : j + 4 = j - 1 := by fin_cases j <;> decide
      rw [h0, h4] at hshift
      omega
    have hrem : u (j + 2) + u (j + 3) ≤ n - 1 := by
      have := hpair_le (j + 2)
      rwa [show (j + 2) + 1 = j + 3 by fin_cases j <;> decide] at this
    omega
  have hsb_le : s + b ≤ n - 1 := hpair_le j
  -- Spanning tree `T ≤ G` and non-tree edges `E'`.
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hT_edges : T.edgeFinset.card + 1 = n := by
    simpa [Fintype.card_fin] using hT.card_edgeFinset
  have hG_edges : G.edgeFinset.card ≤ 2 * n + 1 := by
    rwa [← coe_edgeFinset, Set.ncard_coe_finset] at hGedges
  let E' : Finset (Sym2 (Fin n)) := G.edgeFinset \ T.edgeFinset
  have hT_sub : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hTG he
  have hE'_card : E'.card ≤ n + 2 := by
    rw [Finset.card_sdiff_of_subset hT_sub]
    omega
  -- Shatter `T` into pieces of size at most `M = n / 100000`.
  set M : ℕ := n / 100000
  have hM : 1 ≤ M := by omega
  obtain ⟨W, part, hW_bound, hpart_card, hpart_adj⟩ :=
    tree_shattering_aux n (Fin n) (Fintype.card_fin n) T hT M hM
  rw [Fintype.card_fin] at hW_bound
  have hW_le : W.card ≤ 100000 := by
    have h1 : n < 100000 * (M + 1) := by dsimp [M]; omega
    by_contra hgt
    push Not at hgt
    have h2 : 100000 * (M + 1) ≤ W.card * (M + 1) := Nat.mul_le_mul_right (M + 1) (by omega)
    omega
  -- Numeric bounds on `n'`, `s`, `s'`, `L`, `p`.
  have hnR : (100000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hW_R : (W.card : ℝ) ≤ 100000 := by exact_mod_cast hW_le
  have hM_R : (M : ℝ) ≤ (n : ℝ) / 100000 := by
    have h1 : 100000 * M ≤ n := Nat.mul_div_le n 100000
    have h2 : (100000 : ℝ) * (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hs_lower : (2 : ℝ) * (n : ℝ) / 25 - 1 ≤ (s : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ 2 * ((s + b : ℕ) : ℝ) * ((n - (s + b) : ℕ) : ℝ) := by positivity
    have h1 : ((2 : ℝ) * (n : ℝ) ^ 2 - 17 * (n : ℝ) + 8) / 25 ≤ (n : ℝ) * (s : ℝ) := by
      linarith [hj]
    nlinarith
  have hW_le_s : W.card ≤ s := by
    have h1 : (W.card : ℝ) ≤ (s : ℝ) := by linarith
    exact_mod_cast h1
  set n' : ℕ := n - W.card
  set s' : ℕ := s - W.card
  set L : ℕ := n - (s + b)
  have hn'R : (n' : ℝ) = (n : ℝ) - (W.card : ℝ) := by
    rw [Nat.cast_sub (by omega)]
  have hs'R : (s' : ℝ) = (s : ℝ) - (W.card : ℝ) := by
    rw [Nat.cast_sub hW_le_s]
  have hLR : (L : ℝ) = (n : ℝ) - ((s : ℝ) + (b : ℝ)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by linarith
  have hs'_pos : (0 : ℝ) < (s' : ℝ) := by linarith
  have hs'_le_n : (s' : ℝ) ≤ (n : ℝ) := by
    have : s ≤ n := by omega
    have hsR : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  -- Choose Bernoulli probability `p = (L + n'/100) / n'`.
  let p : ℝ := ((L : ℝ) + (n' : ℝ) / 100) / (n' : ℝ)
  have hp_pos : 0 < p := by
    dsimp [p]
    apply div_pos _ hn'_pos
    have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    linarith
  have hp_lt_one : p < 1 := by
    dsimp [p]
    rw [div_lt_one hn'_pos]
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    linarith
  -- Component sizes `c k` and random partition `(X ω, Y ω)` of `Finset.univ \ W`.
  let piece (k : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun v => v ∉ W ∧ part v = k
  let c (k : Fin n) : ℝ := ((piece k).card : ℝ)
  have hc_le_M (k : Fin n) : c k ≤ (M : ℝ) := by dsimp [c, piece]; exact_mod_cast hpart_card k
  have hc_sum : ∑ k : Fin n, c k = (n' : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) piece := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((Finset.mem_filter.mp hv₁).2.2.symm.trans (Finset.mem_filter.mp hv₂).2.2)
    have huni : (Finset.univ : Finset (Fin n)).biUnion piece = Finset.univ \ W := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, piece, Finset.mem_filter,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨k, hvW, _⟩; exact hvW
      · intro hvW; exact ⟨part v, hvW, rfl⟩
    have hnat : ∑ k : Fin n, (piece k).card = n' := by
      rw [← Finset.card_biUnion (by simpa using hdisj), huni,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    dsimp [c]
    exact_mod_cast hnat
  have hc_sq_sum : ∑ k : Fin n, (c k) ^ 2 ≤ (M : ℝ) * (n' : ℝ) := by
    calc
      ∑ k : Fin n, (c k) ^ 2 = ∑ k : Fin n, c k * c k := by simp [sq]
      _ ≤ ∑ k : Fin n, (M : ℝ) * c k :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hc_le_M k) (Nat.cast_nonneg _)
      _ = (M : ℝ) * ∑ k : Fin n, c k := by rw [← Finset.mul_sum]
      _ = (M : ℝ) * (n' : ℝ) := by rw [hc_sum]
  let X (ω : Fin n → Bool) : Finset (Fin n) :=
    Finset.univ.filter fun v => v ∉ W ∧ ω (part v) = true
  let Y (ω : Fin n → Bool) : Finset (Fin n) :=
    Finset.univ.filter fun v => v ∉ W ∧ ω (part v) = false
  have hX_card (ω : Fin n → Bool) :
      ((X ω).card : ℝ) = ∑ k : Fin n, c k * (if ω k then (1 : ℝ) else 0) := by
    have hdisj : Set.PairwiseDisjoint
        (↑(Finset.univ.filter fun k : Fin n => ω k = true) : Set (Fin n)) piece := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((Finset.mem_filter.mp hv₁).2.2.symm.trans (Finset.mem_filter.mp hv₂).2.2)
    have huni : (Finset.univ.filter fun k : Fin n => ω k = true).biUnion piece = X ω := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, piece, X]
      constructor
      · rintro ⟨k, hωk, hvW, rfl⟩; exact ⟨hvW, hωk⟩
      · rintro ⟨hvW, hωv⟩; exact ⟨part v, hωv, hvW, rfl⟩
    have hnat : (X ω).card = ∑ k ∈ Finset.univ.filter (fun k : Fin n => ω k = true), (piece k).card := by
      rw [← huni, Finset.card_biUnion hdisj]
    rw [hnat, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    cases ω k <;> simp [c]
  -- Bound the crossing edges by non-tree edges whose endpoints fall in differently-colored pieces.
  let edgeCross (ω : Fin n → Bool) (e : Sym2 (Fin n)) : Prop :=
    Sym2.lift ⟨fun u v => u ∉ W ∧ v ∉ W ∧ ω (part u) ≠ ω (part v),
      fun u v => propext ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩,
        fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩⟩⟩ e
  have hcross_le (ω : Fin n → Bool) :
      ((crossEdges G (X ω) (Y ω)).card : ℝ) ≤
        ∑ e ∈ E', if edgeCross ω e then (1 : ℝ) else 0 := by
    let Ecross : Finset (Sym2 (Fin n)) := E'.filter (edgeCross ω)
    have hnat : (crossEdges G (X ω) (Y ω)).card ≤ Ecross.card := by
      refine Finset.card_le_card_of_injOn (fun xy : Fin n × Fin n => s(xy.1, xy.2)) ?_ ?_
      · intro ⟨u, v⟩ huv
        have hmem := Finset.mem_filter.mp huv
        have hprod := Finset.mem_product.mp hmem.1
        have hu := Finset.mem_filter.mp hprod.1
        have hv := Finset.mem_filter.mp hprod.2
        have hadj : G.Adj u v := hmem.2
        have hnotT : ¬ T.Adj u v := by
          intro hTadj
          have heq := hpart_adj u v hu.2.1 hv.2.1 hTadj
          rw [heq, hv.2.2] at hu
          exact Bool.false_ne_true hu.2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
        · exact mem_edgeFinset.mpr hadj
        · intro hTin
          exact hnotT (mem_edgeFinset.mp hTin)
        · change u ∉ W ∧ v ∉ W ∧ ω (part u) ≠ ω (part v)
          exact ⟨hu.2.1, hv.2.1, by rw [hu.2.2, hv.2.2]; decide⟩
      · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
        have hu₁ := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).2.2
        have hv₁ := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2).2.2
        have hu₂ := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1).2.2
        have hv₂ := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2).2.2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rw [hv₁] at hu₂
          exact absurd hu₂ Bool.false_ne_true
    have hcard_sum : (Ecross.card : ℝ) = ∑ e ∈ E', if edgeCross ω e then (1 : ℝ) else 0 := by
      simp [Ecross, Finset.sum_boole]
    rw [← hcard_sum]
    exact_mod_cast hnat
  -- Exact weighted variance bound.
  have hvar_expect :
      ∑ ω : Fin n → Bool, bwt p ω * (((X ω).card : ℝ) - p * (n' : ℝ)) ^ 2 ≤
        (1 / 4 : ℝ) * (M : ℝ) * (n' : ℝ) := by
    have hdiff (ω : Fin n → Bool) :
        ((X ω).card : ℝ) - p * (n' : ℝ) =
          ∑ k : Fin n, c k * ((if ω k then (1 : ℝ) else 0) - p) := by
      rw [hX_card ω, ← hc_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    simp_rw [hdiff]
    rw [sum_bwt_var p c]
    have hpq : p * (1 - p) ≤ 1 / 4 := by
      nlinarith only [sq_nonneg (p - 1 / 2)]
    have hpq_nonneg : 0 ≤ p * (1 - p) :=
      mul_nonneg hp_pos.le (sub_nonneg.mpr hp_lt_one.le)
    calc
      p * (1 - p) * ∑ k : Fin n, (c k) ^ 2 ≤ p * (1 - p) * ((M : ℝ) * (n' : ℝ)) :=
        mul_le_mul_of_nonneg_left hc_sq_sum hpq_nonneg
      _ ≤ (1 / 4 : ℝ) * ((M : ℝ) * (n' : ℝ)) :=
        mul_le_mul_of_nonneg_right hpq (by positivity)
      _ = (1 / 4 : ℝ) * (M : ℝ) * (n' : ℝ) := by ring
  -- Expected crossing non-tree edges bound.
  have hcut_expect :
      ∑ ω : Fin n → Bool, bwt p ω * ((crossEdges G (X ω) (Y ω)).card : ℝ) ≤
        2 * p * (1 - p) * ((n : ℝ) + 2) := by
    have h1 :
        ∑ ω : Fin n → Bool, bwt p ω * ((crossEdges G (X ω) (Y ω)).card : ℝ) ≤
          ∑ ω : Fin n → Bool, bwt p ω * (∑ e ∈ E', if edgeCross ω e then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (hcross_le ω) (bwt_nonneg hp_pos.le hp_lt_one.le ω)
    have h2 :
        ∑ ω : Fin n → Bool, bwt p ω * (∑ e ∈ E', if edgeCross ω e then (1 : ℝ) else 0) =
          ∑ e ∈ E', ∑ ω : Fin n → Bool, bwt p ω * (if edgeCross ω e then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    have h3 : ∀ e ∈ E',
        ∑ ω : Fin n → Bool, bwt p ω * (if edgeCross ω e then (1 : ℝ) else 0) ≤
          2 * p * (1 - p) := by
      intro e _
      induction e using Sym2.ind with
      | _ u v =>
        by_cases huv : u ∉ W ∧ v ∉ W ∧ part u ≠ part v
        · have hterm (ω : Fin n → Bool) :
              (if edgeCross ω s(u, v) then (1 : ℝ) else 0) =
                if ω (part u) ≠ ω (part v) then (1 : ℝ) else 0 := by
            apply if_congr _ rfl rfl
            simp only [edgeCross, Sym2.lift_mk, huv.1, huv.2.1, not_false_eq_true, true_and]
          simp_rw [hterm]
          rw [sum_bwt_ne p huv.2.2]
        · have hzero (ω : Fin n → Bool) :
              bwt p ω * (if edgeCross ω s(u, v) then (1 : ℝ) else 0) = 0 := by
            have hfalse : ¬ edgeCross ω s(u, v) := by
              simp only [edgeCross, Sym2.lift_mk]
              intro ⟨h1, h2, h3⟩
              exact huv ⟨h1, h2, fun heq => h3 (congrArg ω heq)⟩
            rw [if_neg hfalse, mul_zero]
          simp_rw [hzero]
          simp only [Finset.sum_const_zero]
          exact mul_nonneg (mul_nonneg (by norm_num) hp_pos.le) (sub_nonneg.mpr hp_lt_one.le)
    calc
      ∑ ω : Fin n → Bool, bwt p ω * ((crossEdges G (X ω) (Y ω)).card : ℝ)
        ≤ ∑ e ∈ E', ∑ ω : Fin n → Bool, bwt p ω * (if edgeCross ω e then (1 : ℝ) else 0) :=
          h2 ▸ h1
      _ ≤ ∑ _e ∈ E', (2 * p * (1 - p)) := Finset.sum_le_sum h3
      _ = (E'.card : ℝ) * (2 * p * (1 - p)) := by simp
      _ ≤ ((n : ℝ) + 2) * (2 * p * (1 - p)) := by
          apply mul_le_mul_of_nonneg_right _
            (mul_nonneg (mul_nonneg (by norm_num) hp_pos.le) (sub_nonneg.mpr hp_lt_one.le))
          exact_mod_cast hE'_card
      _ = 2 * p * (1 - p) * ((n : ℝ) + 2) := by ring
  -- Combine variance and cut expectations to prove the combined expectation is strictly `< 1`.
  have hvar_ratio :
      (∑ ω : Fin n → Bool, bwt p ω * (((X ω).card : ℝ) - p * (n' : ℝ)) ^ 2) /
        (((n' : ℝ) / 100) ^ 2) ≤ 3 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    have hM_bound : (1 / 4 : ℝ) * (M : ℝ) * (n' : ℝ) ≤ (3 / 100 : ℝ) * ((n' : ℝ) / 100) ^ 2 := by
      have h1 : (n : ℝ) / 100000 ≤ (3 / 250000 : ℝ) * (n' : ℝ) := by linarith only [hnR, hW_R, hn'R]
      have h2 : (M : ℝ) ≤ (3 / 250000 : ℝ) * (n' : ℝ) := hM_R.trans h1
      have h3 := mul_le_mul_of_nonneg_right h2 hn'_pos.le
      linarith only [h3]
    exact hvar_expect.trans hM_bound
  have hcut_ratio :
      (∑ ω : Fin n → Bool, bwt p ω * ((crossEdges G (X ω) (Y ω)).card : ℝ)) / (s' : ℝ) ≤
        96 / 100 := by
    rw [div_le_iff₀ hs'_pos]
    let p₀ : ℝ := (L : ℝ) / (n : ℝ)
    have hp₀_nonneg : 0 ≤ p₀ := by dsimp [p₀]; positivity
    have hp₀_le_one : p₀ ≤ 1 := by
      dsimp [p₀]
      rw [div_le_one (by linarith only [hnR])]
      exact_mod_cast Nat.sub_le n (s + b)
    have h2p₀ : 2 * p₀ * (1 - p₀) * (n : ℝ) ≤ (s : ℝ) - (2 / 25 : ℝ) * (n : ℝ) + 1 := by
      have h1 : 2 * ((s + b : ℕ) : ℝ) * ((L : ℕ) : ℝ) +
          ((2 : ℝ) * (n : ℝ) ^ 2 - 17 * (n : ℝ) + 8) / 25 ≤ (n : ℝ) * (s : ℝ) := hj
      have h2 : 2 * p₀ * (1 - p₀) * (n : ℝ) ^ 2 = 2 * ((s + b : ℕ) : ℝ) * ((L : ℕ) : ℝ) := by
        dsimp [p₀]
        have hn0 : (n : ℝ) ≠ 0 := by linarith only [hnR]
        have hsb_cast : ((s + b : ℕ) : ℝ) = (n : ℝ) - (L : ℝ) := by
          rw [Nat.cast_add]; linarith only [hLR]
        rw [hsb_cast]
        field_simp
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hnR]
      have h3 : (n : ℝ) * (2 * p₀ * (1 - p₀) * (n : ℝ)) ≤
          (n : ℝ) * ((s : ℝ) - (2 / 25 : ℝ) * (n : ℝ) + 1) := by
        nlinarith only [h1, h2, hnR]
      exact le_of_mul_le_mul_left h3 hn_pos
    have hp_diff_lo : 0 ≤ p - p₀ := by
      dsimp [p, p₀]
      have h1 : (L : ℝ) / (n : ℝ) ≤ (L : ℝ) / (n' : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg L) hn'_pos
          (by exact_mod_cast Nat.sub_le n W.card)
      have h2 : ((L : ℝ) + (n' : ℝ) / 100) / (n' : ℝ) = (L : ℝ) / (n' : ℝ) + 1 / 100 := by
        field_simp
      linarith only [h1, h2]
    have hp_diff_hi : p - p₀ ≤ 12 / 1000 := by
      dsimp [p, p₀]
      have hL_le : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n (s + b)
      have h2 : ((L : ℝ) + (n' : ℝ) / 100) / (n' : ℝ) - (L : ℝ) / (n : ℝ) =
          (L : ℝ) * (W.card : ℝ) / ((n : ℝ) * (n' : ℝ)) + 1 / 100 := by
        have hn0 : (n : ℝ) ≠ 0 := by linarith only [hnR]
        have hn'0 : (n' : ℝ) ≠ 0 := hn'_pos.ne'
        field_simp
        rw [hn'R]
        ring
      rw [h2]
      have hfrac : (L : ℝ) * (W.card : ℝ) / ((n : ℝ) * (n' : ℝ)) ≤ 2 / 1000 := by
        rw [div_le_iff₀ (by positivity)]
        have hLW : (L : ℝ) * (W.card : ℝ) ≤ (n : ℝ) * 100000 :=
          mul_le_mul hL_le hW_R (Nat.cast_nonneg _) (by linarith only [hnR])
        have hnn' : (n : ℝ) * 100000 ≤ (2 / 1000 : ℝ) * ((n : ℝ) * (n' : ℝ)) := by
          have : (100000 : ℝ) ≤ (2 / 1000 : ℝ) * (n' : ℝ) := by linarith only [hnR, hW_R, hn'R]
          nlinarith only [this, hnR]
        exact hLW.trans hnn'
      linarith only [hfrac]
    have h2p_le : 2 * p * (1 - p) ≤ 2 * p₀ * (1 - p₀) + 24 / 1000 := by
      have hid : 2 * p * (1 - p) - 2 * p₀ * (1 - p₀) = 2 * (p - p₀) * (1 - p - p₀) := by ring
      have hbound : 1 - p - p₀ ≤ 1 := by linarith only [hp_pos, hp₀_nonneg]
      have hmul : 2 * (p - p₀) * (1 - p - p₀) ≤ 2 * (p - p₀) * 1 :=
        mul_le_mul_of_nonneg_left hbound (by linarith only [hp_diff_lo])
      linarith only [hid, hmul, hp_diff_hi]
    have hmain_num : 2 * p * (1 - p) * ((n : ℝ) + 2) ≤ (96 / 100 : ℝ) * (s' : ℝ) := by
      have hpq_le : 2 * p * (1 - p) ≤ 1 := by
        have hsq : 0 ≤ (p - 1 / 2) ^ 2 := sq_nonneg _
        linarith only [show 1 - 2 * p * (1 - p) = 2 * (p - 1 / 2) ^ 2 + 1 / 2 by ring, hsq]
      have hmul1 : 2 * p * (1 - p) * (n : ℝ) ≤ (2 * p₀ * (1 - p₀) + 24 / 1000) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right h2p_le (by linarith only [hnR])
      linarith only [hmul1, h2p₀, hpq_le, hs'R, hW_R, hnR, hs'_le_n]
    exact hcut_expect.trans hmain_num
  -- Existence of a good assignment `ω₀` with both normalized terms `< 1`.
  let Φ (ω : Fin n → Bool) : ℝ :=
    (((X ω).card : ℝ) - p * (n' : ℝ)) ^ 2 / (((n' : ℝ) / 100) ^ 2) +
      ((crossEdges G (X ω) (Y ω)).card : ℝ) / (s' : ℝ)
  have hΦ_expect : ∑ ω : Fin n → Bool, bwt p ω * Φ ω < 1 := by
    have hsplit : ∑ ω : Fin n → Bool, bwt p ω * Φ ω =
        (∑ ω : Fin n → Bool, bwt p ω * (((X ω).card : ℝ) - p * (n' : ℝ)) ^ 2) /
          (((n' : ℝ) / 100) ^ 2) +
        (∑ ω : Fin n → Bool, bwt p ω * ((crossEdges G (X ω) (Y ω)).card : ℝ)) / (s' : ℝ) := by
      simp_rw [Φ, mul_add, Finset.sum_add_distrib, Finset.sum_div, mul_div_assoc]
    rw [hsplit]
    linarith only [hvar_ratio, hcut_ratio]
  have hex_good : ∃ ω : Fin n → Bool, Φ ω < 1 := by
    by_contra hall
    push Not at hall
    have hge : 1 ≤ ∑ ω : Fin n → Bool, bwt p ω * Φ ω := by
      calc
        (1 : ℝ) = ∑ ω : Fin n → Bool, bwt p ω := (sum_bwt p).symm
        _ = ∑ ω : Fin n → Bool, bwt p ω * 1 := by simp
        _ ≤ ∑ ω : Fin n → Bool, bwt p ω * Φ ω :=
            Finset.sum_le_sum fun ω _ =>
              mul_le_mul_of_nonneg_left (hall ω) (bwt_nonneg hp_pos.le hp_lt_one.le ω)
    linarith
  obtain ⟨ω, hω⟩ := hex_good
  have hterm1_nonneg :
      0 ≤ (((X ω).card : ℝ) - p * (n' : ℝ)) ^ 2 / (((n' : ℝ) / 100) ^ 2) := by positivity
  have hterm2_nonneg : 0 ≤ ((crossEdges G (X ω) (Y ω)).card : ℝ) / (s' : ℝ) := by positivity
  have hterm1 : (((X ω).card : ℝ) - p * (n' : ℝ)) ^ 2 / (((n' : ℝ) / 100) ^ 2) < 1 := by
    dsimp [Φ] at hω; linarith
  have hterm2 : ((crossEdges G (X ω) (Y ω)).card : ℝ) / (s' : ℝ) < 1 := by
    dsimp [Φ] at hω; linarith
  have hX_abs : |((X ω).card : ℝ) - p * (n' : ℝ)| < (n' : ℝ) / 100 := by
    have hsq : (((X ω).card : ℝ) - p * (n' : ℝ)) ^ 2 < ((n' : ℝ) / 100) ^ 2 :=
      (div_lt_one (by positivity)).mp hterm1
    have hpos : 0 ≤ (n' : ℝ) / 100 := by positivity
    simpa [abs_of_nonneg hpos] using sq_lt_sq.mp hsq
  have hpn' : p * (n' : ℝ) = (L : ℝ) + (n' : ℝ) / 100 := by
    dsimp [p]
    exact div_mul_cancel₀ _ hn'_pos.ne'
  have hXlo : n - s - b ≤ (X ω).card := by
    have h1 : (L : ℝ) < ((X ω).card : ℝ) := by
      have := (abs_lt.mp hX_abs).1
      linarith
    have h2 : L ≤ (X ω).card := Nat.le_of_lt (by exact_mod_cast h1)
    dsimp [L] at h2
    omega
  have hXhi : (X ω).card ≤ a + (s - W.card) := by
    have h1 : ((X ω).card : ℝ) < (L : ℝ) + (n' : ℝ) / 50 := by
      have := (abs_lt.mp hX_abs).2
      linarith
    have hasbR : (n : ℝ) ≤ (a : ℝ) + (s : ℝ) + (b : ℝ) := by exact_mod_cast hasb
    have h2 : ((X ω).card : ℝ) ≤ (a : ℝ) + (s' : ℝ) := by linarith
    have h3 : (X ω).card ≤ a + s' := by exact_mod_cast h2
    exact h3
  have hcut : (crossEdges G (X ω) (Y ω)).card ≤ s - W.card := by
    have h1 : ((crossEdges G (X ω) (Y ω)).card : ℝ) < (s' : ℝ) :=
      (div_lt_one hs'_pos).mp hterm2
    exact Nat.le_of_lt (by exact_mod_cast h1)
  have hWX : Disjoint W (X ω) := by
    rw [Finset.disjoint_left]
    intro v hvW hvX
    exact (Finset.mem_filter.mp hvX).2.1 hvW
  have hWY : Disjoint W (Y ω) := by
    rw [Finset.disjoint_left]
    intro v hvW hvY
    exact (Finset.mem_filter.mp hvY).2.1 hvW
  have hXY : Disjoint (X ω) (Y ω) := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    have h1 := (Finset.mem_filter.mp hvX).2.2
    have h2 := (Finset.mem_filter.mp hvY).2.2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hcov : W ∪ X ω ∪ Y ω = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, X, Y]
    by_cases hvW : v ∈ W
    · exact Or.inl (Or.inl hvW)
    · cases hωv : ω (part v)
      · exact Or.inr ⟨hvW, rfl⟩
      · exact Or.inl (Or.inr ⟨hvW, rfl⟩)
  obtain ⟨A, S, B, hAS, hAB, hSB, hASB, hAcard, hScard, hBcard, hnoAB⟩ :=
    cut_to_three_part G W (X ω) (Y ω) hWX hWY hXY hcov hasb hW_le_s hXlo hXhi hcut
  exact embed_of_three_part G C φ j A S B hAS hAB hSB hASB hAcard hScard hBcard hnoAB

end Erdos1182C5H1

theorem OMA.solution :
    OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1.H1 :=
  Erdos1182C5H1.proof_H1
