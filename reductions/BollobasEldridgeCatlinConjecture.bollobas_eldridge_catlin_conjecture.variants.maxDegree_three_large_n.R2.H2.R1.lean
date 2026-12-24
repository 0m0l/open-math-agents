import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2
import Mathlib

/-!
Credit: @bigdegenenergy

Reduction of the nonmatching large-order subcubic packing problem to four embedding facts:
- `H1`: Aigner-Brandt embedding of graphs of maximum degree two into dense hosts.
- `H2`: Hajnal-Szemeredi equitable 4-colouring of subcubic graphs.
- `H3`: the extremal case of Csaba-Shokoufandeh-Szemeredi, where the host has an almost
  independent set of nearly a quarter of the vertices.
- `H4`: the blow-up embedding from a reduced cluster graph in the nonextremal case.

Proved in this file: the Sauer-Spencer theorem, all cases of maximum degree at most one, the
transport from packings to complement hosts on `Fin n`, the dense and exact Turan host cases,
and the degree form of the regularity lemma with the transfer of nonextremality to the cluster
graph.
-/

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1

/-- Aigner-Brandt (1993): every graph `F` on `Fin n` of maximum degree `2` embeds into every host
graph `H` on `Fin n` with `2 * n ≤ 3 * H.degree v + 1` for all `v`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj],
    F.maxDegree = 2 → (∀ v : Fin n, 2 * n ≤ 3 * H.degree v + 1) →
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v)

/-- Hajnal-Szemeredi for subcubic graphs: a proper equitable 4-colouring exists. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
    F.maxDegree ≤ 3 →
    ∃ c : Fin n → Fin 4,
      (∀ u v : Fin n, F.Adj u v → c u ≠ c v) ∧
      (∀ i j : Fin 4,
        (Finset.univ.filter fun v => c v = i).card ≤
        (Finset.univ.filter fun v => c v = j).card + 1)

/-- Extremal stability case of Csaba-Shokoufandeh-Szemeredi (2003): for some ε in (0, 1/8] and all
sufficiently large n, every equitably 4-colored subcubic graph F embeds into every ε-extremal host
H with minimum degree at least (3n - 1)/4 outside the Sauer-Spencer and exact Turan cases. -/
def H3 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
    ∀ (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
      (c : Fin n → Fin 4),
      F.maxDegree ≤ 3 →
      (∀ u v : Fin n, F.Adj u v → c u ≠ c v) →
      (∀ i j : Fin 4,
        (Finset.univ.filter fun v => c v = i).card ≤
        (Finset.univ.filter fun v => c v = j).card + 1) →
      (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
      (∃ v : Fin n, 6 * H.degree v + 6 ≤ 5 * n) →
      (¬ ∃ q : Fin n → Fin 4,
        (∀ u v : Fin n, q u ≠ q v → H.Adj u v) ∧
        (∀ i j : Fin 4,
          (Finset.univ.filter fun v => q v = i).card ≤
          (Finset.univ.filter fun v => q v = j).card + 1)) →
      (∃ S : Finset (Fin n),
        (1 / 4 - ε) * (n : ℝ) ≤ (S.card : ℝ) ∧
        (((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε * (n : ℝ) ^ 2) →
      ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v)

/-- Cluster-graph blow-up embedding theorem of Csaba-Shokoufandeh-Szemeredi (2003): given ε in
(0, 1/8], there exist regularity/density parameters (d, δ, η, l) and part-size thresholds m₀ t
such that whenever H admits an η-uniform d-dense cluster graph R on t >= l equipartite parts of
size at least m₀ t with high-degree core U and independence number below (1/4 - ε/2) t, every
equitably 4-colored subcubic F embeds into H. -/
def H4 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 8 →
    ∃ (d δ η : ℝ) (l : ℕ),
      0 < d ∧ d ≤ ε / 16 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < η ∧ 1 ≤ l ∧
      ∃ m₀ : ℕ → ℕ,
        ∀ (n t : ℕ) (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
          (c : Fin n → Fin 4) (parts : Fin t → Finset (Fin n))
          (R : SimpleGraph (Fin t)) (U : Finset (Fin t)),
          l ≤ t → m₀ t ≤ n / t →
          F.maxDegree ≤ 3 →
          (∀ u v : Fin n, F.Adj u v → c u ≠ c v) →
          (∀ i j : Fin 4,
            (Finset.univ.filter fun v => c v = i).card ≤
            (Finset.univ.filter fun v => c v = j).card + 1) →
          (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
          Pairwise (fun i j => Disjoint (parts i) (parts j)) →
          (∀ x : Fin n, ∃ i : Fin t, x ∈ parts i) →
          (∀ i : Fin t, n / t ≤ (parts i).card ∧ (parts i).card ≤ n / t + 1) →
          (∀ i j : Fin t, R.Adj i j →
            H.IsUniform η (parts i) (parts j) ∧ d ≤ (H.edgeDensity (parts i) (parts j) : ℝ)) →
          (1 - δ) * (t : ℝ) ≤ (U.card : ℝ) →
          (∀ i ∈ U, ∃ N : Finset (Fin t),
            (∀ j ∈ N, R.Adj i j) ∧ (3 / 4 - d - δ) * (t : ℝ) ≤ (N.card : ℝ)) →
          (∀ I : Finset (Fin t),
            (∀ i ∈ I, ∀ j ∈ I, ¬ R.Adj i j) → (I.card : ℝ) < (1 / 4 - ε / 2) * (t : ℝ)) →
          ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v)

lemma sauer_spencer_from_scratch
    {V : Type} [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : 2 * G₁.maxDegree * G₂.maxDegree < Fintype.card V) :
    BollobasEldridgeCatlinConjecture.Packs G₁ G₂ := by
  let bad : Equiv.Perm V → Finset (V × V) := fun σ =>
    Finset.univ.filter (fun p : V × V => G₁.Adj p.1 p.2 ∧ G₂.Adj (σ p.1) (σ p.2))
  have hne : (Finset.univ : Finset (Equiv.Perm V)).Nonempty := ⟨1, Finset.mem_univ _⟩
  obtain ⟨σ, -, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm V)) (fun τ => (bad τ).card) hne
  refine ⟨σ, ?_⟩
  intro u v h1 h2
  have huv : u ≠ v := G₁.ne_of_adj h1
  let B₁ : Finset V :=
    (G₁.neighborFinset u).biUnion (fun x => (G₂.neighborFinset (σ x)).image σ.symm)
  let B₂ : Finset V :=
    (G₂.neighborFinset (σ u)).biUnion (fun z => G₁.neighborFinset (σ.symm z))
  have huB₁ : u ∈ B₁ := by
    rw [Finset.mem_biUnion]
    refine ⟨v, by rw [SimpleGraph.mem_neighborFinset]; exact h1, ?_⟩
    exact Finset.mem_image.mpr ⟨σ u, by rw [SimpleGraph.mem_neighborFinset]; exact h2.symm, σ.symm_apply_apply u⟩
  have huB₂ : u ∈ B₂ := by
    rw [Finset.mem_biUnion]
    refine ⟨σ v, by rw [SimpleGraph.mem_neighborFinset]; exact h2, ?_⟩
    rw [σ.symm_apply_apply, SimpleGraph.mem_neighborFinset]
    exact h1.symm
  have hinter : 1 ≤ (B₁ ∩ B₂).card :=
    Finset.one_le_card.mpr ⟨u, Finset.mem_inter.mpr ⟨huB₁, huB₂⟩⟩
  have hcardB₁ : B₁.card ≤ G₁.maxDegree * G₂.maxDegree := by
    calc
      B₁.card
          ≤ ∑ x ∈ G₁.neighborFinset u, ((G₂.neighborFinset (σ x)).image σ.symm).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ G₁.neighborFinset u, G₂.maxDegree := by
            refine Finset.sum_le_sum fun x _ => ?_
            exact Finset.card_image_le.trans
              (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact G₂.degree_le_maxDegree (σ x))
      _ = G₁.degree u * G₂.maxDegree := by
            rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul]
      _ ≤ G₁.maxDegree * G₂.maxDegree :=
            Nat.mul_le_mul_right _ (G₁.degree_le_maxDegree u)
  have hcardB₂ : B₂.card ≤ G₁.maxDegree * G₂.maxDegree := by
    calc
      B₂.card
          ≤ ∑ z ∈ G₂.neighborFinset (σ u), (G₁.neighborFinset (σ.symm z)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ G₂.neighborFinset (σ u), G₁.maxDegree := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            exact G₁.degree_le_maxDegree (σ.symm z)
      _ = G₂.degree (σ u) * G₁.maxDegree := by
            rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul]
      _ ≤ G₂.maxDegree * G₁.maxDegree :=
            Nat.mul_le_mul_right _ (G₂.degree_le_maxDegree (σ u))
      _ = G₁.maxDegree * G₂.maxDegree := Nat.mul_comm _ _
  have hunion_card : (insert v (B₁ ∪ B₂)).card < (Finset.univ : Finset V).card := by
    have h12 : (B₁ ∪ B₂).card + (B₁ ∩ B₂).card = B₁.card + B₂.card :=
      Finset.card_union_add_card_inter B₁ B₂
    have hins : (insert v (B₁ ∪ B₂)).card ≤ (B₁ ∪ B₂).card + 1 :=
      Finset.card_insert_le v (B₁ ∪ B₂)
    have h2mul :
        2 * G₁.maxDegree * G₂.maxDegree =
          G₁.maxDegree * G₂.maxDegree + G₁.maxDegree * G₂.maxDegree := by
      ring
    rw [Finset.card_univ]
    omega
  have hssub : insert v (B₁ ∪ B₂) ⊂ (Finset.univ : Finset V) := by
    rw [Finset.ssubset_univ_iff]
    intro heq
    rw [heq] at hunion_card
    exact lt_irrefl _ hunion_card
  obtain ⟨w, -, hw⟩ := Finset.exists_of_ssubset hssub
  have hwv : w ≠ v := fun hEq => hw (by rw [hEq]; exact Finset.mem_insert_self v _)
  have hwB₁ : w ∉ B₁ := fun hmem =>
    hw (Finset.mem_insert_of_mem (Finset.mem_union_left B₂ hmem))
  have hwB₂ : w ∉ B₂ := fun hmem =>
    hw (Finset.mem_insert_of_mem (Finset.mem_union_right B₁ hmem))
  have hmemB₁ : ∀ x, G₁.Adj u x → G₂.Adj (σ x) (σ w) → False := by
    intro x hux hxw
    apply hwB₁
    rw [Finset.mem_biUnion]
    refine ⟨x, by rw [SimpleGraph.mem_neighborFinset]; exact hux, ?_⟩
    exact Finset.mem_image.mpr ⟨σ w, by rw [SimpleGraph.mem_neighborFinset]; exact hxw, σ.symm_apply_apply w⟩
  have hmemB₂ : ∀ y, G₂.Adj (σ u) (σ y) → G₁.Adj y w → False := by
    intro y huy hyw
    apply hwB₂
    rw [Finset.mem_biUnion]
    refine ⟨σ y, by rw [SimpleGraph.mem_neighborFinset]; exact huy, ?_⟩
    rw [σ.symm_apply_apply, SimpleGraph.mem_neighborFinset]
    exact hyw
  let σ' : Equiv.Perm V := σ * Equiv.swap u w
  have hσ'_u : σ' u = σ w := by
    simp [σ', Equiv.Perm.mul_apply]
  have hσ'_w : σ' w = σ u := by
    simp [σ', Equiv.Perm.mul_apply]
  have hσ'_other : ∀ x, x ≠ u → x ≠ w → σ' x = σ x := by
    intro x hxu hxw
    simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxu hxw]
  have hsub_bad : bad σ' ⊆ bad σ := by
    intro p hp
    rcases p with ⟨a, b⟩
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨hab₁, hab₂⟩
    refine ⟨hab₁, ?_⟩
    by_cases hau : a = u
    · subst a
      by_cases hbw : b = w
      · subst b
        rw [hσ'_u, hσ'_w] at hab₂
        exact hab₂.symm
      · have hbu : b ≠ u := (G₁.ne_of_adj hab₁).symm
        rw [hσ'_u, hσ'_other b hbu hbw] at hab₂
        exact False.elim (hmemB₁ b hab₁ hab₂.symm)
    · by_cases haw : a = w
      · subst a
        by_cases hbu : b = u
        · subst b
          rw [hσ'_w, hσ'_u] at hab₂
          exact hab₂.symm
        · have hbw : b ≠ w := (G₁.ne_of_adj hab₁).symm
          rw [hσ'_w, hσ'_other b hbu hbw] at hab₂
          exact False.elim (hmemB₂ b hab₂ hab₁.symm)
      · by_cases hbu : b = u
        · subst b
          rw [hσ'_other a hau haw, hσ'_u] at hab₂
          exact False.elim (hmemB₁ a hab₁.symm hab₂)
        · by_cases hbw : b = w
          · subst b
            rw [hσ'_other a hau haw, hσ'_w] at hab₂
            exact False.elim (hmemB₂ a hab₂.symm hab₁)
          · rw [hσ'_other a hau haw, hσ'_other b hbu hbw] at hab₂
            exact hab₂
  have huv_in : (u, v) ∈ bad σ := by
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h1, h2⟩
  have huv_not_in : (u, v) ∉ bad σ' := by
    intro hmem
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hvu : v ≠ u := huv.symm
    have hvw : v ≠ w := hwv.symm
    rw [hσ'_u, hσ'_other v hvu hvw] at hmem
    exact hmemB₁ v h1 hmem.2.symm
  have hlt_bad : (bad σ').card < (bad σ).card := by
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub_bad, ?_⟩
    intro heq
    exact huv_not_in (heq ▸ huv_in)
  exact not_le_of_gt hlt_bad (hmin σ' (Finset.mem_univ _))

lemma degree_comap_equiv
    {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V ≃ W) [DecidableRel (G.comap e.symm).Adj] (w : W) :
    (G.comap e.symm).degree w = G.degree (e.symm w) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_nbij' (fun x => e.symm x) (fun y => e y) ?_ ?_ ?_ ?_
  · intro x hx
    dsimp only
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx ⊢
    exact hx
  · intro y hy
    dsimp only
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy ⊢
    change G.Adj (e.symm w) (e.symm (e y))
    simpa using hy
  · intro x _
    exact e.apply_symm_apply x
  · intro y _
    exact e.symm_apply_apply y

lemma maxDegree_comap_equiv
    {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V ≃ W) [DecidableRel (G.comap e.symm).Adj] :
    (G.comap e.symm).maxDegree = G.maxDegree := by
  have himg :
      Finset.univ.image (fun w => (G.comap e.symm).degree w) =
        Finset.univ.image (fun v => G.degree v) := by
    ext d
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨e.symm w, (degree_comap_equiv G e w).symm⟩
    · rintro ⟨v, rfl⟩
      refine ⟨e v, ?_⟩
      rw [degree_comap_equiv G e (e v), e.symm_apply_apply]
  unfold SimpleGraph.maxDegree
  rw [himg]

lemma compl_degree_bound_of_bec
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    (k : ℕ) (hn : 1 ≤ n)
    (hbec : (k + 1) * (G.maxDegree + 1) ≤ n + 1) (v : Fin n) :
    k * n ≤ (k + 1) * Gᶜ.degree v + 1 := by
  have hdeg_compl : Gᶜ.degree v = n - 1 - G.degree v := by
    simpa only [Fintype.card_fin] using SimpleGraph.degree_compl (G := G) (v := v)
  have hdeg_lt : G.degree v < n := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
      intro x hx
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ x⟩
      intro hxv
      rw [hxv, SimpleGraph.mem_neighborFinset] at hx
      exact G.ne_of_adj hx rfl
    calc
      (G.neighborFinset v).card
          ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
      _ = n - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      _ < n := by omega
  have hdeg_max : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
  have hsum : Gᶜ.degree v + G.degree v + 1 = n := by omega
  have hmul : (k + 1) * (G.degree v + 1) ≤ n + 1 :=
    le_trans (Nat.mul_le_mul_left (k + 1) (Nat.add_le_add_right hdeg_max 1)) hbec
  have hlin : (k + 1) * Gᶜ.degree v + (k + 1) * (G.degree v + 1) = (k + 1) * n := by
    calc
      (k + 1) * Gᶜ.degree v + (k + 1) * (G.degree v + 1)
          = (k + 1) * (Gᶜ.degree v + G.degree v + 1) := by ring
      _ = (k + 1) * n := by rw [hsum]
  have hkn : (k + 1) * n = k * n + n := by ring
  omega

lemma packs_of_fin_compl_embedding
    {V : Type} [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V)
    {n : ℕ} (e : V ≃ Fin n)
    (f : Fin n → Fin n) (hf_inj : Function.Injective f)
    (hf_adj : ∀ u v : Fin n, (G₁.comap e.symm).Adj u v → (G₂.comap e.symm)ᶜ.Adj (f u) (f v)) :
    BollobasEldridgeCatlinConjecture.Packs G₁ G₂ := by
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  let φ : Equiv.Perm (Fin n) := Equiv.ofBijective f hf_bij
  refine ⟨e.trans (φ.trans e.symm), ?_⟩
  intro u v huv
  have hF : (G₁.comap e.symm).Adj (e u) (e v) := by
    change G₁.Adj (e.symm (e u)) (e.symm (e v))
    simpa using huv
  have hH : (G₂.comap e.symm)ᶜ.Adj (f (e u)) (f (e v)) := hf_adj (e u) (e v) hF
  have hnot : ¬ (G₂.comap e.symm).Adj (f (e u)) (f (e v)) := by
    rw [SimpleGraph.compl_adj] at hH
    exact hH.2
  simpa [φ] using hnot

lemma packs_via_fin_complement
    {V : Type} [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : V ≃ Fin (Fintype.card V))
    [DecidableRel (G₁.comap e.symm).Adj]
    [DecidableRel (G₂.comap e.symm).Adj]
    [DecidableRel (G₂.comap e.symm)ᶜ.Adj]
    (h1 : H1)
    {n₀ : ℕ}
    (hn₀ : ∀ (n : ℕ), n₀ ≤ n →
      ∀ (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj],
        F.maxDegree = 3 → (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
        ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v))
    (hn1 : 1 ≤ Fintype.card V) (hn2 : n₀ ≤ Fintype.card V)
    (h23 : G₁.maxDegree = 2 ∨ G₁.maxDegree = 3)
    (hbec : (G₁.maxDegree + 1) * (G₂.maxDegree + 1) ≤ Fintype.card V + 1) :
    BollobasEldridgeCatlinConjecture.Packs G₁ G₂ := by
  have hFmax : (G₁.comap e.symm).maxDegree = G₁.maxDegree := maxDegree_comap_equiv G₁ e
  have hG₂max : (G₂.comap e.symm).maxDegree = G₂.maxDegree := maxDegree_comap_equiv G₂ e
  rcases h23 with hΔ2 | hΔ3
  · have hF2 : (G₁.comap e.symm).maxDegree = 2 := hFmax.trans hΔ2
    have hbec2 : (2 + 1) * ((G₂.comap e.symm).maxDegree + 1) ≤ Fintype.card V + 1 := by
      rw [hG₂max, ← hΔ2]
      exact hbec
    have hdeg2 : ∀ v : Fin (Fintype.card V), 2 * Fintype.card V ≤ 3 * (G₂.comap e.symm)ᶜ.degree v + 1 :=
      fun v => compl_degree_bound_of_bec (G₂.comap e.symm) 2 hn1 hbec2 v
    obtain ⟨f, hf_inj, hf_adj⟩ :=
      h1 (Fintype.card V) hn1 (G₁.comap e.symm) (G₂.comap e.symm)ᶜ hF2 hdeg2
    exact packs_of_fin_compl_embedding G₁ G₂ e f hf_inj hf_adj
  · have hF3 : (G₁.comap e.symm).maxDegree = 3 := hFmax.trans hΔ3
    have hbec3 : (3 + 1) * ((G₂.comap e.symm).maxDegree + 1) ≤ Fintype.card V + 1 := by
      rw [hG₂max, ← hΔ3]
      exact hbec
    have hdeg3 : ∀ v : Fin (Fintype.card V), 3 * Fintype.card V ≤ 4 * (G₂.comap e.symm)ᶜ.degree v + 1 :=
      fun v => compl_degree_bound_of_bec (G₂.comap e.symm) 3 hn1 hbec3 v
    obtain ⟨f, hf_inj, hf_adj⟩ :=
      hn₀ (Fintype.card V) hn2 (G₁.comap e.symm) (G₂.comap e.symm)ᶜ hF3 hdeg3
    exact packs_of_fin_compl_embedding G₁ G₂ e f hf_inj hf_adj

lemma deg_add_compl_deg {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] [DecidableRel Hᶜ.Adj] (v : Fin n) :
    H.degree v + Hᶜ.degree v + 1 = n := by
  have hcompl : Hᶜ.degree v = n - 1 - H.degree v := by
    simpa only [Fintype.card_fin] using SimpleGraph.degree_compl (G := H) (v := v)
  have hlt : H.degree v < n := by
    simpa only [Fintype.card_fin] using H.degree_lt_card_verts v
  omega

private lemma embed_dense_sauer_spencer {n : ℕ}
    (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
    (hFmax : F.maxDegree = 3)
    (hdense : ∀ v : Fin n, 5 * n < 6 * H.degree v + 6) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨id, Function.injective_id, fun u => Fin.elim0 u⟩
  · have hHc_deg : ∀ v : Fin n, Hᶜ.degree v ≤ (n - 1) / 6 := by
      intro v
      have hsum := deg_add_compl_deg H v
      have hdv := hdense v
      omega
    have hHc_max : Hᶜ.maxDegree ≤ (n - 1) / 6 :=
      Hᶜ.maxDegree_le_of_forall_degree_le ((n - 1) / 6) hHc_deg
    have hss : 2 * F.maxDegree * Hᶜ.maxDegree < Fintype.card (Fin n) := by
      rw [hFmax, Fintype.card_fin]
      omega
    obtain ⟨σ, hσ⟩ :=
      sauer_spencer_from_scratch
        F Hᶜ hss
    refine ⟨σ, σ.injective, ?_⟩
    intro u v huv
    by_contra hnot
    have hne : σ u ≠ σ v := fun heq => F.ne_of_adj huv (σ.injective heq)
    exact hσ u v huv ((SimpleGraph.compl_adj _ _ _).mpr ⟨hne, hnot⟩)

private lemma equitable_four_part_counts {n : ℕ} (p : Fin n → Fin 4)
    (heq : ∀ i j : Fin 4,
      (Finset.univ.filter fun v => p v = i).card ≤
      (Finset.univ.filter fun v => p v = j).card + 1) :
    (∀ i : Fin 4,
      (Finset.univ.filter fun v => p v = i).card = n / 4 ∨
      (Finset.univ.filter fun v => p v = i).card = n / 4 + 1) ∧
    (Finset.univ.filter fun i : Fin 4 =>
      (Finset.univ.filter fun v => p v = i).card = n / 4 + 1).card = n % 4 := by
  let a : Fin 4 → ℕ := fun i => (Finset.univ.filter fun v => p v = i).card
  have hsum : ∑ i : Fin 4, a i = n := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin 4))) (f := p) (fun _ _ => Finset.mem_univ _)
    simpa [a] using h.symm
  rw [Fin.sum_univ_four] at hsum
  have h01 := heq 0 1; have h02 := heq 0 2; have h03 := heq 0 3
  have h10 := heq 1 0; have h12 := heq 1 2; have h13 := heq 1 3
  have h20 := heq 2 0; have h21 := heq 2 1; have h23 := heq 2 3
  have h30 := heq 3 0; have h31 := heq 3 1; have h32 := heq 3 2
  change a 0 ≤ a 1 + 1 at h01; change a 0 ≤ a 2 + 1 at h02; change a 0 ≤ a 3 + 1 at h03
  change a 1 ≤ a 0 + 1 at h10; change a 1 ≤ a 2 + 1 at h12; change a 1 ≤ a 3 + 1 at h13
  change a 2 ≤ a 0 + 1 at h20; change a 2 ≤ a 1 + 1 at h21; change a 2 ≤ a 3 + 1 at h23
  change a 3 ≤ a 0 + 1 at h30; change a 3 ≤ a 1 + 1 at h31; change a 3 ≤ a 2 + 1 at h32
  have ha0 : a 0 = n / 4 ∨ a 0 = n / 4 + 1 := by omega
  have ha1 : a 1 = n / 4 ∨ a 1 = n / 4 + 1 := by omega
  have ha2 : a 2 = n / 4 ∨ a 2 = n / 4 + 1 := by omega
  have ha3 : a 3 = n / 4 ∨ a 3 = n / 4 + 1 := by omega
  constructor
  · intro i
    fin_cases i
    · exact ha0
    · exact ha1
    · exact ha2
    · exact ha3
  · have hcard : (Finset.univ.filter fun i : Fin 4 => a i = n / 4 + 1).card =
        ∑ i : Fin 4, if a i = n / 4 + 1 then 1 else 0 := by
      rw [Finset.card_filter]
    rw [hcard, Fin.sum_univ_four]
    rcases ha0 with h0 | h0 <;> rcases ha1 with h1 | h1 <;>
      rcases ha2 with h2 | h2 <;> rcases ha3 with h3 | h3 <;> simp [h0, h1, h2, h3] <;> omega

private lemma embed_equitable_four_partite {n : ℕ}
    (F H : SimpleGraph (Fin n))
    (c q : Fin n → Fin 4)
    (hc_adj : ∀ u v : Fin n, F.Adj u v → c u ≠ c v)
    (hc_eq : ∀ i j : Fin 4,
      (Finset.univ.filter fun v => c v = i).card ≤
      (Finset.univ.filter fun v => c v = j).card + 1)
    (hq_adj : ∀ u v : Fin n, q u ≠ q v → H.Adj u v)
    (hq_eq : ∀ i j : Fin 4,
      (Finset.univ.filter fun v => q v = i).card ≤
      (Finset.univ.filter fun v => q v = j).card + 1) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v) := by
  classical
  obtain ⟨hc_vals, hc_big⟩ := equitable_four_part_counts c hc_eq
  obtain ⟨hq_vals, hq_big⟩ := equitable_four_part_counts q hq_eq
  let Sc : Finset (Fin 4) :=
    Finset.univ.filter fun i : Fin 4 => (Finset.univ.filter fun v => c v = i).card = n / 4 + 1
  let Sq : Finset (Fin 4) :=
    Finset.univ.filter fun i : Fin 4 => (Finset.univ.filter fun v => q v = i).card = n / 4 + 1
  have hS_card : Sc.card = Sq.card := by rw [hc_big, hq_big]
  have eBig : {i : Fin 4 // i ∈ Sc} ≃ {i : Fin 4 // i ∈ Sq} :=
    Fintype.equivOfCardEq (by simp [hS_card])
  have eSmall : {i : Fin 4 // i ∉ Sc} ≃ {i : Fin 4 // i ∉ Sq} :=
    Fintype.equivOfCardEq (by
      have h1 := Fintype.card_congr (Equiv.sumCompl (· ∈ Sc))
      have h2 := Fintype.card_congr (Equiv.sumCompl (· ∈ Sq))
      have h3 := Fintype.card_congr eBig
      rw [Fintype.card_sum] at h1 h2
      omega)
  let π : Fin 4 ≃ Fin 4 :=
    (Equiv.sumCompl (· ∈ Sc)).symm.trans ((Equiv.sumCongr eBig eSmall).trans (Equiv.sumCompl (· ∈ Sq)))
  have hπ_card : ∀ i : Fin 4,
      (Finset.univ.filter fun v => c v = i).card =
      (Finset.univ.filter fun v => q v = π i).card := by
    intro i
    by_cases hi : i ∈ Sc
    · have hπi : π i ∈ Sq := by
        dsimp [π]
        simp [Equiv.sumCompl_symm_apply_of_pos hi]
      have h1 : (Finset.univ.filter fun v => c v = i).card = n / 4 + 1 :=
        (Finset.mem_filter.mp hi).2
      have h2 : (Finset.univ.filter fun v => q v = π i).card = n / 4 + 1 :=
        (Finset.mem_filter.mp hπi).2
      rw [h1, h2]
    · have hπi : π i ∉ Sq := by
        dsimp [π]
        simp only [Equiv.sumCompl_symm_apply_of_neg hi,
          Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
        exact (eSmall ⟨i, hi⟩).2
      have h1 : (Finset.univ.filter fun v => c v = i).card = n / 4 := by
        rcases hc_vals i with h | h
        · exact h
        · exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
      have h2 : (Finset.univ.filter fun v => q v = π i).card = n / 4 := by
        rcases hq_vals (π i) with h | h
        · exact h
        · exact False.elim (hπi (Finset.mem_filter.mpr ⟨Finset.mem_univ (π i), h⟩))
      rw [h1, h2]
  have he : ∀ i : Fin 4, Nonempty ({v : Fin n // c v = i} ≃ {w : Fin n // q w = π i}) := by
    intro i
    refine ⟨Fintype.equivOfCardEq ?_⟩
    simpa [Fintype.card_subtype] using hπ_card i
  let ef : ∀ i : Fin 4, {v : Fin n // c v = i} ≃ {w : Fin n // q w = π i} :=
    fun i => Classical.choice (he i)
  let f : Fin n → Fin n := fun v => (ef (c v) ⟨v, rfl⟩).1
  have hqf : ∀ v : Fin n, q (f v) = π (c v) := fun v => (ef (c v) ⟨v, rfl⟩).2
  refine ⟨f, ?_, ?_⟩
  · intro u v huv
    have hcu : c u = c v := by
      apply π.injective
      rw [← hqf u, ← hqf v, huv]
    have heq_f : ∀ {i j : Fin 4} (h : i = j) (x : Fin n) (hx : c x = i),
        (ef j ⟨x, hx.trans h⟩).1 = (ef i ⟨x, hx⟩).1 := by
      rintro i _ rfl x hx
      rfl
    have hsub : (⟨u, hcu⟩ : {x : Fin n // c x = c v}) = ⟨v, rfl⟩ := by
      apply (ef (c v)).injective
      apply Subtype.ext
      have : (ef (c v) ⟨u, hcu⟩).1 = f u := heq_f hcu u rfl
      rw [this, huv]
    exact congrArg Subtype.val hsub
  · intro u v huv
    apply hq_adj
    rw [hqf u, hqf v]
    exact fun heq => hc_adj u v huv (π.injective heq)

private lemma uniform_part_size_threshold {l T n : ℕ} (m₀ : ℕ → ℕ)
    (hl : 1 ≤ l) (hTM : T * ((Finset.Icc l T).sup m₀) ≤ n)
    {t : ℕ} (hlt : l ≤ t) (htT : t ≤ T) :
    m₀ t ≤ n / t := by
  have ht_pos : 0 < t := by omega
  have ht_mem : t ∈ Finset.Icc l T := Finset.mem_Icc.mpr ⟨hlt, htT⟩
  have hm_le : m₀ t ≤ (Finset.Icc l T).sup m₀ := Finset.le_sup (f := m₀) ht_mem
  have hmul : t * m₀ t ≤ T * ((Finset.Icc l T).sup m₀) := Nat.mul_le_mul htT hm_le
  have hmul_n : t * m₀ t ≤ t * (n / t) + n % t := by
    rw [Nat.div_add_mod]
    exact hmul.trans hTM
  have hrem : n % t < t := Nat.mod_lt n ht_pos
  by_contra hnot
  have hge : n / t + 1 ≤ m₀ t := by omega
  have hmul2 : t * (n / t + 1) ≤ t * m₀ t := Nat.mul_le_mul_left t hge
  have hdistrib : t * (n / t + 1) = t * (n / t) + t := by ring
  omega

theorem subcubic_of_leaves : H2 → (∀ (ε d δ η : ℝ) (l : ℕ),
    0 < ε → ε ≤ 1 / 8 → 0 < d → d ≤ ε / 16 → 0 < δ → δ ≤ 1 → 0 < η → 1 ≤ l →
    ∃ T : ℕ, l ≤ T ∧ ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
        (∀ S : Finset (Fin n),
          (1 / 4 - ε) * (n : ℝ) ≤ (S.card : ℝ) →
          ε * (n : ℝ) ^ 2 < (((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card : ℝ)) →
        ∃ (t : ℕ) (parts : Fin t → Finset (Fin n)) (R : SimpleGraph (Fin t))
          (U : Finset (Fin t)),
          l ≤ t ∧ t ≤ T ∧
          Pairwise (fun i j => Disjoint (parts i) (parts j)) ∧
          (∀ x : Fin n, ∃ i : Fin t, x ∈ parts i) ∧
          (∀ i : Fin t, n / t ≤ (parts i).card ∧ (parts i).card ≤ n / t + 1) ∧
          (∀ i j : Fin t, R.Adj i j →
            H.IsUniform η (parts i) (parts j) ∧ d ≤ (H.edgeDensity (parts i) (parts j) : ℝ)) ∧
          (1 - δ) * (t : ℝ) ≤ (U.card : ℝ) ∧
          (∀ i ∈ U, ∃ N : Finset (Fin t),
            (∀ j ∈ N, R.Adj i j) ∧ (3 / 4 - d - δ) * (t : ℝ) ≤ (N.card : ℝ)) ∧
          (∀ I : Finset (Fin t),
            (∀ i ∈ I, ∀ j ∈ I, ¬ R.Adj i j) → (I.card : ℝ) < (1 / 4 - ε / 2) * (t : ℝ))) → H3 → H4 → (∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
    ∀ (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj],
      F.maxDegree = 3 → (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
      ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v)) := by
  intro h1 h2 h3 h4
  obtain ⟨ε, hε_pos, hε_le, n_ext, hn_ext⟩ := h3
  obtain ⟨d, δ, η, l, hd_pos, hd_le, hδ_pos, hδ_le, hη_pos, hl_ge, m₀, hm₀⟩ := h4 ε hε_pos hε_le
  obtain ⟨T, _hlT, n_reg, hn_reg⟩ :=
    h2 ε d δ η l hε_pos hε_le hd_pos hd_le hδ_pos hδ_le hη_pos hl_ge
  let M : ℕ := (Finset.Icc l T).sup m₀
  refine ⟨max n_ext (max n_reg (T * M)), ?_⟩
  intro n hn F H _ _ hFmax hHdeg
  have hn_ge_ext : n_ext ≤ n := le_trans (le_max_left _ _) hn
  have hn_rest : max n_reg (T * M) ≤ n := le_trans (le_max_right _ _) hn
  have hn_ge_reg : n_reg ≤ n := le_trans (le_max_left _ _) hn_rest
  have hn_ge_TM : T * M ≤ n := le_trans (le_max_right _ _) hn_rest
  have hF_le : F.maxDegree ≤ 3 := hFmax.le
  obtain ⟨c, hc_adj, hc_eq⟩ := h1 n F hF_le
  by_cases hdense : ∀ v : Fin n, 5 * n < 6 * H.degree v + 6
  · exact embed_dense_sauer_spencer F H hFmax hdense
  · push_neg at hdense
    by_cases hturan : ∃ q : Fin n → Fin 4,
        (∀ u v : Fin n, q u ≠ q v → H.Adj u v) ∧
        (∀ i j : Fin 4,
          (Finset.univ.filter fun v => q v = i).card ≤
          (Finset.univ.filter fun v => q v = j).card + 1)
    · obtain ⟨q, hq_adj, hq_eq⟩ := hturan
      exact embed_equitable_four_partite F H c q hc_adj hc_eq hq_adj hq_eq
    · by_cases hext : ∃ S : Finset (Fin n),
          (1 / 4 - ε) * (n : ℝ) ≤ (S.card : ℝ) ∧
          (((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε * (n : ℝ) ^ 2
      · exact hn_ext n hn_ge_ext F H c hF_le hc_adj hc_eq hHdeg hdense hturan hext
      · push_neg at hext
        obtain ⟨t, parts, R, U, hlt, htT, hdisj, hcov, hcard_parts, hR_adj, hU_card, hU_deg, hR_ind⟩ :=
          hn_reg n hn_ge_reg H hHdeg hext
        have hm_div : m₀ t ≤ n / t :=
          uniform_part_size_threshold m₀ hl_ge hn_ge_TM hlt htT
        exact hm₀ n t F H c parts R U hlt hm_div hF_le hc_adj hc_eq hHdeg
          hdisj hcov hcard_parts hR_adj hU_card hU_deg hR_ind


section Regularity

open Finset Finpartition SimpleGraph

private lemma sum_parts_card {n t : ℕ} (parts : Fin t → Finset (Fin n))
    (hdisj : Pairwise (fun i j => Disjoint (parts i) (parts j)))
    (hcov : ∀ x : Fin n, ∃ i : Fin t, x ∈ parts i) :
    ∑ i : Fin t, (parts i).card = n := by
  have hunion : (Finset.univ : Finset (Fin t)).biUnion parts = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hcov x
  have hcard : ((Finset.univ : Finset (Fin t)).biUnion parts).card =
      ∑ i : Fin t, (parts i).card := by
    refine Finset.card_biUnion ?_
    intro i _ j _ hij
    exact hdisj hij
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.symm

private lemma card_adj_from_part {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (A : Finset (Fin n)) :
    (((A ×ˢ (Finset.univ : Finset (Fin n))).filter fun p => H.Adj p.1 p.2).card) =
      ∑ x ∈ A, H.degree x := by
  have heq : ((A ×ˢ (Finset.univ : Finset (Fin n))).filter fun p => H.Adj p.1 p.2) =
      A.biUnion (fun x => (H.neighborFinset x).map ⟨(x, ·), Prod.mk_right_injective x⟩) := by
    ext ⟨x, y⟩
    simp [SimpleGraph.mem_neighborFinset]
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
  · intro x _ y _ hxy
    change Disjoint ((H.neighborFinset x).map _) ((H.neighborFinset y).map _)
    rw [Finset.disjoint_left]
    intro p hpx hpy
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hpx hpy
    rcases hpx with ⟨a, _, rfl⟩
    rcases hpy with ⟨b, _, heq_p⟩
    exact hxy (Prod.mk.inj heq_p).1.symm

private lemma card_interedges_of_lt_density {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {A B : Finset (Fin n)} {d : ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hlt : (H.edgeDensity A B : ℝ) < d) :
    ((H.interedges A B).card : ℝ) ≤ d * (A.card : ℝ) * (B.card : ℝ) := by
  rw [← SimpleGraph.card_interedges_div_card] at hlt
  push_cast at hlt
  have hpos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by
    have h1 : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have h2 : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
    positivity
  have hle := ((div_lt_iff₀ hpos).mp hlt).le
  linarith

private lemma bad_part_edge_bound
    {n t : ℕ} {d δ : ℝ}
    (hd_pos : 0 < d) (hδ_pos : 0 < δ)
    (hn_pos : 0 < n) (ht_pos : 0 < t)
    (h3t : 3 * t + 1 ≤ n)
    (ht_δ : (t : ℝ) + 1 ≤ (δ / 8) * (n : ℝ))
    {pcard degR rpart spart bcard ecard : ℕ}
    (hp_ge : n / t ≤ pcard)
    (hdegR_lt : (degR : ℝ) < (3 / 4 - d - δ) * (t : ℝ))
    (he_lower_nat : pcard * (3 * n) ≤ 4 * ecard + pcard)
    (he_sub : ecard ≤ rpart + spart + bcard)
    (hrpart : rpart ≤ degR * (pcard * (n / t + 1)))
    (hspart : (spart : ℝ) ≤ d * (pcard : ℝ) * (n : ℝ)) :
    (1 / 2) * δ * (n : ℝ) ^ 2 ≤ (t : ℝ) * (bcard : ℝ) := by
  have ht_real_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hp_nn : (0 : ℝ) ≤ (pcard : ℝ) := Nat.cast_nonneg _
  have he_lower : (pcard : ℝ) * ((3 * (n : ℝ) - 1) / 4) ≤ (ecard : ℝ) := by
    have h4r : ((pcard * (3 * n) : ℕ) : ℝ) ≤ ((4 * ecard + pcard : ℕ) : ℝ) :=
      Nat.cast_le.mpr he_lower_nat
    push_cast at h4r
    linarith
  have hdiv_le : ((n / t : ℕ) : ℝ) ≤ (n : ℝ) / (t : ℝ) :=
    (le_div_iff₀ ht_real_pos).mpr (by exact_mod_cast Nat.div_mul_le_self n t)
  have hrpart_real : (rpart : ℝ) ≤ (pcard : ℝ) * ((3 / 4 - d - δ) * (n : ℝ) + (t : ℝ)) := by
    have h1 : (rpart : ℝ) ≤ (degR : ℝ) * (((n / t : ℕ) : ℝ) + 1) * (pcard : ℝ) := by
      have hc : (rpart : ℝ) ≤ ((degR * (pcard * (n / t + 1)) : ℕ) : ℝ) := Nat.cast_le.mpr hrpart
      push_cast at hc
      linarith
    have h_nt1_nn : (0 : ℝ) ≤ ((n / t : ℕ) : ℝ) + 1 := by positivity
    have h34_nn : (0 : ℝ) ≤ (3 / 4 - d - δ) * (t : ℝ) :=
      le_trans (Nat.cast_nonneg _) hdegR_lt.le
    have ha : (degR : ℝ) * (((n / t : ℕ) : ℝ) + 1) ≤
        ((3 / 4 - d - δ) * (t : ℝ)) * (((n / t : ℕ) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hdegR_lt.le h_nt1_nn
    have hb : ((3 / 4 - d - δ) * (t : ℝ)) * (((n / t : ℕ) : ℝ) + 1) ≤
        ((3 / 4 - d - δ) * (t : ℝ)) * ((n : ℝ) / (t : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) h34_nn
    have hab : (degR : ℝ) * (((n / t : ℕ) : ℝ) + 1) * (pcard : ℝ) ≤
        ((3 / 4 - d - δ) * (t : ℝ)) * ((n : ℝ) / (t : ℝ) + 1) * (pcard : ℝ) :=
      mul_le_mul_of_nonneg_right (ha.trans hb) hp_nn
    have heq_t : ((3 / 4 - d - δ) * (t : ℝ)) * ((n : ℝ) / (t : ℝ) + 1) =
        (3 / 4 - d - δ) * (n : ℝ) + (3 / 4 - d - δ) * (t : ℝ) := by
      have ht_ne : (t : ℝ) ≠ 0 := ht_real_pos.ne'
      field_simp [ht_ne]
    rw [heq_t] at hab
    have h_sub_t : (3 / 4 - d - δ) * (t : ℝ) ≤ (t : ℝ) := by
      have hdt : 0 ≤ (1 / 4 + d + δ) * (t : ℝ) := by positivity
      linarith
    have h_rhs : ((3 / 4 - d - δ) * (n : ℝ) + (3 / 4 - d - δ) * (t : ℝ)) * (pcard : ℝ) ≤
        ((3 / 4 - d - δ) * (n : ℝ) + (t : ℝ)) * (pcard : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hp_nn
    linarith [h1.trans (hab.trans h_rhs)]
  have he_upper : (ecard : ℝ) ≤
      (pcard : ℝ) * ((3 / 4 - d - δ) * (n : ℝ) + (t : ℝ)) +
      d * (pcard : ℝ) * (n : ℝ) + (bcard : ℝ) := by
    have hc : (ecard : ℝ) ≤ ((rpart + spart + bcard : ℕ) : ℝ) := Nat.cast_le.mpr he_sub
    push_cast at hc
    linarith
  have hsub_gap : (pcard : ℝ) * (δ * (n : ℝ) - 1 / 4 - (t : ℝ)) ≤ (bcard : ℝ) := by
    have hring : (pcard : ℝ) * ((3 * (n : ℝ) - 1) / 4) -
        ((pcard : ℝ) * ((3 / 4 - d - δ) * (n : ℝ) + (t : ℝ)) + d * (pcard : ℝ) * (n : ℝ)) =
        (pcard : ℝ) * (δ * (n : ℝ) - 1 / 4 - (t : ℝ)) := by ring
    linarith
  have hgap : (3 / 4) * δ * (n : ℝ) ≤ δ * (n : ℝ) - 1 / 4 - (t : ℝ) := by linarith
  have hB_ge1 : (pcard : ℝ) * ((3 / 4) * δ * (n : ℝ)) ≤ (bcard : ℝ) :=
    (mul_le_mul_of_nonneg_left hgap hp_nn).trans hsub_gap
  have h_div_lower : 2 * (n : ℝ) ≤ 3 * (t : ℝ) * (pcard : ℝ) := by
    have hdiv : n = t * (n / t) + n % t := (Nat.div_add_mod n t).symm
    have hrem : n % t < t := Nat.mod_lt n ht_pos
    have hnat : 2 * n ≤ 3 * (t * (n / t)) := by omega
    have hle_p : 3 * (t * (n / t)) ≤ 3 * (t * pcard) :=
      Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left t hp_ge)
    have hcast : ((2 * n : ℕ) : ℝ) ≤ ((3 * (t * pcard) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (hnat.trans hle_p)
    push_cast at hcast
    linarith
  have hmul_t : (3 * (t : ℝ) * (pcard : ℝ)) * ((1 / 4) * δ * (n : ℝ)) ≤ (t : ℝ) * (bcard : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hB_ge1 ht_real_pos.le
    linarith
  have hmul_n : (2 * (n : ℝ)) * ((1 / 4) * δ * (n : ℝ)) ≤
      (3 * (t : ℝ) * (pcard : ℝ)) * ((1 / 4) * δ * (n : ℝ)) :=
    mul_le_mul_of_nonneg_right h_div_lower (by positivity)
  linarith [hmul_n.trans hmul_t, show (2 * (n : ℝ)) * ((1 / 4) * δ * (n : ℝ)) = (1 / 2) * δ * (n : ℝ) ^ 2 by ring]

private lemma indep_union_card_lower
    {n t icard scard : ℕ} {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 8)
    (ht_pos : 0 < t) (htn : t ≤ n)
    (ht_ε : (t : ℝ) ≤ (ε / 2) * (n : ℝ))
    (hI_ge : (1 / 4 - ε / 2) * (t : ℝ) ≤ (icard : ℝ))
    (hS_nat : icard * (n / t) ≤ scard) :
    (1 / 4 - ε) * (n : ℝ) ≤ (scard : ℝ) := by
  have ht_real_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hnt_lower : (n : ℝ) - (t : ℝ) ≤ (t : ℝ) * ((n / t : ℕ) : ℝ) := by
    have hdiv : n = t * (n / t) + n % t := (Nat.div_add_mod n t).symm
    have hrem : n % t < t := Nat.mod_lt n ht_pos
    have hnat : n ≤ t * (n / t) + t := by omega
    have hcast : (n : ℝ) ≤ ((t * (n / t) + t : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hcast
    linarith
  have h_n_sub_t_nn : (0 : ℝ) ≤ (n : ℝ) - (t : ℝ) := by
    have : (t : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr htn
    linarith
  have h1 : (icard : ℝ) * ((n : ℝ) - (t : ℝ)) ≤ (t : ℝ) * (scard : ℝ) := by
    have ha : (icard : ℝ) * ((n : ℝ) - (t : ℝ)) ≤
        (icard : ℝ) * ((t : ℝ) * ((n / t : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hnt_lower (Nat.cast_nonneg _)
    have hb : (icard : ℝ) * ((n / t : ℕ) : ℝ) ≤ (scard : ℝ) := by
      exact_mod_cast hS_nat
    have hbt := mul_le_mul_of_nonneg_left hb ht_real_pos.le
    linarith [ha, show (icard : ℝ) * ((t : ℝ) * ((n / t : ℕ) : ℝ)) = (t : ℝ) * ((icard : ℝ) * ((n / t : ℕ) : ℝ)) by ring, hbt]
  have h2 : ((1 / 4 - ε / 2) * (t : ℝ)) * ((n : ℝ) - (t : ℝ)) ≤ (t : ℝ) * (scard : ℝ) :=
    (mul_le_mul_of_nonneg_right hI_ge h_n_sub_t_nn).trans h1
  have h3 : (1 / 4 - ε / 2) * ((n : ℝ) - (t : ℝ)) ≤ (scard : ℝ) := by
    have h2' : (t : ℝ) * ((1 / 4 - ε / 2) * ((n : ℝ) - (t : ℝ))) ≤ (t : ℝ) * (scard : ℝ) := by
      linarith [h2, show ((1 / 4 - ε / 2) * (t : ℝ)) * ((n : ℝ) - (t : ℝ)) = (t : ℝ) * ((1 / 4 - ε / 2) * ((n : ℝ) - (t : ℝ))) by ring]
    exact le_of_mul_le_mul_left h2' ht_real_pos
  have h4 : (1 / 4 - ε) * (n : ℝ) ≤ (1 / 4 - ε / 2) * ((n : ℝ) - (t : ℝ)) := by
    have hcoef : (0 : ℝ) ≤ 1 / 4 - ε / 2 := by linarith
    have hcoef_le1 : 1 / 4 - ε / 2 ≤ 1 := by linarith
    have hsub : (1 / 4 - ε / 2) * (t : ℝ) ≤ 1 * (t : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef_le1 ht_real_pos.le
    linarith
  exact h4.trans h3


theorem regularity_step : (∀ (ε d δ η : ℝ) (l : ℕ),
    0 < ε → ε ≤ 1 / 8 → 0 < d → d ≤ ε / 16 → 0 < δ → δ ≤ 1 → 0 < η → 1 ≤ l →
    ∃ T : ℕ, l ≤ T ∧ ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
        (∀ S : Finset (Fin n),
          (1 / 4 - ε) * (n : ℝ) ≤ (S.card : ℝ) →
          ε * (n : ℝ) ^ 2 < (((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card : ℝ)) →
        ∃ (t : ℕ) (parts : Fin t → Finset (Fin n)) (R : SimpleGraph (Fin t))
          (U : Finset (Fin t)),
          l ≤ t ∧ t ≤ T ∧
          Pairwise (fun i j => Disjoint (parts i) (parts j)) ∧
          (∀ x : Fin n, ∃ i : Fin t, x ∈ parts i) ∧
          (∀ i : Fin t, n / t ≤ (parts i).card ∧ (parts i).card ≤ n / t + 1) ∧
          (∀ i j : Fin t, R.Adj i j →
            H.IsUniform η (parts i) (parts j) ∧ d ≤ (H.edgeDensity (parts i) (parts j) : ℝ)) ∧
          (1 - δ) * (t : ℝ) ≤ (U.card : ℝ) ∧
          (∀ i ∈ U, ∃ N : Finset (Fin t),
            (∀ j ∈ N, R.Adj i j) ∧ (3 / 4 - d - δ) * (t : ℝ) ≤ (N.card : ℝ)) ∧
          (∀ I : Finset (Fin t),
            (∀ i ∈ I, ∀ j ∈ I, ¬ R.Adj i j) → (I.card : ℝ) < (1 / 4 - ε / 2) * (t : ℝ))) := by
  classical
  intro ε d δ η l hε_pos hε_le hd_pos hd_le hδ_pos hδ_le hη_pos hl_ge
  obtain ⟨η', hη'_pos, hη'_le_η, hη'_le_ε, hη'_le_δ⟩ :
      ∃ η' : ℝ, 0 < η' ∧ η' ≤ η ∧ η' ≤ ε / 16 ∧ η' ≤ δ ^ 2 / 32 :=
    ⟨min η (min (ε / 16) (δ ^ 2 / 32)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨l', hl_le_l', hl'_ge1, hl'_ε, hl'_δ⟩ :
      ∃ l' : ℕ, l ≤ l' ∧ 1 ≤ l' ∧ 16 / ε ≤ (l' : ℝ) ∧ 16 / (δ ^ 2) ≤ (l' : ℝ) := by
    let l₀ : ℕ := max l (max (⌈16 / ε⌉₊ + 1) (⌈16 / (δ ^ 2)⌉₊ + 1))
    refine ⟨l₀, le_max_left _ _, hl_ge.trans (le_max_left _ _), ?_, ?_⟩
    · have h1 : ⌈16 / ε⌉₊ ≤ l₀ :=
        (Nat.le_succ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    · have h1 : ⌈16 / (δ ^ 2)⌉₊ ≤ l₀ :=
        (Nat.le_succ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  obtain ⟨T, hlT, hbound_T⟩ : ∃ T : ℕ, l ≤ T ∧ SzemerediRegularity.bound η' l' ≤ T :=
    ⟨max l (SzemerediRegularity.bound η' l'), le_max_left _ _, le_max_right _ _⟩
  refine ⟨T, hlT, ?_⟩
  obtain ⟨n₀, hn₀_l', hn₀_3T, hn₀_ε, hn₀_δ⟩ :
      ∃ n₀ : ℕ, l' ≤ n₀ ∧ 3 * T + 1 ≤ n₀ ∧ ⌈2 * (T : ℝ) / ε⌉₊ ≤ n₀ ∧
        ⌈8 * ((T : ℝ) + 1) / δ⌉₊ ≤ n₀ := by
    let N₀ : ℕ :=
      max l' (max (3 * T + 1) (max (⌈2 * (T : ℝ) / ε⌉₊ + 1) (⌈8 * ((T : ℝ) + 1) / δ⌉₊ + 1)))
    refine ⟨N₀, le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _),
      (Nat.le_succ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      (Nat.le_succ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
  refine ⟨n₀, ?_⟩
  intro n hn H _ hHdeg hHnonext
  have hn_ge_l' : l' ≤ n := hn₀_l'.trans hn
  have hn_ge_3T : 3 * T + 1 ≤ n := hn₀_3T.trans hn
  have hn_ge_ε : ⌈2 * (T : ℝ) / ε⌉₊ ≤ n := hn₀_ε.trans hn
  have hn_ge_δ : ⌈8 * ((T : ℝ) + 1) / δ⌉₊ ≤ n := hn₀_δ.trans hn
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (hl'_ge1.trans hn_ge_l')
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hUniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  have hl'_card : l' ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn_ge_l'
  obtain ⟨P, hP_eq, hP_l', hP_bound, hP_uni⟩ := szemeredi_regularity H hη'_pos hl'_card
  let t : ℕ := P.parts.card
  have hlt : l ≤ t := hl_le_l'.trans hP_l'
  have htT : t ≤ T := hP_bound.trans hbound_T
  have ht_pos : 0 < t := Nat.lt_of_lt_of_le Nat.zero_lt_one (hl_ge.trans hlt)
  have ht_real_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have ht_le_T_real : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr htT
  let e : Fin t ≃ P.parts := (Finset.equivFin P.parts).symm
  let parts : Fin t → Finset (Fin n) := fun i => (e i).1
  have hparts_mem : ∀ i : Fin t, parts i ∈ P.parts := fun i => (e i).2
  have hparts_ne : ∀ i : Fin t, (parts i).Nonempty :=
    fun i => P.nonempty_of_mem_parts (hparts_mem i)
  have hdisj : Pairwise (fun i j => Disjoint (parts i) (parts j)) := by
    intro i j hij
    exact P.disjoint (e i).2 (e j).2 (fun h => hij (e.injective (Subtype.ext h)))
  have hcov : ∀ x : Fin n, ∃ i : Fin t, x ∈ parts i := by
    intro x
    obtain ⟨V, hV, hxV⟩ := P.exists_mem (Finset.mem_univ x)
    exact ⟨e.symm ⟨V, hV⟩, by simpa [parts] using hxV⟩
  have hcard_parts : ∀ i : Fin t, n / t ≤ (parts i).card ∧ (parts i).card ≤ n / t + 1 := by
    intro i
    have h1 := hP_eq.average_le_card_part (e i).2
    have h2 := hP_eq.card_part_le_average_add_one (e i).2
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
    exact ⟨h1, h2⟩
  let R : SimpleGraph (Fin t) :=
    { Adj := fun i j => i ≠ j ∧ H.IsUniform η' (parts i) (parts j) ∧
        d ≤ (H.edgeDensity (parts i) (parts j) : ℝ)
      symm := ⟨fun i j ⟨hne, hu, hd_ij⟩ =>
        ⟨hne.symm, hu.symm, by rwa [SimpleGraph.edgeDensity_comm]⟩⟩
      loopless := ⟨fun i ⟨hne, _⟩ => hne rfl⟩ }
  let U : Finset (Fin t) :=
    Finset.univ.filter fun i : Fin t =>
      (3 / 4 - d - δ) * (t : ℝ) ≤ ((R.neighborFinset i).card : ℝ)
  let BadNonUni : Finset (Fin n × Fin n) :=
    (P.nonUniforms H η').biUnion fun uv => uv.1 ×ˢ uv.2
  let BadDiag : Finset (Fin n × Fin n) := P.parts.biUnion Finset.offDiag
  let BadSparse : Finset (Fin n × Fin n) :=
    (P.sparsePairs H d).biUnion fun uv => H.interedges uv.1 uv.2
  have h_nonuni_lt : (BadNonUni.card : ℝ) ≤ 4 * η' * (n : ℝ) ^ 2 := by
    have h := hP_eq.sum_nonUniforms_lt (𝕜 := ℝ) hUniv_ne hη'_pos hP_uni
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact h.le
  have h_diag_ε : (BadDiag.card : ℝ) ≤ (ε / 8) * (n : ℝ) ^ 2 := by
    have h4 : 4 / (ε / 4) ≤ (P.parts.card : ℝ) := by
      have h16 : 4 / (ε / 4) = 16 / ε := by ring
      rw [h16]
      exact hl'_ε.trans (Nat.cast_le.mpr hP_l')
    have h := hP_eq.card_biUnion_offDiag_le (𝕜 := ℝ) (by positivity : 0 < ε / 4) h4
    simp only [Finset.card_univ, Fintype.card_fin] at h
    linarith
  have h_diag_δ : (BadDiag.card : ℝ) ≤ (δ ^ 2 / 8) * (n : ℝ) ^ 2 := by
    have h4 : 4 / (δ ^ 2 / 4) ≤ (P.parts.card : ℝ) := by
      have h16 : 4 / (δ ^ 2 / 4) = 16 / (δ ^ 2) := by ring
      rw [h16]
      exact hl'_δ.trans (Nat.cast_le.mpr hP_l')
    have h := hP_eq.card_biUnion_offDiag_le (𝕜 := ℝ) (by positivity : 0 < δ ^ 2 / 4) h4
    simp only [Finset.card_univ, Fintype.card_fin] at h
    linarith
  have h_sparse_le : (BadSparse.card : ℝ) ≤ 4 * d * (n : ℝ) ^ 2 := by
    have h := hP_eq.card_interedges_sparsePairs_le (G := H) (𝕜 := ℝ) hd_pos.le
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact h
  have h_bad_δ : ((BadNonUni ∪ BadDiag).card : ℝ) ≤ (δ ^ 2 / 4) * (n : ℝ) ^ 2 := by
    have hcu : ((BadNonUni ∪ BadDiag).card : ℝ) ≤ (BadNonUni.card : ℝ) + (BadDiag.card : ℝ) := by
      exact_mod_cast Finset.card_union_le BadNonUni BadDiag
    have h1 : 4 * η' * (n : ℝ) ^ 2 ≤ (δ ^ 2 / 8) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (n : ℝ))
    linarith
  have h_bad_all_ε :
      (((BadNonUni ∪ BadDiag) ∪ BadSparse).card : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
    have hcu1 : (((BadNonUni ∪ BadDiag) ∪ BadSparse).card : ℝ) ≤
        (BadNonUni.card : ℝ) + (BadDiag.card : ℝ) + (BadSparse.card : ℝ) := by
      have h1 := Finset.card_union_le (BadNonUni ∪ BadDiag) BadSparse
      have h2 := Finset.card_union_le BadNonUni BadDiag
      exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
    have h1 : 4 * η' * (n : ℝ) ^ 2 ≤ (ε / 4) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (n : ℝ))
    have h2 : 4 * d * (n : ℝ) ^ 2 ≤ (ε / 4) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (n : ℝ))
    linarith
  have h_nonR_edge : ∀ {i j : Fin t} {x y : Fin n},
      x ∈ parts i → y ∈ parts j → H.Adj x y → ¬ R.Adj i j →
      (x, y) ∈ BadNonUni ∪ BadDiag ∨
        (i ≠ j ∧ (H.edgeDensity (parts i) (parts j) : ℝ) < d ∧
          (x, y) ∈ H.interedges (parts i) (parts j)) := by
    intro i j x y hxi hyj hxy hnotR
    by_cases hij : i = j
    · subst hij
      left
      refine Finset.mem_union_right _ ?_
      exact Finset.mem_biUnion.mpr
        ⟨parts i, hparts_mem i, Finset.mem_offDiag.mpr ⟨hxi, hyj, H.ne_of_adj hxy⟩⟩
    · have hp_ne : parts i ≠ parts j := fun h => hij (e.injective (Subtype.ext h))
      by_cases huni : H.IsUniform η' (parts i) (parts j)
      · have hd_lt : (H.edgeDensity (parts i) (parts j) : ℝ) < d := by
          by_contra hge
          exact hnotR ⟨hij, huni, le_of_not_gt hge⟩
        right
        exact ⟨hij, hd_lt, H.mk_mem_interedges_iff.mpr ⟨hxi, hyj, hxy⟩⟩
      · left
        refine Finset.mem_union_left _ ?_
        refine Finset.mem_biUnion.mpr ⟨(parts i, parts j), ?_, Finset.mem_product.mpr ⟨hxi, hyj⟩⟩
        exact (P.mk_mem_nonUniforms H).mpr ⟨hparts_mem i, hparts_mem j, hp_ne, huni⟩
  refine ⟨t, parts, R, U, hlt, htT, hdisj, hcov, hcard_parts, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact ⟨SimpleGraph.IsUniform.mono hη'_le_η hij.2.1, hij.2.2⟩
  · let W : Finset (Fin t) := Finset.univ \ U
    have hUW : U.card + W.card = t := by
      rw [add_comm]
      simpa only [W, Finset.card_univ, Fintype.card_fin] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    let B : Fin t → Finset (Fin n × Fin n) :=
      fun i => ((parts i) ×ˢ (Finset.univ : Finset (Fin n))) ∩ (BadNonUni ∪ BadDiag)
    have hB_sum : ∑ i ∈ W, ((B i).card : ℝ) ≤ (δ ^ 2 / 4) * (n : ℝ) ^ 2 := by
      have hdisjB : (W : Set (Fin t)).PairwiseDisjoint B := by
        intro i _ j _ hij
        change Disjoint (B i) (B j)
        rw [Finset.disjoint_left]
        intro p hpi hpj
        have h1 : p.1 ∈ parts i := (Finset.mem_product.mp (Finset.mem_inter.mp hpi).1).1
        have h2 : p.1 ∈ parts j := (Finset.mem_product.mp (Finset.mem_inter.mp hpj).1).1
        exact Finset.disjoint_left.mp (hdisj hij) h1 h2
      have hsubB : W.biUnion B ⊆ BadNonUni ∪ BadDiag := by
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
        exact (Finset.mem_inter.mp hpi).2
      have hcardB : ∑ i ∈ W, (B i).card ≤ (BadNonUni ∪ BadDiag).card := by
        rw [← Finset.card_biUnion hdisjB]
        exact Finset.card_le_card hsubB
      have hcast : ((∑ i ∈ W, (B i).card : ℕ) : ℝ) ≤ ((BadNonUni ∪ BadDiag).card : ℝ) :=
        Nat.cast_le.mpr hcardB
      push_cast at hcast
      exact hcast.trans h_bad_δ
    have h3t_le_n : 3 * t + 1 ≤ n := by omega
    have h_t_small_δ : (t : ℝ) + 1 ≤ (δ / 8) * (n : ℝ) := by
      have h1 : 8 * ((T : ℝ) + 1) / δ ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hn_ge_δ)
      have h2 : 8 * ((T : ℝ) + 1) ≤ (n : ℝ) * δ := (div_le_iff₀ hδ_pos).mp h1
      linarith
    have hB_each : ∀ i ∈ W, (1 / 2) * δ * (n : ℝ) ^ 2 ≤ (t : ℝ) * ((B i).card : ℝ) := by
      intro i hiW
      let RN_i : Finset (Fin t) := R.neighborFinset i
      have hi_notU : i ∉ U := (Finset.mem_sdiff.mp hiW).2
      have hdegR_lt : (RN_i.card : ℝ) < (3 / 4 - d - δ) * (t : ℝ) := by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi_notU
        exact hi_notU
      let Ei : Finset (Fin n × Fin n) :=
        ((parts i) ×ˢ (Finset.univ : Finset (Fin n))).filter fun p => H.Adj p.1 p.2
      have h4_nat : (parts i).card * (3 * n) ≤ 4 * Ei.card + (parts i).card := by
        rw [card_adj_from_part H (parts i)]
        have hle : ∑ _x ∈ parts i, (3 * n) ≤ ∑ x ∈ parts i, (4 * H.degree x + 1) :=
          Finset.sum_le_sum fun x _ => hHdeg x
        simp only [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hle
        omega
      let SparseJ : Finset (Fin t) :=
        Finset.univ.filter fun j : Fin t => (H.edgeDensity (parts i) (parts j) : ℝ) < d
      let RPart : Finset (Fin n × Fin n) := RN_i.biUnion fun j => (parts i) ×ˢ (parts j)
      let SPart : Finset (Fin n × Fin n) := SparseJ.biUnion fun j => H.interedges (parts i) (parts j)
      have hEi_sub : Ei ⊆ RPart ∪ SPart ∪ B i := by
        rintro ⟨x, y⟩ hxy
        simp only [Ei, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hxy
        obtain ⟨hxi, hAdj⟩ := hxy
        obtain ⟨j, hyj⟩ := hcov y
        by_cases hRij : R.Adj i j
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          refine Finset.mem_biUnion.mpr ⟨j, ?_, Finset.mem_product.mpr ⟨hxi, hyj⟩⟩
          exact (R.mem_neighborFinset i j).mpr hRij
        · rcases h_nonR_edge hxi hyj hAdj hRij with hbad | ⟨_, hd_lt, hinter⟩
          · refine Finset.mem_union_right _ ?_
            exact Finset.mem_inter.mpr ⟨Finset.mem_product.mpr ⟨hxi, Finset.mem_univ y⟩, hbad⟩
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hd_lt⟩, hinter⟩
      have he_sub_card : Ei.card ≤ RPart.card + SPart.card + (B i).card := by
        refine (Finset.card_le_card hEi_sub).trans ?_
        refine (Finset.card_union_le (RPart ∪ SPart) (B i)).trans ?_
        exact Nat.add_le_add_right (Finset.card_union_le RPart SPart) _
      have hrpart_card : RPart.card ≤ RN_i.card * ((parts i).card * (n / t + 1)) := by
        have h1 : RPart.card ≤ ∑ _j ∈ RN_i, (parts i).card * (n / t + 1) := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
          rw [Finset.card_product]
          exact Nat.mul_le_mul_left _ (hcard_parts j).2
        simpa using h1
      have hspart_card : (SPart.card : ℝ) ≤ d * ((parts i).card : ℝ) * (n : ℝ) := by
        have h1 : (SPart.card : ℝ) ≤ ∑ j ∈ SparseJ, ((H.interedges (parts i) (parts j)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        have h2 : ∑ j ∈ SparseJ, ((H.interedges (parts i) (parts j)).card : ℝ) ≤
            ∑ j ∈ SparseJ, d * ((parts i).card : ℝ) * ((parts j).card : ℝ) :=
          Finset.sum_le_sum fun j hj =>
            card_interedges_of_lt_density H (hparts_ne i) (hparts_ne j) (Finset.mem_filter.mp hj).2
        have h3 : ∑ j ∈ SparseJ, d * ((parts i).card : ℝ) * ((parts j).card : ℝ) ≤
            ∑ j : Fin t, d * ((parts i).card : ℝ) * ((parts j).card : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
        have h4 : ∑ j : Fin t, d * ((parts i).card : ℝ) * ((parts j).card : ℝ) =
            d * ((parts i).card : ℝ) * (n : ℝ) := by
          rw [← Finset.mul_sum]
          have hsum_n : (∑ j : Fin t, ((parts j).card : ℝ)) = (n : ℝ) := by
            exact_mod_cast sum_parts_card parts hdisj hcov
          rw [hsum_n]
        linarith
      exact bad_part_edge_bound hd_pos hδ_pos hn_pos ht_pos h3t_le_n h_t_small_δ
        (hcard_parts i).1 hdegR_lt h4_nat he_sub_card hrpart_card hspart_card
    have hW_sum_lower :
        (W.card : ℝ) * ((1 / 2) * δ * (n : ℝ) ^ 2) ≤ (t : ℝ) * ∑ i ∈ W, ((B i).card : ℝ) := by
      have h1 : ∑ _i ∈ W, ((1 / 2) * δ * (n : ℝ) ^ 2) ≤ ∑ i ∈ W, (t : ℝ) * ((B i).card : ℝ) :=
        Finset.sum_le_sum fun i hi => hB_each i hi
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h1
      exact h1
    have hW_bound : (W.card : ℝ) * ((1 / 2) * δ * (n : ℝ) ^ 2) ≤
        (t : ℝ) * ((δ ^ 2 / 4) * (n : ℝ) ^ 2) :=
      hW_sum_lower.trans (mul_le_mul_of_nonneg_left hB_sum ht_real_pos.le)
    have hdn2_pos : (0 : ℝ) < (1 / 2) * δ * (n : ℝ) ^ 2 := by positivity
    have hW_le_half : (W.card : ℝ) ≤ (δ / 2) * (t : ℝ) := by
      have hW_bound' : ((1 / 2) * δ * (n : ℝ) ^ 2) * (W.card : ℝ) ≤
          ((1 / 2) * δ * (n : ℝ) ^ 2) * ((δ / 2) * (t : ℝ)) := by
        linarith [hW_bound,
          show (W.card : ℝ) * ((1 / 2) * δ * (n : ℝ) ^ 2) = ((1 / 2) * δ * (n : ℝ) ^ 2) * (W.card : ℝ) by ring,
          show (t : ℝ) * ((δ ^ 2 / 4) * (n : ℝ) ^ 2) = ((1 / 2) * δ * (n : ℝ) ^ 2) * ((δ / 2) * (t : ℝ)) by ring]
      exact le_of_mul_le_mul_left hW_bound' hdn2_pos
    have hW_le : (W.card : ℝ) ≤ δ * (t : ℝ) := by
      have hhalf : (δ / 2) * (t : ℝ) ≤ δ * (t : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) ht_real_pos.le
      exact hW_le_half.trans hhalf
    have hUWr : (U.card : ℝ) + (W.card : ℝ) = (t : ℝ) := by exact_mod_cast hUW
    linarith
  · intro i hiU
    refine ⟨R.neighborFinset i,
      fun j hj => (R.mem_neighborFinset i j).mp hj, ?_⟩
    exact (Finset.mem_filter.mp hiU).2
  · intro I hI
    by_contra hnot_lt
    have hI_ge : (1 / 4 - ε / 2) * (t : ℝ) ≤ (I.card : ℝ) := le_of_not_gt hnot_lt
    let S : Finset (Fin n) := I.biUnion parts
    have hS_edges_sub :
        ((S ×ˢ S).filter fun p => H.Adj p.1 p.2) ⊆ (BadNonUni ∪ BadDiag) ∪ BadSparse := by
      rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_filter, Finset.mem_product] at hxy
      obtain ⟨⟨hxS, hyS⟩, hAdj⟩ := hxy
      rcases Finset.mem_biUnion.mp hxS with ⟨i, hiI, hxi⟩
      rcases Finset.mem_biUnion.mp hyS with ⟨j, hjI, hyj⟩
      rcases h_nonR_edge hxi hyj hAdj (hI i hiI j hjI) with hbad | ⟨hij, hd_lt, hinter⟩
      · exact Finset.mem_union_left _ hbad
      · refine Finset.mem_union_right _ ?_
        have hp_ne : parts i ≠ parts j := fun h => hij (e.injective (Subtype.ext h))
        refine Finset.mem_biUnion.mpr ⟨(parts i, parts j), ?_, hinter⟩
        exact (P.mk_mem_sparsePairs H (parts i) (parts j) d).mpr
          ⟨hparts_mem i, hparts_mem j, hp_ne, hd_lt⟩
    have hS_edges_le :
        (((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε * (n : ℝ) ^ 2 :=
      (Nat.cast_le.mpr (Finset.card_le_card hS_edges_sub)).trans h_bad_all_ε
    have hS_card_nat : I.card * (n / t) ≤ S.card := by
      have hdisjI : (I : Set (Fin t)).PairwiseDisjoint parts :=
        fun i _ j _ hij => hdisj hij
      rw [Finset.card_biUnion hdisjI]
      have hsum : ∑ _i ∈ I, (n / t) ≤ ∑ i ∈ I, (parts i).card :=
        Finset.sum_le_sum fun i _ => (hcard_parts i).1
      simpa using hsum
    have h_t_le_εn : (t : ℝ) ≤ (ε / 2) * (n : ℝ) := by
      have h1 : 2 * (T : ℝ) / ε ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hn_ge_ε)
      have h2 : 2 * (T : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε_pos).mp h1
      linarith
    have htn : t ≤ n := by omega
    have hS_card_ge : (1 / 4 - ε) * (n : ℝ) ≤ (S.card : ℝ) :=
      indep_union_card_lower hε_pos hε_le ht_pos htn h_t_le_εn hI_ge hS_card_nat
    exact not_lt_of_ge hS_edges_le (hHnonext S hS_card_ge)

end Regularity

theorem main : H1 → H2 → H3 → H4 → OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2.H2 := by
  intro h1 hHS hExt hBlow
  have h2 : (∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
    ∀ (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj],
      F.maxDegree = 3 → (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
      ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v)) := subcubic_of_leaves hHS regularity_step hExt hBlow
  rcases h2 with ⟨n₀, hn₀⟩
  refine ⟨max 1 n₀, ?_⟩
  intro V _ _ G₁ G₂ _ _ hcard hΔ₁ _ hbec
  have hn1 : 1 ≤ Fintype.card V := le_trans (le_max_left 1 n₀) hcard
  have hn2 : n₀ ≤ Fintype.card V := le_trans (le_max_right 1 n₀) hcard
  by_cases h01 : G₁.maxDegree ≤ 1
  · refine sauer_spencer_from_scratch G₁ G₂ ?_
    have h01' : G₁.maxDegree = 0 ∨ G₁.maxDegree = 1 := by omega
    rcases h01' with h0 | h1'
    · rw [h0]
      omega
    · rw [h1'] at hbec ⊢
      omega
  · have h23 : G₁.maxDegree = 2 ∨ G₁.maxDegree = 3 := by omega
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let instF : DecidableRel (G₁.comap e.symm).Adj :=
      fun i j => ‹DecidableRel G₁.Adj› (e.symm i) (e.symm j)
    let instG₂' : DecidableRel (G₂.comap e.symm).Adj :=
      fun i j => ‹DecidableRel G₂.Adj› (e.symm i) (e.symm j)
    let instH : DecidableRel (G₂.comap e.symm)ᶜ.Adj :=
      fun i j =>
        decidable_of_iff (i ≠ j ∧ ¬ G₂.Adj (e.symm i) (e.symm j))
          (by rw [SimpleGraph.compl_adj]; rfl)
    exact @packs_via_fin_complement V _ _ G₁ G₂ _ _ e instF instG₂' instH h1 n₀ hn₀ hn1 hn2 h23 hbec


end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1
