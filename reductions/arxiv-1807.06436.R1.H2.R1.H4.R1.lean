import OMAReductions.R_arxiv_1807_06436_R1_H2_R1

-- Credit: @devallibus

/-!
# Wave 4 Extremal & Inductive Reduction of `OMA.R_arxiv_1807_06436_R1_H2_R1.H4`

We attack the pure `SimpleGraph` extremal combinatorics conjecture `H4`
(`σ(G) ≥ 2 ∧ σ(Gᶜ) ≥ 2 → σ(G) + σ(Gᶜ) ≥ n - 2` for all `n ≥ 8`, completing
Conjecture 1.2 of Levene, Oblak, and Šmigoc, `arXiv:1807.06436`) via minimal-counterexample
strong induction on `n ≥ 8`, 2-core vertex peeling, optimal-packing uncovered-degree bounds,
Ramsey/Turán block-intersection bounds, and the 1-Redundant Edge-Sum Inequality:

1. `H1` (`n = 8` Finite Base Case): Every graph `G` on `Fin 8` with `σ(G) ≥ 2` and `σ(Gᶜ) ≥ 2`
   satisfies `σ(G) + σ(Gᶜ) ≥ 6`.
2. `H2` (Critical `σ = 2` Non-Redundant Boundary for `n ≥ 9`): Every graph `G` on `n ≥ 9`
   vertices with `σ(G) = 2` and some vertex `v₀` satisfying `σ(G \ v₀) ≤ 1` satisfies
   `σ(Gᶜ) ≥ n - 4`.
3. `H3` (Coupled All-`v`-Redundant Obstruction for `n ≥ 9`): No graph `G` on `n ≥ 9` vertices
   with maximum savings `s = σ(G) ≥ 2` and `t = σ(Gᶜ) ≥ 2` satisfying `s + t + 3 ≤ n` can have
   both `G` and `Gᶜ` 1-redundant (`∀ v, σ(G \ v) = s` and `∀ v, σ(Gᶜ \ v) = t`).

In this file we prove unconditionally in Lean 4:
- Block-packing algebra, maximum-saving and maximum-coverage packing existence, and `deg ≤ 1`
  peeling invariance (`hasSavingOn_erase_of_deg_le_one`);
- Induced-subgraph (`comap` / `Fin.succAboveEmb`) saving and edge-count transport, together
  with the complement edge-sum identity `2 * e(G, S) + 2 * e(Gᶜ, S) = |S| * (|S| - 1)`;
- Cyclic non-consecutive Pigeonhole (`2 * |A| ≤ L`), universal uncovered-degree bounds
  `deg_K(u, V_L) ≤ s` for every maximum-coverage optimal packing (handling dense blocks, odd
  cycles, and even cycles), unconditional resolution `n ≤ s + t + 2` of the even-cycle-free
  full/almost-full replacement regime, and exact Ramsey/Turán block-intersection bounds
  `|B ∩ D| * (|B ∩ D| - 1) + 4 ≤ 2 * (w_B + w_D)` and `2 * |B ∩ D| + 1 ≤ (k + 3) + w_D`;
- Ore's Hamiltonian Cycle Theorem (`hasSaving_of_ore`) and the Girth-≥-5 Complement Theorem
  (`hasSaving_of_compl_girth_ge_five`);
- 2-core peeling (`oneRedundant_edge_bound_of_h3`), algebraic refutation of all-`v`-redundant
  counterexamples (`no_all_v_redundant_of_h3`, using the exact constant gap
  `n(n - 1) - ((n - 3)(n + 2) + 4) = 2`), and the full strong-induction reduction `main`
  (automatically closing the `s ≥ 3, σ(G \ v₀) ≤ 1` branch via `hasSaving_compl_of_not_two`).
-/

namespace OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1

open SimpleGraph OMA.R_arxiv_1807_06436_R1_H2_R1

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 8)),
    let IsElem (K : SimpleGraph (Fin 8)) (B : Finset (Fin 8)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin 8)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin 8), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSaving (K : SimpleGraph (Fin 8)) (s : ℕ) : Prop :=
      ∃ L : List (Finset (Fin 8) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, IsElem K p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum
    HasSaving G 2 → HasSaving Gᶜ 2 →
    ∃ s t : ℕ, HasSaving G s ∧ HasSaving Gᶜ t ∧ 8 ≤ s + t + 2

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 9 ≤ n →
    let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSaving (K : SimpleGraph (Fin n)) (s : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, IsElem K p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum
    HasSaving G 2 → ¬ HasSaving G 3 →
    (∃ v₀ : Fin n, ¬ ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, v₀ ∉ p.1 ∧ IsElem G p.1 p.2) ∧ 2 ≤ (L.map Prod.snd).sum) →
    HasSaving Gᶜ (n - 4)

def H3 : Prop :=
  ∀ (n s t : ℕ) (G : SimpleGraph (Fin n)), 9 ≤ n → 2 ≤ s → 2 ≤ t → s + t + 3 ≤ n →
    let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSaving (K : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, IsElem K p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    HasSaving G s → ¬ HasSaving G (s + 1) →
    HasSaving Gᶜ t → ¬ HasSaving Gᶜ (t + 1) →
    (∀ v : Fin n, ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, v ∉ p.1 ∧ IsElem G p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum) →
    (∀ v : Fin n, ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, v ∉ p.1 ∧ IsElem Gᶜ p.1 p.2) ∧ t ≤ (L.map Prod.snd).sum) →
    False

/- ============================================================================
   SECTION 1: Block-Packing Algebra, Max-Saving Existence & `deg ≤ 1` Invariance
   ============================================================================ -/

lemma subset_univ_erase_iff {n : ℕ} {B : Finset (Fin n)} {v : Fin n} :
    B ⊆ (Finset.univ : Finset (Fin n)).erase v ↔ v ∉ B := by
  constructor
  · intro hsub hv
    exact (Finset.mem_erase.mp (hsub hv)).1 rfl
  · intro hnv x hx
    exact Finset.mem_erase.mpr ⟨fun h => hnv (h ▸ hx), Finset.mem_univ x⟩

lemma isElem_card_ge_three {n : ℕ} {K : SimpleGraph (Fin n)} {B : Finset (Fin n)} {w : ℕ}
    (h : (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :
    3 ≤ B.card := by
  rcases h with ⟨h3, _, _⟩ | ⟨k, f, rfl, _, _⟩
  · exact h3
  · rw [Finset.card_map, Finset.card_fin]; omega

lemma isElem_weight_add_two_le {n : ℕ} {K : SimpleGraph (Fin n)} {B : Finset (Fin n)} {w : ℕ}
    (h : (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :
    w + 2 ≤ B.card := by
  rcases h with ⟨_, hw, _⟩ | ⟨k, f, rfl, rfl, _⟩
  · omega
  · rw [Finset.card_map, Finset.card_fin]; omega

lemma isElem_pos {n : ℕ} {K : SimpleGraph (Fin n)} {B : Finset (Fin n)} {w : ℕ}
    (h : (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :
    1 ≤ w := by
  rcases h with ⟨h3, hw, _⟩ | ⟨k, _, _, rfl, _⟩ <;> omega

lemma hasSavingOn_zero {n : ℕ} (K : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    let IsElem (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ S ∧ IsElem p.1 p.2) ∧ 0 ≤ (L.map Prod.snd).sum := by
  intro IsElem
  exact ⟨[], List.Pairwise.nil, fun _ hp => False.elim (List.not_mem_nil hp), Nat.zero_le _⟩

lemma hasSavingOn_le_of_le {n : ℕ} {K : SimpleGraph (Fin n)} {S : Finset (Fin n)} {s₁ s₂ : ℕ}
    (hle : s₁ ≤ s₂) :
    let IsElem (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ S ∧ IsElem p.1 p.2) ∧ s₂ ≤ (L.map Prod.snd).sum) →
    (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ S ∧ IsElem p.1 p.2) ∧ s₁ ≤ (L.map Prod.snd).sum) := by
  intro IsElem h
  obtain ⟨L, hpw, hall, hsum⟩ := h
  exact ⟨L, hpw, hall, hle.trans hsum⟩

lemma hasSaving_le_of_le {n : ℕ} {K : SimpleGraph (Fin n)} {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    let IsElem (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, IsElem p.1 p.2) ∧ s₂ ≤ (L.map Prod.snd).sum) →
    (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, IsElem p.1 p.2) ∧ s₁ ≤ (L.map Prod.snd).sum) := by
  intro IsElem h
  obtain ⟨L, hpw, hall, hsum⟩ := h
  exact ⟨L, hpw, hall, hle.trans hsum⟩

lemma hasSavingOn_mono {n : ℕ} {K : SimpleGraph (Fin n)} {S₁ S₂ : Finset (Fin n)} {s : ℕ}
    (hsub : S₁ ⊆ S₂) :
    let IsElem (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ S₁ ∧ IsElem p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum) →
    (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ S₂ ∧ IsElem p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum) := by
  intro IsElem h
  obtain ⟨L, hpw, hall, hsum⟩ := h
  exact ⟨L, hpw, fun p hp => ⟨(hall p hp).1.trans hsub, (hall p hp).2⟩, hsum⟩

lemma hasSavingOn_disjUnion {n : ℕ} {K : SimpleGraph (Fin n)} {S₁ S₂ : Finset (Fin n)} {s₁ s₂ : ℕ}
    (hd : Disjoint S₁ S₂) :
    let IsElem (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ S₁ ∧ IsElem p.1 p.2) ∧ s₁ ≤ (L.map Prod.snd).sum) →
    (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ S₂ ∧ IsElem p.1 p.2) ∧ s₂ ≤ (L.map Prod.snd).sum) →
    (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ S₁ ∪ S₂ ∧ IsElem p.1 p.2) ∧ s₁ + s₂ ≤ (L.map Prod.snd).sum) := by
  intro IsElem h₁ h₂
  obtain ⟨L₁, hpw₁, hall₁, hsum₁⟩ := h₁
  obtain ⟨L₂, hpw₂, hall₂, hsum₂⟩ := h₂
  refine ⟨L₁ ++ L₂, List.pairwise_append.mpr ⟨hpw₁, hpw₂, ?_⟩, ?_, ?_⟩
  · intro a ha b hb
    exact Disjoint.mono (hall₁ a ha).1 (hall₂ b hb).1 hd
  · intro p hp
    rcases List.mem_append.mp hp with hp₁ | hp₂
    · exact ⟨(hall₁ p hp₁).1.trans Finset.subset_union_left, (hall₁ p hp₁).2⟩
    · exact ⟨(hall₂ p hp₂).1.trans Finset.subset_union_right, (hall₂ p hp₂).2⟩
  · rw [List.map_append, List.sum_append]
    omega

lemma hasSavingOn_univ_iff {n : ℕ} {K : SimpleGraph (Fin n)} {s : ℕ} :
    let IsElem (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ Finset.univ ∧ IsElem p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum) ↔
    (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, IsElem p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum) := by
  dsimp only
  constructor
  · rintro ⟨L, hpw, hall, hsum⟩
    exact ⟨L, hpw, fun p hp => (hall p hp).2, hsum⟩
  · rintro ⟨L, hpw, hall, hsum⟩
    exact ⟨L, hpw, fun p hp => ⟨Finset.subset_univ _, hall p hp⟩, hsum⟩

lemma hasSavingOn_erase_iff_avoid {n : ℕ} {K : SimpleGraph (Fin n)} {v : Fin n} {s : ℕ} :
    let IsElem (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ (Finset.univ : Finset (Fin n)).erase v ∧ IsElem p.1 p.2) ∧
      s ≤ (L.map Prod.snd).sum) ↔
    (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, v ∉ p.1 ∧ IsElem p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum) := by
  dsimp only
  constructor
  · rintro ⟨L, hpw, hall, hsum⟩
    exact ⟨L, hpw, fun p hp => ⟨subset_univ_erase_iff.mp (hall p hp).1, (hall p hp).2⟩, hsum⟩
  · rintro ⟨L, hpw, hall, hsum⟩
    exact ⟨L, hpw, fun p hp => ⟨subset_univ_erase_iff.mpr (hall p hp).1, (hall p hp).2⟩, hsum⟩

lemma list_sum_card_le_of_pairwise_disjoint {n : ℕ} {L : List (Finset (Fin n) × ℕ)}
    {S : Finset (Fin n)} (hpw : L.Pairwise (fun a b => Disjoint a.1 b.1))
    (hsub : ∀ p ∈ L, p.1 ⊆ S) :
    (L.map (fun p => p.1.card)).sum ≤ S.card := by
  induction L generalizing S with
  | nil => simp
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hpw
    have hhdS : hd.1 ⊆ S := hsub hd List.mem_cons_self
    have htlS : ∀ p ∈ tl, p.1 ⊆ S \ hd.1 := by
      intro p hp
      have hpS := hsub p (List.mem_cons_of_mem hd hp)
      have hdisj := hpw.1 p hp
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨hpS hx, Finset.disjoint_right.mp hdisj hx⟩
    have hih := ih hpw.2 htlS
    have hcard : (S \ hd.1).card + hd.1.card = S.card := by
      have h1 := Finset.card_sdiff_add_card_inter S hd.1
      rw [Finset.inter_eq_right.mpr hhdS] at h1
      exact h1
    simp only [List.map_cons, List.sum_cons]
    omega

lemma list_sum_snd_le_sum_card {n : ℕ} {K : SimpleGraph (Fin n)}
    {L : List (Finset (Fin n) × ℕ)}
    (hall : ∀ p ∈ L,
      (3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
        ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :
    (L.map Prod.snd).sum ≤ (L.map (fun p => p.1.card)).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    have h1 := isElem_weight_add_two_le (hall hd List.mem_cons_self)
    have h2 := ih (fun p hp => hall p (List.mem_cons_of_mem hd hp))
    simp only [List.map_cons, List.sum_cons]
    omega

lemma hasSavingOn_le_card {n : ℕ} {K : SimpleGraph (Fin n)} {S : Finset (Fin n)} {s : ℕ}
    (h : ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ S ∧
        ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
          ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
        ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = (k + 3) / 2 ∧
          ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧
      s ≤ (L.map Prod.snd).sum) :
    s ≤ S.card := by
  obtain ⟨L, hpw, hall, hsum⟩ := h
  have hwle := list_sum_snd_le_sum_card (fun p hp => (hall p hp).2)
  have hcle := list_sum_card_le_of_pairwise_disjoint hpw (fun p hp => (hall p hp).1)
  omega

lemma exists_max_hasSavingOn {n : ℕ} (K : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    let IsElem (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSavingOn (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, p.1 ⊆ S ∧ IsElem p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    ∃ s ≤ S.card, HasSavingOn s ∧ ¬ HasSavingOn (s + 1) := by
  classical
  intro IsElem HasSavingOn
  let P := (Finset.range (S.card + 1)).filter HasSavingOn
  have h0 : 0 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), hasSavingOn_zero K S⟩
  let s := P.max' ⟨0, h0⟩
  have hs_mem := Finset.mem_filter.mp (Finset.max'_mem P ⟨0, h0⟩)
  refine ⟨s, Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_mem.1), hs_mem.2, fun hs1 => ?_⟩
  have hs1_le : s + 1 ≤ S.card := hasSavingOn_le_card hs1
  have hs1_mem : s + 1 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs1⟩
  have := Finset.le_max' P (s + 1) hs1_mem
  omega

lemma exists_max_hasSaving {n : ℕ} (K : SimpleGraph (Fin n)) :
    let IsElem (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSaving (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, IsElem p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    ∃ s ≤ n, HasSaving s ∧ ¬ HasSaving (s + 1) := by
  intro IsElem HasSaving
  obtain ⟨s, hs_le, hs, hns1⟩ := exists_max_hasSavingOn K Finset.univ
  rw [Finset.card_fin] at hs_le
  exact ⟨s, hs_le, hasSavingOn_univ_iff.mp hs, fun h => hns1 (hasSavingOn_univ_iff.mpr h)⟩

lemma exists_max_cover_packing {n : ℕ} (K : SimpleGraph (Fin n)) (S : Finset (Fin n)) {s : ℕ} :
    let IsElem (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ S ∧ IsElem p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum) →
    ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ S ∧ IsElem p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum ∧
      ∀ L' : List (Finset (Fin n) × ℕ), L'.Pairwise (fun a b => Disjoint a.1 b.1) →
        (∀ p ∈ L', p.1 ⊆ S ∧ IsElem p.1 p.2) → s ≤ (L'.map Prod.snd).sum →
        (L'.map (fun p => p.1.card)).sum ≤ (L.map (fun p => p.1.card)).sum := by
  classical
  intro IsElem ⟨L₀, hpw₀, hall₀, hsum₀⟩
  let Achievable (c : ℕ) : Prop :=
    ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ S ∧ IsElem p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum ∧
      c = (L.map (fun p => p.1.card)).sum
  let P := (Finset.range (S.card + 1)).filter Achievable
  have hc₀_le : (L₀.map (fun p => p.1.card)).sum ≤ S.card :=
    list_sum_card_le_of_pairwise_disjoint hpw₀ (fun p hp => (hall₀ p hp).1)
  have hc₀_mem : (L₀.map (fun p => p.1.card)).sum ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨L₀, hpw₀, hall₀, hsum₀, rfl⟩⟩
  let cmax := P.max' ⟨_, hc₀_mem⟩
  obtain ⟨L, hpw, hall, hsum, hc_eq⟩ := (Finset.mem_filter.mp (Finset.max'_mem P ⟨_, hc₀_mem⟩)).2
  refine ⟨L, hpw, hall, hsum, fun L' hpw' hall' hsum' => ?_⟩
  have hc'_le : (L'.map (fun p => p.1.card)).sum ≤ S.card :=
    list_sum_card_le_of_pairwise_disjoint hpw' (fun p hp => (hall' p hp).1)
  have hc'_mem : (L'.map (fun p => p.1.card)).sum ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨L', hpw', hall', hsum', rfl⟩⟩
  have hle_max := Finset.le_max' P _ hc'_mem
  omega

lemma sym2_pair_lt_inj {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (heq : (s(a₁, b₁) : Sym2 (Fin n)) = s(a₂, b₂)) : a₁ = a₂ ∧ b₁ = b₂ := by
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exfalso; exact lt_asymm h₁ h₂

lemma isElem_compl_of_edgesOn_le {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    {B : Finset (Fin n)} (hB3 : 3 ≤ B.card)
    (hedges : ((B ×ˢ B).filter (fun p => p.1 < p.2 ∧ K.Adj p.1 p.2)).card + 3 ≤ B.card) :
    (3 ≤ B.card ∧ (B.card - 2) + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ Kᶜ.Adj u v → s(u, v) ∈ F) ∨
    ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ B.card - 2 = (k + 3) / 2 ∧
      ∀ i : Fin (k + 3), Kᶜ.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  classical
  set P := (B ×ˢ B).filter (fun p => p.1 < p.2 ∧ K.Adj p.1 p.2)
  let F : Finset (Sym2 (Fin n)) := P.image (fun p => s(p.1, p.2))
  have hF_le : F.card ≤ P.card := Finset.card_image_le
  refine Or.inl ⟨hB3, by omega, F, by omega, fun a ha b hb hab hnKc => ?_⟩
  have hadj : K.Adj a b := by
    by_contra hnK
    exact hnKc ((K.compl_adj a b).mpr ⟨hab, hnK⟩)
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hlt, hadj⟩, rfl⟩
  · exact absurd rfl hab
  · rw [Sym2.eq_swap]
    exact Finset.mem_image.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hgt, hadj.symm⟩, rfl⟩

lemma hasSavingOn_single {n : ℕ} {K : SimpleGraph (Fin n)} {S B : Finset (Fin n)} {w : ℕ}
    (hBS : B ⊆ S) :
    let IsElem (D : Finset (Fin n)) (r : ℕ) : Prop :=
      (3 ≤ D.card ∧ r + 2 = D.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ D.card ∧
        ∀ u ∈ D, ∀ v ∈ D, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = D ∧ r = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    IsElem B w →
    ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ S ∧ IsElem p.1 p.2) ∧ w ≤ (L.map Prod.snd).sum := by
  intro IsElem hB
  refine ⟨[(B, w)], List.pairwise_singleton _ _, ?_, by simp⟩
  intro p hp
  rw [List.mem_singleton] at hp
  subst hp
  exact ⟨hBS, hB⟩

lemma two_le_deg_of_mem_isElem {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    {B : Finset (Fin n)} {w : ℕ}
    (h : (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))
    {x : Fin n} (hx : x ∈ B) :
    2 ≤ (B.filter (K.Adj x)).card := by
  classical
  rcases h with ⟨hB3, _, F, hFcard, hFmem⟩ | ⟨k, f, rfl, _, hadj⟩
  · by_contra hlt2
    have hle1 : (B.filter (K.Adj x)).card ≤ 1 := by omega
    have her_eq : (B.erase x).filter (K.Adj x) = B.filter (K.Adj x) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hy⟩, hxy⟩; exact ⟨hy, hxy⟩
      · rintro ⟨hy, hxy⟩; exact ⟨⟨(K.ne_of_adj hxy).symm, hy⟩, hxy⟩
    set Nnon := (B.erase x).filter (fun v => ¬ K.Adj x v)
    have hpart := card_filter_add_card_filter_not_eq (B.erase x) (K.Adj x)
    change ((B.erase x).filter (K.Adj x)).card + Nnon.card = (B.erase x).card at hpart
    rw [her_eq, Finset.card_erase_of_mem hx] at hpart
    have hinj : Function.Injective (fun v : Fin n => (s(x, v) : Sym2 (Fin n))) := by
      intro v₁ v₂ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
    have himg_card : (Nnon.image (fun v => s(x, v))).card = Nnon.card :=
      Finset.card_image_of_injective Nnon hinj
    have himg_sub : Nnon.image (fun v => s(x, v)) ⊆ F := by
      intro e he
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hv_er, hnv⟩ := Finset.mem_filter.mp hv
      obtain ⟨hvx, hvB⟩ := Finset.mem_erase.mp hv_er
      exact hFmem x hx v hvB hvx.symm hnv
    have hFle : Nnon.card ≤ F.card := himg_card ▸ Finset.card_le_card himg_sub
    omega
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    let inext : Fin (k + 3) := ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩
    let iprev : Fin (k + 3) := ⟨(i.1 + (k + 2)) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩
    have hadj_next : K.Adj (f i) (f inext) := hadj i
    have hprev_succ : (⟨(iprev.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (k + 3)) = i := by
      ext
      dsimp [iprev]
      have hi := i.2
      by_cases h0 : i.1 = 0
      · rw [h0]
        simp [Nat.mod_eq_of_lt (by omega : k + 2 < k + 3)]
      · have hlt : i.1 - 1 < k + 3 := by omega
        have heq1 : i.1 + (k + 2) = (i.1 - 1) + (k + 3) := by omega
        rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        have heq2 : i.1 - 1 + 1 = i.1 := by omega
        rw [heq2, Nat.mod_eq_of_lt hi]
    have hadj_prev : K.Adj (f i) (f iprev) := by
      have h := hadj iprev
      rw [hprev_succ] at h
      exact h.symm
    have hne_idx : inext ≠ iprev := by
      intro heq
      have hval : inext.1 = iprev.1 := congrArg Fin.val heq
      dsimp [inext, iprev] at hval
      have hi := i.2
      by_cases hi_last : i.1 = k + 2
      · rw [hi_last] at hval
        have h1 : (k + 2 + 1) % (k + 3) = 0 := Nat.mod_self (k + 3)
        have h2 : (k + 2 + (k + 2)) % (k + 3) = k + 1 := by
          have : k + 2 + (k + 2) = (k + 1) + (k + 3) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (i.1 + 1) % (k + 3) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        by_cases hi0 : i.1 = 0
        · rw [hi0] at hval h1
          have h2 : (0 + (k + 2)) % (k + 3) = k + 2 := by
            rw [Nat.zero_add]
            exact Nat.mod_eq_of_lt (by omega)
          omega
        · have h2 : (i.1 + (k + 2)) % (k + 3) = i.1 - 1 := by
            have : i.1 + (k + 2) = (i.1 - 1) + (k + 3) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
    have hne_val : f inext ≠ f iprev := fun h => hne_idx (f.injective h)
    have hsub : ({f inext, f iprev} : Finset (Fin n)) ⊆ (Finset.univ.map f).filter (K.Adj (f i)) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem f (Finset.mem_univ _), hadj_next⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem f (Finset.mem_univ _), hadj_prev⟩
    calc 2 = ({f inext, f iprev} : Finset (Fin n)).card := (Finset.card_pair hne_val).symm
      _ ≤ ((Finset.univ.map f).filter (K.Adj (f i))).card := Finset.card_le_card hsub

lemma hasSavingOn_erase_of_deg_le_one {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    {S : Finset (Fin n)} {x : Fin n} (hdeg : (S.filter (K.Adj x)).card ≤ 1) {s : ℕ} :
    let IsElem (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ S ∧ IsElem p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum) →
    (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ S.erase x ∧ IsElem p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum) := by
  intro IsElem ⟨L, hpw, hall, hsum⟩
  refine ⟨L, hpw, fun p hp => ⟨?_, (hall p hp).2⟩, hsum⟩
  intro y hy
  have hyS : y ∈ S := (hall p hp).1 hy
  refine Finset.mem_erase.mpr ⟨?_, hyS⟩
  rintro rfl
  have h2 := two_le_deg_of_mem_isElem K (hall p hp).2 hy
  have hsub : p.1.filter (K.Adj y) ⊆ S.filter (K.Adj y) :=
    Finset.filter_subset_filter _ (hall p hp).1
  have := Finset.card_le_card hsub
  omega

/- ============================================================================
   SECTION 2: Induced-Subgraph Transport & Complement Edge-Sum Identity
   ============================================================================ -/

lemma isElem_map_of_comap {m n : ℕ} {K : SimpleGraph (Fin n)} (f : Fin m ↪ Fin n)
    {B : Finset (Fin m)} {w : ℕ}
    (h : (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin m)), F.card + 3 ≤ B.card ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ (K.comap f).Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (g : Fin (k + 3) ↪ Fin m), Finset.univ.map g = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), (K.comap f).Adj (g i)
          (g ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :
    (3 ≤ (B.map f).card ∧ w + 2 = (B.map f).card ∧
      ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ (B.map f).card ∧
        ∀ u ∈ B.map f, ∀ v ∈ B.map f, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
    ∃ (k : ℕ) (g : Fin (k + 3) ↪ Fin n), Finset.univ.map g = B.map f ∧ w = (k + 3) / 2 ∧
      ∀ i : Fin (k + 3), K.Adj (g i) (g ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  classical
  rcases h with ⟨hB3, hw, F', hF'card, hF'mem⟩ | ⟨k, g, rfl, hw, hadj⟩
  · let F : Finset (Sym2 (Fin n)) := F'.image (Sym2.map f)
    have hcard : (B.map f).card = B.card := Finset.card_map f
    have hFle : F.card ≤ F'.card := Finset.card_image_le
    refine Or.inl ⟨by omega, by omega, F, by omega, fun u hu v hv huv hnadj => ?_⟩
    obtain ⟨i, hiB, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, hjB, rfl⟩ := Finset.mem_map.mp hv
    have hij : i ≠ j := fun h => huv (congrArg f h)
    have hmem' : s(i, j) ∈ F' := hF'mem i hiB j hjB hij hnadj
    exact Finset.mem_image.mpr ⟨s(i, j), hmem', rfl⟩
  · refine Or.inr ⟨k, g.trans f, ?_, hw, fun i => hadj i⟩
    rw [Finset.map_map]

lemma hasSavingOn_of_hasSaving_comap {m n : ℕ} {K : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (f : Fin m ↪ Fin n) (hfS : ∀ i, f i ∈ S) {s : ℕ} :
    (∃ L : List (Finset (Fin m) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L,
        (3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin m)), F.card + 3 ≤ p.1.card ∧
          ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ (K.comap f).Adj u v → s(u, v) ∈ F) ∨
        ∃ (k : ℕ) (g : Fin (k + 3) ↪ Fin m), Finset.univ.map g = p.1 ∧ p.2 = (k + 3) / 2 ∧
          ∀ i : Fin (k + 3), (K.comap f).Adj (g i)
            (g ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) ∧
      s ≤ (L.map Prod.snd).sum) →
    (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ S ∧
        ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
          ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
        ∃ (k : ℕ) (g : Fin (k + 3) ↪ Fin n), Finset.univ.map g = p.1 ∧ p.2 = (k + 3) / 2 ∧
          ∀ i : Fin (k + 3), K.Adj (g i)
            (g ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧
      s ≤ (L.map Prod.snd).sum) := by
  rintro ⟨L, hpw, hall, hsum⟩
  refine ⟨L.map (fun p => (p.1.map f, p.2)), ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine hpw.imp ?_
    intro a b hd
    exact Finset.disjoint_map f |>.mpr hd
  · intro p hp
    obtain ⟨q, hqL, rfl⟩ := List.mem_map.mp hp
    refine ⟨?_, isElem_map_of_comap f (hall q hqL)⟩
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hfS i
  · have hmap : (L.map (fun p => (p.1.map f, p.2))).map Prod.snd = L.map Prod.snd := by
      rw [List.map_map]; rfl
    rw [hmap]
    exact hsum

lemma hasSavingOn_comap_of_hasSavingOn {m n : ℕ} {K : SimpleGraph (Fin n)} {T : Finset (Fin n)}
    (f : Fin m ↪ Fin n) (hT : T ⊆ Finset.univ.map f) {s : ℕ} :
    (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ T ∧
        ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
          ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
        ∃ (k : ℕ) (g : Fin (k + 3) ↪ Fin n), Finset.univ.map g = p.1 ∧ p.2 = (k + 3) / 2 ∧
          ∀ i : Fin (k + 3), K.Adj (g i)
            (g ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧
      s ≤ (L.map Prod.snd).sum) →
    (∃ L : List (Finset (Fin m) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ Finset.univ.filter (fun i => f i ∈ T) ∧
        ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin m)), F.card + 3 ≤ p.1.card ∧
          ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ (K.comap f).Adj u v → s(u, v) ∈ F) ∨
        ∃ (k : ℕ) (g : Fin (k + 3) ↪ Fin m), Finset.univ.map g = p.1 ∧ p.2 = (k + 3) / 2 ∧
          ∀ i : Fin (k + 3), (K.comap f).Adj (g i)
            (g ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧
      s ≤ (L.map Prod.snd).sum) := by
  classical
  rintro ⟨L, hpw, hall, hsum⟩
  let pullSet : Finset (Fin n) → Finset (Fin m) := fun B => Finset.univ.filter (fun i => f i ∈ B)
  have hpull_map : ∀ {B : Finset (Fin n)}, B ⊆ T → (pullSet B).map f = B := by
    intro B hBT
    ext x
    simp only [pullSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hfi, rfl⟩; exact hfi
    · intro hxB
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (hT (hBT hxB))
      exact ⟨i, hxB, rfl⟩
  refine ⟨L.map (fun p => (pullSet p.1, p.2)), ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine hpw.imp ?_
    intro a b hd
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [pullSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    exact Finset.disjoint_left.mp hd hi1 hi2
  · intro p hp
    obtain ⟨q, hqL, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hqT, hqElem⟩ := hall q hqL
    have hpcard : (pullSet q.1).card = q.1.card := by
      conv_rhs => rw [← hpull_map hqT, Finset.card_map]
    refine ⟨fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hqT (Finset.mem_filter.mp hi).2⟩, ?_⟩
    dsimp only
    rcases hqElem with ⟨h3, hw, F, hFcard, hFmem⟩ | ⟨k, g, hgB, hw, hadj⟩
    · let F' : Finset (Sym2 (Fin m)) := Finset.univ.filter (fun e => Sym2.map f e ∈ F)
      have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
      have hF'le : F'.card ≤ F.card := by
        rw [← Finset.card_image_of_injective F' hinj]
        refine Finset.card_le_card ?_
        intro e he
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        exact (Finset.mem_filter.mp he').2
      refine Or.inl ⟨by omega, by omega, F', by omega, fun i hi j hj hij hnadj => ?_⟩
      simp only [pullSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact hFmem (f i) hi (f j) hj (fun h => hij (f.injective h)) hnadj
    · have hgT : ∀ j : Fin (k + 3), g j ∈ Finset.univ.map f := by
        intro j
        apply hT
        apply hqT
        rw [← hgB]
        exact Finset.mem_map_of_mem g (Finset.mem_univ j)
      let g' : Fin (k + 3) ↪ Fin m :=
        ⟨fun j => Classical.choose (Finset.mem_map.mp (hgT j)), by
          intro j₁ j₂ heq
          have h1 := (Classical.choose_spec (Finset.mem_map.mp (hgT j₁))).2
          have h2 := (Classical.choose_spec (Finset.mem_map.mp (hgT j₂))).2
          exact g.injective (h1.symm.trans ((congrArg f heq).trans h2))⟩
      have hfg' : ∀ j, f (g' j) = g j := fun j =>
        (Classical.choose_spec (Finset.mem_map.mp (hgT j))).2
      refine Or.inr ⟨k, g', ?_, hw, fun j => ?_⟩
      · apply Finset.map_injective f
        rw [hpull_map hqT, ← hgB, Finset.map_map]
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply]
        constructor
        · rintro ⟨j, rfl⟩; exact ⟨j, (hfg' j).symm⟩
        · rintro ⟨j, rfl⟩; exact ⟨j, hfg' j⟩
      · change K.Adj (f (g' j)) (f (g' ⟨(j.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))
        rw [hfg', hfg']
        exact hadj j
  · have hmap_snd : (L.map (fun p => (pullSet p.1, p.2))).map Prod.snd = L.map Prod.snd := by
      rw [List.map_map]; rfl
    rw [hmap_snd]
    exact hsum

lemma hasSaving_comap_of_hasSavingOn {m n : ℕ} {K : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (f : Fin m ↪ Fin n) (hmap : Finset.univ.map f = S) {s : ℕ} :
    (∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, p.1 ⊆ S ∧
        ((3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
          ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
        ∃ (k : ℕ) (g : Fin (k + 3) ↪ Fin n), Finset.univ.map g = p.1 ∧ p.2 = (k + 3) / 2 ∧
          ∀ i : Fin (k + 3), K.Adj (g i)
            (g ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))) ∧
      s ≤ (L.map Prod.snd).sum) →
    (∃ L : List (Finset (Fin m) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L,
        (3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin m)), F.card + 3 ≤ p.1.card ∧
          ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ (K.comap f).Adj u v → s(u, v) ∈ F) ∨
        ∃ (k : ℕ) (g : Fin (k + 3) ↪ Fin m), Finset.univ.map g = p.1 ∧ p.2 = (k + 3) / 2 ∧
          ∀ i : Fin (k + 3), (K.comap f).Adj (g i)
            (g ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) ∧
      s ≤ (L.map Prod.snd).sum) := by
  intro h
  have hc := hasSavingOn_comap_of_hasSavingOn f (le_of_eq hmap.symm) h
  exact hasSavingOn_univ_iff.mp (hasSavingOn_mono (Finset.subset_univ _) hc)

lemma comap_compl_eq {m n : ℕ} (K : SimpleGraph (Fin n)) (f : Fin m ↪ Fin n) :
    (K.comap f)ᶜ = Kᶜ.comap f := by
  ext i j
  simp only [compl_adj, comap_adj]
  constructor
  · rintro ⟨hij, hn⟩
    exact ⟨fun h => hij (f.injective h), hn⟩
  · rintro ⟨hfij, hn⟩
    exact ⟨fun h => hfij (congrArg f h), hn⟩

lemma succAboveEmb_univ_map_eq_erase {m : ℕ} (x : Fin (m + 1)) :
    (Finset.univ : Finset (Fin m)).map (Fin.succAboveEmb x) =
      (Finset.univ : Finset (Fin (m + 1))).erase x := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne x i, Finset.mem_univ _⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin, Finset.card_map, Finset.card_fin]
    omega

lemma deg_add_deg_compl_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] {S : Finset (Fin n)} {u : Fin n} (hu : u ∈ S) :
    (S.filter (G.Adj u)).card + (S.filter (Gᶜ.Adj u)).card = S.card - 1 := by
  have h1 : S.filter (G.Adj u) = (S.erase u).filter (G.Adj u) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hx, hadj⟩ => ⟨⟨(G.ne_of_adj hadj).symm, hx⟩, hadj⟩, fun ⟨⟨_, hx⟩, hadj⟩ => ⟨hx, hadj⟩⟩
  have h2 : S.filter (Gᶜ.Adj u) = (S.erase u).filter (fun x => ¬ G.Adj u x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, compl_adj]
    exact ⟨fun ⟨hx, hne, hn⟩ => ⟨⟨hne.symm, hx⟩, hn⟩, fun ⟨⟨hne, hx⟩, hn⟩ => ⟨hx, hne.symm, hn⟩⟩
  rw [h1, h2, card_filter_add_card_filter_not_eq, Finset.card_erase_of_mem hu]

lemma two_mul_edges_add_compl_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] (S : Finset (Fin n)) :
    2 * ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card +
      2 * ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ Gᶜ.Adj p.1 p.2)).card =
      S.card * (S.card - 1) := by
  rw [← sum_deg_eq_two_mul_edges G S, ← sum_deg_eq_two_mul_edges Gᶜ S, ← Finset.sum_add_distrib]
  have hcongr : ∀ u ∈ S,
      (S.filter (G.Adj u)).card + (S.filter (Gᶜ.Adj u)).card = S.card - 1 :=
    fun u hu => deg_add_deg_compl_eq G hu
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]

lemma edges_comap_mono_eq {m n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    (f : Fin m ↪ Fin n) (hmono : ∀ i j : Fin m, f i < f j ↔ i < j)
    [DecidableRel (K.comap f).Adj] :
    (((Finset.univ : Finset (Fin m)) ×ˢ Finset.univ).filter
      (fun p => p.1 < p.2 ∧ (K.comap f).Adj p.1 p.2)).card =
    ((((Finset.univ : Finset (Fin m)).map f) ×ˢ ((Finset.univ : Finset (Fin m)).map f)).filter
      (fun p => p.1 < p.2 ∧ K.Adj p.1 p.2)).card := by
  refine Finset.card_bij (fun p _ => (f p.1, f p.2))
    (fun ⟨i, j⟩ hp => ?_) (fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq => ?_) (fun ⟨a, b⟩ hp => ?_)
  · obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_map_of_mem f (Finset.mem_univ i),
       Finset.mem_map_of_mem f (Finset.mem_univ j)⟩, (hmono i j).mpr hlt, hadj⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    exact Prod.ext (f.injective h1) (f.injective h2)
  · obtain ⟨habS, hlt, hadj⟩ := Finset.mem_filter.mp hp
    obtain ⟨haS, hbS⟩ := Finset.mem_product.mp habS
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp haS
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hbS
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩,
      (hmono i j).mp hlt, hadj⟩, rfl⟩

/- ============================================================================
   SECTION 3: Uncovered-Degree Bounds, Replacement Regime & Block Intersections
   ============================================================================ -/

lemma rotate_cycle_emb {n L : ℕ} (hL : 3 ≤ L) (K : SimpleGraph (Fin n))
    (f : Fin L ↪ Fin n) (r : ℕ)
    (hadj : ∀ i : Fin L, K.Adj (f i) (f ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)) :
    ∃ g : Fin L ↪ Fin n,
      Finset.univ.map g = Finset.univ.map f ∧
      (∀ i : Fin L, g i = f ⟨(i.1 + r) % L, Nat.mod_lt _ (by omega)⟩) ∧
      (∀ i : Fin L, K.Adj (g i) (g ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)) := by
  have hLpos : 0 < L := by omega
  let shift : Fin L ↪ Fin L :=
    ⟨fun i => ⟨(i.1 + r) % L, Nat.mod_lt _ hLpos⟩, by
      intro i₁ i₂ heq
      have hval : (i₁.1 + r) % L = (i₂.1 + r) % L := congrArg Fin.val heq
      let r0 := r % L
      have hr0 : r0 < L := Nat.mod_lt r hLpos
      have hrmod : (i₁.1 + r0) % L = (i₂.1 + r0) % L := by
        dsimp [r0]; simpa [Nat.add_mod] using hval
      have hi1 : i₁.1 < L := i₁.2
      have hi2 : i₂.1 < L := i₂.2
      by_cases c1 : i₁.1 + r0 < L <;> by_cases c2 : i₂.1 + r0 < L
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hrmod
        exact Fin.ext (by omega)
      · have heq2 : i₂.1 + r0 = (i₂.1 + r0 - L) + L := by omega
        have hlt2 : i₂.1 + r0 - L < L := by omega
        rw [Nat.mod_eq_of_lt c1, heq2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at hrmod
        omega
      · have heq1 : i₁.1 + r0 = (i₁.1 + r0 - L) + L := by omega
        have hlt1 : i₁.1 + r0 - L < L := by omega
        rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt c2] at hrmod
        omega
      · have heq1 : i₁.1 + r0 = (i₁.1 + r0 - L) + L := by omega
        have hlt1 : i₁.1 + r0 - L < L := by omega
        have heq2 : i₂.1 + r0 = (i₂.1 + r0 - L) + L := by omega
        have hlt2 : i₂.1 + r0 - L < L := by omega
        rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1,
            heq2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at hrmod
        exact Fin.ext (by omega)⟩
  let g : Fin L ↪ Fin n := shift.trans f
  have hbij : Finset.univ.map shift = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_map, Finset.card_fin, Fintype.card_fin]
  refine ⟨g, ?_, fun _ => rfl, fun i => ?_⟩
  · rw [← Finset.map_map, hbij]
  · change K.Adj (f (shift i)) (f (shift ⟨(i.1 + 1) % L, Nat.mod_lt _ hLpos⟩))
    have hstep : shift ⟨(i.1 + 1) % L, Nat.mod_lt _ hLpos⟩ =
        ⟨((shift i).1 + 1) % L, Nat.mod_lt _ hLpos⟩ := by
      apply Fin.ext
      dsimp [shift]
      calc ((i.1 + 1) % L + r) % L
          = ((i.1 + 1) + r) % L := Nat.mod_add_mod _ _ _
        _ = ((i.1 + r) + 1) % L := by ring_nf
        _ = ((i.1 + r) % L + 1) % L := (Nat.mod_add_mod _ _ _).symm
    rw [hstep]
    exact hadj (shift i)

lemma cyclic_nonadj_card_le {L : ℕ} (hL : 1 ≤ L) (A : Finset (Fin L))
    (hno : ∀ i ∈ A, (⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) ∉ A) :
    2 * A.card ≤ L := by
  let shift : Fin L ↪ Fin L :=
    ⟨fun i => ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩, by
      intro i₁ i₂ heq
      have hval : (i₁.1 + 1) % L = (i₂.1 + 1) % L := congrArg Fin.val heq
      have hi1 : i₁.1 < L := i₁.2
      have hi2 : i₂.1 < L := i₂.2
      by_cases c1 : i₁.1 + 1 < L <;> by_cases c2 : i₂.1 + 1 < L
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hval
        exact Fin.ext (by omega)
      · have h2 : i₂.1 + 1 = L := by omega
        rw [Nat.mod_eq_of_lt c1, h2, Nat.mod_self] at hval; omega
      · have h1 : i₁.1 + 1 = L := by omega
        rw [h1, Nat.mod_self, Nat.mod_eq_of_lt c2] at hval; omega
      · exact Fin.ext (by omega)⟩
  have hdisj : Disjoint A (A.map shift) := by
    rw [Finset.disjoint_right]
    intro y hy hyA
    obtain ⟨i, hiA, rfl⟩ := Finset.mem_map.mp hy
    exact hno i hiA hyA
  have hle : (A ∪ A.map shift).card ≤ L := by
    calc (A ∪ A.map shift).card
        ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = L := Finset.card_fin L
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map] at hle
  omega

lemma cycle_insert_of_deg_gt_half {n L : ℕ} (hL : 3 ≤ L) (K : SimpleGraph (Fin n))
    [DecidableRel K.Adj] {B : Finset (Fin n)} {u : Fin n} (hu : u ∉ B)
    (f : Fin L ↪ Fin n) (hB : Finset.univ.map f = B)
    (hadj : ∀ i : Fin L, K.Adj (f i) (f ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (hdeg : L < 2 * (B.filter (K.Adj u)).card) :
    (3 ≤ (insert u B).card ∧ ((L + 1) / 2) + 2 = (insert u B).card ∧
      ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ (insert u B).card ∧
        ∀ x ∈ insert u B, ∀ y ∈ insert u B, x ≠ y → ¬ K.Adj x y → s(x, y) ∈ F) ∨
    ∃ (k : ℕ) (g : Fin (k + 3) ↪ Fin n), Finset.univ.map g = insert u B ∧
      (L + 1) / 2 = (k + 3) / 2 ∧
      ∀ i : Fin (k + 3), K.Adj (g i) (g ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  classical
  let A : Finset (Fin L) := Finset.univ.filter (fun i => K.Adj u (f i))
  have hAmap : A.map f = B.filter (K.Adj u) := by
    ext x
    rw [← hB]
    simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hui, rfl⟩; exact ⟨⟨i, rfl⟩, hui⟩
    · rintro ⟨⟨i, rfl⟩, hui⟩; exact ⟨i, hui, rfl⟩
  have hAcard : A.card = (B.filter (K.Adj u)).card := by
    rw [← hAmap, Finset.card_map]
  have hex_consec : ∃ r ∈ A, (⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ A := by
    by_contra hno
    push Not at hno
    have hle := cyclic_nonadj_card_le (by omega : 1 ≤ L) A hno
    omega
  obtain ⟨r, hrA, hr'A⟩ := hex_consec
  have hru : K.Adj (f r) u := (Finset.mem_filter.mp hrA).2.symm
  have hur' : K.Adj u (f ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) := (Finset.mem_filter.mp hr'A).2
  obtain ⟨g, hg_map, hg_eq, hg_adj⟩ := rotate_cycle_emb hL K f (r.1 + 1) hadj
  have hg0 : g ⟨0, by omega⟩ = f ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
    rw [hg_eq]; congr 1; exact Fin.ext (by simp)
  have hglast : g ⟨L - 1, by omega⟩ = f r := by
    rw [hg_eq]; congr 1; apply Fin.ext; dsimp only
    have hr_lt : r.1 < L := r.2
    have hsum : L - 1 + (r.1 + 1) = r.1 + L := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
  have hg_not_u : ∀ i : Fin L, g i ≠ u := by
    intro i hgu
    apply hu
    rw [← hB, ← hg_map, ← hgu]
    exact Finset.mem_map_of_mem g (Finset.mem_univ i)
  let k' := L - 2
  have hk'3 : k' + 3 = L + 1 := by dsimp [k']; omega
  let cyc : Fin (k' + 3) ↪ Fin n :=
    ⟨fun i => if hi : i.1 < L then g ⟨i.1, hi⟩ else u, by
      intro i₁ i₂ heq
      dsimp at heq
      split_ifs at heq with h1 h2 h2
      · exact Fin.ext (Fin.mk.inj (g.injective heq))
      · exact absurd heq (hg_not_u _)
      · exact absurd heq.symm (hg_not_u _)
      · have := i₁.2; have := i₂.2; exact Fin.ext (by omega)⟩
  refine Or.inr ⟨k', cyc, ?_, by rw [hk'3], fun i => ?_⟩
  · ext z
    rw [← hB, ← hg_map]
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i.1 < L
      · rw [show cyc i = g ⟨i.1, hi⟩ from dif_pos hi]
        exact Or.inr ⟨⟨i.1, hi⟩, rfl⟩
      · rw [show cyc i = u from dif_neg hi]
        exact Or.inl rfl
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨⟨L, by omega⟩, dif_neg (Nat.lt_irrefl L)⟩
      · exact ⟨⟨j.1, by have := j.2; omega⟩, dif_pos j.2⟩
  · by_cases hi1 : i.1 + 1 < L
    · have hiL : i.1 < L := by omega
      have hmod1 : (i.1 + 1) % (k' + 3) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hmodL : (i.1 + 1) % L = i.1 + 1 := Nat.mod_eq_of_lt hi1
      have hc1 : cyc i = g ⟨i.1, hiL⟩ := dif_pos hiL
      have hc2 : cyc ⟨(i.1 + 1) % (k' + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ = g ⟨i.1 + 1, hi1⟩ := by
        have hidx : (⟨(i.1 + 1) % (k' + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (k' + 3)) =
            ⟨i.1 + 1, by omega⟩ := Fin.ext hmod1
        rw [hidx]; exact dif_pos hi1
      rw [hc1, hc2]
      have hg_step := hg_adj ⟨i.1, hiL⟩
      have hidxL : (⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨i.1 + 1, hi1⟩ :=
        Fin.ext hmodL
      rwa [hidxL] at hg_step
    · by_cases hi2 : i.1 = L - 1
      · have hiL : i.1 < L := by omega
        have hmod1 : (i.1 + 1) % (k' + 3) = L := by
          have : i.1 + 1 = L := by omega
          rw [this]; exact Nat.mod_eq_of_lt (by omega)
        have hc1 : cyc i = f r :=
          (dif_pos hiL).trans ((congrArg g (Fin.ext hi2)).trans hglast)
        have hc2 : cyc ⟨(i.1 + 1) % (k' + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ = u := by
          have hidx : (⟨(i.1 + 1) % (k' + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (k' + 3)) =
              ⟨L, by omega⟩ := Fin.ext hmod1
          rw [hidx]; exact dif_neg (Nat.lt_irrefl L)
        rw [hc1, hc2]; exact hru
      · have hi3 : i.1 = L := by have := i.2; omega
        have hniL : ¬ (i.1 < L) := by omega
        have hmod1 : (i.1 + 1) % (k' + 3) = 0 := by
          have : i.1 + 1 = k' + 3 := by omega
          rw [this, Nat.mod_self]
        have hc1 : cyc i = u := dif_neg hniL
        have hc2 : cyc ⟨(i.1 + 1) % (k' + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ =
            f ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
          have hidx : (⟨(i.1 + 1) % (k' + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (k' + 3)) =
              ⟨0, Nat.succ_pos _⟩ := Fin.ext hmod1
          have hc0 : cyc ⟨0, Nat.succ_pos _⟩ = g ⟨0, by omega⟩ :=
            dif_pos (show (⟨0, Nat.succ_pos _⟩ : Fin (k' + 3)).1 < L by dsimp; omega)
          rw [hidx, hc0, hg0]
        rw [hc1, hc2]; exact hur'

lemma dense_insert_of_deg_gt_weight {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    {B : Finset (Fin n)} {w : ℕ} {u : Fin n} (hu : u ∉ B)
    (hdense : 3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ K.Adj x y → s(x, y) ∈ F)
    (hdeg : w + 1 ≤ (B.filter (K.Adj u)).card) :
    (3 ≤ (insert u B).card ∧ (w + 1) + 2 = (insert u B).card ∧
      ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ (insert u B).card ∧
        ∀ x ∈ insert u B, ∀ y ∈ insert u B, x ≠ y → ¬ K.Adj x y → s(x, y) ∈ F) ∨
    ∃ (k : ℕ) (g : Fin (k + 3) ↪ Fin n), Finset.univ.map g = insert u B ∧
      w + 1 = (k + 3) / 2 ∧
      ∀ i : Fin (k + 3), K.Adj (g i) (g ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  classical
  obtain ⟨hB3, hw, F, hFcard, hFmem⟩ := hdense
  have hpart := card_filter_add_card_filter_not_eq B (K.Adj u)
  let Nbad := B.filter (fun b => ¬ K.Adj u b)
  have hNbad_le : Nbad.card ≤ 1 := by dsimp [Nbad]; omega
  let E_u : Finset (Sym2 (Fin n)) := Nbad.image (fun b => s(u, b))
  let F' : Finset (Sym2 (Fin n)) := F ∪ E_u
  have hEu_le : E_u.card ≤ 1 := Finset.card_image_le.trans hNbad_le
  have hF'_le : F'.card ≤ F.card + 1 := (Finset.card_union_le F E_u).trans (by omega)
  have hins_card : (insert u B).card = B.card + 1 := Finset.card_insert_of_notMem hu
  refine Or.inl ⟨by omega, by omega, F', by omega, fun x hx y hy hxy hnxy => ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hxB
  · rcases Finset.mem_insert.mp hy with rfl | hyB
    · exact absurd rfl hxy
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyB, hnxy⟩, rfl⟩)
  · rcases Finset.mem_insert.mp hy with rfl | hyB
    · rw [Sym2.eq_swap]
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxB, fun h => hnxy h.symm⟩, rfl⟩)
    · exact Finset.mem_union_left _ (hFmem x hxB y hyB hxy hnxy)

lemma isElem_compl_insert_of_dense_of_deg_le_one {n : ℕ} (K : SimpleGraph (Fin n))
    [DecidableRel K.Adj] {B : Finset (Fin n)} {w : ℕ} {x : Fin n} (hx : x ∉ B)
    (hdeg : (B.filter (K.Adj x)).card ≤ 1)
    (hdense : 3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ Kᶜ.Adj u v → s(u, v) ∈ F) :
    (3 ≤ (insert x B).card ∧ (w + 1) + 2 = (insert x B).card ∧
      ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ (insert x B).card ∧
        ∀ u ∈ insert x B, ∀ v ∈ insert x B, u ≠ v → ¬ Kᶜ.Adj u v → s(u, v) ∈ F) ∨
    ∃ (k : ℕ) (g : Fin (k + 3) ↪ Fin n), Finset.univ.map g = insert x B ∧
      w + 1 = (k + 3) / 2 ∧
      ∀ i : Fin (k + 3), Kᶜ.Adj (g i) (g ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  classical
  have hxc_deg : w + 1 ≤ (B.filter (Kᶜ.Adj x)).card := by
    have hsub : B.filter (fun b => ¬ K.Adj x b) ⊆ B.filter (Kᶜ.Adj x) := by
      intro b hb
      obtain ⟨hbB, hnKb⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hbB, (K.compl_adj x b).mpr ⟨fun h => hx (h ▸ hbB), hnKb⟩⟩
    have hpart := card_filter_add_card_filter_not_eq B (K.Adj x)
    have hle := Finset.card_le_card hsub
    have hw := hdense.2.1
    omega
  exact dense_insert_of_deg_gt_weight Kᶜ hx hdense hxc_deg

lemma isElem_compl_insert_of_odd_cycle_of_deg_le_one {n m : ℕ} (K : SimpleGraph (Fin n))
    [DecidableRel K.Adj] {B : Finset (Fin n)} {x : Fin n} (hx : x ∉ B)
    (hdeg : (B.filter (K.Adj x)).card ≤ 1)
    (f : Fin (2 * m + 3) ↪ Fin n) (hB : Finset.univ.map f = B)
    (hadj : ∀ i : Fin (2 * m + 3),
      Kᶜ.Adj (f i) (f ⟨(i.1 + 1) % (2 * m + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :
    (3 ≤ (insert x B).card ∧ (m + 2) + 2 = (insert x B).card ∧
      ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ (insert x B).card ∧
        ∀ u ∈ insert x B, ∀ v ∈ insert x B, u ≠ v → ¬ Kᶜ.Adj u v → s(u, v) ∈ F) ∨
    ∃ (k : ℕ) (g : Fin (k + 3) ↪ Fin n), Finset.univ.map g = insert x B ∧
      m + 2 = (k + 3) / 2 ∧
      ∀ i : Fin (k + 3), Kᶜ.Adj (g i) (g ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  classical
  have hBcard : B.card = 2 * m + 3 := by rw [← hB, Finset.card_map, Finset.card_fin]
  have hxc_deg : m + 2 ≤ (B.filter (Kᶜ.Adj x)).card := by
    have hsub : B.filter (fun b => ¬ K.Adj x b) ⊆ B.filter (Kᶜ.Adj x) := by
      intro b hb
      obtain ⟨hbB, hnKb⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hbB, (K.compl_adj x b).mpr ⟨fun h => hx (h ▸ hbB), hnKb⟩⟩
    have hpart := card_filter_add_card_filter_not_eq B (K.Adj x)
    have hle := Finset.card_le_card hsub
    omega
  have hcyc := cycle_insert_of_deg_gt_half (L := 2 * m + 3) (by omega) Kᶜ hx f hB hadj (by omega)
  have hdiv : (2 * m + 3 + 1) / 2 = m + 2 := by omega
  rwa [hdiv] at hcyc

lemma isElem_compl_insert_of_c4_of_deg_zero {n : ℕ} (K : SimpleGraph (Fin n))
    [DecidableRel K.Adj] {B : Finset (Fin n)} {x : Fin n} (hx : x ∉ B)
    (hdeg0 : (B.filter (K.Adj x)).card = 0)
    (f : Fin (1 + 3) ↪ Fin n) (hB : Finset.univ.map f = B)
    (hadj : ∀ i : Fin (1 + 3),
      Kᶜ.Adj (f i) (f ⟨(i.1 + 1) % (1 + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :
    (3 ≤ (insert x B).card ∧ 3 + 2 = (insert x B).card ∧
      ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ (insert x B).card ∧
        ∀ u ∈ insert x B, ∀ v ∈ insert x B, u ≠ v → ¬ Kᶜ.Adj u v → s(u, v) ∈ F) ∨
    ∃ (k : ℕ) (g : Fin (k + 3) ↪ Fin n), Finset.univ.map g = insert x B ∧
      3 = (k + 3) / 2 ∧
      ∀ i : Fin (k + 3), Kᶜ.Adj (g i) (g ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  classical
  have hBcard : B.card = 4 := by rw [← hB, Finset.card_map, Finset.card_fin]
  have hins_card : (insert x B).card = 5 := by rw [Finset.card_insert_of_notMem hx, hBcard]
  have hx_no_adj : ∀ b ∈ B, ¬ K.Adj x b := by
    intro b hb hxb
    have hmem : b ∈ B.filter (K.Adj x) := Finset.mem_filter.mpr ⟨hb, hxb⟩
    have hpos : 0 < (B.filter (K.Adj x)).card := Finset.card_pos.mpr ⟨b, hmem⟩
    omega
  let F : Finset (Sym2 (Fin n)) := {s(f 0, f 2), s(f 1, f 3)}
  have hF_le : F.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  refine Or.inl ⟨by omega, by omega, F, by omega, fun u hu v hv huv hnKc => ?_⟩
  have hadjK : K.Adj u v := by
    by_contra hnK
    exact hnKc ((K.compl_adj u v).mpr ⟨huv, hnK⟩)
  rcases Finset.mem_insert.mp hu with rfl | huB
  · rcases Finset.mem_insert.mp hv with rfl | hvB
    · exact absurd rfl huv
    · exact absurd hadjK (hx_no_adj v hvB)
  · rcases Finset.mem_insert.mp hv with rfl | hvB
    · exact absurd hadjK.symm (hx_no_adj u huB)
    · rw [← hB] at huB hvB
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp huB
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hvB
      have hij : i ≠ j := fun h => huv (congrArg f h)
      have ha01 : Kᶜ.Adj (f 0) (f 1) := by simpa using hadj 0
      have ha12 : Kᶜ.Adj (f 1) (f 2) := by simpa using hadj 1
      have ha23 : Kᶜ.Adj (f 2) (f 3) := by simpa using hadj 2
      have ha30 : Kᶜ.Adj (f 3) (f 0) := by simpa using hadj 3
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact absurd ha01 hnKc
      · simp [F]
      · exact absurd ha30.symm hnKc
      · exact absurd ha01.symm hnKc
      · exact absurd rfl hij
      · exact absurd ha12 hnKc
      · simp [F]
      · simp [F, Sym2.eq_swap]
      · exact absurd ha12.symm hnKc
      · exact absurd rfl hij
      · exact absurd ha23 hnKc
      · exact absurd ha30 hnKc
      · simp [F, Sym2.eq_swap]
      · exact absurd ha23.symm hnKc
      · exact absurd rfl hij

lemma packing_replace_insert_mem {n : ℕ} {K : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {u : Fin n} (huS : u ∈ S) {L : List (Finset (Fin n) × ℕ)}
    (hpw : L.Pairwise (fun a b => Disjoint a.1 b.1))
    (hu_uncov : ∀ p ∈ L, u ∉ p.1) :
    let IsElem (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ K.Adj x y → s(x, y) ∈ F) ∨
      ∃ (k : ℕ) (g : Fin (k + 3) ↪ Fin n), Finset.univ.map g = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (g i) (g ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    (∀ p ∈ L, p.1 ⊆ S ∧ IsElem p.1 p.2) →
    ∀ {p₀ : Finset (Fin n) × ℕ} {w' : ℕ}, p₀ ∈ L → IsElem (insert u p₀.1) w' →
      ∃ L' : List (Finset (Fin n) × ℕ), L'.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ q ∈ L', q.1 ⊆ S ∧ IsElem q.1 q.2) ∧
        (L'.map Prod.snd).sum + p₀.2 = (L.map Prod.snd).sum + w' ∧
        (L'.map (fun q => q.1.card)).sum = (L.map (fun q => q.1.card)).sum + 1 := by
  classical
  intro IsElem hall p₀ w' hp₀ hElem'
  have hup₀ : u ∉ p₀.1 := hu_uncov p₀ hp₀
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hp₀
  rw [List.pairwise_append, List.pairwise_cons] at hpw
  obtain ⟨hpw₁, ⟨hd_p₀_L₂, hpw₂⟩, hcross⟩ := hpw
  let p₀' : Finset (Fin n) × ℕ := (insert u p₀.1, w')
  refine ⟨L₁ ++ p₀' :: L₂, ?_, ?_, ?_, ?_⟩
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨hpw₁, ⟨?_, hpw₂⟩, ?_⟩
    · intro q hq
      exact Finset.disjoint_insert_left.mpr
        ⟨hu_uncov q (List.mem_append_right _ (List.mem_cons_of_mem _ hq)), hd_p₀_L₂ q hq⟩
    · intro a ha b hb
      rcases List.mem_cons.mp hb with rfl | hb₂
      · exact Finset.disjoint_insert_right.mpr
          ⟨hu_uncov a (List.mem_append_left _ ha), hcross a ha p₀ List.mem_cons_self⟩
      · exact hcross a ha b (List.mem_cons_of_mem _ hb₂)
  · intro q hq
    rcases List.mem_append.mp hq with hq₁ | hq_rest
    · exact hall q (List.mem_append_left _ hq₁)
    · rcases List.mem_cons.mp hq_rest with rfl | hq₂
      · have hp₀S : p₀.1 ⊆ S := (hall p₀ (List.mem_append_right _ List.mem_cons_self)).1
        exact ⟨Finset.insert_subset huS hp₀S, hElem'⟩
      · exact hall q (List.mem_append_right _ (List.mem_cons_of_mem _ hq₂))
  · simp only [p₀', List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  · simp only [p₀', List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      Finset.card_insert_of_notMem hup₀]
    omega

lemma deg_le_sum_of_pointwise_le {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    (u : Fin n) (L : List (Finset (Fin n) × ℕ))
    (hle : ∀ p ∈ L, (p.1.filter (K.Adj u)).card ≤ p.2) :
    ((L.foldr (fun (p : Finset (Fin n) × ℕ) (acc : Finset (Fin n)) => p.1 ∪ acc) ∅).filter
      (K.Adj u)).card ≤ (L.map Prod.snd).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr, List.map_cons, List.sum_cons]
    rw [Finset.filter_union]
    have h1 := hle hd List.mem_cons_self
    have h2 := ih (fun p hp => hle p (List.mem_cons_of_mem hd hp))
    have h3 := Finset.card_union_le (hd.1.filter (K.Adj u))
      ((tl.foldr (fun (p : Finset (Fin n) × ℕ) (acc : Finset (Fin n)) => p.1 ∪ acc) ∅).filter
        (K.Adj u))
    omega

lemma deg_into_packing_le_of_max_cover {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    {S : Finset (Fin n)} {s : ℕ} {L : List (Finset (Fin n) × ℕ)}
    (hpw : L.Pairwise (fun a b => Disjoint a.1 b.1)) :
    let IsElem (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ K.Adj x y → s(x, y) ∈ F) ∨
      ∃ (k : ℕ) (g : Fin (k + 3) ↪ Fin n), Finset.univ.map g = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (g i) (g ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    (∀ p ∈ L, p.1 ⊆ S ∧ IsElem p.1 p.2) →
    s ≤ (L.map Prod.snd).sum →
    (¬ ∃ L' : List (Finset (Fin n) × ℕ), L'.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L', p.1 ⊆ S ∧ IsElem p.1 p.2) ∧ s + 1 ≤ (L'.map Prod.snd).sum) →
    (∀ L' : List (Finset (Fin n) × ℕ), L'.Pairwise (fun a b => Disjoint a.1 b.1) →
      (∀ p ∈ L', p.1 ⊆ S ∧ IsElem p.1 p.2) → s ≤ (L'.map Prod.snd).sum →
      (L'.map (fun p => p.1.card)).sum ≤ (L.map (fun p => p.1.card)).sum) →
    ∀ {u : Fin n}, u ∈ S → (∀ p ∈ L, u ∉ p.1) →
      ((L.foldr (fun (p : Finset (Fin n) × ℕ) (acc : Finset (Fin n)) => p.1 ∪ acc) ∅).filter
        (K.Adj u)).card ≤ s := by
  intro IsElem hall hsum hns1 hmax_cov u huS hu_uncov
  have hsum_eq : (L.map Prod.snd).sum = s := by
    by_contra hne
    exact hns1 ⟨L, hpw, hall, by omega⟩
  rw [← hsum_eq]
  refine deg_le_sum_of_pointwise_le K u L (fun p hp => ?_)
  by_contra hgt
  have hdeg : p.2 + 1 ≤ (p.1.filter (K.Adj u)).card := by omega
  have hup : u ∉ p.1 := hu_uncov p hp
  rcases (hall p hp).2 with hdense | ⟨k, f, hfB, hpw_eq, hadj⟩
  · have hElem' := dense_insert_of_deg_gt_weight K hup hdense hdeg
    obtain ⟨L', hpw', hall', hw_eq, _⟩ :=
      packing_replace_insert_mem huS hpw hu_uncov hall hp hElem'
    exact hns1 ⟨L', hpw', hall', by omega⟩
  · have hcyc := cycle_insert_of_deg_gt_half (L := k + 3) (by omega) K hup f hfB hadj (by omega)
    by_cases hpar : (k + 3) % 2 = 1
    · have hw' : (k + 3 + 1) / 2 = p.2 + 1 := by omega
      rw [hw'] at hcyc
      obtain ⟨L', hpw', hall', hw_eq, _⟩ :=
        packing_replace_insert_mem huS hpw hu_uncov hall hp hcyc
      exact hns1 ⟨L', hpw', hall', by omega⟩
    · have hw' : (k + 3 + 1) / 2 = p.2 := by omega
      rw [hw'] at hcyc
      obtain ⟨L', hpw', hall', hw_eq, hcard_eq⟩ :=
        packing_replace_insert_mem huS hpw hu_uncov hall hp hcyc
      have hcov_le := hmax_cov L' hpw' hall' (by omega)
      omega

lemma deg_into_even_free_packing_le {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj]
    {u : Fin n} {L : List (Finset (Fin n) × ℕ)}
    (hpw : L.Pairwise (fun a b => Disjoint a.1 b.1))
    (hu_uncov : ∀ p ∈ L, u ∉ p.1)
    (heven_free : ∀ p ∈ L,
      (3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
        ∀ x ∈ p.1, ∀ y ∈ p.1, x ≠ y → ¬ K.Adj x y → s(x, y) ∈ F) ∨
      ∃ (m : ℕ) (f : Fin (2 * m + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = m + 1 ∧
        ∀ i : Fin (2 * m + 3),
          K.Adj (f i) (f ⟨(i.1 + 1) % (2 * m + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) :
    let IsElem (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ K.Adj x y → s(x, y) ∈ F) ∨
      ∃ (k : ℕ) (g : Fin (k + 3) ↪ Fin n), Finset.univ.map g = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (g i) (g ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    (¬ ∃ L' : List (Finset (Fin n) × ℕ), L'.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L', IsElem p.1 p.2) ∧ (L.map Prod.snd).sum + 1 ≤ (L'.map Prod.snd).sum) →
    ((L.foldr (fun (p : Finset (Fin n) × ℕ) (acc : Finset (Fin n)) => p.1 ∪ acc) ∅).filter
      (K.Adj u)).card ≤ (L.map Prod.snd).sum := by
  intro IsElem hns1
  have hall_univ : ∀ p ∈ L, p.1 ⊆ Finset.univ ∧ IsElem p.1 p.2 := by
    intro p hp
    refine ⟨Finset.subset_univ _, ?_⟩
    rcases heven_free p hp with hdense | ⟨m, f, hfB, hpw_eq, hadj⟩
    · exact Or.inl hdense
    · exact Or.inr ⟨2 * m, f, hfB, by omega, hadj⟩
  refine deg_le_sum_of_pointwise_le K u L (fun p hp => ?_)
  by_contra hgt
  have hdeg : p.2 + 1 ≤ (p.1.filter (K.Adj u)).card := by omega
  have hup : u ∉ p.1 := hu_uncov p hp
  rcases heven_free p hp with hdense | ⟨m, f, hfB, hpw_eq, hadj⟩
  · have hElem' := dense_insert_of_deg_gt_weight K hup hdense hdeg
    obtain ⟨L', hpw', hall', hw_eq, _⟩ :=
      packing_replace_insert_mem (Finset.mem_univ u) hpw hu_uncov hall_univ hp hElem'
    exact hns1 ⟨L', hpw', fun q hq => (hall' q hq).2, by omega⟩
  · have hcyc := cycle_insert_of_deg_gt_half (L := 2 * m + 3) (by omega) K hup f hfB hadj (by omega)
    have hw' : (2 * m + 3 + 1) / 2 = p.2 + 1 := by omega
    rw [hw'] at hcyc
    obtain ⟨L', hpw', hall', hw_eq, _⟩ :=
      packing_replace_insert_mem (Finset.mem_univ u) hpw hu_uncov hall_univ hp hcyc
    exact hns1 ⟨L', hpw', fun q hq => (hall' q hq).2, by omega⟩

lemma le_add_two_of_even_free_replacement {n s t : ℕ} (hn1 : 1 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (v : Fin n)
    {LG LGc : List (Finset (Fin n) × ℕ)}
    (hpwG : LG.Pairwise (fun a b => Disjoint a.1 b.1))
    (hpwGc : LGc.Pairwise (fun a b => Disjoint a.1 b.1))
    (hvG : ∀ p ∈ LG, v ∉ p.1)
    (hvGc : ∀ q ∈ LGc, v ∉ q.1)
    (hefG : ∀ p ∈ LG,
      (3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ p.1.card ∧
        ∀ x ∈ p.1, ∀ y ∈ p.1, x ≠ y → ¬ G.Adj x y → s(x, y) ∈ F) ∨
      ∃ (m : ℕ) (f : Fin (2 * m + 3) ↪ Fin n), Finset.univ.map f = p.1 ∧ p.2 = m + 1 ∧
        ∀ i : Fin (2 * m + 3),
          G.Adj (f i) (f ⟨(i.1 + 1) % (2 * m + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))
    (hefGc : ∀ q ∈ LGc,
      (3 ≤ q.1.card ∧ q.2 + 2 = q.1.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ q.1.card ∧
        ∀ x ∈ q.1, ∀ y ∈ q.1, x ≠ y → ¬ Gᶜ.Adj x y → s(x, y) ∈ F) ∨
      ∃ (m : ℕ) (f : Fin (2 * m + 3) ↪ Fin n), Finset.univ.map f = q.1 ∧ q.2 = m + 1 ∧
        ∀ i : Fin (2 * m + 3),
          Gᶜ.Adj (f i) (f ⟨(i.1 + 1) % (2 * m + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))
    (hsumG : (LG.map Prod.snd).sum = s)
    (hsumGc : (LGc.map Prod.snd).sum = t) :
    let IsElem (K : SimpleGraph (Fin n)) (B : Finset (Fin n)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ B.card ∧
        ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ K.Adj x y → s(x, y) ∈ F) ∨
      ∃ (k : ℕ) (g : Fin (k + 3) ↪ Fin n), Finset.univ.map g = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (g i) (g ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    (¬ ∃ L' : List (Finset (Fin n) × ℕ), L'.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L', IsElem G p.1 p.2) ∧ s + 1 ≤ (L'.map Prod.snd).sum) →
    (¬ ∃ L' : List (Finset (Fin n) × ℕ), L'.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ q ∈ L', IsElem Gᶜ q.1 q.2) ∧ t + 1 ≤ (L'.map Prod.snd).sum) →
    ((((Finset.univ : Finset (Fin n)).erase v \
        LG.foldr (fun (p : Finset (Fin n) × ℕ) (acc : Finset (Fin n)) => p.1 ∪ acc) ∅) ∪
      ((Finset.univ : Finset (Fin n)).erase v \
        LGc.foldr (fun (q : Finset (Fin n) × ℕ) (acc : Finset (Fin n)) => q.1 ∪ acc) ∅)).card ≤ 1) →
    n ≤ s + t + 2 := by
  intro IsElem hns1 hnt1 hrem_le1
  let VG := LG.foldr (fun (p : Finset (Fin n) × ℕ) (acc : Finset (Fin n)) => p.1 ∪ acc) ∅
  let VGc := LGc.foldr (fun (q : Finset (Fin n) × ℕ) (acc : Finset (Fin n)) => q.1 ∪ acc) ∅
  let S := (Finset.univ : Finset (Fin n)).erase v
  let Rem := (S \ VG) ∪ (S \ VGc)
  have hdG : (VG.filter (G.Adj v)).card ≤ s := by
    have h := deg_into_even_free_packing_le G hpwG hvG hefG (by rwa [hsumG])
    rwa [hsumG] at h
  have hdGc : (VGc.filter (Gᶜ.Adj v)).card ≤ t := by
    have h := deg_into_even_free_packing_le Gᶜ hpwGc hvGc hefGc (by rwa [hsumGc])
    rwa [hsumGc] at h
  have hcov : S ⊆ (VG.filter (G.Adj v) ∪ VGc.filter (Gᶜ.Adj v)) ∪ Rem := by
    intro x hxS
    have hvx : v ≠ x := (Finset.mem_erase.mp hxS).1.symm
    by_cases hadj : G.Adj v x
    · by_cases hxVG : x ∈ VG
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxVG, hadj⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxS, hxVG⟩))
    · have hadjc : Gᶜ.Adj v x := (G.compl_adj v x).mpr ⟨hvx, hadj⟩
      by_cases hxVGc : x ∈ VGc
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxVGc, hadjc⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxS, hxVGc⟩))
  have hScard : S.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
  have hcard_le : S.card ≤ (VG.filter (G.Adj v)).card + (VGc.filter (Gᶜ.Adj v)).card + Rem.card := by
    calc S.card
        ≤ ((VG.filter (G.Adj v) ∪ VGc.filter (Gᶜ.Adj v)) ∪ Rem).card := Finset.card_le_card hcov
      _ ≤ (VG.filter (G.Adj v) ∪ VGc.filter (Gᶜ.Adj v)).card + Rem.card := Finset.card_union_le _ _
      _ ≤ (VG.filter (G.Adj v)).card + (VGc.filter (Gᶜ.Adj v)).card + Rem.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
  change Rem.card ≤ 1 at hrem_le1
  omega

lemma dense_inter_dense_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] {B D : Finset (Fin n)} {wB wD : ℕ}
    (hB : 3 ≤ B.card ∧ wB + 2 = B.card ∧ ∃ FB : Finset (Sym2 (Fin n)), FB.card + 3 ≤ B.card ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ G.Adj u v → s(u, v) ∈ FB)
    (hD : 3 ≤ D.card ∧ wD + 2 = D.card ∧ ∃ FD : Finset (Sym2 (Fin n)), FD.card + 3 ≤ D.card ∧
      ∀ u ∈ D, ∀ v ∈ D, u ≠ v → ¬ Gᶜ.Adj u v → s(u, v) ∈ FD) :
    (B ∩ D).card * ((B ∩ D).card - 1) + 4 ≤ 2 * (wB + wD) := by
  classical
  obtain ⟨hB3, hwB, FB, hFB_card, hFB_mem⟩ := hB
  obtain ⟨hD3, hwD, FD, hFD_card, hFD_mem⟩ := hD
  set I := B ∩ D
  let PG := (I ×ˢ I).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  let PGc := (I ×ˢ I).filter (fun p => p.1 < p.2 ∧ Gᶜ.Adj p.1 p.2)
  have hPG_le : PG.card ≤ FD.card := by
    have hinj : Set.InjOn (fun p : Fin n × Fin n => (s(p.1, p.2) : Sym2 (Fin n))) PG := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2.1
      have h2 := (Finset.mem_filter.mp hp₂).2.1
      obtain ⟨ha, hb⟩ := sym2_pair_lt_inj h1 h2 heq
      exact Prod.ext ha hb
    rw [← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card (fun e he => ?_)
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨habI, hlt, hadj⟩ := Finset.mem_filter.mp hp
    obtain ⟨haI, hbI⟩ := Finset.mem_product.mp habI
    exact hFD_mem a (Finset.mem_inter.mp haI).2 b (Finset.mem_inter.mp hbI).2
      (ne_of_lt hlt) (fun hc => hc.2 hadj)
  have hPGc_le : PGc.card ≤ FB.card := by
    have hinj : Set.InjOn (fun p : Fin n × Fin n => (s(p.1, p.2) : Sym2 (Fin n))) PGc := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2.1
      have h2 := (Finset.mem_filter.mp hp₂).2.1
      obtain ⟨ha, hb⟩ := sym2_pair_lt_inj h1 h2 heq
      exact Prod.ext ha hb
    rw [← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card (fun e he => ?_)
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨habI, hlt, hadjc⟩ := Finset.mem_filter.mp hp
    obtain ⟨haI, hbI⟩ := Finset.mem_product.mp habI
    exact hFB_mem a (Finset.mem_inter.mp haI).1 b (Finset.mem_inter.mp hbI).1
      (ne_of_lt hlt) hadjc.2
  have hsum := two_mul_edges_add_compl_eq G I
  change 2 * PG.card + 2 * PGc.card = I.card * (I.card - 1) at hsum
  omega

lemma cycle_inter_dense_bound {n k wD : ℕ} (G : SimpleGraph (Fin n))
    {B D : Finset (Fin n)} (f : Fin (k + 3) ↪ Fin n) (hB : Finset.univ.map f = B)
    (hadj : ∀ i : Fin (k + 3), G.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩))
    (hD : 3 ≤ D.card ∧ wD + 2 = D.card ∧ ∃ FD : Finset (Sym2 (Fin n)), FD.card + 3 ≤ D.card ∧
      ∀ u ∈ D, ∀ v ∈ D, u ≠ v → ¬ Gᶜ.Adj u v → s(u, v) ∈ FD) :
    2 * (B ∩ D).card + 1 ≤ (k + 3) + wD := by
  classical
  obtain ⟨hD3, hwD, FD, hFD_card, hFD_mem⟩ := hD
  let L := k + 3
  have hL3 : 3 ≤ L := by dsimp [L]; omega
  let shift : Fin L ↪ Fin L :=
    ⟨fun i => ⟨(i.1 + 1) % L, Nat.mod_lt _ (Nat.succ_pos _)⟩, by
      intro i₁ i₂ heq
      have hval : (i₁.1 + 1) % L = (i₂.1 + 1) % L := congrArg Fin.val heq
      have hi1 : i₁.1 < L := i₁.2
      have hi2 : i₂.1 < L := i₂.2
      by_cases c1 : i₁.1 + 1 < L <;> by_cases c2 : i₂.1 + 1 < L
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hval; exact Fin.ext (by omega)
      · have h2 : i₂.1 + 1 = L := by omega
        rw [Nat.mod_eq_of_lt c1, h2, Nat.mod_self] at hval; omega
      · have h1 : i₁.1 + 1 = L := by omega
        rw [h1, Nat.mod_self, Nat.mod_eq_of_lt c2] at hval; omega
      · exact Fin.ext (by omega)⟩
  let J : Finset (Fin L) := Finset.univ.filter (fun i => f i ∈ D)
  have hJmap : J.map f = B ∩ D := by
    ext x
    rw [← hB]
    simp only [J, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · rintro ⟨i, hiD, rfl⟩; exact ⟨⟨i, rfl⟩, hiD⟩
    · rintro ⟨⟨i, rfl⟩, hiD⟩; exact ⟨i, hiD, rfl⟩
  have hJcard : J.card = (B ∩ D).card := by rw [← hJmap, Finset.card_map]
  let Jc := J.filter (fun i => shift i ∈ J)
  let Je := J.filter (fun i => ¬ shift i ∈ J)
  have hJpart : Jc.card + Je.card = J.card :=
    card_filter_add_card_filter_not_eq J (fun i => shift i ∈ J)
  have hJe_sub : Je.map shift ⊆ (Finset.univ : Finset (Fin L)) \ J := by
    intro j hj
    obtain ⟨i, hiJe, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hiJe).2⟩
  have hJe_le : Je.card + J.card ≤ L := by
    have h1 := Finset.card_le_card hJe_sub
    rw [Finset.card_map] at h1
    have h2 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin L)) J
    rw [Finset.inter_eq_right.mpr (Finset.subset_univ J), Finset.card_fin] at h2
    omega
  have heMap_inj : Function.Injective (fun i : Fin L => (s(f i, f (shift i)) : Sym2 (Fin n))) := by
    intro i₁ i₂ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact f.injective h1
    · exfalso
      have hi12 : i₁ = shift i₂ := f.injective h1
      have hi21 : shift i₁ = i₂ := f.injective h2
      have hss : shift (shift i₂) = i₂ := hi12 ▸ hi21
      have hv : ((i₂.1 + 1) % L + 1) % L = i₂.1 := congrArg Fin.val hss
      have hv2 : (i₂.1 + 2) % L = i₂.1 := by
        calc (i₂.1 + 2) % L = ((i₂.1 + 1) + 1) % L := by ring_nf
          _ = ((i₂.1 + 1) % L + 1) % L := (Nat.mod_add_mod _ _ _).symm
          _ = i₂.1 := hv
      have hi2_lt : i₂.1 < L := i₂.2
      by_cases hlt : i₂.1 + 2 < L
      · rw [Nat.mod_eq_of_lt hlt] at hv2; omega
      · have heqL : i₂.1 + 2 = (i₂.1 + 2 - L) + L := by omega
        rw [heqL, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv2
        omega
  have hJc_le : Jc.card ≤ FD.card := by
    rw [← Finset.card_image_of_injective Jc heMap_inj]
    refine Finset.card_le_card (fun e he => ?_)
    obtain ⟨i, hiJc, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hiJ, hsiJ⟩ := Finset.mem_filter.mp hiJc
    have hfiD : f i ∈ D := (Finset.mem_filter.mp hiJ).2
    have hfsiD : f (shift i) ∈ D := (Finset.mem_filter.mp hsiJ).2
    have hadji : G.Adj (f i) (f (shift i)) := hadj i
    exact hFD_mem (f i) hfiD (f (shift i)) hfsiD (G.ne_of_adj hadji) (fun hc => hc.2 hadji)
  omega

/- ============================================================================
   SECTION 4: Ore's Theorem & Girth-≥-5 Complement Theorem
   ============================================================================ -/

lemma ore_path_close_to_cycle {m ℓ : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (hℓ2 : 2 ≤ ℓ) (hore : ∀ u v : Fin m, u ≠ v → ¬ H.Adj u v →
      m ≤ (Finset.univ.filter (H.Adj u)).card + (Finset.univ.filter (H.Adj v)).card)
    (p : Fin (ℓ + 1) ↪ Fin m) (hpAdj : ∀ i : Fin ℓ, H.Adj (p i.castSucc) (p i.succ))
    (h0_sub : Finset.univ.filter (H.Adj (p ⟨0, Nat.succ_pos _⟩)) ⊆ Finset.univ.map p)
    (hlast_sub : Finset.univ.filter (H.Adj (p (Fin.last ℓ))) ⊆ Finset.univ.map p) :
    ∃ g : Fin (ℓ + 1) ↪ Fin m, Finset.univ.map g = Finset.univ.map p ∧
      ∀ i : Fin (ℓ + 1), H.Adj (g i) (g ⟨(i.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  classical
  let p0 := p ⟨0, Nat.succ_pos _⟩
  let plast := p (Fin.last ℓ)
  by_cases hadj_end : H.Adj plast p0
  · refine ⟨p, rfl, fun i => ?_⟩
    by_cases hi : i.1 < ℓ
    · have hmod : (i.1 + 1) % (ℓ + 1) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : p i = p (⟨i.1, hi⟩ : Fin ℓ).castSucc := rfl
      have h2 : p ⟨(i.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ =
          p (⟨i.1, hi⟩ : Fin ℓ).succ := congrArg p (Fin.ext hmod)
      rw [h1, h2]; exact hpAdj ⟨i.1, hi⟩
    · have hieq : i = Fin.last ℓ := Fin.ext (by simp only [Fin.val_last]; have := i.2; omega)
      have hmod : (i.1 + 1) % (ℓ + 1) = 0 := by
        have : i.1 + 1 = ℓ + 1 := by have := i.2; omega
        rw [this, Nat.mod_self]
      have h2 : p ⟨(i.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ = p0 :=
        congrArg p (Fin.ext hmod)
      rw [h2, hieq]; exact hadj_end
  · have h0_ne_last : p0 ≠ plast := fun h => by
      have hv := congrArg Fin.val (p.injective h)
      simp only [Fin.val_last] at hv; omega
    have hn0_last : ¬ H.Adj p0 plast := fun h => hadj_end h.symm
    have hdeg_sum := hore p0 plast h0_ne_last hn0_last
    have hm_ge : ℓ + 1 ≤ m := by
      simpa using Fintype.card_le_of_injective p p.injective
    let I0 := (Finset.range ℓ).filter (fun i =>
      if hi : i < ℓ then H.Adj p0 (p ⟨i + 1, by omega⟩) else False)
    let I1 := (Finset.range ℓ).filter (fun i =>
      if hi : i < ℓ then H.Adj plast (p ⟨i, by omega⟩) else False)
    have hdeg0_le : (Finset.univ.filter (H.Adj p0)).card ≤ I0.card := by
      refine Finset.card_le_card_of_injOn
        (fun x => if hx : x ∈ Finset.univ.map p then (Classical.choose (Finset.mem_map.mp hx)).1 - 1 else 0)
        (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_)
      · dsimp only
        have hx_map : x ∈ Finset.univ.map p := h0_sub hx
        have hxp : H.Adj p0 x := (Finset.mem_filter.mp hx).2
        set j := Classical.choose (Finset.mem_map.mp hx_map)
        have hj_eq : p j = x := (Classical.choose_spec (Finset.mem_map.mp hx_map)).2
        have hj_ne0 : j.1 ≠ 0 := by
          intro h0
          have : p j = p0 := congrArg p (Fin.ext h0)
          exact H.ne_of_adj hxp (hj_eq.symm.trans this).symm
        have hj_sub_lt : j.1 - 1 < ℓ := by have := j.2; omega
        rw [dif_pos hx_map]
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_sub_lt, ?_⟩
        rw [dif_pos hj_sub_lt]
        have hidx : (⟨j.1 - 1 + 1, by omega⟩ : Fin (ℓ + 1)) = j := Fin.ext (by dsimp; omega)
        rw [hidx, hj_eq]; exact hxp
      · dsimp only at heq
        have hx1_map : x₁ ∈ Finset.univ.map p := h0_sub hx₁
        have hx2_map : x₂ ∈ Finset.univ.map p := h0_sub hx₂
        rw [dif_pos hx1_map, dif_pos hx2_map] at heq
        set j₁ := Classical.choose (Finset.mem_map.mp hx1_map)
        set j₂ := Classical.choose (Finset.mem_map.mp hx2_map)
        have hj1_eq : p j₁ = x₁ := (Classical.choose_spec (Finset.mem_map.mp hx1_map)).2
        have hj2_eq : p j₂ = x₂ := (Classical.choose_spec (Finset.mem_map.mp hx2_map)).2
        have hj1_ne0 : j₁.1 ≠ 0 := fun h0 =>
          H.ne_of_adj (Finset.mem_filter.mp hx₁).2 ((congrArg p (Fin.ext h0)).symm.trans hj1_eq)
        have hj2_ne0 : j₂.1 ≠ 0 := fun h0 =>
          H.ne_of_adj (Finset.mem_filter.mp hx₂).2 ((congrArg p (Fin.ext h0)).symm.trans hj2_eq)
        have hj_eq : j₁ = j₂ := Fin.ext (by omega)
        exact hj1_eq.symm.trans ((congrArg p hj_eq).trans hj2_eq)
    have hdeg1_le : (Finset.univ.filter (H.Adj plast)).card ≤ I1.card := by
      refine Finset.card_le_card_of_injOn
        (fun x => if hx : x ∈ Finset.univ.map p then (Classical.choose (Finset.mem_map.mp hx)).1 else 0)
        (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_)
      · dsimp only
        have hx_map : x ∈ Finset.univ.map p := hlast_sub hx
        have hxp : H.Adj plast x := (Finset.mem_filter.mp hx).2
        set j := Classical.choose (Finset.mem_map.mp hx_map)
        have hj_eq : p j = x := (Classical.choose_spec (Finset.mem_map.mp hx_map)).2
        have hj_lt : j.1 < ℓ := by
          have := j.2
          by_contra hge
          have hj_last : j = Fin.last ℓ := Fin.ext (by simp only [Fin.val_last]; omega)
          exact H.ne_of_adj hxp ((congrArg p hj_last).symm.trans hj_eq)
        rw [dif_pos hx_map]
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, ?_⟩
        rw [dif_pos hj_lt]
        have hidx : (⟨j.1, by omega⟩ : Fin (ℓ + 1)) = j := Fin.ext rfl
        rw [hidx, hj_eq]; exact hxp
      · dsimp only at heq
        have hx1_map : x₁ ∈ Finset.univ.map p := hlast_sub hx₁
        have hx2_map : x₂ ∈ Finset.univ.map p := hlast_sub hx₂
        rw [dif_pos hx1_map, dif_pos hx2_map] at heq
        set j₁ := Classical.choose (Finset.mem_map.mp hx1_map)
        set j₂ := Classical.choose (Finset.mem_map.mp hx2_map)
        have hj1_eq : p j₁ = x₁ := (Classical.choose_spec (Finset.mem_map.mp hx1_map)).2
        have hj2_eq : p j₂ = x₂ := (Classical.choose_spec (Finset.mem_map.mp hx2_map)).2
        exact hj1_eq.symm.trans ((congrArg p (Fin.ext heq)).trans hj2_eq)
    have hunion_le : (I0 ∪ I1).card ≤ ℓ := by
      calc (I0 ∪ I1).card ≤ (Finset.range ℓ).card :=
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        _ = ℓ := Finset.card_range ℓ
    have hinter_pos : 0 < (I0 ∩ I1).card := by
      have hcard_ui := Finset.card_union_add_card_inter I0 I1
      omega
    obtain ⟨i₀, hi₀_mem⟩ := Finset.card_pos.mp hinter_pos
    obtain ⟨hi0_I0, hi0_I1⟩ := Finset.mem_inter.mp hi₀_mem
    have hi0_lt : i₀ < ℓ := Finset.mem_range.mp (Finset.mem_filter.mp hi0_I0).1
    have hadj0 : H.Adj p0 (p ⟨i₀ + 1, by omega⟩) := by
      have h := (Finset.mem_filter.mp hi0_I0).2; rwa [dif_pos hi0_lt] at h
    have hadj1 : H.Adj plast (p ⟨i₀, by omega⟩) := by
      have h := (Finset.mem_filter.mp hi0_I1).2; rwa [dif_pos hi0_lt] at h
    let revMap : Fin (ℓ + 1) ↪ Fin (ℓ + 1) :=
      ⟨fun j => if j.1 ≤ i₀ then ⟨i₀ - j.1, by omega⟩ else j, by
        intro j₁ j₂ heq
        dsimp at heq
        split_ifs at heq with c1 c2 c2
        · have hv := Fin.mk.inj heq; exact Fin.ext (by omega)
        · have hv := Fin.mk.inj heq; omega
        · have hv := Fin.mk.inj heq; omega
        · exact heq⟩
    have hrev_bij : Finset.univ.map revMap = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_map, Finset.card_fin, Fintype.card_fin]
    refine ⟨revMap.trans p, ?_, fun j => ?_⟩
    · rw [← Finset.map_map, hrev_bij]
    · change H.Adj (p (revMap j)) (p (revMap ⟨(j.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩))
      by_cases hj1 : j.1 < i₀
      · have hj_le : j.1 ≤ i₀ := by omega
        have hj1_le : j.1 + 1 ≤ i₀ := by omega
        have hmod : (j.1 + 1) % (ℓ + 1) = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hr1 : revMap j = ⟨i₀ - j.1, by omega⟩ := dif_pos hj_le
        have hr2 : revMap ⟨(j.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ =
            ⟨i₀ - (j.1 + 1), by omega⟩ := by
          have hidx : (⟨(j.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (ℓ + 1)) =
              ⟨j.1 + 1, by omega⟩ := Fin.ext hmod
          rw [hidx]; exact dif_pos hj1_le
        rw [hr1, hr2]
        have hstep := (hpAdj ⟨i₀ - (j.1 + 1), by omega⟩).symm
        have heq_idx : (⟨i₀ - (j.1 + 1), by omega⟩ : Fin ℓ).succ = ⟨i₀ - j.1, by omega⟩ :=
          Fin.ext (by change i₀ - (j.1 + 1) + 1 = i₀ - j.1; omega)
        rwa [heq_idx] at hstep
      · by_cases hj2 : j.1 = i₀
        · have hj_le : j.1 ≤ i₀ := by omega
          have hmod : (j.1 + 1) % (ℓ + 1) = i₀ + 1 := by
            rw [hj2]; exact Nat.mod_eq_of_lt (by omega)
          have hr1 : revMap j = ⟨0, Nat.succ_pos _⟩ :=
            (dif_pos hj_le).trans (Fin.ext (by dsimp; omega))
          have hr2 : revMap ⟨(j.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ =
              ⟨i₀ + 1, by omega⟩ := by
            have hidx : (⟨(j.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (ℓ + 1)) =
                ⟨i₀ + 1, by omega⟩ := Fin.ext hmod
            rw [hidx]
            exact dif_neg (show ¬ ((⟨i₀ + 1, by omega⟩ : Fin (ℓ + 1)).1 ≤ i₀) by dsimp; omega)
          rw [hr1, hr2]; exact hadj0
        · by_cases hj3 : j.1 < ℓ
          · have hnj_le : ¬ (j.1 ≤ i₀) := by omega
            have hnj1_le : ¬ ((⟨j.1 + 1, by omega⟩ : Fin (ℓ + 1)).1 ≤ i₀) := by dsimp; omega
            have hmod : (j.1 + 1) % (ℓ + 1) = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
            have hr1 : revMap j = (⟨j.1, hj3⟩ : Fin ℓ).castSucc := dif_neg hnj_le
            have hr2 : revMap ⟨(j.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ =
                (⟨j.1, hj3⟩ : Fin ℓ).succ := by
              have hidx : (⟨(j.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (ℓ + 1)) =
                  ⟨j.1 + 1, by omega⟩ := Fin.ext hmod
              rw [hidx]; exact dif_neg hnj1_le
            rw [hr1, hr2]; exact hpAdj ⟨j.1, hj3⟩
          · have hj_last : j.1 = ℓ := by have := j.2; omega
            have hnj_le : ¬ (j.1 ≤ i₀) := by omega
            have hmod : (j.1 + 1) % (ℓ + 1) = 0 := by
              rw [hj_last, Nat.mod_self]
            have hr1 : revMap j = Fin.last ℓ :=
              (dif_neg hnj_le).trans (Fin.ext (by simp only [Fin.val_last]; exact hj_last))
            have hr2 : revMap ⟨(j.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ =
                ⟨i₀, by omega⟩ := by
              have hidx : (⟨(j.1 + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (ℓ + 1)) =
                  ⟨0, Nat.succ_pos _⟩ := Fin.ext hmod
              rw [hidx]
              apply Fin.ext
              change (if (0 : ℕ) ≤ i₀ then (⟨i₀ - 0, by omega⟩ : Fin (ℓ + 1)) else ⟨0, Nat.succ_pos _⟩).1 = i₀
              rw [if_pos (Nat.zero_le i₀)]
              rfl
            rw [hr1, hr2]; exact hadj1

lemma exists_ham_cycle_of_ore {m : ℕ} (hm : 3 ≤ m) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (hore : ∀ u v : Fin m, u ≠ v → ¬ H.Adj u v →
      m ≤ (Finset.univ.filter (H.Adj u)).card + (Finset.univ.filter (H.Adj v)).card) :
    ∃ g : Fin m ↪ Fin m, Finset.univ.map g = Finset.univ ∧
      ∀ i : Fin m, H.Adj (g i) (g ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
  classical
  have hex_path : ∀ ℓ : ℕ, ℓ < m → ∃ p : Fin (ℓ + 1) ↪ Fin m,
      ∀ i : Fin ℓ, H.Adj (p i.castSucc) (p i.succ) := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro _
      exact ⟨⟨fun _ => ⟨0, by omega⟩, fun i j _ => Fin.ext (by omega)⟩, fun i => Fin.elim0 i⟩
    | succ ℓ ih =>
      intro hℓ_lt
      obtain ⟨p, hpAdj⟩ := ih (by omega)
      by_contra hno_ext
      have hno_out_last : ∀ w : Fin m, w ∉ Finset.univ.map p → ¬ H.Adj (p (Fin.last ℓ)) w := by
        intro w hw hadjw
        let q : Fin (ℓ + 2) ↪ Fin m :=
          ⟨fun i => if hi : i.1 < ℓ + 1 then p ⟨i.1, hi⟩ else w, by
            intro i₁ i₂ heq
            dsimp at heq
            split_ifs at heq with h1 h2 h2
            · exact Fin.ext (Fin.mk.inj (p.injective heq))
            · exfalso; exact hw (heq ▸ Finset.mem_map_of_mem p (Finset.mem_univ _))
            · exfalso; exact hw (heq.symm ▸ Finset.mem_map_of_mem p (Finset.mem_univ _))
            · have := i₁.2; have := i₂.2; exact Fin.ext (by omega)⟩
        refine hno_ext ⟨q, fun i => ?_⟩
        by_cases hi : i.1 < ℓ
        · have hi1 : i.1 < ℓ + 1 := by omega
          have hi2 : i.1 + 1 < ℓ + 1 := by omega
          have hq1 : q i.castSucc = p ⟨i.1, hi1⟩ := dif_pos hi1
          have hq2 : q i.succ = p ⟨i.1 + 1, hi2⟩ := dif_pos hi2
          rw [hq1, hq2]; exact hpAdj ⟨i.1, hi⟩
        · have hieq : i.1 = ℓ := by have := i.2; omega
          have hi1 : i.1 < ℓ + 1 := by omega
          have hi2 : ¬ (i.1 + 1 < ℓ + 1) := by omega
          have hq1 : q i.castSucc = p (Fin.last ℓ) :=
            (dif_pos hi1).trans (congrArg p (Fin.ext hieq))
          have hq2 : q i.succ = w := dif_neg hi2
          rw [hq1, hq2]; exact hadjw
      have hno_out_zero : ∀ w : Fin m, w ∉ Finset.univ.map p →
          ¬ H.Adj (p ⟨0, Nat.succ_pos _⟩) w := by
        intro w hw hadjw
        let q : Fin (ℓ + 2) ↪ Fin m :=
          ⟨fun i => if hi : i.1 = 0 then w else p ⟨i.1 - 1, by have := i.2; omega⟩, by
            intro i₁ i₂ heq
            dsimp at heq
            split_ifs at heq with h1 h2 h2
            · exact Fin.ext (by omega)
            · exfalso; exact hw (heq.symm ▸ Finset.mem_map_of_mem p (Finset.mem_univ _))
            · exfalso; exact hw (heq ▸ Finset.mem_map_of_mem p (Finset.mem_univ _))
            · have hv := Fin.mk.inj (p.injective heq); exact Fin.ext (by omega)⟩
        refine hno_ext ⟨q, fun i => ?_⟩
        by_cases hi0 : i.1 = 0
        · have hq1 : q i.castSucc = w := dif_pos hi0
          have hq2_step : q i.succ = p ⟨i.succ.1 - 1, by have := i.succ.2; omega⟩ := rfl
          have hq2 : q i.succ = p ⟨0, Nat.succ_pos _⟩ :=
            hq2_step.trans (congrArg p (Fin.ext (by change i.1 + 1 - 1 = 0; omega)))
          rw [hq1, hq2]; exact hadjw.symm
        · have hq1 : q i.castSucc = (p (⟨i.1 - 1, by have := i.2; omega⟩ : Fin ℓ).castSucc) :=
            dif_neg (show ¬ (i.castSucc.1 = 0) from hi0)
          have hq2_step : q i.succ = p ⟨i.succ.1 - 1, by have := i.succ.2; omega⟩ := rfl
          have hq2 : q i.succ = (p (⟨i.1 - 1, by have := i.2; omega⟩ : Fin ℓ).succ) :=
            hq2_step.trans (congrArg p (Fin.ext (by change i.1 + 1 - 1 = i.1 - 1 + 1; omega)))
          rw [hq1, hq2]
          exact hpAdj ⟨i.1 - 1, by have := i.2; omega⟩
      have hex_out : ∃ w : Fin m, w ∉ Finset.univ.map p := by
        have hlt_card : (Finset.univ.map p).card < (Finset.univ : Finset (Fin m)).card := by
          rw [Finset.card_map, Finset.card_fin, Finset.card_fin]; omega
        exact Finset.exists_mem_notMem_of_card_lt_card hlt_card |> fun ⟨w, _, hw⟩ => ⟨w, hw⟩
      obtain ⟨w₀, hw₀⟩ := hex_out
      rcases ℓ with _ | ℓ'
      · have hp0_empty : Finset.univ.filter (H.Adj (p ⟨0, Nat.succ_pos _⟩)) = ∅ := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hadj
          by_cases hzp : z ∈ Finset.univ.map p
          · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hzp
            have hj0 : j = ⟨0, Nat.succ_pos _⟩ := Fin.ext (by have := j.2; omega)
            rw [hj0] at hadj
            exact H.ne_of_adj hadj rfl
          · exact hno_out_zero z hzp hadj
        have hp0w_ne : p ⟨0, Nat.succ_pos _⟩ ≠ w₀ := fun h =>
          hw₀ (h ▸ Finset.mem_map_of_mem p (Finset.mem_univ _))
        have hdeg_sum := hore _ w₀ hp0w_ne (hno_out_zero w₀ hw₀)
        rw [hp0_empty, Finset.card_empty, Nat.zero_add] at hdeg_sum
        have hw_sub : Finset.univ.filter (H.Adj w₀) ⊆ (Finset.univ : Finset (Fin m)).erase w₀ := by
          intro z hz
          exact Finset.mem_erase.mpr ⟨(H.ne_of_adj (Finset.mem_filter.mp hz).2).symm, Finset.mem_univ z⟩
        have hw_le : (Finset.univ.filter (H.Adj w₀)).card ≤ m - 1 := by
          calc (Finset.univ.filter (H.Adj w₀)).card
              ≤ ((Finset.univ : Finset (Fin m)).erase w₀).card := Finset.card_le_card hw_sub
            _ = m - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_fin]
        omega
      · rcases ℓ' with _ | ℓ''
        · have h0_le1 : (Finset.univ.filter (H.Adj (p ⟨0, Nat.succ_pos _⟩))).card ≤ 1 := by
            have hsub : Finset.univ.filter (H.Adj (p ⟨0, Nat.succ_pos _⟩)) ⊆ {p ⟨1, by omega⟩} := by
              intro z hz
              have hadj := (Finset.mem_filter.mp hz).2
              by_cases hzp : z ∈ Finset.univ.map p
              · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hzp
                have hj : j.1 = 0 ∨ j.1 = 1 := by have := j.2; omega
                rcases hj with hj0 | hj1
                · exfalso; exact H.ne_of_adj hadj (congrArg p (Fin.ext hj0)).symm
                · exact Finset.mem_singleton.mpr (congrArg p (Fin.ext hj1))
              · exfalso; exact hno_out_zero z hzp hadj
            exact (Finset.card_le_card hsub).trans (by simp)
          have hw_le : (Finset.univ.filter (H.Adj w₀)).card ≤ m - 3 := by
            have hsub : Finset.univ.filter (H.Adj w₀) ⊆
                (((Finset.univ : Finset (Fin m)).erase w₀).erase (p ⟨0, Nat.succ_pos _⟩)).erase
                  (p ⟨1, by omega⟩) := by
              intro z hz
              have hadj := (Finset.mem_filter.mp hz).2
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ z⟩⟩⟩
              · rintro rfl; exact hno_out_last w₀ hw₀ hadj.symm
              · rintro rfl; exact hno_out_zero w₀ hw₀ hadj.symm
              · exact (H.ne_of_adj hadj).symm
            have hne0w : p ⟨0, Nat.succ_pos _⟩ ≠ w₀ := fun h =>
              hw₀ (h ▸ Finset.mem_map_of_mem p (Finset.mem_univ _))
            have hne1w : p ⟨1, by omega⟩ ≠ w₀ := fun h =>
              hw₀ (h ▸ Finset.mem_map_of_mem p (Finset.mem_univ _))
            have hne10 : p ⟨1, by omega⟩ ≠ p ⟨0, Nat.succ_pos _⟩ := fun h => by
              have := Fin.mk.inj (p.injective h); omega
            calc (Finset.univ.filter (H.Adj w₀)).card
                ≤ ((((Finset.univ : Finset (Fin m)).erase w₀).erase (p ⟨0, Nat.succ_pos _⟩)).erase
                    (p ⟨1, by omega⟩)).card := Finset.card_le_card hsub
              _ = m - 3 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne10, Finset.mem_erase.mpr ⟨hne1w, Finset.mem_univ _⟩⟩),
                      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne0w, Finset.mem_univ _⟩),
                      Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_fin]
                  omega
          have hp0w_ne : p ⟨0, Nat.succ_pos _⟩ ≠ w₀ := fun h =>
            hw₀ (h ▸ Finset.mem_map_of_mem p (Finset.mem_univ _))
          have hdeg_sum := hore _ w₀ hp0w_ne (hno_out_zero w₀ hw₀)
          omega
        · let L := (ℓ'' + 2) + 1
          have hL3 : 3 ≤ L := by dsimp [L]; omega
          have h0_sub : Finset.univ.filter (H.Adj (p ⟨0, Nat.succ_pos _⟩)) ⊆ Finset.univ.map p := by
            intro z hz
            by_contra hnz
            exact hno_out_zero z hnz (Finset.mem_filter.mp hz).2
          have hlast_sub : Finset.univ.filter (H.Adj (p (Fin.last (ℓ'' + 2)))) ⊆ Finset.univ.map p := by
            intro z hz
            by_contra hnz
            exact hno_out_last z hnz (Finset.mem_filter.mp hz).2
          obtain ⟨g, hg_map, hg_cyc⟩ :=
            ore_path_close_to_cycle H (by omega : 2 ≤ ℓ'' + 2) hore p hpAdj h0_sub hlast_sub
          have hw₀_ng : w₀ ∉ Finset.univ.map g := hg_map.symm ▸ hw₀
          by_cases hex_cross : ∃ (r : Fin L) (w : Fin m), w ∉ Finset.univ.map g ∧ H.Adj (g r) w
          · obtain ⟨r, w, hw_ng, hrw⟩ := hex_cross
            obtain ⟨g', hg'_map, hg'_eq, hg'_adj⟩ :=
              rotate_cycle_emb hL3 H g (r.1 + 1) hg_cyc
            have hg'_last : g' ⟨L - 1, by omega⟩ = g r := by
              rw [hg'_eq]; congr 1; apply Fin.ext; dsimp only
              have hr_lt : r.1 < L := r.2
              have h1 : L - 1 + (r.1 + 1) = r.1 + L := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
            have hw_ng' : w ∉ Finset.univ.map g' := hg'_map.symm ▸ hw_ng
            let q : Fin (L + 1) ↪ Fin m :=
              ⟨fun i => if hi : i.1 < L then g' ⟨i.1, hi⟩ else w, by
                intro i₁ i₂ heq
                dsimp at heq
                split_ifs at heq with h1 h2 h2
                · exact Fin.ext (Fin.mk.inj (g'.injective heq))
                · exfalso; exact hw_ng' (heq ▸ Finset.mem_map_of_mem g' (Finset.mem_univ _))
                · exfalso; exact hw_ng' (heq.symm ▸ Finset.mem_map_of_mem g' (Finset.mem_univ _))
                · have := i₁.2; have := i₂.2; exact Fin.ext (by omega)⟩
            refine hno_ext ⟨q, fun i => ?_⟩
            by_cases hi : i.1 + 1 < L
            · have hiL : i.1 < L := by omega
              have hq1 : q i.castSucc = g' ⟨i.1, hiL⟩ := dif_pos hiL
              have hq2 : q i.succ = g' ⟨i.1 + 1, hi⟩ := dif_pos hi
              rw [hq1, hq2]
              have hst := hg'_adj ⟨i.1, hiL⟩
              have hmod : (⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨i.1 + 1, hi⟩ :=
                Fin.ext (Nat.mod_eq_of_lt hi)
              rwa [hmod] at hst
            · have hieq : i.1 = L - 1 := by have := i.2; omega
              have hiL : i.1 < L := by omega
              have hni2 : ¬ (i.1 + 1 < L) := by omega
              have hq1 : q i.castSucc = g r :=
                (dif_pos hiL).trans ((congrArg g' (Fin.ext hieq)).trans hg'_last)
              have hq2 : q i.succ = w := dif_neg hni2
              rw [hq1, hq2]; exact hrw
          · push Not at hex_cross
            let g0 := g ⟨0, by omega⟩
            have hg0w_ne : g0 ≠ w₀ := fun h =>
              hw₀_ng (h ▸ Finset.mem_map_of_mem g (Finset.mem_univ _))
            have hng0w : ¬ H.Adj g0 w₀ := hex_cross ⟨0, by omega⟩ w₀ hw₀_ng
            have hdeg_g0 : (Finset.univ.filter (H.Adj g0)).card ≤ L - 1 := by
              have hsub : Finset.univ.filter (H.Adj g0) ⊆ (Finset.univ.map g).erase g0 := by
                intro z hz
                have hadj := (Finset.mem_filter.mp hz).2
                refine Finset.mem_erase.mpr ⟨(H.ne_of_adj hadj).symm, ?_⟩
                by_contra hnz
                exact hex_cross ⟨0, by omega⟩ z hnz hadj
              calc (Finset.univ.filter (H.Adj g0)).card
                  ≤ ((Finset.univ.map g).erase g0).card := Finset.card_le_card hsub
                _ = L - 1 := by
                    rw [Finset.card_erase_of_mem (Finset.mem_map_of_mem g (Finset.mem_univ _)),
                        Finset.card_map, Finset.card_fin]
            have hdeg_w0 : (Finset.univ.filter (H.Adj w₀)).card ≤ m - L - 1 := by
              have hsub : Finset.univ.filter (H.Adj w₀) ⊆
                  ((Finset.univ : Finset (Fin m)) \ Finset.univ.map g).erase w₀ := by
                intro z hz
                have hadj := (Finset.mem_filter.mp hz).2
                refine Finset.mem_erase.mpr ⟨(H.ne_of_adj hadj).symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩⟩
                intro hzg
                obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hzg
                exact hex_cross r w₀ hw₀_ng hadj.symm
              have hsdiff_card : ((Finset.univ : Finset (Fin m)) \ Finset.univ.map g).card = m - L := by
                have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) (Finset.univ.map g)
                rw [Finset.inter_eq_right.mpr (Finset.subset_univ _), Finset.card_fin,
                    Finset.card_map, Finset.card_fin] at h1
                omega
              calc (Finset.univ.filter (H.Adj w₀)).card
                  ≤ (((Finset.univ : Finset (Fin m)) \ Finset.univ.map g).erase w₀).card :=
                      Finset.card_le_card hsub
                _ = m - L - 1 := by
                    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w₀, hw₀_ng⟩), hsdiff_card]
            have hdeg_sum := hore g0 w₀ hg0w_ne hng0w
            omega
  obtain ⟨p, hpAdj⟩ := hex_path (m - 1) (by omega)
  have hm_eq : m - 1 + 1 = m := by omega
  have hp_map_univ : Finset.univ.map p = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_map, Finset.card_fin, Fintype.card_fin]; omega
  obtain ⟨g, hg_map, hg_cyc⟩ := ore_path_close_to_cycle H (by omega : 2 ≤ m - 1) hore p hpAdj
    (by rw [hp_map_univ]; exact Finset.subset_univ _)
    (by rw [hp_map_univ]; exact Finset.subset_univ _)
  rw [hp_map_univ] at hg_map
  let castEmb : Fin m ↪ Fin (m - 1 + 1) :=
    ⟨fun i => ⟨i.1, by omega⟩, fun i₁ i₂ heq => Fin.ext (Fin.mk.inj heq)⟩
  have hcast_bij : Finset.univ.map castEmb = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_map, Finset.card_fin, Fintype.card_fin]; omega
  refine ⟨castEmb.trans g, ?_, fun i => ?_⟩
  · rw [← Finset.map_map, hcast_bij, hg_map]
  · have hmod_lt : (i.1 + 1) % m < m - 1 + 1 := by
      have : (i.1 + 1) % m < m := Nat.mod_lt _ (by omega)
      omega
    change H.Adj (g ⟨i.1, by omega⟩) (g ⟨(i.1 + 1) % m, hmod_lt⟩)
    have hst := hg_cyc ⟨i.1, by omega⟩
    have hmod_eq : (⟨(i.1 + 1) % (m - 1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (m - 1 + 1)) =
        ⟨(i.1 + 1) % m, hmod_lt⟩ := Fin.ext (by dsimp only; rw [hm_eq])
    rwa [hmod_eq] at hst

lemma hasSaving_of_ore {m : ℕ} (hm : 3 ≤ m) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (hore : ∀ u v : Fin m, u ≠ v → ¬ H.Adj u v →
      m ≤ (Finset.univ.filter (H.Adj u)).card + (Finset.univ.filter (H.Adj v)).card) :
    let IsElem (B : Finset (Fin m)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin m)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ H.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin m), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), H.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    ∃ L : List (Finset (Fin m) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, IsElem p.1 p.2) ∧ m / 2 ≤ (L.map Prod.snd).sum := by
  intro IsElem
  obtain ⟨g, hg_map, hg_cyc⟩ := exists_ham_cycle_of_ore hm H hore
  let k := m - 3
  have hk : k + 3 = m := by dsimp [k]; omega
  let castEmb : Fin (k + 3) ↪ Fin m :=
    ⟨fun i => ⟨i.1, by omega⟩, fun i₁ i₂ heq => Fin.ext (Fin.mk.inj heq)⟩
  have hcast_bij : Finset.univ.map castEmb = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_map, Finset.card_fin, Fintype.card_fin]; omega
  refine ⟨[(Finset.univ, m / 2)], List.pairwise_singleton _ _, ?_, by simp⟩
  intro p hp
  rw [List.mem_singleton] at hp
  subst hp
  refine Or.inr ⟨k, castEmb.trans g, ?_, by dsimp [k]; omega, fun i => ?_⟩
  · rw [← Finset.map_map, hcast_bij, hg_map]
  · have hmod_lt : (i.1 + 1) % (k + 3) < m := by
      have : (i.1 + 1) % (k + 3) < k + 3 := Nat.mod_lt _ (Nat.succ_pos _)
      omega
    change H.Adj (g ⟨i.1, by omega⟩) (g ⟨(i.1 + 1) % (k + 3), hmod_lt⟩)
    have hst := hg_cyc ⟨i.1, by omega⟩
    have hmod_eq : (⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
        ⟨(i.1 + 1) % (k + 3), hmod_lt⟩ := Fin.ext (by dsimp only; congr 1; exact hk.symm)
    rwa [hmod_eq] at hst

lemma isElem_of_clique {n : ℕ} {K : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    (hC3 : 3 ≤ C.card) (hclique : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → K.Adj x y) :
    (3 ≤ C.card ∧ (C.card - 2) + 2 = C.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ C.card ∧
      ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
    ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = C ∧ C.card - 2 = (k + 3) / 2 ∧
      ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩) :=
  Or.inl ⟨hC3, by omega, ∅, by simp; omega, fun x hx y hy hxy hn => absurd (hclique x hx y hy hxy) hn⟩

lemma hasSaving_of_isElem_univ {n : ℕ} {K : SimpleGraph (Fin n)} {B : Finset (Fin n)} {w s : ℕ} :
    let IsElem (D : Finset (Fin n)) (r : ℕ) : Prop :=
      (3 ≤ D.card ∧ r + 2 = D.card ∧ ∃ F : Finset (Sym2 (Fin n)), F.card + 3 ≤ D.card ∧
        ∀ u ∈ D, ∀ v ∈ D, u ≠ v → ¬ K.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin n), Finset.univ.map f = D ∧ r = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), K.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    IsElem B w → s ≤ w →
    ∃ L : List (Finset (Fin n) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, IsElem p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum := by
  intro IsElem h hle
  exact hasSavingOn_univ_iff.mp (hasSavingOn_le_of_le hle (hasSavingOn_single (Finset.subset_univ B) h))

lemma hasSaving_ham_of_z_u_B_A_v {m : ℕ} (hm : 5 ≤ m) (H : SimpleGraph (Fin m))
    (z u v : Fin m) (A B : Finset (Fin m))
    (hzu : z ≠ u) (hzv : z ≠ v) (huv : u ≠ v)
    (hzA : z ∉ A) (hzB : z ∉ B) (huA : u ∉ A) (huB : u ∉ B) (hvA : v ∉ A) (hvB : v ∉ B)
    (hAB_disj : Disjoint A B)
    (hcard : A.card + B.card = m - 3)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hadj_zu : H.Adj z u) (hadj_vz : H.Adj v z)
    (hadj_uB : ∀ x ∈ B, H.Adj u x) (hadj_vA : ∀ x ∈ A, H.Adj v x)
    (hclique : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, x ≠ y → H.Adj x y) :
    let IsElem (D : Finset (Fin m)) (r : ℕ) : Prop :=
      (3 ≤ D.card ∧ r + 2 = D.card ∧ ∃ F : Finset (Sym2 (Fin m)), F.card + 3 ≤ D.card ∧
        ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ¬ H.Adj x y → s(x, y) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin m), Finset.univ.map f = D ∧ r = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), H.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    ∃ L : List (Finset (Fin m) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, IsElem p.1 p.2) ∧ m / 2 ≤ (L.map Prod.snd).sum := by
  classical
  intro IsElem
  let a := A.card
  let b := B.card
  have ha_pos : 1 ≤ a := Finset.Nonempty.card_pos hAne
  have hb_pos : 1 ≤ b := Finset.Nonempty.card_pos hBne
  have hab_eq : 2 + b + a = m - 1 := by dsimp [a, b]; omega
  let eB : Fin b ≃ {x : Fin m // x ∈ B} := B.equivFin.symm
  let eA : Fin a ≃ {x : Fin m // x ∈ A} := A.equivFin.symm
  let cycFun : Fin m → Fin m := fun i =>
    if i.1 = 0 then z
    else if i.1 = 1 then u
    else if hb_lt : i.1 < 2 + b then (eB ⟨i.1 - 2, by omega⟩).1
    else if ha_lt : i.1 < 2 + b + a then (eA ⟨i.1 - (2 + b), by omega⟩).1
    else v
  let tag : Fin m → ℕ := fun w =>
    if w = z then 0 else if w = u then 1 else if w ∈ B then 2 else if w ∈ A then 3 else 4
  have htag : ∀ i : Fin m,
      tag (cycFun i) =
        if i.1 = 0 then 0
        else if i.1 = 1 then 1
        else if i.1 < 2 + b then 2
        else if i.1 < 2 + b + a then 3
        else 4 := by
    intro i
    dsimp only [cycFun]
    split_ifs with h0 h1 hb_lt ha_lt
    · simp [tag]
    · simp [tag, hzu.symm]
    · have hwB : (eB ⟨i.1 - 2, by omega⟩).1 ∈ B := (eB _).2
      have hne_z : (eB ⟨i.1 - 2, by omega⟩).1 ≠ z := fun h => hzB (h ▸ hwB)
      have hne_u : (eB ⟨i.1 - 2, by omega⟩).1 ≠ u := fun h => huB (h ▸ hwB)
      simp [tag, hne_z, hne_u, hwB]
    · have hwA : (eA ⟨i.1 - (2 + b), by omega⟩).1 ∈ A := (eA _).2
      have hne_z : (eA ⟨i.1 - (2 + b), by omega⟩).1 ≠ z := fun h => hzA (h ▸ hwA)
      have hne_u : (eA ⟨i.1 - (2 + b), by omega⟩).1 ≠ u := fun h => huA (h ▸ hwA)
      have hnotB : (eA ⟨i.1 - (2 + b), by omega⟩).1 ∉ B := Finset.disjoint_left.mp hAB_disj hwA
      simp [tag, hne_z, hne_u, hnotB, hwA]
    · simp [tag, hzv.symm, huv.symm, hvB, hvA]
  let cyc : Fin m ↪ Fin m := ⟨cycFun, by
    intro i₁ i₂ heq
    have ht : tag (cycFun i₁) = tag (cycFun i₂) := congrArg tag heq
    rw [htag i₁, htag i₂] at ht
    by_cases c10 : i₁.1 = 0 <;> by_cases c20 : i₂.1 = 0
    · exact Fin.ext (by omega)
    · rw [if_pos c10, if_neg c20] at ht; split_ifs at ht
    · rw [if_neg c10, if_pos c20] at ht; split_ifs at ht
    · rw [if_neg c10, if_neg c20] at ht
      by_cases c11 : i₁.1 = 1 <;> by_cases c21 : i₂.1 = 1
      · exact Fin.ext (by omega)
      · rw [if_pos c11, if_neg c21] at ht; split_ifs at ht <;> omega
      · rw [if_neg c11, if_pos c21] at ht; split_ifs at ht <;> omega
      · rw [if_neg c11, if_neg c21] at ht
        by_cases c1b : i₁.1 < 2 + b <;> by_cases c2b : i₂.1 < 2 + b
        · dsimp only [cycFun] at heq
          rw [if_neg c10, if_neg c11, dif_pos c1b, if_neg c20, if_neg c21, dif_pos c2b] at heq
          have hv := Fin.mk.inj (eB.injective (Subtype.ext heq))
          exact Fin.ext (by omega)
        · rw [if_pos c1b, if_neg c2b] at ht; split_ifs at ht <;> omega
        · rw [if_neg c1b, if_pos c2b] at ht; split_ifs at ht <;> omega
        · rw [if_neg c1b, if_neg c2b] at ht
          by_cases c1a : i₁.1 < 2 + b + a <;> by_cases c2a : i₂.1 < 2 + b + a
          · dsimp only [cycFun] at heq
            rw [if_neg c10, if_neg c11, dif_neg c1b, dif_pos c1a,
                if_neg c20, if_neg c21, dif_neg c2b, dif_pos c2a] at heq
            have hv := Fin.mk.inj (eA.injective (Subtype.ext heq))
            exact Fin.ext (by omega)
          · rw [if_pos c1a, if_neg c2a] at ht; omega
          · rw [if_neg c1a, if_pos c2a] at ht; omega
          · have := i₁.2; have := i₂.2; exact Fin.ext (by omega)⟩
  have hmem_AB : ∀ j : Fin m, 2 ≤ j.1 → j.1 < 2 + b + a → cyc j ∈ A ∪ B := by
    intro j hj2 hj_lt
    change cycFun j ∈ A ∪ B
    dsimp only [cycFun]
    rw [if_neg (by omega), if_neg (by omega)]
    by_cases hjb : j.1 < 2 + b
    · rw [dif_pos hjb]
      exact Finset.mem_union_right _ (eB _).2
    · rw [dif_neg hjb, dif_pos hj_lt]
      exact Finset.mem_union_left _ (eA _).2
  let k := m - 3
  have hk : k + 3 = m := by dsimp [k]; omega
  let castEmb : Fin (k + 3) ↪ Fin m :=
    ⟨fun i => ⟨i.1, by omega⟩, fun i₁ i₂ heq => Fin.ext (Fin.mk.inj heq)⟩
  refine hasSaving_of_isElem_univ (K := H) (B := Finset.univ.map (castEmb.trans cyc)) (w := m / 2)
    (Or.inr ⟨k, castEmb.trans cyc, rfl, by dsimp [k]; omega, fun i => ?_⟩) (le_refl _)
  have hi_lt : i.1 < m := by have := i.2; omega
  let i0 : Fin m := ⟨i.1, hi_lt⟩
  have hmod_lt : (i.1 + 1) % (k + 3) < m := by
    have : (i.1 + 1) % (k + 3) < k + 3 := Nat.mod_lt _ (Nat.succ_pos _)
    omega
  let i1 : Fin m := ⟨(i.1 + 1) % (k + 3), hmod_lt⟩
  change H.Adj (cyc i0) (cyc i1)
  by_cases hc0 : i.1 = 0
  · have hmod : (i.1 + 1) % (k + 3) = 1 := by rw [hc0]; exact Nat.mod_eq_of_lt (by omega)
    have h0 : cyc i0 = z := by change cycFun i0 = z; dsimp [cycFun, i0]; rw [if_pos hc0]
    have h1 : cyc i1 = u := by
      change cycFun i1 = u; dsimp [cycFun, i1]; rw [if_neg (by omega), if_pos hmod]
    rw [h0, h1]; exact hadj_zu
  · by_cases hc1 : i.1 = 1
    · have hmod : (i.1 + 1) % (k + 3) = 2 := by rw [hc1]; exact Nat.mod_eq_of_lt (by omega)
      have h0 : cyc i0 = u := by
        change cycFun i0 = u; dsimp [cycFun, i0]; rw [if_neg hc0, if_pos hc1]
      have h1_mem : cyc i1 ∈ B := by
        change cycFun i1 ∈ B; dsimp [cycFun, i1]
        rw [if_neg (by omega), if_neg (by omega), dif_pos (by omega)]
        exact (eB _).2
      rw [h0]; exact hadj_uB _ h1_mem
    · by_cases hcmid : i.1 + 1 < 2 + b + a
      · have hmod : (i.1 + 1) % (k + 3) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hmem0 : cyc i0 ∈ A ∪ B := hmem_AB i0 (by dsimp [i0]; omega) (by dsimp [i0]; omega)
        have hmem1 : cyc i1 ∈ A ∪ B := hmem_AB i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega)
        have hne01 : cyc i0 ≠ cyc i1 := fun h => by
          have hv := Fin.mk.inj (cyc.injective h)
          omega
        exact hclique _ hmem0 _ hmem1 hne01
      · by_cases hc_pen : i.1 = 2 + b + a - 1
        · have hmod : (i.1 + 1) % (k + 3) = m - 1 := by
            have : i.1 + 1 = m - 1 := by omega
            rw [this]; exact Nat.mod_eq_of_lt (by omega)
          have h0_mem : cyc i0 ∈ A := by
            change cycFun i0 ∈ A; dsimp [cycFun, i0]
            rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
            exact (eA _).2
          have h1 : cyc i1 = v := by
            change cycFun i1 = v; dsimp [cycFun, i1]
            rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          rw [h1]; exact (hadj_vA _ h0_mem).symm
        · have hc_last : i.1 = m - 1 := by omega
          have hmod : (i.1 + 1) % (k + 3) = 0 := by
            have : i.1 + 1 = k + 3 := by omega
            rw [this, Nat.mod_self]
          have h0 : cyc i0 = v := by
            change cycFun i0 = v; dsimp [cycFun, i0]
            rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          have h1 : cyc i1 = z := by
            change cycFun i1 = z; dsimp [cycFun, i1]; rw [if_pos hmod]
          rw [h0, h1]; exact hadj_vz

lemma hasSaving_of_compl_girth_ge_five {m : ℕ} (hm : 5 ≤ m) (H : SimpleGraph (Fin m))
    (hno_k3 : ∀ a b c : Fin m, Hᶜ.Adj a b → Hᶜ.Adj b c → ¬ Hᶜ.Adj c a)
    (hno_c4 : ∀ a b c d : Fin m, a ≠ c → b ≠ d →
      Hᶜ.Adj a b → Hᶜ.Adj b c → Hᶜ.Adj c d → ¬ Hᶜ.Adj d a) :
    let IsElem (B : Finset (Fin m)) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin m)), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ H.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin m), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), H.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    ∃ L : List (Finset (Fin m) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, IsElem p.1 p.2) ∧ (m - 1) / 2 ≤ (L.map Prod.snd).sum := by
  classical
  intro IsElem
  have hdisj_nc : ∀ u v : Fin m, Hᶜ.Adj u v →
      Disjoint (Finset.univ.filter (Hᶜ.Adj u)) (Finset.univ.filter (Hᶜ.Adj v)) := by
    intro u v huv
    rw [Finset.disjoint_left]
    intro w hwu hwv
    exact hno_k3 u v w huv (Finset.mem_filter.mp hwv).2 (Finset.mem_filter.mp hwu).2.symm
  have hdeg_compl : ∀ u : Fin m,
      (Finset.univ.filter (H.Adj u)).card + (Finset.univ.filter (Hᶜ.Adj u)).card = m - 1 := by
    intro u
    have h := deg_add_deg_compl_eq H (Finset.mem_univ u)
    rwa [Finset.card_fin] at h
  have hdeg_ge : ∀ u v : Fin m, u ≠ v → ¬ H.Adj u v →
      m - 2 ≤ (Finset.univ.filter (H.Adj u)).card + (Finset.univ.filter (H.Adj v)).card := by
    intro u v huv hnH
    have huv_c : Hᶜ.Adj u v := (H.compl_adj u v).mpr ⟨huv, hnH⟩
    have hdisj := hdisj_nc u v huv_c
    have hunion_le : (Finset.univ.filter (Hᶜ.Adj u) ∪ Finset.univ.filter (Hᶜ.Adj v)).card ≤ m := by
      calc (Finset.univ.filter (Hᶜ.Adj u) ∪ Finset.univ.filter (Hᶜ.Adj v)).card
          ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = m := Finset.card_fin m
    rw [Finset.card_union_of_disjoint hdisj] at hunion_le
    have hdu := hdeg_compl u
    have hdv := hdeg_compl v
    omega
  have hab_props : ∀ u v : Fin m, Hᶜ.Adj u v →
      let A := (Finset.univ.filter (Hᶜ.Adj u)).erase v
      let B := (Finset.univ.filter (Hᶜ.Adj v)).erase u
      Disjoint A B ∧
      (∀ b ∈ B, H.Adj u b) ∧ (∀ a ∈ A, H.Adj v a) ∧
      (∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, x ≠ y → H.Adj x y) := by
    intro u v huv_c
    dsimp only
    set A := (Finset.univ.filter (Hᶜ.Adj u)).erase v
    set B := (Finset.univ.filter (Hᶜ.Adj v)).erase u
    have hAB_disj : Disjoint A B :=
      Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) (hdisj_nc u v huv_c)
    have huB_adj : ∀ b ∈ B, H.Adj u b := by
      intro b hb
      obtain ⟨hbu, hvb⟩ := Finset.mem_erase.mp hb
      have hvb_c := (Finset.mem_filter.mp hvb).2
      by_contra hnub
      have hub_c : Hᶜ.Adj u b := (H.compl_adj u b).mpr ⟨hbu.symm, hnub⟩
      exact hno_k3 u v b huv_c hvb_c hub_c.symm
    have hvA_adj : ∀ a ∈ A, H.Adj v a := by
      intro a ha
      obtain ⟨hav, hua⟩ := Finset.mem_erase.mp ha
      have hua_c := (Finset.mem_filter.mp hua).2
      by_contra hnva
      have hva_c : Hᶜ.Adj v a := (H.compl_adj v a).mpr ⟨hav.symm, hnva⟩
      exact hno_k3 v u a huv_c.symm hua_c hva_c.symm
    refine ⟨hAB_disj, huB_adj, hvA_adj, fun x hx y hy hxy => ?_⟩
    by_contra hnxy
    have hxy_c : Hᶜ.Adj x y := (H.compl_adj x y).mpr ⟨hxy, hnxy⟩
    rcases Finset.mem_union.mp hx with hxA | hxB <;> rcases Finset.mem_union.mp hy with hyA | hyB
    · have hux := (Finset.mem_filter.mp (Finset.mem_erase.mp hxA).2).2
      have huy := (Finset.mem_filter.mp (Finset.mem_erase.mp hyA).2).2
      exact hno_k3 u x y hux hxy_c huy.symm
    · have hxv : x ≠ v := (Finset.mem_erase.mp hxA).1
      have huy : u ≠ y := (Finset.mem_erase.mp hyB).1.symm
      have hux := (Finset.mem_filter.mp (Finset.mem_erase.mp hxA).2).2
      have hvy := (Finset.mem_filter.mp (Finset.mem_erase.mp hyB).2).2
      exact hno_c4 x u v y hxv huy hux.symm huv_c hvy hxy_c.symm
    · have hyv : y ≠ v := (Finset.mem_erase.mp hyA).1
      have hux : u ≠ x := (Finset.mem_erase.mp hxB).1.symm
      have huy := (Finset.mem_filter.mp (Finset.mem_erase.mp hyA).2).2
      have hvx := (Finset.mem_filter.mp (Finset.mem_erase.mp hxB).2).2
      exact hno_c4 y u v x hyv hux huy.symm huv_c hvx hxy_c
    · have hvx := (Finset.mem_filter.mp (Finset.mem_erase.mp hxB).2).2
      have hvy := (Finset.mem_filter.mp (Finset.mem_erase.mp hyB).2).2
      exact hno_k3 v x y hvx hxy_c hvy.symm
  by_cases hore : ∀ u v : Fin m, u ≠ v → ¬ H.Adj u v →
      m ≤ (Finset.univ.filter (H.Adj u)).card + (Finset.univ.filter (H.Adj v)).card
  · exact hasSaving_le_of_le (by omega) (hasSaving_of_ore (by omega) H hore)
  · push Not at hore
    by_cases hex_m2 : ∃ u v : Fin m, u ≠ v ∧ ¬ H.Adj u v ∧
        (Finset.univ.filter (H.Adj u)).card + (Finset.univ.filter (H.Adj v)).card = m - 2
    · obtain ⟨u, v, huv, hnH, hsum_m2⟩ := hex_m2
      have huv_c : Hᶜ.Adj u v := (H.compl_adj u v).mpr ⟨huv, hnH⟩
      obtain ⟨hAB_disj, huB_adj, hvA_adj, hclique⟩ := hab_props u v huv_c
      set A := (Finset.univ.filter (Hᶜ.Adj u)).erase v
      set B := (Finset.univ.filter (Hᶜ.Adj v)).erase u
      have hv_mem : v ∈ Finset.univ.filter (Hᶜ.Adj u) := Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv_c⟩
      have hu_mem : u ∈ Finset.univ.filter (Hᶜ.Adj v) := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv_c.symm⟩
      have hAcard : A.card + 1 = (Finset.univ.filter (Hᶜ.Adj u)).card := Finset.card_erase_add_one hv_mem
      have hBcard : B.card + 1 = (Finset.univ.filter (Hᶜ.Adj v)).card := Finset.card_erase_add_one hu_mem
      have hdu := hdeg_compl u; have hdv := hdeg_compl v
      have hAB_card : (A ∪ B).card = m - 2 := by
        rw [Finset.card_union_of_disjoint hAB_disj]; omega
      by_cases hm6 : 6 ≤ m
      · exact hasSaving_of_isElem_univ (isElem_of_clique (by omega) hclique) (by omega)
      · have hm5 : m = 5 := by omega
        have hAB_sum : A.card + B.card = 3 := by
          have := Finset.card_union_of_disjoint hAB_disj; omega
        have hu_not_AB : u ∉ A ∪ B := by
          intro h
          rcases Finset.mem_union.mp h with huA | huB
          · exact Hᶜ.ne_of_adj (Finset.mem_filter.mp (Finset.mem_erase.mp huA).2).2 rfl
          · exact (Finset.mem_erase.mp huB).1 rfl
        have hv_not_AB : v ∉ A ∪ B := by
          intro h
          rcases Finset.mem_union.mp h with hvA | hvB
          · exact (Finset.mem_erase.mp hvA).1 rfl
          · exact Hᶜ.ne_of_adj (Finset.mem_filter.mp (Finset.mem_erase.mp hvB).2).2 rfl
        by_cases hAle1 : A.card ≤ 1
        · let D := insert u (A ∪ B)
          have hDcard : D.card = 4 := by rw [Finset.card_insert_of_notMem hu_not_AB, hAB_card, hm5]
          let F := A.image (fun a => s(u, a))
          have hFle : F.card ≤ 1 := Finset.card_image_le.trans hAle1
          refine hasSaving_of_isElem_univ (K := H) (B := D) (w := 2)
            (Or.inl ⟨by omega, by omega, F, by omega, fun x hx y hy hxy hnxy => ?_⟩) (by omega)
          rcases Finset.mem_insert.mp hx with rfl | hxAB
          · rcases Finset.mem_insert.mp hy with rfl | hyAB
            · exact absurd rfl hxy
            · rcases Finset.mem_union.mp hyAB with hyA | hyB
              · exact Finset.mem_image.mpr ⟨y, hyA, rfl⟩
              · exact absurd (huB_adj y hyB) hnxy
          · rcases Finset.mem_insert.mp hy with rfl | hyAB
            · rcases Finset.mem_union.mp hxAB with hxA | hxB
              · rw [Sym2.eq_swap]; exact Finset.mem_image.mpr ⟨x, hxA, rfl⟩
              · exact absurd (huB_adj x hxB).symm hnxy
            · exact absurd (hclique x hxAB y hyAB hxy) hnxy
        · have hBle1 : B.card ≤ 1 := by omega
          let D := insert v (A ∪ B)
          have hDcard : D.card = 4 := by rw [Finset.card_insert_of_notMem hv_not_AB, hAB_card, hm5]
          let F := B.image (fun b => s(v, b))
          have hFle : F.card ≤ 1 := Finset.card_image_le.trans hBle1
          refine hasSaving_of_isElem_univ (K := H) (B := D) (w := 2)
            (Or.inl ⟨by omega, by omega, F, by omega, fun x hx y hy hxy hnxy => ?_⟩) (by omega)
          rcases Finset.mem_insert.mp hx with rfl | hxAB
          · rcases Finset.mem_insert.mp hy with rfl | hyAB
            · exact absurd rfl hxy
            · rcases Finset.mem_union.mp hyAB with hyA | hyB
              · exact absurd (hvA_adj y hyA) hnxy
              · exact Finset.mem_image.mpr ⟨y, hyB, rfl⟩
          · rcases Finset.mem_insert.mp hy with rfl | hyAB
            · rcases Finset.mem_union.mp hxAB with hxA | hxB
              · exact absurd (hvA_adj x hxA).symm hnxy
              · rw [Sym2.eq_swap]; exact Finset.mem_image.mpr ⟨x, hxB, rfl⟩
            · exact absurd (hclique x hxAB y hyAB hxy) hnxy
    · push Not at hex_m2
      obtain ⟨u, v, huv, hnH, hlt_m⟩ := hore
      have hge_m2 := hdeg_ge u v huv hnH
      have hne_m2 := hex_m2 u v huv hnH
      have hsum_m1 : (Finset.univ.filter (H.Adj u)).card + (Finset.univ.filter (H.Adj v)).card = m - 1 := by omega
      have huv_c : Hᶜ.Adj u v := (H.compl_adj u v).mpr ⟨huv, hnH⟩
      obtain ⟨hAB_disj, huB_adj, hvA_adj, hclique⟩ := hab_props u v huv_c
      have hdu := hdeg_compl u; have hdv := hdeg_compl v
      set Nu := Finset.univ.filter (Hᶜ.Adj u)
      set Nv := Finset.univ.filter (Hᶜ.Adj v)
      set A := Nu.erase v
      set B := Nv.erase u
      have hv_mem : v ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv_c⟩
      have hu_mem : u ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv_c.symm⟩
      have hAcard : A.card + 1 = Nu.card := Finset.card_erase_add_one hv_mem
      have hBcard : B.card + 1 = Nv.card := Finset.card_erase_add_one hu_mem
      have hNuNv_sum : Nu.card + Nv.card = m - 1 := by omega
      have hNuNv_card : (Nu ∪ Nv).card = m - 1 := by
        rw [Finset.card_union_of_disjoint (hdisj_nc u v huv_c)]; exact hNuNv_sum
      have hex_z : ((Finset.univ : Finset (Fin m)) \ (Nu ∪ Nv)).Nonempty := by
        apply Finset.card_pos.mp
        have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) (Nu ∪ Nv)
        rw [Finset.inter_eq_right.mpr (Finset.subset_univ _), Finset.card_fin, hNuNv_card] at h1
        omega
      obtain ⟨z, hz_sdiff⟩ := hex_z
      have hz_not : z ∉ Nu ∪ Nv := (Finset.mem_sdiff.mp hz_sdiff).2
      have hzNu : z ∉ Nu := fun h => hz_not (Finset.mem_union_left _ h)
      have hzNv : z ∉ Nv := fun h => hz_not (Finset.mem_union_right _ h)
      have hzu : z ≠ u := fun h => hzNv (h ▸ hu_mem)
      have hzv : z ≠ v := fun h => hzNu (h ▸ hv_mem)
      have hadj_zu : H.Adj z u := by
        by_contra hn
        exact hzNu (Finset.mem_filter.mpr ⟨Finset.mem_univ z, (H.compl_adj u z).mpr ⟨hzu.symm, fun h => hn h.symm⟩⟩)
      have hadj_vz : H.Adj v z := by
        by_contra hn
        exact hzNv (Finset.mem_filter.mpr ⟨Finset.mem_univ z, (H.compl_adj v z).mpr ⟨hzv.symm, hn⟩⟩)
      have hzA : z ∉ A := fun h => hzNu (Finset.mem_of_mem_erase h)
      have hzB : z ∉ B := fun h => hzNv (Finset.mem_of_mem_erase h)
      have huA : u ∉ A := fun h => Hᶜ.ne_of_adj (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2 rfl
      have huB : u ∉ B := fun h => (Finset.mem_erase.mp h).1 rfl
      have hvA : v ∉ A := fun h => (Finset.mem_erase.mp h).1 rfl
      have hvB : v ∉ B := fun h => Hᶜ.ne_of_adj (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2 rfl
      have hAB_sum : A.card + B.card = m - 3 := by omega
      by_cases hAemp : A = ∅
      · have hB_eq : B.card = m - 3 := by rw [hAemp, Finset.card_empty, Nat.zero_add] at hAB_sum; exact hAB_sum
        have huB_clique : ∀ x ∈ insert u B, ∀ y ∈ insert u B, x ≠ y → H.Adj x y := by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hxB <;> rcases Finset.mem_insert.mp hy with rfl | hyB
          · exact absurd rfl hxy
          · exact huB_adj y hyB
          · exact (huB_adj x hxB).symm
          · exact hclique x (Finset.mem_union_right _ hxB) y (Finset.mem_union_right _ hyB) hxy
        by_cases hm6 : 6 ≤ m
        · have hins_card : (insert u B).card = m - 2 := by
            rw [Finset.card_insert_of_notMem huB, hB_eq]; omega
          exact hasSaving_of_isElem_univ (isElem_of_clique (by omega) huB_clique) (by omega)
        · have hm5 : m = 5 := by omega
          let D := insert z (insert u B)
          have hz_nin : z ∉ insert u B := by simp [hzu, hzB]
          have hDcard : D.card = 4 := by
            rw [Finset.card_insert_of_notMem hz_nin, Finset.card_insert_of_notMem huB, hB_eq, hm5]
          let Bbad := B.filter (fun b => ¬ H.Adj z b)
          have hBbad_le : Bbad.card ≤ 1 := by
            by_contra hgt1
            obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < Bbad.card)
            have hb1B := (Finset.mem_filter.mp hb₁).1
            have hb2B := (Finset.mem_filter.mp hb₂).1
            have hzb1_c : Hᶜ.Adj z b₁ := (H.compl_adj z b₁).mpr
              ⟨fun h => hzB (h ▸ hb1B), (Finset.mem_filter.mp hb₁).2⟩
            have hzb2_c : Hᶜ.Adj b₂ z := (H.compl_adj b₂ z).mpr
              ⟨fun h => hzB (h.symm ▸ hb2B), fun h => (Finset.mem_filter.mp hb₂).2 h.symm⟩
            have hvb1_c : Hᶜ.Adj b₁ v := (Finset.mem_filter.mp (Finset.mem_erase.mp hb1B).2).2.symm
            have hvb2_c : Hᶜ.Adj v b₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp hb2B).2).2
            exact hno_c4 z b₁ v b₂ hzv hb12 hzb1_c hvb1_c hvb2_c hzb2_c
          let F := Bbad.image (fun b => s(z, b))
          have hFle : F.card ≤ 1 := Finset.card_image_le.trans hBbad_le
          refine hasSaving_of_isElem_univ (K := H) (B := D) (w := 2)
            (Or.inl ⟨by omega, by omega, F, by omega, fun x hx y hy hxy hnxy => ?_⟩) (by omega)
          rcases Finset.mem_insert.mp hx with rfl | hxuB
          · rcases Finset.mem_insert.mp hy with rfl | hyuB
            · exact absurd rfl hxy
            · rcases Finset.mem_insert.mp hyuB with rfl | hyB
              · exact absurd hadj_zu hnxy
              · exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyB, hnxy⟩, rfl⟩
          · rcases Finset.mem_insert.mp hy with rfl | hyuB
            · rcases Finset.mem_insert.mp hxuB with rfl | hxB
              · exact absurd hadj_zu.symm hnxy
              · rw [Sym2.eq_swap]
                exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxB, fun h => hnxy h.symm⟩, rfl⟩
            · exact absurd (huB_clique x hxuB y hyuB hxy) hnxy
      · by_cases hBemp : B = ∅
        · have hA_eq : A.card = m - 3 := by rw [hBemp, Finset.card_empty, Nat.add_zero] at hAB_sum; exact hAB_sum
          have hvA_clique : ∀ x ∈ insert v A, ∀ y ∈ insert v A, x ≠ y → H.Adj x y := by
            intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hxA <;> rcases Finset.mem_insert.mp hy with rfl | hyA
            · exact absurd rfl hxy
            · exact hvA_adj y hyA
            · exact (hvA_adj x hxA).symm
            · exact hclique x (Finset.mem_union_left _ hxA) y (Finset.mem_union_left _ hyA) hxy
          by_cases hm6 : 6 ≤ m
          · have hins_card : (insert v A).card = m - 2 := by
              rw [Finset.card_insert_of_notMem hvA, hA_eq]; omega
            exact hasSaving_of_isElem_univ (isElem_of_clique (by omega) hvA_clique) (by omega)
          · have hm5 : m = 5 := by omega
            let D := insert z (insert v A)
            have hz_nin : z ∉ insert v A := by simp [hzv, hzA]
            have hDcard : D.card = 4 := by
              rw [Finset.card_insert_of_notMem hz_nin, Finset.card_insert_of_notMem hvA, hA_eq, hm5]
            let Abad := A.filter (fun a => ¬ H.Adj z a)
            have hAbad_le : Abad.card ≤ 1 := by
              by_contra hgt1
              obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < Abad.card)
              have ha1A := (Finset.mem_filter.mp ha₁).1
              have ha2A := (Finset.mem_filter.mp ha₂).1
              have hza1_c : Hᶜ.Adj z a₁ := (H.compl_adj z a₁).mpr
                ⟨fun h => hzA (h ▸ ha1A), (Finset.mem_filter.mp ha₁).2⟩
              have hza2_c : Hᶜ.Adj a₂ z := (H.compl_adj a₂ z).mpr
                ⟨fun h => hzA (h.symm ▸ ha2A), fun h => (Finset.mem_filter.mp ha₂).2 h.symm⟩
              have hua1_c : Hᶜ.Adj a₁ u := (Finset.mem_filter.mp (Finset.mem_erase.mp ha1A).2).2.symm
              have hua2_c : Hᶜ.Adj u a₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp ha2A).2).2
              exact hno_c4 z a₁ u a₂ hzu ha12 hza1_c hua1_c hua2_c hza2_c
            let F := Abad.image (fun a => s(z, a))
            have hFle : F.card ≤ 1 := Finset.card_image_le.trans hAbad_le
            refine hasSaving_of_isElem_univ (K := H) (B := D) (w := 2)
              (Or.inl ⟨by omega, by omega, F, by omega, fun x hx y hy hxy hnxy => ?_⟩) (by omega)
            rcases Finset.mem_insert.mp hx with rfl | hxvA
            · rcases Finset.mem_insert.mp hy with rfl | hyvA
              · exact absurd rfl hxy
              · rcases Finset.mem_insert.mp hyvA with rfl | hyA
                · exact absurd hadj_vz.symm hnxy
                · exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyA, hnxy⟩, rfl⟩
            · rcases Finset.mem_insert.mp hy with rfl | hyvA
              · rcases Finset.mem_insert.mp hxvA with rfl | hxA
                · exact absurd hadj_vz hnxy
                · rw [Sym2.eq_swap]
                  exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxA, fun h => hnxy h.symm⟩, rfl⟩
              · exact absurd (hvA_clique x hxvA y hyvA hxy) hnxy
        · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAemp
          have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBemp
          have hham := hasSaving_ham_of_z_u_B_A_v hm H z u v A B hzu hzv huv
            hzA hzB huA huB hvA hvB hAB_disj hAB_sum hAne hBne hadj_zu hadj_vz huB_adj hvA_adj hclique
          exact hasSaving_le_of_le (by omega) hham

/- ============================================================================
   SECTION 5: 2-Core Peeling & Refutation of All-`v`-Redundancy (Capped Excess)
   ============================================================================ -/

lemma min6_le_one_of_le_one {d s : ℕ} (hd : d ≤ 1) : min 6 (d - (s - 2)) ≤ 1 := by omega

lemma min6_le_succ_of_le_succ {d d' s : ℕ} (h : d ≤ d' + 1) :
    min 6 (d - (s - 2)) ≤ min 6 (d' - (s - 2)) + 1 := by omega

lemma min6_le_of_le {d d' s : ℕ} (h : d ≤ d') :
    min 6 (d - (s - 2)) ≤ min 6 (d' - (s - 2)) := by omega

lemma six_le_min6_add_min6 {d1 d2 s t n : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hst : s + t + 3 ≤ n) (hd : d1 + d2 = n - 1) :
    6 ≤ min 6 (d1 - (s - 2)) + min 6 (d2 - (t - 2)) := by omega


/- ============================================================================
   SECTION 6: Minimal-Counterexample Strong Induction (`main`)
   ============================================================================ -/

lemma step_of_exists_drop (h2 : H2) {m s t : ℕ} (hm8 : 8 ≤ m) (hs2 : 2 ≤ s) (ht2 : 2 ≤ t)
    (ih_m : ∀ (G' : SimpleGraph (Fin m)),
      let IsElem (H : SimpleGraph (Fin m)) (B : Finset (Fin m)) (w : ℕ) : Prop :=
        (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin m)), F.card + 3 ≤ B.card ∧
          ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ H.Adj u v → s(u, v) ∈ F) ∨
        ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin m), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
          ∀ i : Fin (k + 3), H.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
      let HasSaving (H : SimpleGraph (Fin m)) (r : ℕ) : Prop :=
        ∃ L : List (Finset (Fin m) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
          (∀ p ∈ L, IsElem H p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
      HasSaving G' 2 → HasSaving G'ᶜ 2 →
      ∃ s' t' : ℕ, HasSaving G' s' ∧ HasSaving G'ᶜ t' ∧ m ≤ s' + t' + 2)
    (K : SimpleGraph (Fin (m + 1))) (v₀ : Fin (m + 1)) :
    let IsElem (H : SimpleGraph (Fin (m + 1))) (B : Finset (Fin (m + 1))) (w : ℕ) : Prop :=
      (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin (m + 1))), F.card + 3 ≤ B.card ∧
        ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ H.Adj u v → s(u, v) ∈ F) ∨
      ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin (m + 1)), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
        ∀ i : Fin (k + 3), H.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
    let HasSaving (H : SimpleGraph (Fin (m + 1))) (r : ℕ) : Prop :=
      ∃ L : List (Finset (Fin (m + 1)) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L, IsElem H p.1 p.2) ∧ r ≤ (L.map Prod.snd).sum
    HasSaving K s → ¬ HasSaving K (s + 1) →
    HasSaving Kᶜ t → ¬ HasSaving Kᶜ (t + 1) →
    (¬ ∃ L : List (Finset (Fin (m + 1)) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L, v₀ ∉ p.1 ∧ IsElem K p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum) →
    ∃ a b : ℕ, HasSaving K a ∧ HasSaving Kᶜ b ∧ m + 1 ≤ a + b + 2 := by
  intro IsElem HasSaving hs hns1 ht hnt1 hnv₀
  have hm9 : 9 ≤ m + 1 := by omega
  let f : Fin m ↪ Fin (m + 1) := Fin.succAboveEmb v₀
  have hmap_f : (Finset.univ : Finset (Fin m)).map f =
      (Finset.univ : Finset (Fin (m + 1))).erase v₀ :=
    succAboveEmb_univ_map_eq_erase v₀
  let K' : SimpleGraph (Fin m) := K.comap f
  have hK'c : K'ᶜ = Kᶜ.comap f := comap_compl_eq K f
  by_cases hK'2 : ∃ L : List (Finset (Fin m) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ p ∈ L,
        (3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin m)), F.card + 3 ≤ p.1.card ∧
          ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ K'.Adj u v → s(u, v) ∈ F) ∨
        ∃ (k : ℕ) (g : Fin (k + 3) ↪ Fin m), Finset.univ.map g = p.1 ∧ p.2 = (k + 3) / 2 ∧
          ∀ i : Fin (k + 3), K'.Adj (g i)
            (g ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) ∧
      2 ≤ (L.map Prod.snd).sum
  · by_cases hK'c2 : ∃ L : List (Finset (Fin m) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
        (∀ p ∈ L,
          (3 ≤ p.1.card ∧ p.2 + 2 = p.1.card ∧ ∃ F : Finset (Sym2 (Fin m)), F.card + 3 ≤ p.1.card ∧
            ∀ u ∈ p.1, ∀ v ∈ p.1, u ≠ v → ¬ K'ᶜ.Adj u v → s(u, v) ∈ F) ∨
          ∃ (k : ℕ) (g : Fin (k + 3) ↪ Fin m), Finset.univ.map g = p.1 ∧ p.2 = (k + 3) / 2 ∧
            ∀ i : Fin (k + 3), K'ᶜ.Adj (g i)
              (g ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)) ∧
        2 ≤ (L.map Prod.snd).sum
    · obtain ⟨s', t', hs', ht', hm_le⟩ := ih_m K' hK'2 hK'c2
      have hs'_avoid : ∃ L : List (Finset (Fin (m + 1)) × ℕ),
          L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
          (∀ p ∈ L, v₀ ∉ p.1 ∧ IsElem K p.1 p.2) ∧ s' ≤ (L.map Prod.snd).sum := by
        refine hasSavingOn_erase_iff_avoid.mp ?_
        refine hasSavingOn_of_hasSaving_comap f (fun i => ?_) hs'
        rw [← hmap_f]
        exact Finset.mem_map_of_mem f (Finset.mem_univ i)
      have hs'_lt : s' < s := by
        by_contra hge
        obtain ⟨L, hpw, hall, hsum⟩ := hs'_avoid
        exact hnv₀ ⟨L, hpw, hall, by omega⟩
      rw [hK'c] at ht'
      have ht'_lift : HasSaving Kᶜ t' :=
        hasSavingOn_univ_iff.mp (hasSavingOn_of_hasSaving_comap f (fun _ => Finset.mem_univ _) ht')
      exact ⟨s, t', hs, ht'_lift, by omega⟩
    · by_cases ht_eq2 : t = 2
      · subst ht_eq2
        have hnv₀_c : ¬ ∃ L : List (Finset (Fin (m + 1)) × ℕ),
            L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
            (∀ p ∈ L, v₀ ∉ p.1 ∧ IsElem Kᶜ p.1 p.2) ∧ 2 ≤ (L.map Prod.snd).sum := by
          intro h2_c
          have hc_comap := hasSaving_comap_of_hasSavingOn f hmap_f
            (hasSavingOn_erase_iff_avoid.mpr h2_c)
          rw [← hK'c] at hc_comap
          exact hK'c2 hc_comap
        have hcompl := h2 (m + 1) Kᶜ hm9 ht hnt1 ⟨v₀, hnv₀_c⟩
        rw [compl_compl] at hcompl
        exact ⟨(m + 1) - 4, 2, hcompl, ht, by omega⟩
      · have ht3 : 3 ≤ t := by omega
        have hc := hasSaving_compl_of_not_two K'ᶜ hm8 hK'c2
        rw [compl_compl] at hc
        have hK_lift : HasSaving K (m - 4) :=
          hasSavingOn_univ_iff.mp (hasSavingOn_of_hasSaving_comap f (fun _ => Finset.mem_univ _) hc)
        exact ⟨m - 4, t, hK_lift, ht, by omega⟩
  · by_cases hs_eq2 : s = 2
    · subst hs_eq2
      have hnv₀_2 : ¬ ∃ L : List (Finset (Fin (m + 1)) × ℕ),
          L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
          (∀ p ∈ L, v₀ ∉ p.1 ∧ IsElem K p.1 p.2) ∧ 2 ≤ (L.map Prod.snd).sum := hnv₀
      have hcompl := h2 (m + 1) K hm9 hs hns1 ⟨v₀, hnv₀_2⟩
      exact ⟨2, (m + 1) - 4, hs, hcompl, by omega⟩
    · have hs3 : 3 ≤ s := by omega
      have hc := hasSaving_compl_of_not_two K' hm8 hK'2
      rw [hK'c] at hc
      have hKc_lift : HasSaving Kᶜ (m - 4) :=
        hasSavingOn_univ_iff.mp (hasSavingOn_of_hasSaving_comap f (fun _ => Finset.mem_univ _) hc)
      exact ⟨s, m - 4, hs, hKc_lift, by omega⟩

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1807_06436_R1_H2_R1.H4 := by
  intro h1 h2 h3
  unfold OMA.R_arxiv_1807_06436_R1_H2_R1.H4
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hn
    dsimp only
    intro hG2 hGc2
    classical
    by_cases hn8 : n = 8
    · subst hn8
      exact h1 G hG2 hGc2
    · rcases n with _ | m
      · omega
      · have hm8 : 8 ≤ m := by omega
        obtain ⟨s, _, hs, hns1⟩ := exists_max_hasSaving G
        obtain ⟨t, _, ht, hnt1⟩ := exists_max_hasSaving Gᶜ
        have hs2 : 2 ≤ s := by
          by_contra hlt2
          exact hns1 (hasSaving_le_of_le (by omega : s + 1 ≤ 2) hG2)
        have ht2 : 2 ≤ t := by
          by_contra hlt2
          exact hnt1 (hasSaving_le_of_le (by omega : t + 1 ≤ 2) hGc2)
        by_cases hdone : m + 1 ≤ s + t + 2
        · exact ⟨s, t, hs, ht, hdone⟩
        · let IsElem (H : SimpleGraph (Fin (m + 1))) (B : Finset (Fin (m + 1))) (w : ℕ) : Prop :=
            (3 ≤ B.card ∧ w + 2 = B.card ∧ ∃ F : Finset (Sym2 (Fin (m + 1))), F.card + 3 ≤ B.card ∧
              ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ H.Adj u v → s(u, v) ∈ F) ∨
            ∃ (k : ℕ) (f : Fin (k + 3) ↪ Fin (m + 1)), Finset.univ.map f = B ∧ w = (k + 3) / 2 ∧
              ∀ i : Fin (k + 3), H.Adj (f i) (f ⟨(i.1 + 1) % (k + 3), Nat.mod_lt _ (Nat.succ_pos _)⟩)
          have ih_m := fun (G' : SimpleGraph (Fin m)) => ih m (Nat.lt_succ_self m) G' hm8
          by_cases hredG : ∀ v : Fin (m + 1),
              ∃ L : List (Finset (Fin (m + 1)) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
                (∀ p ∈ L, v ∉ p.1 ∧ IsElem G p.1 p.2) ∧ s ≤ (L.map Prod.snd).sum
          · by_cases hredGc : ∀ v : Fin (m + 1),
                ∃ L : List (Finset (Fin (m + 1)) × ℕ), L.Pairwise (fun a b => Disjoint a.1 b.1) ∧
                  (∀ p ∈ L, v ∉ p.1 ∧ IsElem Gᶜ p.1 p.2) ∧ t ≤ (L.map Prod.snd).sum
            · exfalso
              exact h3 (m + 1) s t G (by omega) hs2 ht2 (by omega)
                hs hns1 ht hnt1 hredG hredGc
            · obtain ⟨v₀, hnv₀⟩ := Classical.not_forall.mp hredGc
              have hstep := step_of_exists_drop h2 hm8 ht2 hs2 ih_m Gᶜ v₀
                ht hnt1 (by rwa [compl_compl]) (by rwa [compl_compl]) hnv₀
              obtain ⟨b, a, hb, ha, hle⟩ := hstep
              rw [compl_compl] at ha
              exact ⟨a, b, ha, hb, by omega⟩
          · obtain ⟨v₀, hnv₀⟩ := Classical.not_forall.mp hredG
            exact step_of_exists_drop h2 hm8 hs2 ht2 ih_m G v₀ hs hns1 ht hnt1 hnv₀

end OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1
