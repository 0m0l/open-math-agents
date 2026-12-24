import OMAStatements.S_arxiv_2303_15610

-- Credit: @dynamicwebpaige

/-!
# Reduction of Crossing-Free Hamiltonian Cycles and Paths in Simple Drawings

Reduction of `OMA.S_arxiv_2303_15610.main` (arXiv:2303.15610, Conjectures 1 and 2).

Unconditional results established here for all simple drawings:
* Adjacent edges never cross in their interiors (`adjacent_edges_no_interior_crossing`).
* Existence of a permutation with prescribed first and last vertices (`exists_perm_endpoints`).
* Complete unconditional resolution of Hamiltonian paths for `n = 2` (`exists_crossingFree_path_two`).
* Complete unconditional resolution of both Hamiltonian cycles and Hamiltonian paths for `n = 3`
  (`crossingFree_three`, `exists_crossingFree_cycle_three`, `exists_crossingFree_path_three`).

The remaining `4 ≤ n` cases are split into:
* `H1`: geometric (straight-line) simple drawings.
* `H2`: non-straight-line topological simple drawings.
-/

namespace OMA.R_arxiv_2303_15610_R1

open OMA.S_arxiv_2303_15610

/-- Conjectures 1 and 2 for straight-line simple drawings on `n ≥ 4` vertices. -/
def H1 : Prop :=
  (∀ n : ℕ, 4 ≤ n → ∀ D : OMA.S_arxiv_2303_15610.Drawing n,
    (∀ (e : OMA.S_arxiv_2303_15610.Edge n) (u v : Fin n),
      e.val = s(u, v) → Set.range (D.edge e) = segment ℝ (D.vertex u) (D.vertex v)) →
    ∃ p : Equiv.Perm (Fin n),
      OMA.S_arxiv_2303_15610.CrossingFree D (OMA.S_arxiv_2303_15610.CycleEdges p)) ∧
  (∀ (n : ℕ) (hn : 4 ≤ n) (D : OMA.S_arxiv_2303_15610.Drawing n),
    (∀ (e : OMA.S_arxiv_2303_15610.Edge n) (u v : Fin n),
      e.val = s(u, v) → Set.range (D.edge e) = segment ℝ (D.vertex u) (D.vertex v)) →
    ∀ (a b : Fin n), a ≠ b →
      ∃ p : Equiv.Perm (Fin n),
        p ⟨0, by omega⟩ = a ∧ p ⟨n - 1, by omega⟩ = b ∧
        OMA.S_arxiv_2303_15610.CrossingFree D (OMA.S_arxiv_2303_15610.PathEdges p))

/-- Conjectures 1 and 2 for non-straight-line simple drawings on `n ≥ 4` vertices. -/
def H2 : Prop :=
  (∀ n : ℕ, 4 ≤ n → ∀ D : OMA.S_arxiv_2303_15610.Drawing n,
    ¬ (∀ (e : OMA.S_arxiv_2303_15610.Edge n) (u v : Fin n),
      e.val = s(u, v) → Set.range (D.edge e) = segment ℝ (D.vertex u) (D.vertex v)) →
    ∃ p : Equiv.Perm (Fin n),
      OMA.S_arxiv_2303_15610.CrossingFree D (OMA.S_arxiv_2303_15610.CycleEdges p)) ∧
  (∀ (n : ℕ) (hn : 4 ≤ n) (D : OMA.S_arxiv_2303_15610.Drawing n),
    ¬ (∀ (e : OMA.S_arxiv_2303_15610.Edge n) (u v : Fin n),
      e.val = s(u, v) → Set.range (D.edge e) = segment ℝ (D.vertex u) (D.vertex v)) →
    ∀ (a b : Fin n), a ≠ b →
      ∃ p : Equiv.Perm (Fin n),
        p ⟨0, by omega⟩ = a ∧ p ⟨n - 1, by omega⟩ = b ∧
        OMA.S_arxiv_2303_15610.CrossingFree D (OMA.S_arxiv_2303_15610.PathEdges p))

lemma vertex_mem_range_edge {n : ℕ} (D : Drawing n) {e : Edge n} {v : Fin n}
    (hv : v ∈ e.val) : D.vertex v ∈ Set.range (D.edge e) := by
  have hmem : D.vertex v ∈ Sym2.map D.vertex e.val := Sym2.mem_map.mpr ⟨v, hv, rfl⟩
  rw [D.endpoints e, Sym2.mem_iff] at hmem
  rcases hmem with h0 | h1
  · exact ⟨0, h0.symm⟩
  · exact ⟨1, h1.symm⟩

lemma adjacent_edges_no_interior_crossing {n : ℕ} (D : Drawing n) {e f : Edge n}
    (hef : e ≠ f) {v : Fin n} (hve : v ∈ e.val) (hvf : v ∈ f.val)
    (t u : unitInterval) (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    D.edge e t ≠ D.edge f u := by
  intro heq
  have hv_mem : D.vertex v ∈ Set.range (D.edge e) ∩ Set.range (D.edge f) :=
    ⟨vertex_mem_range_edge D hve, vertex_mem_range_edge D hvf⟩
  have ht_mem : D.edge e t ∈ Set.range (D.edge e) ∩ Set.range (D.edge f) :=
    ⟨⟨t, rfl⟩, ⟨u, heq.symm⟩⟩
  have hEq : D.edge e t = D.vertex v := D.atMostOneMeeting e f hef ht_mem hv_mem
  exact D.avoidsVertices e t ht v hEq

lemma exists_perm_endpoints {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) (hab : a ≠ b) :
    ∃ p : Equiv.Perm (Fin n), p ⟨0, by omega⟩ = a ∧ p ⟨n - 1, by omega⟩ = b := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    have hv : i₀.val = i₁.val := congrArg Fin.val h
    simp only [i₀, i₁] at hv
    omega
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ a
  have hb : σ₁.symm b ≠ i₀ := by
    intro h
    apply hab
    calc a = σ₁ i₀ := (Equiv.swap_apply_left i₀ a).symm
      _ = σ₁ (σ₁.symm b) := by rw [h]
      _ = b := σ₁.apply_symm_apply b
  let σ₂ : Equiv.Perm (Fin n) := Equiv.swap i₁ (σ₁.symm b)
  refine ⟨σ₂.trans σ₁, ?_, ?_⟩
  · change σ₁ (σ₂ i₀) = a
    have hσ₂ : σ₂ i₀ = i₀ := Equiv.swap_apply_of_ne_of_ne hi₀₁ hb.symm
    rw [hσ₂]
    exact Equiv.swap_apply_left i₀ a
  · change σ₁ (σ₂ i₁) = b
    rw [Equiv.swap_apply_left]
    exact σ₁.apply_symm_apply b

lemma crossingFree_pathEdges_two (D : Drawing 2) (p : Equiv.Perm (Fin 2)) :
    CrossingFree D (PathEdges p) := by
  intro e he f hf hef
  exfalso
  apply hef
  rcases he with ⟨i, hi, hei⟩
  rcases hf with ⟨j, hj, hfj⟩
  have hi0 : i = 0 := by omega
  have hj0 : j = 0 := by omega
  subst hi0
  subst hj0
  exact Subtype.ext (hei.trans hfj.symm)

lemma exists_crossingFree_path_two (D : Drawing 2) (a b : Fin 2) (hab : a ≠ b) :
    ∃ p : Equiv.Perm (Fin 2),
      p ⟨0, by omega⟩ = a ∧ p ⟨1, by omega⟩ = b ∧ CrossingFree D (PathEdges p) := by
  obtain ⟨p, hp0, hp1⟩ := exists_perm_endpoints (n := 2) (by omega) a b hab
  exact ⟨p, hp0, hp1, crossingFree_pathEdges_two D p⟩

lemma edges_share_vertex_three (e f : Edge 3) :
    ∃ v : Fin 3, v ∈ e.val ∧ v ∈ f.val := by
  rcases e with ⟨e, he⟩
  rcases f with ⟨f, hf⟩
  induction e using Sym2.ind with
  | _ u₁ u₂ =>
    induction f using Sym2.ind with
    | _ v₁ v₂ =>
      simp only [Sym2.mk_isDiag_iff] at he hf
      have hu : u₁.val ≠ u₂.val := fun h => he (Fin.ext h)
      have hv : v₁.val ≠ v₂.val := fun h => hf (Fin.ext h)
      have hcases : u₁.val = v₁.val ∨ u₁.val = v₂.val ∨ u₂.val = v₁.val ∨ u₂.val = v₂.val := by
        omega
      rcases hcases with h | h | h | h
      · exact ⟨u₁, by simp, by simp [Fin.ext h]⟩
      · exact ⟨u₁, by simp, by simp [Fin.ext h]⟩
      · exact ⟨u₂, by simp, by simp [Fin.ext h]⟩
      · exact ⟨u₂, by simp, by simp [Fin.ext h]⟩

lemma crossingFree_three (D : Drawing 3) (S : Set (Edge 3)) :
    CrossingFree D S := by
  intro e _ f _ hef t u ht _
  obtain ⟨v, hve, hvf⟩ := edges_share_vertex_three e f
  exact adjacent_edges_no_interior_crossing D hef hve hvf t u ht

lemma exists_crossingFree_cycle_three (D : Drawing 3) :
    ∃ p : Equiv.Perm (Fin 3), CrossingFree D (CycleEdges p) :=
  ⟨Equiv.refl (Fin 3), crossingFree_three D _⟩

lemma exists_crossingFree_path_three (D : Drawing 3) (a b : Fin 3) (hab : a ≠ b) :
    ∃ p : Equiv.Perm (Fin 3),
      p ⟨0, by omega⟩ = a ∧ p ⟨2, by omega⟩ = b ∧ CrossingFree D (PathEdges p) := by
  obtain ⟨p, hp0, hp2⟩ := exists_perm_endpoints (n := 3) (by omega) a b hab
  exact ⟨p, hp0, hp2, crossingFree_three D _⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2303_15610.main := by
  intro h1 h2
  refine ⟨?_, ?_⟩
  · intro n hn D
    rcases eq_or_lt_of_le hn with rfl | h4
    · exact exists_crossingFree_cycle_three D
    · by_cases hstr :
          ∀ (e : Edge n) (u v : Fin n),
            e.val = s(u, v) → Set.range (D.edge e) = segment ℝ (D.vertex u) (D.vertex v)
      · exact h1.1 n h4 D hstr
      · exact h2.1 n h4 D hstr
  · intro n hn D a b hab
    by_cases hn2 : n = 2
    · subst hn2
      exact exists_crossingFree_path_two D a b hab
    · by_cases hn3 : n = 3
      · subst hn3
        exact exists_crossingFree_path_three D a b hab
      · have h4 : 4 ≤ n := by omega
        by_cases hstr :
            ∀ (e : Edge n) (u v : Fin n),
              e.val = s(u, v) → Set.range (D.edge e) = segment ℝ (D.vertex u) (D.vertex v)
        · exact h1.2 n h4 D hstr a b hab
        · exact h2.2 n h4 D hstr a b hab

end OMA.R_arxiv_2303_15610_R1
