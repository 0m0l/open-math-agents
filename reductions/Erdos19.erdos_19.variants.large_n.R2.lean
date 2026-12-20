import FormalConjectures.ErdosProblems.«19»

-- Reduction Erdos19.erdos_19.variants.large_n.R2 of Erdős Problem 19 — large n
-- Adapted from the Apache-2.0 formalization in https://github.com/plby/lean-proofs
-- (src/latest/ErdosProblems/Erdos19.lean and supporting modules).
-- Splits asymptotic Erdős-Faber-Lovász into:
--   H1: near-regular bounded-uniformity Pippenger-Spencer edge coloring
--   H2: near-complete case (few missing 2-edges), given Pippenger-Spencer
--   H3: complementary case (many missing 2-edges), given Pippenger-Spencer

namespace OMA.R_Erdos19_erdos_19_variants_large_n_R2

open Filter Finset

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∃ D₀ : ℕ,
      ∀ (V E : Type) [DecidableEq V] [Fintype E] [DecidableEq E]
        (vs : Finset V) (supp : E → Finset V),
        (∀ e, supp e ⊆ vs) →
        ∀ D : ℕ, D₀ ≤ D → (∀ e, (supp e).card = k) →
        (∀ v ∈ vs, (1 - δ) * (D : ℝ) ≤ ((Finset.univ.filter fun e => v ∈ supp e).card : ℝ)) →
        (∀ v ∈ vs, (Finset.univ.filter fun e => v ∈ supp e).card ≤ D) →
        (∀ u ∈ vs, ∀ v ∈ vs, u ≠ v →
          ((Finset.univ.filter fun e => u ∈ supp e ∧ v ∈ supp e).card : ℝ) < δ * (D : ℝ)) →
        ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ (1 + ε) * (D : ℝ) ∧
          ∃ c : E → Fin q, ∀ e f : E, e ≠ f → (supp e ∩ supp f).Nonempty → c e ≠ c f

def H2 : Prop :=
  (∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∃ D₀ : ℕ,
      ∀ (V E : Type) [DecidableEq V] [Fintype E] [DecidableEq E]
        (vs : Finset V) (supp : E → Finset V),
        (∀ e, supp e ⊆ vs) →
        ∀ D : ℕ, D₀ ≤ D → (∀ e, (supp e).card = k) →
        (∀ v ∈ vs, (1 - δ) * (D : ℝ) ≤ ((Finset.univ.filter fun e => v ∈ supp e).card : ℝ)) →
        (∀ v ∈ vs, (Finset.univ.filter fun e => v ∈ supp e).card ≤ D) →
        (∀ u ∈ vs, ∀ v ∈ vs, u ≠ v →
          ((Finset.univ.filter fun e => u ∈ supp e ∧ v ∈ supp e).card : ℝ) < δ * (D : ℝ)) →
        ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ (1 + ε) * (D : ℝ) ∧
          ∃ c : E → Fin q, ∀ e f : E, e ≠ f → (supp e ∩ supp f).Nonempty → c e ≠ c f) →
  ∃ s : ℕ, 0 < s ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ H : Finset (Finset (Fin n)),
      (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ A ∈ H, 2 ≤ A.card) →
      s * ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset (Fin n)) ∉ H)).card < n ^ 2 →
      ∃ c : Finset (Fin n) → Fin n,
        ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

def H3 : Prop :=
  (∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∃ D₀ : ℕ,
      ∀ (V E : Type) [DecidableEq V] [Fintype E] [DecidableEq E]
        (vs : Finset V) (supp : E → Finset V),
        (∀ e, supp e ⊆ vs) →
        ∀ D : ℕ, D₀ ≤ D → (∀ e, (supp e).card = k) →
        (∀ v ∈ vs, (1 - δ) * (D : ℝ) ≤ ((Finset.univ.filter fun e => v ∈ supp e).card : ℝ)) →
        (∀ v ∈ vs, (Finset.univ.filter fun e => v ∈ supp e).card ≤ D) →
        (∀ u ∈ vs, ∀ v ∈ vs, u ≠ v →
          ((Finset.univ.filter fun e => u ∈ supp e ∧ v ∈ supp e).card : ℝ) < δ * (D : ℝ)) →
        ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ (1 + ε) * (D : ℝ) ∧
          ∃ c : E → Fin q, ∀ e f : E, e ≠ f → (supp e ∩ supp f).Nonempty → c e ≠ c f) →
  ∀ s : ℕ, 0 < s → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ H : Finset (Finset (Fin n)),
      (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ A ∈ H, 2 ≤ A.card) →
      n ^ 2 ≤ s * ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset (Fin n)) ∉ H)).card →
      ∃ c : Finset (Fin n) → Fin n,
        ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

section

private theorem colorable_of_linear_hypergraph_colorable {V : Type} {n : ℕ}
    (C : Erdos19.EFLConfig V n)
    (hlincol : ∀ H : Finset (Finset (Fin n)),
      (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ A ∈ H, 2 ≤ A.card) →
      ∃ c : Finset (Fin n) → Fin n,
        ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) :
    C.graph.Colorable n := by
  classical
  let S (v : V) : Finset (Fin n) := univ.filter (fun i => v ∈ C.A i)
  let H := C.sharedSet.image S
  have memS (v : V) (i : Fin n) : i ∈ S v ↔ v ∈ C.A i := by simp [S]
  have shared (v : V) : v ∈ C.sharedSet ↔ C.IsShared v := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
    obtain ⟨i, hi⟩ := C.cover v
    exact mem_biUnion.mpr ⟨i, mem_univ _, hi⟩
  have same {u v : V} {i j : Fin n} (hij : i ≠ j)
      (hiu : i ∈ S u) (hju : j ∈ S u) (hiv : i ∈ S v) (hjv : j ∈ S v) : u = v :=
    card_le_one.mp (C.inter_le i j hij) u
      (mem_inter.mpr ⟨(memS _ _).mp hiu, (memS _ _).mp hju⟩) v
      (mem_inter.mpr ⟨(memS _ _).mp hiv, (memS _ _).mp hjv⟩)
  have hsize : ∀ A ∈ H, 2 ≤ A.card := by
    intro A hA
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hA
    obtain ⟨i, j, hij, hi, hj⟩ := (shared v).mp hv
    exact one_lt_card.mpr ⟨i, (memS _ _).mpr hi, j, (memS _ _).mpr hj, hij⟩
  have hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1 := by
    intro A hA B hB hAB
    rw [Finset.card_le_one]
    intro i hi j hj
    by_contra hij
    obtain ⟨u, _, rfl⟩ := mem_image.mp hA
    obtain ⟨v, _, rfl⟩ := mem_image.mp hB
    exact hAB (congrArg S (same hij (mem_inter.mp hi).1 (mem_inter.mp hj).1
      (mem_inter.mp hi).2 (mem_inter.mp hj).2))
  obtain ⟨c, hc⟩ := hlincol H hlin hsize
  let col (v : V) : Fin n :=
    if v ∈ C.sharedSet then c (S v) else (C.cover v).choose
  apply C.colorable_of_sharedColoring col
  intro k u v hku hkv hu hv heq
  have hmU := (shared u).mpr hu
  have hmV := (shared v).mpr hv
  have hs : S u = S v := by
    by_contra hne
    apply hc (S u) (mem_image_of_mem S hmU) (S v) (mem_image_of_mem S hmV) hne
      ⟨k, mem_inter.mpr ⟨(memS _ _).mpr hku, (memS _ _).mpr hkv⟩⟩
    simpa only [col, if_pos hmU, if_pos hmV] using heq
  obtain ⟨i, j, hij, hi, hj⟩ := hu
  have his := (memS u i).mpr hi
  have hjs := (memS u j).mpr hj
  exact same hij his hjs (hs ▸ his) (hs ▸ hjs)

end

theorem main : H1 → H2 → H3 → type_of% @Erdos19.erdos_19.variants.large_n := by
  intro h1 h2 h3
  obtain ⟨s, hs, N₀, hnear⟩ := h2 h1
  obtain ⟨N₁, hfar⟩ := h3 h1 s hs
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ N₁, fun n hn V C => ?_⟩
  have hcol : C.graph.Colorable n := by
    apply colorable_of_linear_hypergraph_colorable C
    intro H hlin hsize
    by_cases hmiss :
        s * ((Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset (Fin n)) ∉ H)).card < n ^ 2
    · exact hnear n ((le_max_left _ _).trans hn) H hlin hsize hmiss
    · exact hfar n ((le_max_right _ _).trans hn) H hlin hsize (Nat.le_of_not_gt hmiss)
  exact le_antisymm hcol.chromaticNumber_le C.le_chromaticNumber

end OMA.R_Erdos19_erdos_19_variants_large_n_R2
