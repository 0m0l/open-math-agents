import FormalConjectures.ErdosProblems.«813»

/-!
# A graph-theoretic reduction for the Erdős–Hajnal bounds

Credit: @bigdegenenergy
-/

namespace OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R3

open Erdos813 Filter Asymptotics
open scoped BigOperators

/-- The quadratic vertex bound when there is no independent triple.
The triangle condition is not needed in this case. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (¬ ∃ s : Finset (Fin n), G.IsNIndepSet 3 s) →
    n ≤ G.cliqueNum * (G.cliqueNum + 1)

/-- The remaining lower-bound problem: admissible graphs with an independent triple. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    EverySevenHasTriangle G → (∃ s : Finset (Fin n), G.IsNIndepSet 3 s) →
    n ≤ C * G.cliqueNum ^ 3

/-- The upper-bound problem: construct an admissible graph with small clique number. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, ∃ G : SimpleGraph (Fin n),
    EverySevenHasTriangle G ∧ G.cliqueNum ^ 2 ≤ C * n

lemma quadratic_case : H1 := by
  classical
  intro n G hno
  obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
  let B (v : Fin n) : Finset (Fin n) := Finset.univ.filter (fun x ↦ x ∉ S ∧ ¬ G.Adj v x)
  have hB (v : Fin n) (hv : v ∈ S) : (B v).card ≤ G.cliqueNum := by
    apply SimpleGraph.IsClique.card_le_cliqueNum
    intro x hx y hy hxy
    obtain ⟨hxS, hvx⟩ := (Finset.mem_filter.mp (show x ∈ B v from hx)).2
    obtain ⟨hyS, hvy⟩ := (Finset.mem_filter.mp (show y ∈ B v from hy)).2
    have hvx' : v ≠ x := fun e ↦ hxS (e ▸ hv)
    have hvy' : v ≠ y := fun e ↦ hyS (e ▸ hv)
    by_contra hn
    have hp : Gᶜ.IsNClique 2 ({x, y} : Finset (Fin n)) := by
      refine ⟨?_, by simp [hxy]⟩
      rw [Finset.coe_insert, Finset.coe_singleton]
      exact SimpleGraph.isClique_pair.mpr (fun _ ↦ ⟨hxy, hn⟩)
    have ht := hp.insert (a := v) (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨hvx', hvx⟩
      · have hz' : z = y := Finset.mem_singleton.mp hz
        subst z
        exact ⟨hvy', hvy⟩)
    exact hno ⟨insert v {x, y}, by simpa only [SimpleGraph.isNClique_compl] using ht⟩
  have hcover : (Finset.univ : Finset (Fin n)) ⊆ S ∪ S.biUnion B := by
    intro x _
    by_cases hx : x ∈ S
    · exact Finset.mem_union.mpr (Or.inl hx)
    · apply Finset.mem_union.mpr
      right
      have he : ∃ v ∈ S, ¬ G.Adj x v := by
        by_contra! ha
        have hlarge := (hS.insert ha).isClique.card_le_cliqueNum
        rw [Finset.card_insert_of_notMem hx, hS.card_eq] at hlarge
        omega
      obtain ⟨v, hv, hxv⟩ := he
      exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hx, fun h ↦ hxv h.symm⟩⟩
  calc
    n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ (S ∪ S.biUnion B).card := Finset.card_le_card hcover
    _ ≤ S.card + (S.biUnion B).card := Finset.card_union_le _ _
    _ ≤ S.card + ∑ v ∈ S, (B v).card := Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ S.card + ∑ _v ∈ S, G.cliqueNum := Nat.add_le_add_left (Finset.sum_le_sum hB) _
    _ = G.cliqueNum * (G.cliqueNum + 1) := by simp [hS.card_eq]; ring

private lemma minimizing_graph (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), EverySevenHasTriangle G ∧ G.cliqueNum = h n := by
  have hs : {k : ℕ | ∃ G : SimpleGraph (Fin n),
      EverySevenHasTriangle G ∧ G.cliqueNum = k}.Nonempty :=
    ⟨_, ⊤, everySevenHasTriangle_top n, rfl⟩
  exact Nat.sInf_mem hs

private lemma quadratic_to_cubic {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k * (k + 1)) :
    n ≤ 2 * k ^ 3 := by
  have hk1 : 1 ≤ k := by
    by_contra! hlt
    have : k = 0 := by omega
    simp [this] at hk
    omega
  have hkk : k ≤ k * k := by simpa using Nat.mul_le_mul_left k hk1
  calc
    n ≤ k * (k + 1) := hk
    _ ≤ k * (2 * (k * k)) := Nat.mul_le_mul_left k (by omega)
    _ = 2 * k ^ 3 := by ring

theorem main : H1 → H2 → H3 → type_of% @Erdos813.erdos_813.variants.erdos_hajnal := by
  intro hquad hcubic hconstruct
  obtain ⟨C, hC⟩ := hcubic
  obtain ⟨D, hD⟩ := hconstruct
  constructor
  · let A := max (2 : ℕ) C
    apply IsBigO.of_bound ((A : ℝ) ^ (1 / 3 : ℝ))
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    obtain ⟨G, hG, hmin⟩ := minimizing_graph n
    have hb : n ≤ A * h n ^ 3 := by
      rw [← hmin]
      by_cases ht : ∃ s : Finset (Fin n), G.IsNIndepSet 3 s
      · exact (hC n G hG ht).trans (Nat.mul_le_mul_right _ (le_max_right 2 C))
      · exact (quadratic_to_cubic hn (hquad n G ht)).trans
          (Nat.mul_le_mul_right _ (le_max_left 2 C))
    have hbR : (n : ℝ) ≤ (A : ℝ) * (h n : ℝ) ^ (3 : ℕ) := by exact_mod_cast hb
    have hp := Real.rpow_le_rpow (by positivity : 0 ≤ (n : ℝ)) hbR
      (by norm_num : 0 ≤ (1 / 3 : ℝ))
    rw [Real.mul_rpow (by positivity : 0 ≤ (A : ℝ)) (by positivity),
      ← Real.rpow_natCast_mul (by positivity : 0 ≤ (h n : ℝ)),
      show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (h n : ℝ) by positivity),
      abs_of_nonneg (show 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) by positivity)] using hp
  · apply IsBigO.of_bound ((D : ℝ) ^ (1 / 2 : ℝ))
    apply Eventually.of_forall
    intro n
    obtain ⟨G, hG, hsmall⟩ := hD n
    have hle : h n ≤ G.cliqueNum := Nat.sInf_le (show
      G.cliqueNum ∈ {k : ℕ | ∃ G : SimpleGraph (Fin n),
        EverySevenHasTriangle G ∧ G.cliqueNum = k} from ⟨G, hG, rfl⟩)
    have hb : h n ^ 2 ≤ D * n := (by gcongr : h n ^ 2 ≤ G.cliqueNum ^ 2).trans hsmall
    have hbR : (h n : ℝ) ^ (2 : ℕ) ≤ (D : ℝ) * n := by exact_mod_cast hb
    have hp := Real.rpow_le_rpow (by positivity : 0 ≤ (h n : ℝ) ^ (2 : ℕ)) hbR
      (by norm_num : 0 ≤ (1 / 2 : ℝ))
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (h n : ℝ)),
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
      Real.mul_rpow (by positivity : 0 ≤ (D : ℝ)) (by positivity)] at hp
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (h n : ℝ) by positivity),
      abs_of_nonneg (show 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) by positivity)] using hp

end OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R3
