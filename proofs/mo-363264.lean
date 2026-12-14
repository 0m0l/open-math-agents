import OMAStatements.S_mo_363264
import Mathlib

namespace OMA.Aux_mo363264
open OMA.S_mo_363264

def PP : ℕ → PartOrd.{0}
  | 0 => PartOrd.of (Set ℕ)
  | 2 => PartOrd.of ℕᵒᵈ
  | _ + 1 => PartOrd.of PUnit

lemma dist_unit (κ : Cardinal.{0}) : distributive PUnit κ := by
  intro I _ D hD p
  refine ⟨p, le_rfl, ?_⟩
  simp only [Set.mem_iInter]
  intro i
  obtain ⟨q, _, hq⟩ := (hD i).1 p
  have : q = p := Subsingleton.elim _ _
  exact this ▸ hq

lemma dist_two (P : Type) [PartialOrder P] (κ : Cardinal.{0})
    (hκ : κ ≤ Order.succ (1 : Cardinal.{0})) : distributive P κ := by
  intro I hI D hD p
  have h1 : Cardinal.mk I ≤ 1 := Order.lt_succ_iff.1 (lt_of_lt_of_le hI hκ)
  have hs : Subsingleton I := Cardinal.le_one_iff_subsingleton.1 h1
  by_cases hne : Nonempty I
  · obtain ⟨i⟩ := hne
    obtain ⟨q, hq, hqD⟩ := (hD i).1 p
    refine ⟨q, hq, ?_⟩
    simp only [Set.mem_iInter]
    intro j
    rwa [Subsingleton.elim j i]
  · refine ⟨p, le_rfl, ?_⟩
    simp only [Set.mem_iInter]
    intro j
    exact absurd ⟨j⟩ hne

lemma PP_hyp : ∀ n, distributive (PP (n + 1)) (Order.succ (Cardinal.mk (PP n))) := by
  intro n
  rcases n with _ | _ | _ | n
  · exact dist_unit _
  · have : Cardinal.mk (PP 1) = 1 := Cardinal.mk_punit
    show distributive ℕᵒᵈ _
    exact dist_two _ _ (by rw [this])
  · exact dist_unit _
  · exact dist_unit _

def val (f : (n : ℕ) → PP (n + 1)) : ℕ := OrderDual.ofDual (f 1)

lemma not_dist : ¬ distributive ((n : ℕ) → PP (n + 1)) (Cardinal.mk (PP 0)) := by
  intro h
  let D : ℕ → Set ((n : ℕ) → PP (n + 1)) := fun k => {f | k ≤ val f}
  have hlt : Cardinal.mk ℕ < Cardinal.mk (PP 0) := by
    show Cardinal.mk ℕ < Cardinal.mk (Set ℕ)
    simpa using Cardinal.cantor Cardinal.aleph0
  have hD : ∀ k, forcingDense (D k) ∧ IsLowerSet (D k) := by
    intro k
    refine ⟨?_, ?_⟩
    · intro p
      let q : (n : ℕ) → PP (n + 1) := fun n =>
        match n with
        | 0 => p 0
        | 1 => (OrderDual.toDual (max k (val p)) : ℕᵒᵈ)
        | n + 2 => p (n + 2)
      refine ⟨q, ?_, ?_⟩
      · intro n
        rcases n with _ | _ | n
        · exact le_rfl
        · show val p ≤ max k (val p)
          exact le_max_right _ _
        · exact le_rfl
      · show k ≤ max k (val p)
        exact le_max_left _ _
    · intro f g hgf hf
      have h2 : val f ≤ val g := hgf 1
      exact le_trans (show k ≤ val f from hf) h2
  obtain ⟨q, -, hq⟩ := h ℕ hlt D hD (fun n => match n with
    | 0 => PUnit.unit
    | 1 => (OrderDual.toDual 0 : ℕᵒᵈ)
    | n + 2 => PUnit.unit)
  have := Set.mem_iInter.1 hq (val q + 1)
  exact absurd (show val q + 1 ≤ val q from this) (by omega)

end OMA.Aux_mo363264

theorem OMA.solution : type_of% @OMA.S_mo_363264.main :=
  fun h => OMA.Aux_mo363264.not_dist (h OMA.Aux_mo363264.PP OMA.Aux_mo363264.PP_hyp)
