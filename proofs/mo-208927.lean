import OMAStatements.S_mo_208927
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Order.Filter.Ultrafilter.Basic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208927.main) := by
  intro h
  have := alternatingGroup.isSimpleGroup (by simp : 5 ≤ Nat.card (Fin 5))
  choose f hf using fun x : ℕ → alternatingGroup (Fin 5) =>
    (Ultrafilter.eventually_exists_iff.1 (.of_forall fun i => ⟨x i, rfl⟩) :
      ∃ g, ∀ᶠ i in Filter.hyperfilter ℕ, x i = g)
  have u {x : ℕ → alternatingGroup (Fin 5)} {a b} (h₁ : ∀ᶠ i in Filter.hyperfilter ℕ, x i = a)
      (h₂ : ∀ᶠ i in Filter.hyperfilter ℕ, x i = b) : a = b :=
    (h₁.and h₂).exists.elim fun _ h => h.1.symm.trans h.2
  obtain ⟨g, hg⟩ := exists_ne (1 : alternatingGroup (Fin 5))
  obtain ⟨s, hs⟩ := h _ (commutator_alternatingGroup_eq_top (by simp))
    (MonoidHom.ker ⟨⟨f, u (hf 1) (.of_forall fun _ => rfl)⟩, fun x y =>
      u (hf _) ((hf x).mp ((hf y).mono fun i hy hx => by simp [hx, hy]))⟩) (Subgroup.finiteIndex_ker _)
  exact hg ((u (hf _) (Filter.mem_of_superset s.finite_toSet.compl_mem_hyperfilter fun i hi => if_neg hi)).symm.trans
    (hs (fun i => if i ∈ s then 1 else g) fun i hi => if_pos hi))
