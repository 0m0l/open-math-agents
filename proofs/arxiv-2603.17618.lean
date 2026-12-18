import OMAStatements.S_arxiv_2603_17618
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_17618.main := by
  intro Q I hne product leftDiv rightDiv K _ ρ mapProduct separates
  have assoc : ∀ x y z, product (product x y) z = product x (product y z) := by
    intro x y z
    apply separates
    intro i
    simp only [mapProduct, mul_assoc]
  refine ⟨assoc, ?_⟩
  obtain ⟨a⟩ := hne
  obtain ⟨e, he⟩ := (rightDiv a).2 a
  have he' : product e a = a := he
  have hone : ∀ x, product e x = x := by
    intro x
    obtain ⟨y, rfl⟩ := (leftDiv a).2 x
    rw [← assoc, he']
  choose inv hinv using fun x => (rightDiv x).2 e
  have hinv' : ∀ x, product (inv x) x = e := hinv
  exact ⟨@Group.ofLeftAxioms Q ⟨product⟩ ⟨inv⟩ ⟨e⟩ assoc hone hinv', fun x y => rfl⟩
