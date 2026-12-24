import OMAStatements.S_arxiv_2208_12762
import Mathlib

namespace OMA.P_arxiv_2208_12762

open OMA.S_arxiv_2208_12762

lemma map_sup_closure {S : Type} [Group S] (φ : MulAut S) (P : Subgroup S) (x : S) :
    φ.mapSubgroup (P ⊔ Subgroup.closure {x}) = φ.mapSubgroup P ⊔ Subgroup.closure {φ x} := by
  rw [OrderIso.map_sup]
  congr 1
  rw [MulEquiv.coe_mapSubgroup, MonoidHom.map_closure, Set.image_singleton]
  rfl

lemma map_prod_eq {S : Type} [Group S] (φ : MulAut S) (P Q : Subgroup S) :
    (φ.prodCongr φ).mapSubgroup (P.prod Q) = (φ.mapSubgroup P).prod (φ.mapSubgroup Q) := by
  ext ⟨a, b⟩
  simp only [MulEquiv.coe_mapSubgroup, Subgroup.mem_map_equiv, Subgroup.mem_prod]
  rfl

lemma mem_map_diag {S : Type} [Group S] (φ : MulAut S) (E : Subgroup (S × S)) (x : S) :
    (φ x, φ x) ∈ (φ.prodCongr φ).mapSubgroup E ↔ (x, x) ∈ E := by
  simp only [MulEquiv.coe_mapSubgroup, Subgroup.mem_map_equiv]
  have h : (φ.prodCongr φ).symm (φ x, φ x) = (x, x) := by
    simp [MulEquiv.prodCongr]
  rw [h]

lemma map_snd_eq {S : Type} [Group S] (φ : MulAut S) (R : Subgroup (S × S)) :
    ((φ.prodCongr φ).mapSubgroup R).map (MonoidHom.snd S S) =
      φ.mapSubgroup (R.map (MonoidHom.snd S S)) := by
  simp only [MulEquiv.coe_mapSubgroup, Subgroup.map_map]
  congr 1

theorem solution_main : type_of% @OMA.S_arxiv_2208_12762.main := by
  intro S _ F T s φ hT hF
  set ψ := φ.prodCongr φ with hψ
  have key : ∀ (P Q : Subgroup S) (R : Subgroup (S × S)),
      ψ.mapSubgroup R ∈ F (φ.mapSubgroup P) (φ.mapSubgroup Q) ↔ R ∈ F P Q := hF
  refine ⟨fun P Q R => ?_, fun R => ?_⟩
  · unfold centralizerGraph
    rw [key, ← map_sup_closure, ← map_sup_closure, ← map_prod_eq]
    apply and_congr Iff.rfl
    constructor
    · rintro ⟨E', hE', hs, hR⟩
      obtain ⟨E, rfl⟩ := ψ.mapSubgroup.surjective E'
      refine ⟨E, (key _ _ _).1 hE', (mem_map_diag φ E s).1 hs, ?_⟩
      rw [← OrderIso.map_inf] at hR
      exact ψ.mapSubgroup.injective hR
    · rintro ⟨E, hE, hs, rfl⟩
      refine ⟨ψ.mapSubgroup E, (key _ _ _).2 hE, (mem_map_diag φ E s).2 hs, ?_⟩
      rw [OrderIso.map_inf]
  · unfold weylStabilizerGraph
    have h1 := key T T R
    rw [hT] at h1
    rw [h1, map_snd_eq, mem_map_diag]
    apply and_congr Iff.rfl
    apply and_congr _ Iff.rfl
    conv_lhs => rw [← hT]
    exact φ.mapSubgroup.injective.eq_iff

end OMA.P_arxiv_2208_12762

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_12762.main :=
  OMA.P_arxiv_2208_12762.solution_main
