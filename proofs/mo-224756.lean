import OMAStatements.S_mo_224756

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace OMA.P_mo_224756

open OMA.S_mo_224756

universe u v w

variable {S : FirstOrder.Language.{v, w}} {n : ℕ}

private def sameNeighborhood (φ : S.BoundedFormula (Fin n) 1) :
    S.Formula (Fin n ⊕ Fin n) :=
  ((φ.relabel (n := 0) (Sum.inl ∘ Sum.inl)).iff
    (φ.relabel (n := 0) (Sum.inl ∘ Sum.inr))).alls

private lemma realize_sameNeighborhood {A : Type u} [S.Structure A]
    (φ : S.BoundedFormula (Fin n) 1) (a : Fin n ⊕ Fin n → A) :
    (sameNeighborhood φ).Realize a ↔
      neighborhood φ (a ∘ Sum.inl) = neighborhood φ (a ∘ Sum.inr) := by
  simp only [sameNeighborhood, BoundedFormula.realize_alls, BoundedFormula.realize_iff,
    BoundedFormula.realize_relabel, Function.comp_def, Sum.elim_inl]
  constructor
  · intro h
    ext x
    exact h (fun _ => x)
  · intro h xs
    have hx : xs = fun _ => xs 0 :=
      funext fun j => congrArg xs (Subsingleton.elim (α := Fin 1) j 0)
    rw [hx]
    exact Set.ext_iff.mp h (xs 0)

private lemma canonical_trace {K L : Type u} [S.Structure K] [S.Structure L]
    (φ : S.BoundedFormula (Fin n) 1) (g : K ↪ₑ[S] L) (c : Fin n → K) :
    g ⁻¹' neighborhood φ (g ∘ c) = neighborhood φ c := by
  ext x
  exact g.map_boundedFormula φ c (fun _ => x)

private lemma canonical_eq {K L : Type u} [S.Structure K] [S.Structure L]
    (φ : S.BoundedFormula (Fin n) 1) (g : K ↪ₑ[S] L) {c d : Fin n → K}
    (h : neighborhood φ c = neighborhood φ d) :
    neighborhood φ (g ∘ c) = neighborhood φ (g ∘ d) := by
  let a : Fin n ⊕ Fin n → K := Sum.elim c d
  have ha : (sameNeighborhood φ).Realize a :=
    (realize_sameNeighborhood φ a).2 h
  exact (realize_sameNeighborhood φ (g ∘ a)).1 ((g.map_formula (sameNeighborhood φ) a).2 ha)

end OMA.P_mo_224756

open OMA.P_mo_224756

theorem OMA.solution : type_of% @OMA.S_mo_224756.main := by
  intro S i hi T n φ hTopologicalTheory hModelComplete K L strK strL modelK modelL
    fieldK fieldL topK topL hKRing hLRing hKBasis hLBasis e selected hSubfamily
    hCompatible hCanonical t ht c
  obtain ⟨g, hg⟩ := hModelComplete K L e
  have hgFun : (g : K → L) = (e : K → L) := funext hg
  obtain ⟨W, hW, hTrace⟩ := hCompatible.1 _ ⟨c, rfl⟩
  obtain ⟨d, hd⟩ := hCanonical W hW
  have hdTrace : e ⁻¹' OMA.S_mo_224756.neighborhood φ (e ∘ d) =
      OMA.S_mo_224756.neighborhood φ d := by
    rw [← hgFun]
    exact canonical_trace φ g d
  rw [hd, hdTrace] at hTrace
  have hEq := canonical_eq φ g hTrace
  rw [hgFun] at hEq
  simpa only [hd, hEq] using ht W hW
