import OMAStatements.S_mo_123694
import Mathlib

-- Disproof: complex points are all scheme morphisms Spec C -> X, not only those over C.
-- For n = m = 0 the natural map is zero, so injectivity of e forces the structure-map invariant
-- of the ind-scheme points of p and q to agree; p = (id, id) and q = (conj, conj) differ there.

namespace OMA.P123694
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_123694

lemma trans_struct (X : IndSchemeOverC) (n : ℕ) :
    ∀ k, X.trans n k ≫ X.structureMap (n + k) = X.structureMap n
  | 0 => by simp [IndSchemeOverC.trans]
  | k + 1 => by
      have h1 : X.map (n + k) ≫ X.structureMap (n + (k + 1)) = X.structureMap (n + k) :=
        X.w (n + k)
      have h2 := trans_struct X n k
      simp only [IndSchemeOverC.trans, Category.assoc]
      rw [h1, h2]

lemma eq_struct (X : IndSchemeOverC) {a b : ℕ} (h : a = b) (e : X.obj a = X.obj b) :
    eqToHom e ≫ X.structureMap b = X.structureMap a := by
  subst h; simp

lemma transLE_struct (X : IndSchemeOverC) {n m : ℕ} (h : n ≤ m) :
    X.transLE h ≫ X.structureMap m = X.structureMap n := by
  unfold IndSchemeOverC.transLE
  rw [Category.assoc, eq_struct X (Nat.add_sub_of_le h), trans_struct]

noncomputable def inv (X : IndSchemeOverC) : X.CPoints → (CSpec ⟶ CSpec) :=
  Quot.lift (fun a => a.2 ≫ X.structureMap a.1) (by
    rintro a b ⟨N, hA, hB, h⟩
    have := congrArg (· ≫ X.structureMap N) h
    simpa only [Category.assoc, transLE_struct] using this)

lemma conj_ne : Spec.map (CommRingCat.ofHom (starRingEnd ℂ)) ≠ 𝟙 CSpec := by
  intro h
  have h2 : Spec.map (CommRingCat.ofHom (starRingEnd ℂ)) = Spec.map (𝟙 (CommRingCat.of ℂ)) := by
    rw [Spec.map_id]; exact h
  have h3 := Spec.map_injective h2
  have h4 := congrArg (fun f => f.hom Complex.I) h3
  simp at h4
  have := congrArg Complex.im h4
  simp at this
  norm_num at this

end OMA.P123694

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.P123694 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123694.main) := by
  intro h
  obtain ⟨X, e, H⟩ := h OMA.S_mo_123694.CSpec (𝟙 _)
    (by unfold OMA.S_mo_123694.CSpec; infer_instance) inferInstance inferInstance
  obtain ⟨φ, hφ⟩ := H 0 0
  let c : OMA.S_mo_123694.CSpec ⟶ OMA.S_mo_123694.CSpec :=
    Spec.map (CommRingCat.ofHom (starRingEnd ℂ))
  let p : OMA.S_mo_123694.CSpec ⟶ OMA.S_mo_123694.fiberPowProd (𝟙 OMA.S_mo_123694.CSpec) 0 0 :=
    pullback.lift (𝟙 _) (𝟙 _) rfl
  let q : OMA.S_mo_123694.CSpec ⟶ OMA.S_mo_123694.fiberPowProd (𝟙 OMA.S_mo_123694.CSpec) 0 0 :=
    pullback.lift c c rfl
  have h0 : ∀ r, OMA.S_mo_123694.naturalFreeAb (𝟙 OMA.S_mo_123694.CSpec) 0 0 r = 0 := by
    intro r; simp [OMA.S_mo_123694.naturalFreeAb]
  have hp := hφ p
  have hq := hφ q
  rw [h0] at hp hq
  have h1 := congrArg (inv X) (e.injective (hp.trans hq.symm))
  have h2 : ∀ r : OMA.S_mo_123694.CSpec ⟶ OMA.S_mo_123694.fiberPowProd (𝟙 OMA.S_mo_123694.CSpec) 0 0,
      inv X (X.mkPoint φ.1 (r ≫ φ.2.1)) = r ≫ pullback.fst _ _ ≫ 𝟙 _ := by
    intro r
    show (r ≫ φ.2.1) ≫ X.structureMap φ.1 = _
    rw [Category.assoc, φ.2.2]
    rfl
  rw [h2, h2] at h1
  simp only [p, q] at h1
  erw [pullback.lift_fst, pullback.lift_fst] at h1
  exact conj_ne h1.symm
