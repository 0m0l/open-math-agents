import OMAStatements.S_arxiv_1812_05034
import Mathlib

noncomputable section

namespace CluX
open OMA.S_arxiv_1812_05034

abbrev P := MvPolynomial (Index 2 1) ℚ

def g : Index 2 1 → P := Sum.elim (fun i => MvPolynomial.X (Sum.inl i)) (fun j => - MvPolynomial.X (Sum.inr j))

def phi : P →ₐ[ℚ] P := MvPolynomial.aeval g

lemma phi_phi : phi.comp phi = AlgHom.id ℚ P := by
  apply MvPolynomial.algHom_ext
  intro j
  cases j <;> simp [phi, g]

def psi : P ≃ₐ[ℚ] P := AlgEquiv.ofAlgHom phi phi phi_phi phi_phi

def sigma : Ambient 2 1 ≃+* Ambient 2 1 :=
  IsFractionRing.ringEquivOfRingEquiv psi.toRingEquiv

lemma sigma_coord_inl (i : Fin 2) : sigma (coordinate (.inl i)) = coordinate (.inl i) := by
  simp [sigma, coordinate, psi, phi, g]

lemma sigma_coord_inr (j : Fin 1) : sigma (coordinate (.inr j)) = - coordinate (.inr j) := by
  simp [sigma, coordinate, psi, phi, g]

def B : ExMatrix 2 1 := fun i j => match i with
  | .inl i => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  | .inr _ => 0


lemma inv_seed : ∀ w : List (Fin 2),
    (∀ i, sigma ((seed B w).cluster i) = (seed B w).cluster i) ∧
    ∀ j k, (seed B w).matrix (.inr j) k = 0 := by
  intro w
  induction w with
  | nil =>
    refine ⟨fun i => sigma_coord_inl i, fun j k => rfl⟩
  | cons k w ih =>
    obtain ⟨h1, h2⟩ := ih
    have hex : ∀ sign : ℤ, sigma (∏ j : Index 2 1,
        (Sum.elim (seed B w).cluster (fun j => coordinate (.inr j))) j ^
          (positivePart (sign * (seed B w).matrix j k)).toNat) =
        ∏ j : Index 2 1,
        (Sum.elim (seed B w).cluster (fun j => coordinate (.inr j))) j ^
          (positivePart (sign * (seed B w).matrix j k)).toNat := by
      intro sign
      rw [map_prod]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [map_pow]
      cases j with
      | inl i => simp [h1 i]
      | inr j => simp [h2 j k, positivePart]
    refine ⟨fun i => ?_, fun j k' => ?_⟩
    · simp only [seed, Seed.mutate]
      split_ifs with hik
      · rw [map_div₀, map_add, hex, hex, h1]
      · exact h1 i
    · simp [seed, Seed.mutate, h2, positivePart]


lemma gen_mem : ∀ a ∈ generators B, sigma a ∈ clusterRing B := by
  intro a ha
  rcases ha with ⟨j, rfl | rfl⟩ | ⟨w, i, rfl⟩
  · rw [sigma_coord_inr]
    exact neg_mem (Subring.subset_closure (Or.inl ⟨j, Or.inl rfl⟩))
  · rw [map_inv₀, sigma_coord_inr, inv_neg]
    exact neg_mem (Subring.subset_closure (Or.inl ⟨j, Or.inr rfl⟩))
  · rw [(inv_seed w).1 i]
    exact Subring.subset_closure (Or.inr ⟨w, i, rfl⟩)

lemma cl_mem : ∀ x ∈ clusterRing B, (sigma : Ambient 2 1 →+* Ambient 2 1) x ∈ clusterRing B := by
  have : clusterRing B ≤ (clusterRing B).comap (sigma : Ambient 2 1 →+* Ambient 2 1) :=
    Subring.closure_le.2 (fun a ha => gen_mem a ha)
  exact fun x hx => this hx

def f : clusterRing B →+* clusterRing B :=
  (sigma : Ambient 2 1 →+* Ambient 2 1).restrict (clusterRing B) (clusterRing B) cl_mem

lemma exB : ExchangeData B := by
  refine ⟨⟨fun _ => 1, fun _ => by norm_num, ?_⟩, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [B]
  · intro i j
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [B])
    · exact Relation.ReflTransGen.single (by simp [B])
    · exact Relation.ReflTransGen.refl

lemma mc : MapsCluster f [] [] (Equiv.refl _) := by
  intro i
  refine ⟨Subring.subset_closure (Or.inr ⟨[], i, rfl⟩), ?_⟩
  exact (inv_seed []).1 i

lemma coord_ne (j : Fin 1) : coordinate (n := 2) (l := 1) (.inr j) ≠ 0 := by
  intro h
  have := (IsFractionRing.injective (MvPolynomial (Index 2 1) ℚ) (Ambient 2 1))
    (h.trans (map_zero _).symm)
  exact MvPolynomial.X_ne_zero _ this

end CluX

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_05034.main) := by
  intro hmain
  obtain ⟨_, ⟨e, he⟩, _⟩ := (hmain 2 1 (by norm_num) CluX.B CluX.exB CluX.f).2
    ⟨[], [], Equiv.refl _, CluX.mc⟩
  obtain ⟨h, hy⟩ := he 0
  have he0 : e 0 = 0 := Subsingleton.elim _ _
  rw [he0] at hy
  have h2 : CluX.sigma (OMA.S_arxiv_1812_05034.coordinate (n := 2) (l := 1) (.inr 0)) =
      OMA.S_arxiv_1812_05034.coordinate (.inr 0) := hy
  rw [CluX.sigma_coord_inr] at h2
  have h3 : (2 : OMA.S_arxiv_1812_05034.Ambient 2 1) *
      OMA.S_arxiv_1812_05034.coordinate (n := 2) (l := 1) (.inr 0) = 0 := by
    linear_combination -h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact two_ne_zero h4
  · exact CluX.coord_ne 0 h4

end
