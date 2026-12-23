import OMAStatements.S_mo_242894
import Mathlib.Tactic

open OMA.S_mo_242894

namespace OMA.Mo242894

section General

variable {R : Type} [CommRing R] {C : ℕ → ℕ → ℕ → Type}
  [∀ p r s, AddCommGroup (C p r s)] [∀ p r s, Module R (C p r s)]
  (B : CechDolbeaultBicomplex R C)

private lemma swap (p r s : ℕ) (x : C p r s) :
    B.dbar p (r + 1) s (B.del p r s x) =
      -B.del p r (s + 1) (B.dbar p r s x) := by
  apply eq_neg_iff_add_eq_zero.mpr
  exact (add_comm _ _).trans (B.del_dbar_anticomm p r s x)

private lemma square01 (f : TotDR0 C) : totDR12 B (totDR01 B f) = 0 := by
  simp [totDR12, totDR01, B.δ_sq, B.δ_del_comm, B.δ_dbar_comm,
    B.del_sq, B.dbar_sq, swap, Prod.mk_eq_zero]

private lemma square12 (v : TotDR1 C) : totDR23 B (totDR12 B v) = 0 := by
  simp [totDR23, totDR12, B.δ_sq, B.δ_del_comm, B.δ_dbar_comm,
    B.del_sq, B.dbar_sq, swap, sub_eq_add_neg, Prod.mk_eq_zero]; abel

private lemma squareDbar (θ : TotDbar0 C) : totDbar12 B (totDbar01 B θ) = 0 := by
  simp [totDbar12, totDbar01, B.δ_sq, B.δ_dbar_comm, B.dbar_sq, Prod.mk_eq_zero]

private lemma boundary_sum {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module R U] [Module R V] [Module R W]
    {F : U →ₗ[R] V} {G : V →ₗ[R] W} (x y : LinearMap.ker G) (u : U)
    (h : F u = x.val + y.val) :
    (Submodule.Quotient.mk x : LinearMap.ker G ⧸
        (LinearMap.range F).comap (LinearMap.ker G).subtype) =
      -Submodule.Quotient.mk y := by
  rw [eq_neg_iff_add_eq_zero, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
  exact ⟨u, h⟩

end General

section Examples

variable {K : Type} [Field K]

private def edge (n p r s : ℕ) (enabled : Prop) [Decidable enabled] : K →ₗ[K] K :=
  if p + r + s = n ∧ enabled then LinearMap.id else 0

private lemma edge_comp (n p r s p' r' s' : ℕ) (a b : Prop)
    [Decidable a] [Decidable b] (x : K) (h : p' + r' + s' = p + r + s + 1) :
    edge n p' r' s' b (edge n p r s a x) = 0 := by
  by_cases hn : p + r + s = n
  · have hn' : p' + r' + s' ≠ n := by omega
    simp [edge, hn']
  · simp [edge, hn]

private def exampleComplex (n : ℕ) : CechDolbeaultBicomplex K (fun _ _ _ => K) where
  δ p r s := edge n p r s (s = 0)
  del p r s := edge n p r s (s = 0 ∧ r = 0)
  dbar p r s := edge n p r s (r = 1)
  δ_sq := by intros; simp (disch := omega) only [edge_comp]
  del_sq := by intros; simp (disch := omega) only [edge_comp]
  dbar_sq := by intros; simp (disch := omega) only [edge_comp]
  del_dbar_anticomm := by intros; simp (disch := omega) only [edge_comp, add_zero]
  δ_del_comm := by intros; simp (disch := omega) only [edge_comp]
  δ_dbar_comm := by intros; simp (disch := omega) only [edge_comp]

end Examples
end OMA.Mo242894

open OMA.Mo242894

theorem OMA.solution : type_of% @OMA.S_mo_242894.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ C _ _ B
    exact ⟨square01 B, square12 B, squareDbar B⟩
  · intro R _ C _ _ B f hf hδ
    dsimp only
    have hc : (B.δ 0 0 0 f, 0, 0) ∈ LinearMap.ker (totDR12 B) := by
      have hd : B.del 1 0 0 (B.δ 0 0 0 f) = 0 :=
        (B.δ_del_comm 0 0 0 f).symm.trans hδ
      have hb : B.dbar 1 0 0 (B.δ 0 0 0 f) = 0 := by
        rw [← B.δ_dbar_comm, hf, map_zero]
      simp [LinearMap.mem_ker, totDR12, B.δ_sq, hd, hb, Prod.mk_eq_zero]
    have hβ : (0, B.del 0 0 0 f, 0) ∈ LinearMap.ker (totDR12 B) := by
      simp [LinearMap.mem_ker, totDR12, hδ, B.del_sq, swap, hf, Prod.mk_eq_zero]
    refine ⟨hc, hβ, boundary_sum (F := totDR01 B) _ _ f ?_⟩
    simp [totDR01, hf]
  · intro R _ C _ _ B ℓ θ hℓ hθ hd
    dsimp only
    have hαδ : B.δ 1 1 0 (B.del 1 0 0 ℓ) = 0 := by
      rw [← hθ, B.δ_sq]
    have hαb : B.dbar 1 1 0 (B.del 1 0 0 ℓ) = 0 := by
      simp [swap, hℓ]
    have hΩδ : B.δ 0 1 1 (B.dbar 0 1 0 θ) = 0 := by
      rw [B.δ_dbar_comm, hθ, hαb]
    have hΩd : B.del 0 1 1 (B.dbar 0 1 0 θ) = 0 := by
      simpa [hd] using B.del_dbar_anticomm 0 1 0 θ
    have hΩb := B.dbar_sq 0 1 0 θ
    refine ⟨⟨hΩδ, hΩd, hΩb⟩, ?_, ?_⟩
    · have hcd : B.del 2 0 0 (B.δ 1 0 0 ℓ) = 0 :=
        (B.δ_del_comm 1 0 0 ℓ).symm.trans hαδ
      have hcb : B.dbar 2 0 0 (B.δ 1 0 0 ℓ) = 0 := by
        rw [← B.δ_dbar_comm, hℓ, map_zero]
      have hc : (B.δ 1 0 0 ℓ, 0, 0, 0, 0, 0) ∈ LinearMap.ker (totDR23 B) := by
        simp [LinearMap.mem_ker, totDR23, B.δ_sq, hcd, hcb, Prod.mk_eq_zero]
      have hΩ : (0, 0, 0, 0, B.dbar 0 1 0 θ, 0) ∈ LinearMap.ker (totDR23 B) := by
        simp [LinearMap.mem_ker, totDR23, hΩδ, hΩd, hΩb, Prod.mk_eq_zero]
      refine ⟨hc, hΩ, boundary_sum (F := totDR12 B) _ _ (ℓ, θ, 0) ?_⟩
      simp [totDR12, hθ, hℓ, hd]
    · have hα : (B.del 1 0 0 ℓ, 0) ∈ LinearMap.ker (totDbar12 B) := by
        simp [LinearMap.mem_ker, totDbar12, hαδ, hαb, Prod.mk_eq_zero]
      have hΩ : (0, B.dbar 0 1 0 θ) ∈ LinearMap.ker (totDbar12 B) := by
        simp [LinearMap.mem_ker, totDbar12, hΩδ, hΩb, Prod.mk_eq_zero]
      refine ⟨hα, hΩ, boundary_sum (F := totDbar01 B) _ _ θ ?_⟩
      simp [totDbar01, hθ]
  · intro K _ hTwo
    constructor
    · refine ⟨exampleComplex 0, 1, by simp [exampleComplex, edge],
        by simp [exampleComplex, edge], ?_, ?_, ?_⟩
      · simp [LinearMap.mem_ker, totDR12, exampleComplex, edge, Prod.mk_eq_zero]
      · simp [LinearMap.mem_ker, totDR12, exampleComplex, edge, Prod.mk_eq_zero]
      · intro h
        rw [Submodule.Quotient.eq] at h
        obtain ⟨t, ht⟩ := h
        change totDR01 (exampleComplex (K := K) 0) t =
          ((0, 1, 0) : K × K × K) - (1, 0, 0) at ht
        simp [totDR01, exampleComplex, edge, Prod.mk.injEq] at ht
        apply hTwo
        linear_combination ht.1 - ht.2
    · refine ⟨exampleComplex 1, 1, 1, by simp [exampleComplex, edge],
        by simp [exampleComplex, edge], by simp [exampleComplex, edge], ?_, ?_⟩
      · refine ⟨by
          simp [LinearMap.mem_ker, totDR23, exampleComplex, edge, Prod.mk_eq_zero], ?_⟩
        intro h
        rw [Submodule.Quotient.mk_eq_zero] at h
        obtain ⟨v, hv⟩ := h
        change totDR12 (exampleComplex (K := K) 1) v = (1, 0, 0, 0, 0, 0) at hv
        simp [totDR12, exampleComplex, edge, Prod.mk.injEq] at hv
        rcases hv with ⟨h₁, h₂, h₃⟩
        exact one_ne_zero (by linear_combination -h₂ - h₁ + h₃ : (1 : K) = 0)
      · refine ⟨by
          simp [LinearMap.mem_ker, totDbar12, exampleComplex, edge, Prod.mk_eq_zero], ?_⟩
        intro h
        rw [Submodule.Quotient.mk_eq_zero] at h
        obtain ⟨t, ht⟩ := h
        change totDbar01 (exampleComplex (K := K) 1) t = (1, 0) at ht
        simp [totDbar01, exampleComplex, edge, Prod.mk.injEq] at ht
        exact one_ne_zero (ht.1.symm.trans ht.2)
