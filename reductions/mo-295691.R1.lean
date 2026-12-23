import OMAStatements.S_mo_295691
import Mathlib.Tactic

-- Credit: @bigdegenenergy

namespace OMA.R_mo_295691_R1

open OMA.S_mo_295691

/-- A transversal for the inertia double cosets, arranged into Frobenius cycles.
The degree function counts the steps after the initial member of each cycle. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (H I : Subgroup G) [Fintype (G ⧸ H)] (F : G),
    (∀ z : G, F * z * F⁻¹ ∈ I ↔ z ∈ I) →
    let O := MulAction.orbitRel.Quotient (Subgroup.closure ((I : Set G) ∪ {F})) (G ⧸ H)
    ∃ (g : O → G) (d : O → ℕ) (h : O → H) (x : O → I),
      (∀ o, Quotient.mk'' (g o : G ⧸ H) = o) ∧
      (∀ o, F ^ (d o + 1) * g o = (x o : G) * g o * (h o : G)) ∧
      (∀ u : G, ∃ (a : Σ o, Fin (d o + 1)) (y : I) (t : H),
        u = (y : G) * (F ^ a.2.val * g a.1) * (t : G)) ∧
      (∀ (a b : Σ o, Fin (d o + 1)) (y : I) (t : H),
        F ^ a.2.val * g a.1 = (y : G) * (F ^ b.2.val * g b.1) * (t : G) → a = b)

/-- Evaluation on any inertia double-coset transversal describes invariant
induced functions, without using Frobenius or the finiteness of the transversal. -/
def H2 : Prop :=
  ∀ (k G V A : Type) [Field k] [Group G] [AddCommGroup V] [Module k V]
    (H I : Subgroup G) (ρ : H →* (V ≃ₗ[k] V)) (η : A → G),
    (∀ u : G, ∃ (a : A) (y : I) (t : H), u = (y : G) * η a * (t : G)) →
    (∀ (a b : A) (y : I) (t : H), η a = (y : G) * η b * (t : G) → a = b) →
    ∃ e : indInvariants H ρ I ≃ₗ[k] (∀ a, localInvariants H ρ I (η a)),
      ∀ φ a, (e φ a : V) = φ.val.val (η a)

/-- A linear algebra identity for disjoint twisted cycles. It may be proved in
product bases by eliminating the subdiagonal identity blocks in each cycle. -/
def H3 : Prop :=
  ∀ (k U O : Type) [Field k] [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    [Fintype O] (W : O → Type) [∀ o, AddCommGroup (W o)] [∀ o, Module k (W o)]
    [∀ o, FiniteDimensional k (W o)] (d : O → ℕ)
    (B : ∀ o, W o →ₗ[k] W o) (A : U →ₗ[k] U)
    (e : U ≃ₗ[k] (∀ o, Fin (d o + 1) → W o)),
    (∀ v o, e (A v) o 0 = B o (e v o (Fin.last (d o)))) →
    (∀ v o (j : Fin (d o)), e (A v) o j.succ = e v o j.castSucc) →
    localLFactor U 1 A = ∏ o, localLFactor (W o) (d o + 1) (B o)

section

private theorem pow_normalizes {G : Type} [Group G] {I : Subgroup G} {F : G}
    (hnorm : ∀ z : G, F * z * F⁻¹ ∈ I ↔ z ∈ I) (n : ℕ) (z : G) :
    F ^ n * z * (F ^ n)⁻¹ ∈ I ↔ z ∈ I := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_inv_rev]
    simpa only [mul_assoc] using (hnorm (F ^ n * z * (F ^ n)⁻¹)).trans ih

private theorem invariant_eval {k G V : Type} [Field k] [Group G] [AddCommGroup V]
    [Module k V] {H I : Subgroup G} {ρ : H →* (V ≃ₗ[k] V)}
    (φ : indInvariants H ρ I) (y : G) (hy : y ∈ I) (u : G) :
    φ.val.val (y * u) = φ.val.val u := by
  have he := congrArg (fun ψ : IndRep H ρ => ψ.val u) (φ.property y⁻¹ (I.inv_mem hy))
  simpa [indAction] using he

end

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_295691.main := by
  classical
  intro h1 h2 h3 k G V fk gg av mv fv H fq ρ I F hnorm fu fo
  obtain ⟨g, d, h, x, hg, hret, hcov, hsep⟩ := h1 G H I F hnorm
  refine ⟨g, fun o => d o + 1, h, fun o => (x o : G), fun o => (x o).property,
    hret, hg, ?_, ?_⟩
  · intro o
    refine ⟨Nat.zero_lt_succ _, ?_⟩
    intro r hr hrd y hy hyH
    let a : Σ o, Fin (d o + 1) := ⟨o, ⟨r, hrd⟩⟩
    let b : Σ o, Fin (d o + 1) := ⟨o, 0⟩
    let t : H := ⟨(g o)⁻¹ * y⁻¹ * F ^ r * g o, hyH⟩
    have hs := hsep a b ⟨y, hy⟩ t (by
      change F ^ r * g o = y * (F ^ (0 : ℕ) * g o) * ((g o)⁻¹ * y⁻¹ * F ^ r * g o)
      rw [pow_zero, one_mul]
      group)
    have hz := congrArg (fun c : Σ o, Fin (d o + 1) => c.2.val) hs
    change r = 0 at hz
    omega
  · let O := MulAction.orbitRel.Quotient (Subgroup.closure ((I : Set G) ∪ {F})) (G ⧸ H)
    let η (a : Σ o, Fin (d o + 1)) := F ^ a.2.val * g a.1
    obtain ⟨E, hE⟩ := h2 k G V _ H I ρ η hcov hsep
    let W (o : O) := localInvariants H ρ I (g o)
    let B (o : O) := localFrob H ρ I F hnorm (g o) (d o + 1) (h o) (x o) (x o).property (hret o)
    have hW (o : O) (j : Fin (d o + 1)) : localInvariants H ρ I (η ⟨o,j⟩) = W o := by
      ext v
      change (∀ t : H, η ⟨o,j⟩ * (t : G) * (η ⟨o,j⟩)⁻¹ ∈ I → ρ t v = v) ↔
        (∀ t : H, g o * (t : G) * (g o)⁻¹ ∈ I → ρ t v = v)
      have hc (t : H) : η ⟨o,j⟩ * (t : G) * (η ⟨o,j⟩)⁻¹ ∈ I ↔
          g o * (t : G) * (g o)⁻¹ ∈ I := by
        simpa only [η, mul_inv_rev, mul_assoc] using
          pow_normalizes hnorm j.val (g o * (t : G) * (g o)⁻¹)
      simp only [hc]
    let e : indInvariants H ρ I ≃ₗ[k] (∀ o : O, Fin (d o + 1) → W o) :=
      E.trans <| (LinearEquiv.piCongrRight (fun (a : Σ o : O, Fin (d o + 1)) =>
        LinearEquiv.ofEq _ _ (hW a.1 a.2))).trans
        (LinearEquiv.piCurry k (fun o (_ : Fin (d o + 1)) => W o))
    have he (φ : indInvariants H ρ I) (o : O) (j : Fin (d o + 1)) :
        (e φ o j : V) = φ.val.val (F ^ j.val * g o) := by
      exact hE φ ⟨o,j⟩
    change localLFactor (indInvariants H ρ I) 1 (frobOnInd H ρ I F hnorm) =
      ∏ o : O, localLFactor (W o) (d o + 1) (B o)
    refine @h3 k (indInvariants H ρ I) O fk inferInstance inferInstance fu fo
      (fun o => ↥(W o)) (fun o => inferInstanceAs (AddCommGroup ↥(W o)))
      (fun o => inferInstanceAs (Module k ↥(W o)))
      (fun o => inferInstanceAs (FiniteDimensional k ↥(W o)))
      d B (frobOnInd H ρ I F hnorm) e ?_ ?_
    · intro φ o
      apply Subtype.ext
      rw [he]
      change φ.val.val (F⁻¹ * (F ^ (0 : ℕ) * g o)) =
        ρ (h o) ((e φ o (Fin.last (d o))).val)
      rw [he, pow_zero, one_mul]
      change φ.val.val (F⁻¹ * g o) = ρ (h o) (φ.val.val (F ^ d o * g o))
      have hx' : F⁻¹ * (x o : G) * F ∈ I := by
        apply (hnorm _).mp
        simpa [mul_assoc] using (x o).property
      have hmul : F ^ d o * g o = (F⁻¹ * (x o : G) * F) * (F⁻¹ * g o * (h o : G)) := by
        calc
          F ^ d o * g o = F⁻¹ * (F ^ (d o + 1) * g o) := by rw [pow_succ']; group
          _ = _ := by rw [hret]; group
      rw [hmul, invariant_eval φ _ hx']
      have hφ : φ.val.val (F⁻¹ * g o * (h o : G)) = ρ (h o)⁻¹ (φ.val.val (F⁻¹ * g o)) :=
        φ.val.property _ (h o)
      rw [hφ]
      simp
    · intro φ o j
      apply Subtype.ext
      rw [he, he]
      change φ.val.val (F⁻¹ * (F ^ (j.val + 1) * g o)) = φ.val.val (F ^ j.val * g o)
      rw [pow_succ']
      congr 1
      group

end OMA.R_mo_295691_R1
