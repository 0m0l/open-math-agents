import Mathlib

open scoped TensorProduct

/-!
# Twisting isomorphism for rank-one motives modulo `p^n`

Source: https://arxiv.org/abs/2105.10975 (`Lemma \ref{twist lem}` and
`Hypothesis \ref{hypcong}` in `bbs.tex`, Burns-Sakamoto-Sano).

Given a prime `p`, a natural number `n`, a finite abelian group `G = Gal(L/K)`
with a homomorphism `res : G_K →* G`, a commutative `ℤ_p`-algebra `R` (`R_p`),
its quotient `R_n := R / p^n R`, a free rank-one `R`-module `T` with `R`-linear
equivalence `eT : R ≃ₗ[R] T` (a choice of `R_p`-basis element `t₀ = eT 1`), and
a character `χ : G_K →* R_nˣ` giving the `G_K`-action on `T_n := T / p^n T`:
- Hypothesis (i): `χ` factors through `res` via some `χG : G →* R_nˣ`.
- Hypothesis (ii)(a): there is an idempotent `ε ∈ ℤ_p[G]` such that the ring
  homomorphism `φ : ℤ_p[G] →+* R_n` induced by `χG⁻¹` sends `ε` to `1`.
  (Under the induced-module action `g · x = g⁻¹ x` on `ℤ_{p,L/K} = ℤ_p[G]`,
  the homomorphism induced by `χ_{T,n}` sends `g` to `χG(g)⁻¹`.)

Then:
1. There is an additive equivalence
   `e : (ε · ℤ_p[G]) ⊗_{ℤ_p[G], φ} R_n ≃+ T_n` that is `R_n`-linear (hence
   `R_p`-linear via `R → R_n`), `G_K`-equivariant (with `σ ∈ G_K` acting by
   `single (res σ)⁻¹ 1 * ·` on `ε · ℤ_p[G]` and by `χ σ` on `T_n`), and sends
   `ε ⊗ 1` to the image of the chosen basis element `eT 1` in `T_n`.
2. The composite `tw : ε · ℤ_p[G] →ₗ[ℤ_p] T_n`, `x ↦ e (x ⊗ 1)`, is `ℤ_p`-linear,
   `G_K`-equivariant, sends `ε` to the image of `eT 1` in `T_n`, and its image generates `T_n` over `R_n`.
3. Sharpness of Hypothesis (ii)(a): if instead `φ ε = 0`, then the tensor
   product `(ε · ℤ_p[G]) ⊗_{ℤ_p[G], φ} R_n` is trivial (`Subsingleton`).

Conventions mapped to Mathlib:
- `ℤ_p[G]` is `MonoidAlgebra ℤ_[p] G` (commutative since `G` is a `CommGroup`).
- `R_n` is `R ⧸ Ideal.span {(p : R) ^ n}` and `T_n` is
  `T ⧸ ((Ideal.span {(p : R) ^ n}) • (⊤ : Submodule R T))`.
- `charRingHom p n χG` is the ring homomorphism `MonoidAlgebra ℤ_[p] G →+* R_n`
  induced by `algebraMap ℤ_[p] R_n` and `g ↦ (χG g)⁻¹`.
- `smulMod` gives the natural `R_n`-scalar multiplication on `T_n`.
- `ε · ℤ_p[G]` is the ideal `Ideal.span {ε} : Ideal (MonoidAlgebra ℤ_[p] G)`.

Honest note: we do not formalize number fields, Galois cohomology, `G_K` as an
absolute Galois group, or the full `Ind_{G_L}^{G_K}(ℤ_p)` motive realization;
we formalize the exact algebraic `R_p[G_K]`-isomorphism and `ℤ_p[G_K]`-map of
`Lemma \ref{twist lem}` (with `R_n`-linearity, which implies `R_p`-linearity)
and the sharpness remark when `φ ε = 0`. Also, Hypothesis (ii)(a) is phrased
directly on the ring homomorphism `φ = charRingHom p n χG` induced by `χG⁻¹`
so the statement matches equation `\eqref{twist iso}` and the proof of
`Lemma \ref{twist modpn}` with zero sign ambiguity.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2105_10975

/-- The quotient ring `R / p^n R`. -/
abbrev Rmod (p : ℕ) (n : ℕ) (R : Type) [CommRing R] : Type :=
  R ⧸ Ideal.span {(p : R) ^ n}

/-- The quotient module `T / p^n T`. -/
abbrev Tmod (p : ℕ) (n : ℕ) (R : Type) [CommRing R] (T : Type) [AddCommGroup T] [Module R T] : Type :=
  T ⧸ (Ideal.span {(p : R) ^ n} • (⊤ : Submodule R T))

/-- Natural `R / p^n R`-scalar multiplication on `T / p^n T`. -/
def smulMod (p n : ℕ) (R : Type) [CommRing R] (T : Type) [AddCommGroup T] [Module R T]
    (s : Rmod p n R) (t : Tmod p n R T) : Tmod p n R T :=
  Quotient.liftOn₂' s t
    (fun r v => Submodule.Quotient.mk (r • v))
    (fun r₁ v₁ r₂ v₂ hr hv => by
      rw [Submodule.Quotient.eq]
      have hr' : r₁ - r₂ ∈ Ideal.span {(p : R) ^ n} :=
        (Ideal.Quotient.eq).mp (Quotient.sound' hr)
      have hv' : v₁ - v₂ ∈ Ideal.span {(p : R) ^ n} • (⊤ : Submodule R T) :=
        (Submodule.Quotient.eq _).mp (Quotient.sound' hv)
      have hdecomp : r₁ • v₁ - r₂ • v₂ = (r₁ - r₂) • v₁ + r₂ • (v₁ - v₂) := by
        rw [sub_smul, smul_sub]; abel
      rw [hdecomp]
      exact Submodule.add_mem _
        (Submodule.smul_mem_smul hr' Submodule.mem_top)
        (Submodule.smul_mem _ r₂ hv'))

/-- The ring homomorphism `ℤ_p[G] →+* R / p^n R` induced by `χG⁻¹`. -/
noncomputable def charRingHom (p : ℕ) [Fact p.Prime] (n : ℕ)
    {G : Type} [CommGroup G]
    {R : Type} [CommRing R] [Algebra ℤ_[p] R]
    (χG : G →* (Rmod p n R)ˣ) :
    MonoidAlgebra ℤ_[p] G →+* Rmod p n R :=
  (MonoidAlgebra.lift ℤ_[p] (Rmod p n R) G
    { toFun := fun g => (((χG g)⁻¹ : (Rmod p n R)ˣ) : Rmod p n R)
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by simp [mul_comm] }).toRingHom

/-- The `ℤ_p[G]`-module `R / p^n R` via `charRingHom p n χG`. -/
noncomputable def charAlgebra (p : ℕ) [Fact p.Prime] (n : ℕ)
    {G : Type} [CommGroup G]
    {R : Type} [CommRing R] [Algebra ℤ_[p] R]
    (χG : G →* (Rmod p n R)ˣ) :
    Algebra (MonoidAlgebra ℤ_[p] G) (Rmod p n R) :=
  (charRingHom p n χG).toAlgebra

/-- Multiplication by `single (res σ)⁻¹ 1` preserves the ideal `ε · ℤ_p[G]`. -/
noncomputable def gActionEps (p : ℕ) [Fact p.Prime]
    {G : Type} [CommGroup G] {GK : Type} [Group GK]
    (res : GK →* G) (ε : MonoidAlgebra ℤ_[p] G) (σ : GK)
    (x : Ideal.span {ε}) : Ideal.span {ε} :=
  ⟨MonoidAlgebra.single (res σ)⁻¹ (1 : ℤ_[p]) * x.1,
    (Ideal.span {ε}).mul_mem_left _ x.2⟩

/-- Twisting isomorphism and map from Lemma `twist lem` of arXiv:2105.10975:
Given a finite abelian group `G`, a homomorphism `res : G_K →* G`, a commutative
`ℤ_p`-algebra `R`, a rank-one free `R`-module `T` with `R`-basis `eT : R ≃ₗ[R] T`,
and a character `χ : G_K →* (R / p^n R)ˣ` factoring through `res` as `χG`:
1. If `ε ∈ ℤ_p[G]` is an idempotent with `charRingHom p n χG ε = 1`, then there is
   an additive equivalence `e : (ε · ℤ_p[G]) ⊗_{ℤ_p[G], χG⁻¹} (R / p^n R) ≃+ T / p^n T`
   that is `R / p^n R`-linear, `G_K`-equivariant, and maps `ε ⊗ 1` to the image of
   `eT 1` in `T / p^n T`.
2. Moreover, the induced `ℤ_p`-linear map `tw : ε · ℤ_p[G] →ₗ[ℤ_p] T / p^n T`,
   `x ↦ e (x ⊗ 1)`, is `G_K`-equivariant, surjective, and sends `ε` to the image of
   `eT 1` in `T / p^n T`.
3. Conversely, if `charRingHom p n χG ε = 0`, then the tensor product
   `(ε · ℤ_p[G]) ⊗_{ℤ_p[G], χG⁻¹} (R / p^n R)` is trivial (`Subsingleton`). -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ)
      (G : Type) [CommGroup G] [Fintype G]
      (GK : Type) [Group GK] (res : GK →* G)
      (R : Type) [CommRing R] [Algebra ℤ_[p] R]
      (T : Type) [AddCommGroup T] [Module R T] (eT : R ≃ₗ[R] T)
      (χ : GK →* (Rmod p n R)ˣ) (χG : G →* (Rmod p n R)ˣ)
      (ε : MonoidAlgebra ℤ_[p] G),
      (∀ σ : GK, χG (res σ) = χ σ) →
      ε * ε = ε →
      let _ : Algebra (MonoidAlgebra ℤ_[p] G) (Rmod p n R) := charAlgebra p n χG
      let Iε : Ideal (MonoidAlgebra ℤ_[p] G) := Ideal.span {ε}
      (charRingHom p n χG ε = 1 →
        ∃ e : Iε ⊗[MonoidAlgebra ℤ_[p] G] Rmod p n R ≃+ Tmod p n R T,
          (∀ (s r : Rmod p n R) (x : Iε),
            e (x ⊗ₜ[MonoidAlgebra ℤ_[p] G] (s * r)) =
              smulMod p n R T s (e (x ⊗ₜ[MonoidAlgebra ℤ_[p] G] r))) ∧
          (∀ (σ : GK) (x : Iε) (r : Rmod p n R),
            e (gActionEps p res ε σ x ⊗ₜ[MonoidAlgebra ℤ_[p] G] r) =
              smulMod p n R T (χ σ : Rmod p n R) (e (x ⊗ₜ[MonoidAlgebra ℤ_[p] G] r))) ∧
          e (⟨ε, Ideal.subset_span (Set.mem_singleton ε)⟩ ⊗ₜ[MonoidAlgebra ℤ_[p] G] 1) =
            Submodule.Quotient.mk (eT 1) ∧
          ∃ tw : Iε →+ Tmod p n R T,
            (∀ (a : ℤ_[p]) (x : Iε), tw (a • x) = smulMod p n R T (algebraMap ℤ_[p] (Rmod p n R) a) (tw x)) ∧
            (∀ x : Iε, tw x = e (x ⊗ₜ[MonoidAlgebra ℤ_[p] G] 1)) ∧
            (∀ (σ : GK) (x : Iε),
              tw (gActionEps p res ε σ x) = smulMod p n R T (χ σ : Rmod p n R) (tw x)) ∧
            (∀ t : Tmod p n R T, ∃ s : Rmod p n R, t = smulMod p n R T s (tw ⟨ε, Ideal.subset_span (Set.mem_singleton ε)⟩)) ∧
            tw ⟨ε, Ideal.subset_span (Set.mem_singleton ε)⟩ =
              Submodule.Quotient.mk (eT 1)) ∧
      (charRingHom p n χG ε = 0 →
        Subsingleton (Iε ⊗[MonoidAlgebra ℤ_[p] G] Rmod p n R)) := by
  sorry

end OMA.S_arxiv_2105_10975
