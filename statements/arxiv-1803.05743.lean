import Mathlib

/-!
# Equivariant tensor-product description of twisted group-ring invariants

Source: https://arxiv.org/abs/1803.05743 (Proposition \ref{prop:phi-iso} in `epsilon_v61.tex`,
Section `subsec:embeddings`).

The paper proves that for a finite Galois extension `L/K` of `p`-adic fields, an integer `n ≥ 0`,
and an embedding `τ ∈ Σ(K)`, there is a natural isomorphism of `O_{L'_τ}[G_n]`-modules
`δ_{τ,n} : O_{L_{τ,n}}[G_n]_φ ≃ O_{L'_τ}[G_n] ⊗_{O_{L'_τ}[Γ_{n+n_0}]} O_{L_{τ,n}}`,
sending `y` to `∑_{c ∈ C} c ⊗ y_c` for any set `C` of left coset representatives of `G_n / Γ_{n+n_0}`,
where `O_{L_{τ,n}}[G_n]_φ = { y ∈ O_{L_{τ,n}}[G_n] | (φ ⊗ 1) y = y (1 ⊗ φ) }`.

Conventions mapped to Mathlib:
- The ring of integers `O_{L'_τ}` is abstracted to a commutative ring `A`, `O_{L_{τ,n}}` to a
  commutative `A`-algebra `B`, the finite Galois group `G_n` to a finite group `G`, the generator
  `φ_n = φ|_{L_n}` of the cyclic subgroup `Γ_{n+n_0} ≤ G_n` to an element `φ_n : G` with
  `H = Subgroup.zpowers φ_n`, and the coefficient action of `φ` on `O_{L_{τ,n}}` to an `A`-algebra
  automorphism `φ : B ≃ₐ[A] B` satisfying `φ ^ orderOf φ_n = 1`.
- The action of `H` on `B` sends `φ_n ^ k` to `φ ^ k`, inducing a commutative
  `MonoidAlgebra A H`-module structure on `B`, while `MonoidAlgebra A H` acts on
  `MonoidAlgebra A G` by right multiplication along the inclusion `H.subtype`.
- The twisted invariant submodule `phiInvariant φ_n φ` consists of `y : MonoidAlgebra B G` with
  `MonoidAlgebra.mapRingHom φ.toRingHom y = y * MonoidAlgebra.single φ_n 1`, viewed as a left
  `MonoidAlgebra A G`-module via coefficient extension `algebraMap A B`.
- The theorem asserts the existence of a `MonoidAlgebra A G`-linear equivalence between
  `phiInvariant φ_n φ` and `MonoidAlgebra A G ⊗[MonoidAlgebra A H] B` which, for every `Finset G`
  of left coset representatives `C` of `G / H`, sends `y` to
  `∑ c ∈ C, MonoidAlgebra.single c 1 ⊗ₜ y.1.coeff c` (hence is independent of `C`).
- Not formalized here: the specific `p`-adic rings of integers and Galois groups from Section
  `subsec:embeddings`; instead the exact algebraic statement used in the proof of
  Proposition \ref{prop:phi-iso} is proved in full generality.

Credit: @yhay81
-/

namespace OMA.S_arxiv_1803_05743

noncomputable section

/-- The `CommGroup` structure on `Subgroup.zpowers φ_n`. -/
abbrev zpowersCommGroup {G : Type} [Group G] (φ_n : G) : CommGroup (Subgroup.zpowers φ_n) :=
  { (inferInstance : Group (Subgroup.zpowers φ_n)) with
    mul_comm := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      ext
      rcases Subgroup.mem_zpowers_iff.mp ha with ⟨i, rfl⟩
      rcases Subgroup.mem_zpowers_iff.mp hb with ⟨j, rfl⟩
      change φ_n ^ i * φ_n ^ j = φ_n ^ j * φ_n ^ i
      rw [← zpow_add, add_comm, zpow_add] }

/-- The cyclic group homomorphism `Subgroup.zpowers φ_n →* (B ≃ₐ[A] B)` sending `φ_n ^ k ↦ φ ^ k`,
well-defined whenever `φ ^ orderOf φ_n = 1`. -/
def zpowersAction {A B G : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] (φ_n : G) (φ : B ≃ₐ[A] B) (hφ : φ ^ orderOf φ_n = 1) :
    Subgroup.zpowers φ_n →* (B ≃ₐ[A] B) :=
  have hpow : ∀ k : ℤ, φ_n ^ k = 1 → φ ^ k = 1 := by
    intro k hk
    have hdvd : (orderOf φ_n : ℤ) ∣ k := orderOf_dvd_iff_zpow_eq_one.mpr hk
    rcases hdvd with ⟨q, rfl⟩
    rw [zpow_mul, zpow_natCast, hφ, one_zpow]
  { toFun := fun h => φ ^ (Classical.choose (Subgroup.mem_zpowers_iff.mp h.2))
    map_one' := by
      apply hpow
      exact Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (1 : Subgroup.zpowers φ_n).2)
    map_mul' := by
      intro x y
      set i := Classical.choose (Subgroup.mem_zpowers_iff.mp x.2)
      set j := Classical.choose (Subgroup.mem_zpowers_iff.mp y.2)
      set k := Classical.choose (Subgroup.mem_zpowers_iff.mp (x * y).2)
      have hi : φ_n ^ i = x.1 := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp x.2)
      have hj : φ_n ^ j = y.1 := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp y.2)
      have hk : φ_n ^ k = x.1 * y.1 := Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (x * y).2)
      have hdiff : φ_n ^ (k - (i + j)) = 1 := by
        rw [zpow_sub, zpow_add, hk, hi, hj, mul_inv_cancel]
      have h1 : φ ^ (k - (i + j)) = 1 := hpow _ hdiff
      rw [zpow_sub, mul_eq_one_iff_eq_inv, inv_inv] at h1
      rw [h1, zpow_add] }

/-- `B` as a module over `MonoidAlgebra A (Subgroup.zpowers φ_n)`, where `φ_n ^ k` acts as `φ ^ k`. -/
abbrev coeffGroupModule {A B G : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] (φ_n : G) (φ : B ≃ₐ[A] B) (hφ : φ ^ orderOf φ_n = 1) :
    Module (MonoidAlgebra A (Subgroup.zpowers φ_n)) B :=
  let ρ : Subgroup.zpowers φ_n →* Module.End A B :=
    { toFun := fun h => (zpowersAction φ_n φ hφ h).toLinearMap
      map_one' := by
        ext b
        change (zpowersAction φ_n φ hφ 1) b = b
        simp
      map_mul' := fun x y => by
        ext b
        change (zpowersAction φ_n φ hφ (x * y)) b =
          (zpowersAction φ_n φ hφ x) ((zpowersAction φ_n φ hφ y) b)
        simp }
  Module.compHom B ((MonoidAlgebra.lift A (Module.End A B) (Subgroup.zpowers φ_n) ρ).toRingHom)

/-- Right-multiplication module structure of `MonoidAlgebra A (Subgroup.zpowers φ_n)` on
`MonoidAlgebra A G`. -/
abbrev rightGroupAlgebraModule {A G : Type} [CommRing A] [Group G] (φ_n : G) :
    Module (MonoidAlgebra A (Subgroup.zpowers φ_n)) (MonoidAlgebra A G) :=
  let ι : MonoidAlgebra A (Subgroup.zpowers φ_n) →ₐ[A] MonoidAlgebra A G :=
    MonoidAlgebra.mapDomainAlgHom A A (Subgroup.zpowers φ_n).subtype
  { smul := fun r x => x * ι r
    one_smul := fun x => by
      change x * ι 1 = x
      rw [map_one, mul_one]
    mul_smul := fun r s x => by
      change x * ι (r * s) = (x * ι s) * ι r
      have hcomm : Commute (ι r) (ι s) := by
        let _ : CommGroup (Subgroup.zpowers φ_n) := zpowersCommGroup φ_n
        have : r * s = s * r := mul_comm r s
        rw [Commute, SemiconjBy, ← map_mul, ← map_mul, this]
      rw [map_mul, hcomm.eq, mul_assoc]
    smul_zero := fun r => zero_mul (ι r)
    smul_add := fun r x y => add_mul x y (ι r)
    add_smul := fun r s x => by
      change x * ι (r + s) = x * ι r + x * ι s
      rw [map_add, mul_add]
    zero_smul := fun x => by
      change x * ι 0 = 0
      rw [map_zero, mul_zero] }

/-- Coefficient extension `MonoidAlgebra A G →+* MonoidAlgebra B G`. -/
abbrev coeffMapRingHom {A B G : Type} [CommRing A] [CommRing B] [Algebra A B] [Group G] :
    MonoidAlgebra A G →+* MonoidAlgebra B G :=
  MonoidAlgebra.mapRingHom G (algebraMap A B)

/-- `MonoidAlgebra B G` as a left `MonoidAlgebra A G`-module via `coeffMapRingHom`. -/
abbrev coeffExtModule {A B G : Type} [CommRing A] [CommRing B] [Algebra A B] [Group G] :
    Module (MonoidAlgebra A G) (MonoidAlgebra B G) :=
  Module.compHom (MonoidAlgebra B G) (coeffMapRingHom (A := A) (B := B) (G := G))

/-- The `φ`-twisted invariant `MonoidAlgebra A G`-submodule
`B[G]_φ = { y ∈ B[G] | (φ ⊗ 1) y = y (1 ⊗ φ_n) }`. -/
def phiInvariant {A B G : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [Fintype G] (φ_n : G) (φ : B ≃ₐ[A] B) :
    @Submodule (MonoidAlgebra A G) (MonoidAlgebra B G) _ _ coeffExtModule :=
  let _ := coeffExtModule (A := A) (B := B) (G := G)
  { carrier := { y : MonoidAlgebra B G |
      MonoidAlgebra.mapRingHom G φ.toRingHom y = y * MonoidAlgebra.single φ_n 1 }
    add_mem' := by
      intro x y hx hy
      change MonoidAlgebra.mapRingHom G φ.toRingHom (x + y) = (x + y) * MonoidAlgebra.single φ_n 1
      rw [map_add, hx, hy, add_mul]
    zero_mem' := by
      change MonoidAlgebra.mapRingHom G φ.toRingHom 0 = 0 * MonoidAlgebra.single φ_n 1
      rw [map_zero, zero_mul]
    smul_mem' := by
      intro r y hy
      change MonoidAlgebra.mapRingHom G φ.toRingHom (coeffMapRingHom r * y) =
        (coeffMapRingHom r * y) * MonoidAlgebra.single φ_n 1
      have hfix : MonoidAlgebra.mapRingHom G φ.toRingHom (coeffMapRingHom r) = coeffMapRingHom r := by
        ext g
        change φ (algebraMap A B (r.coeff g)) = algebraMap A B (r.coeff g)
        exact φ.commutes (r.coeff g)
      rw [map_mul, hfix, hy, mul_assoc] }

theorem main :
    ∀ (A B G : Type) [CommRing A] [CommRing B] [Algebra A B] [Group G] [Fintype G]
      (φ_n : G) (φ : B ≃ₐ[A] B) (hφ : φ ^ orderOf φ_n = 1),
      let _ := zpowersCommGroup φ_n
      let _ := rightGroupAlgebraModule (A := A) φ_n
      let _ := coeffGroupModule φ_n φ hφ
      let _ : @SMulCommClass (MonoidAlgebra A (Subgroup.zpowers φ_n)) (MonoidAlgebra A G)
          (MonoidAlgebra A G) (rightGroupAlgebraModule φ_n).toSMul _ :=
        ⟨fun h g x => by
          change (g * x) * MonoidAlgebra.mapDomainAlgHom A A (Subgroup.zpowers φ_n).subtype h =
            g * (x * MonoidAlgebra.mapDomainAlgHom A A (Subgroup.zpowers φ_n).subtype h)
          rw [mul_assoc]⟩
      let _ := coeffExtModule (A := A) (B := B) (G := G)
      ∃ δ : (phiInvariant φ_n φ) ≃ₗ[MonoidAlgebra A G]
          TensorProduct (MonoidAlgebra A (Subgroup.zpowers φ_n)) (MonoidAlgebra A G) B,
        ∀ (C : Finset G),
          (∀ g : G, ∃! c : C, (c : G)⁻¹ * g ∈ Subgroup.zpowers φ_n) →
          ∀ y : phiInvariant φ_n φ,
            δ y = ∑ c ∈ C,
              TensorProduct.tmul (MonoidAlgebra A (Subgroup.zpowers φ_n))
                (MonoidAlgebra.single c (1 : A)) (y.1.coeff c) := by
  sorry

end

end OMA.S_arxiv_1803_05743
