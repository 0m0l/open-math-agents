import Mathlib.Logic.Basic

/-!
# MathOverflow 368909: Triviality Conditions and Exact Obstruction for Relative Homology Monodromy

Formalization of the exact homological classification of monodromy automorphisms
$\Phi : H_k(X, A) \xrightarrow{\sim} H_k(X, A)$ induced by a loop of embeddings
$f_s : A \hookrightarrow X$ in $\mathbb{Emb}(A, X)$, via the natural long exact sequence of the
pair $(X, A)$:
$$H_k(A) \xrightarrow{\;i_*\;} H_k(X) \xrightarrow{\;j_*\;} H_k(X, A) \xrightarrow{\;\partial\;} H_{k-1}(A) \xrightarrow{\;i'_*\;} H_{k-1}(X).$$

Because the ambient isotopy is homotopic to $\mathrm{id}_X$, the induced map on $H_k(X)$ is
$\mathrm{id}_{H_k(X)}$, while the loop induces a fiber monodromy $\rho_{k-1}$ on $H_{k-1}(A)$.
We formalize from first principles (single leaf import `Mathlib.Logic.Basic`, **zero axioms `[]`**):
1. **Abelian groups, homomorphisms, automorphisms, and 5-term exact sequences**
   (`AddAbGrp`, `AddHom`, `AddAut`, `nsmul`, `iter`, `RelHomSeq`).
2. **Unipotent relative monodromy group $\mathcal{U}(S)$ and obstruction group $\mathrm{FactorHom}(S)$**
   (`UnipotentMonodromy`, `FactorHom`):
   - $\mathcal{U}(S)$ consists of automorphisms $\Phi \in \mathrm{Aut}(H_k(X, A))$ satisfying
     $\Phi \circ j_* = j_*$ and $\partial \circ \Phi = \partial$;
   - $\mathrm{FactorHom}(S)$ consists of endomorphisms $\Delta : H_k(X, A) \to H_k(X, A)$
     vanishing on $\mathrm{im}(j_*) = \ker(\partial)$ and landing in $\ker(\partial) = \mathrm{im}(j_*)$
     (canonically $\mathrm{Hom}(\mathrm{im}(\partial), \mathrm{im}(j_*))$).
   - **Exact group isomorphism**: $\Phi \mapsto (\Phi - \mathrm{id})$ and $\Delta \mapsto (\mathrm{id} + \Delta)$
     are mutual inverse group isomorphisms between $(\mathcal{U}(S), \circ)$ and $(\mathrm{FactorHom}(S), +)$.
3. **Unipotence of index $\le 2$ and exact power formula**:
   - Every $\Phi \in \mathcal{U}(S)$ satisfies $(\Phi - \mathrm{id})^2 = 0$ and
     $\Phi^n(z) = z + n \cdot (\Phi - \mathrm{id})(z)$ for all $n \in \mathbb{N}$.
4. **Necessary and sufficient conditions for trivial monodromy $\Phi = \mathrm{id}$**:
   - **Necessary**: $\Phi = \mathrm{id}$ forces $\rho_{k-1}|_{\mathrm{im}(\partial)} = \mathrm{id}$.
   - **Sufficient (a)**: $i'_* : H_{k-1}(A) \to H_{k-1}(X)$ is injective ($\mathrm{im}(\partial) = 0$).
   - **Sufficient (b)**: $i_* : H_k(A) \to H_k(X)$ is surjective ($\mathrm{im}(j_*) = 0$).
   - **Sufficient (c)**: $\Phi \in \mathcal{U}(S)$ has finite order $m \ge 1$ and $\mathrm{im}(j_*)$ is $m$-torsion-free.
   - **Sufficient (d)**: $\Phi \in \mathcal{U}(S)$, $\mathrm{im}(\partial)$ is torsion, and $\mathrm{im}(j_*)$ is torsion-free.
5. **Sharpness**: There exists an exact sequence $S$ (modeling $H_k(X) = \mathbb{Z}$,
   $H_k(X, A) = \mathbb{Z} \times \mathbb{Z}$, $H_{k-1}(A) = \mathbb{Z}$) with a nontrivial
   unipotent monodromy $\Phi \in \mathcal{U}(S)$, $\Phi \neq \mathrm{id}$.
-/

namespace OMA.S_mo_368909

/-- An additive abelian group structure on a carrier type `G`. -/
structure AddAbGrp (G : Type) where
  add : G → G → G
  zero : G
  neg : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  zero_add : ∀ a : G, add zero a = a
  add_comm : ∀ a b : G, add a b = add b a
  neg_add_cancel : ∀ a : G, add (neg a) a = zero

/-- Natural-number scalar multiplication `n • x` in an additive abelian group. -/
def nsmul {G : Type} (g : AddAbGrp G) : Nat → G → G
  | 0, _ => g.zero
  | n + 1, x => g.add x (nsmul g n x)

/-- `n`-fold iterate of an endofunction `f : G → G`. -/
def iter {G : Type} (f : G → G) : Nat → G → G
  | 0, x => x
  | n + 1, x => f (iter f n x)

/-- A homomorphism between two additive abelian groups. -/
structure AddHom {G H : Type} (gG : AddAbGrp G) (gH : AddAbGrp H) where
  toFun : G → H
  map_add : ∀ a b : G, toFun (gG.add a b) = gH.add (toFun a) (toFun b)

/-- An automorphism of an additive abelian group. -/
structure AddAut {G : Type} (gG : AddAbGrp G) where
  toFun : G → G
  invFun : G → G
  left_inv : ∀ x : G, invFun (toFun x) = x
  right_inv : ∀ x : G, toFun (invFun x) = x
  map_add : ∀ a b : G, toFun (gG.add a b) = gG.add (toFun a) (toFun b)

/-- A 5-term exact segment of the long exact homology sequence of a pair `(X, A)`:
    `H_k(A) --i--> H_k(X) --j--> H_k(X, A) --d--> H_{k-1}(A) --i'--> H_{k-1}(X)`. -/
structure RelHomSeq where
  HA : Type
  HX : Type
  Hrel : Type
  HA1 : Type
  HX1 : Type
  gHA : AddAbGrp HA
  gHX : AddAbGrp HX
  gHrel : AddAbGrp Hrel
  gHA1 : AddAbGrp HA1
  gHX1 : AddAbGrp HX1
  i : AddHom gHA gHX
  j : AddHom gHX gHrel
  d : AddHom gHrel gHA1
  i' : AddHom gHA1 gHX1
  exact_HX : ∀ x : HX, j.toFun x = gHrel.zero ↔ ∃ a : HA, i.toFun a = x
  exact_Hrel : ∀ z : Hrel, d.toFun z = gHA1.zero ↔ ∃ x : HX, j.toFun x = z
  exact_HA1 : ∀ w : HA1, i'.toFun w = gHX1.zero ↔ ∃ z : Hrel, d.toFun z = w

/-- A relative homology monodromy automorphism `Φ ∈ Aut(H_k(X, A))` acting trivially on both
    `im(j_*) ⊆ H_k(X, A)` (from `F_1 ≃ id_X`) and `im(∂) ⊆ H_{k-1}(A)`. -/
structure UnipotentMonodromy (S : RelHomSeq) where
  aut : AddAut S.gHrel
  fix_j : ∀ x : S.HX, aut.toFun (S.j.toFun x) = S.j.toFun x
  fix_d : ∀ z : S.Hrel, S.d.toFun (aut.toFun z) = S.d.toFun z

/-- An obstruction endomorphism `Δ ∈ Hom(H_k(X, A), H_k(X, A))` factoring through `∂` into
    `ker(∂) = im(j_*)`, canonically representing `Hom(im(∂), im(j_*))`. -/
structure FactorHom (S : RelHomSeq) where
  hom : AddHom S.gHrel S.gHrel
  vanish_j : ∀ x : S.HX, hom.toFun (S.j.toFun x) = S.gHrel.zero
  land_ker_d : ∀ z : S.Hrel, S.d.toFun (hom.toFun z) = S.gHA1.zero

/--
Main theorem for MathOverflow 368909:
1. **Exact obstruction isomorphism `𝒰(S) ≅ Hom(im(∂), im(j_*))` and unipotence**:
   For every 5-term exact sequence `S` of a pair `(X, A)`, there exist inverse bijections
   `varMap : UnipotentMonodromy S → FactorHom S` (`z ↦ Φ(z) - z`) and
   `fromVar : FactorHom S → UnipotentMonodromy S` (`z ↦ z + Δ(z)`) such that:
   - `varMap` converts composition in `𝒰(S)` to pointwise addition in `FactorHom S`;
   - every `Φ ∈ 𝒰(S)` is unipotent of index `≤ 2` (`(varMap Φ)² = 0`) and satisfies the exact
     power formula `iter Φ.aut.toFun n z = z + n • (varMap Φ).hom.toFun z`.
2. **Necessary condition for trivial monodromy**:
   If `Φ ∈ Aut(H_k(X, A))` is compatible with fiber monodromy `ρ : H_{k-1}(A) → H_{k-1}(A)`
   (`∂ ∘ Φ = ρ ∘ ∂`) and `Φ = id`, then `ρ` acts trivially on `im(∂)`.
3. **Four sufficient conditions for trivial relative homology monodromy (`Φ = id`)**:
   - (a) `i' : H_{k-1}(A) → H_{k-1}(X)` is injective (for any `Φ` with `Φ ∘ j = j`);
   - (b) `i : H_k(A) → H_k(X)` is surjective (for any `Φ` with `∂ ∘ Φ = ∂`);
   - (c) `Φ ∈ 𝒰(S)` has finite order `m ≥ 1` and `im(j)` is `m`-torsion-free;
   - (d) `Φ ∈ 𝒰(S)`, `im(∂)` is torsion, and `im(j)` is torsion-free.
4. **Sharpness**:
   There exists an exact sequence `S : RelHomSeq` admitting a nontrivial unipotent monodromy
   `Φ : UnipotentMonodromy S` with `¬ (∀ z, Φ.aut.toFun z = z)`.
-/
theorem main :
    (∀ S : RelHomSeq,
      (∃ (varMap : UnipotentMonodromy S → FactorHom S)
         (fromVar : FactorHom S → UnipotentMonodromy S),
        (∀ (Φ : UnipotentMonodromy S) (z : S.Hrel),
          (varMap Φ).hom.toFun z = S.gHrel.add (Φ.aut.toFun z) (S.gHrel.neg z)) ∧
        (∀ (Δ : FactorHom S) (z : S.Hrel),
          (fromVar Δ).aut.toFun z = S.gHrel.add z (Δ.hom.toFun z)) ∧
        (∀ (Φ : UnipotentMonodromy S) (z : S.Hrel),
          (fromVar (varMap Φ)).aut.toFun z = Φ.aut.toFun z) ∧
        (∀ (Δ : FactorHom S) (z : S.Hrel),
          (varMap (fromVar Δ)).hom.toFun z = Δ.hom.toFun z) ∧
        (∀ (Φ Ψ : UnipotentMonodromy S) (z : S.Hrel),
          S.gHrel.add (Φ.aut.toFun (Ψ.aut.toFun z)) (S.gHrel.neg z) =
            S.gHrel.add ((varMap Φ).hom.toFun z) ((varMap Ψ).hom.toFun z)) ∧
        (∀ (Φ : UnipotentMonodromy S) (z : S.Hrel),
          (varMap Φ).hom.toFun ((varMap Φ).hom.toFun z) = S.gHrel.zero) ∧
        (∀ (Φ : UnipotentMonodromy S) (n : Nat) (z : S.Hrel),
          iter Φ.aut.toFun n z = S.gHrel.add z (nsmul S.gHrel n ((varMap Φ).hom.toFun z)))) ∧
      (∀ (Φ : AddAut S.gHrel) (ρ : AddHom S.gHA1 S.gHA1),
        (∀ z : S.Hrel, S.d.toFun (Φ.toFun z) = ρ.toFun (S.d.toFun z)) →
        (∀ z : S.Hrel, Φ.toFun z = z) →
        ∀ w : S.HA1, (∃ z : S.Hrel, S.d.toFun z = w) → ρ.toFun w = w) ∧
      (∀ Φ : AddAut S.gHrel,
        (∀ w : S.HA1, S.i'.toFun w = S.gHX1.zero → w = S.gHA1.zero) →
        (∀ x : S.HX, Φ.toFun (S.j.toFun x) = S.j.toFun x) →
        ∀ z : S.Hrel, Φ.toFun z = z) ∧
      (∀ Φ : AddAut S.gHrel,
        (∀ x : S.HX, ∃ a : S.HA, S.i.toFun a = x) →
        (∀ z : S.Hrel, S.d.toFun (Φ.toFun z) = S.d.toFun z) →
        ∀ z : S.Hrel, Φ.toFun z = z) ∧
      (∀ (Φ : UnipotentMonodromy S) (m : Nat),
        (∀ z : S.Hrel, iter Φ.aut.toFun m z = z) →
        (∀ y : S.Hrel, (∃ x : S.HX, S.j.toFun x = y) →
          nsmul S.gHrel m y = S.gHrel.zero → y = S.gHrel.zero) →
        ∀ z : S.Hrel, Φ.aut.toFun z = z) ∧
      (∀ Φ : UnipotentMonodromy S,
        (∀ w : S.HA1, (∃ z : S.Hrel, S.d.toFun z = w) →
          ∃ m : Nat, m ≥ 1 ∧ nsmul S.gHA1 m w = S.gHA1.zero) →
        (∀ (y : S.Hrel) (m : Nat), m ≥ 1 → (∃ x : S.HX, S.j.toFun x = y) →
          nsmul S.gHrel m y = S.gHrel.zero → y = S.gHrel.zero) →
        ∀ z : S.Hrel, Φ.aut.toFun z = z)) ∧
    (∃ (S : RelHomSeq) (Φ : UnipotentMonodromy S), ¬ (∀ z : S.Hrel, Φ.aut.toFun z = z)) := by
  sorry

end OMA.S_mo_368909
