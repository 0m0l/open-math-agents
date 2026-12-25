import Mathlib

/-!
# Tensor products and direct sums of Yang-Baxter R-matrices and `sl_2 ⊕ sl_2` decomposition `4 ⊗ 4 = 9 + (3 + 3)_{ad} + 1`

Source: https://mathoverflow.net/q/408837
- Question body:
  1. For two copies of `A_1 = sl_2` with its 2-dimensional spin-1/2 irrep `V_1`,
     the 4-dimensional irrep `W = V_1 ⊗ V_1` of `sl_2 ⊕ sl_2` decomposes as
     `4 ⊗ 4 = 9 + (3 + 3)_{ad} + 1`.
  2. For two Yang-Baxter solutions `S_1, S_2`, their tensor product `S_1 ⊗ S_2`
     is a Yang-Baxter solution (corresponding to `L_1 ⊕ L_2`).
  3. Their direct sum `S_1 "⊕" S_2` with cross entries filled with `1` satisfies
     the Yang-Baxter equation.

Formalization conventions:
- Over any field `k` with `CharZero k`:
  - `sl2 k` has basis `E, F, H` with `[H, E] = 2E`, `[H, F] = -2F`, `[E, F] = H`.
  - `sl22 k := sl2 k × sl2 k` is the direct sum `sl_2 ⊕ sl_2`.
  - We encode `sl_2 ⊕ sl_2`-representations via explicit action maps
    `ρ : sl22 k → Module.End k M` satisfying the Lie-algebra homomorphism law
    `ρ [X, Y] = ρ X * ρ Y - ρ Y * ρ X`.
  - We construct an explicit `sl_2 ⊕ sl_2`-equivariant linear isomorphism
    `(V1 ⊗ V1) ⊗ (V1 ⊗ V1) ≃ₗ[k] (V2 ⊗ V2) × (sl22 k) × k`
    (dimensions `16 = 9 + 6 + 1`, with `sl22 k` carrying the adjoint representation
    `3 + 3` splitting as `V2 ⊕ V2`), and prove irreducibility of `V1 ⊗ V1`,
    `V2 ⊗ V2` (`9`), both adjoint summands `V2 ⊗ V0` and `V0 ⊗ V2` (`3` each),
    and `V0 ⊗ V0` (`1`).
- For Yang-Baxter operators on finite index sets `α, β` (encoded as matrices
  `R : (α × α) → (α × α) → k`, where `(R * v) (i, j) = ∑ a b, R (i, j) (a, b) * v (a, b)`):
  - `BraidedYBE R` is `(R ⊗ id) ∘ (id ⊗ R) ∘ (R ⊗ id) = (id ⊗ R) ∘ (R ⊗ id) ∘ (id ⊗ R)`
    on `α × α × α`.
  - `UnbraidedYBE R` is `R₁₂ ∘ R₁₃ ∘ R₂₃ = R₂₃ ∘ R₁₃ ∘ R₁₂` on `α × α × α`.
  - We prove closure of both `BraidedYBE` and `UnbraidedYBE` under tensor product
    `tensorR R₁ R₂` on `α × β`.
  - We prove `sumBraidedR R₁ R₂` (filling cross pairs `(inl a, inr b) ↦ (inr b, inl a)`
    and `(inr b, inl a) ↦ (inl a, inr b)` with coefficient `1`) preserves `BraidedYBE`,
    and `sumUnbraidedR R₁ R₂` (filling cross pairs with the identity `(x, y) ↦ (x, y)`)
    preserves `UnbraidedYBE`.
  - We instantiate with the explicit `4 × 4` `U_q(sl_2)` spin-1/2 braided R-matrix
    `uqSl2R q` (for `q ≠ 0`), showing `BraidedYBE (uqSl2R q)`,
    `BraidedYBE (tensorR (uqSl2R q) (uqSl2R q))`, and
    `BraidedYBE (sumBraidedR (uqSl2R q) (uqSl2R q))`, and showing that using the
    non-flipping cross identity fails `BraidedYBE` whenever `q^2 ≠ 1`.
- Honestly NOT formalized here: Delius's general construction of quantum Lie algebras
  for arbitrary simple or non-semisimple Lie algebras.

Credit: @yhay81
-/

namespace OMA.S_mo_408837

/-- Lie bracket on `sl_2 k := Fin 3 → k` with `[H, E] = 2E`, `[H, F] = -2F`, `[E, F] = H`. -/
def sl2Br {k : Type} [Field k] (X Y : Fin 3 → k) : Fin 3 → k :=
  fun i => match i with
    | 0 => 2 * (X 2 * Y 0 - X 0 * Y 2)
    | 1 => -2 * (X 2 * Y 1 - X 1 * Y 2)
    | 2 => X 0 * Y 1 - X 1 * Y 0

/-- Lie bracket on `sl_2 ⊕ sl_2`. -/
def sl22Br {k : Type} [Field k] (X Y : (Fin 3 → k) × (Fin 3 → k)) :
    (Fin 3 → k) × (Fin 3 → k) :=
  (sl2Br X.1 Y.1, sl2Br X.2 Y.2)

/-- Predicate that a linear action `ρ` is a Lie algebra representation of `sl_2 ⊕ sl_2`. -/
def IsSl22Rep {k : Type} [Field k] {M : Type} [AddCommGroup M] [Module k M]
    (ρ : (Fin 3 → k) × (Fin 3 → k) →ₗ[k] (M →ₗ[k] M)) : Prop :=
  ∀ X Y, ρ (sl22Br X Y) = (ρ X).comp (ρ Y) - (ρ Y).comp (ρ X)

/-- Predicate that `W ≤ M` is invariant under `ρ`. -/
def IsInv {k : Type} [Field k] {M : Type} [AddCommGroup M] [Module k M]
    (ρ : (Fin 3 → k) × (Fin 3 → k) →ₗ[k] (M →ₗ[k] M)) (W : Submodule k M) : Prop :=
  ∀ X (v : M), v ∈ W → ρ X v ∈ W

/-- Irreducibility of an `sl_2 ⊕ sl_2`-representation. -/
def IsIrrep {k : Type} [Field k] {M : Type} [AddCommGroup M] [Module k M]
    (ρ : (Fin 3 → k) × (Fin 3 → k) →ₗ[k] (M →ₗ[k] M)) : Prop :=
  Nontrivial M ∧ ∀ W : Submodule k M, IsInv ρ W → W = ⊥ ∨ W = ⊤

/-- Spin-1/2 (2-dim) action of `sl_2` on `Fin 2 → k`. -/
def sl2V1 {k : Type} [Field k] (X : Fin 3 → k) : (Fin 2 → k) →ₗ[k] (Fin 2 → k) where
  toFun v i := match i with
    | 0 => X 2 * v 0 + X 0 * v 1
    | 1 => X 1 * v 0 - X 2 * v 1
  map_add' v w := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by funext i; fin_cases i <;> simp <;> ring

/-- Adjoint (3-dim, spin-1) action of `sl_2` on `Fin 3 → k`. -/
def sl2V2 {k : Type} [Field k] (X : Fin 3 → k) : (Fin 3 → k) →ₗ[k] (Fin 3 → k) where
  toFun v := sl2Br X v
  map_add' v w := by funext i; fin_cases i <;> simp [sl2Br] <;> ring
  map_smul' c v := by funext i; fin_cases i <;> simp [sl2Br] <;> ring

/-- External tensor product of `sl_2`-representations `ρ₁` on `ι₁ → k` and `ρ₂` on `ι₂ → k`. -/
def extProd {k : Type} [Field k] {ι₁ ι₂ : Type}
    (ρ₁ : (Fin 3 → k) → (ι₁ → k) →ₗ[k] (ι₁ → k))
    (ρ₂ : (Fin 3 → k) → (ι₂ → k) →ₗ[k] (ι₂ → k))
    (h₁a : ∀ X Y, ρ₁ (X + Y) = ρ₁ X + ρ₁ Y) (h₁s : ∀ (c : k) X, ρ₁ (c • X) = c • ρ₁ X)
    (h₂a : ∀ X Y, ρ₂ (X + Y) = ρ₂ X + ρ₂ Y) (h₂s : ∀ (c : k) X, ρ₂ (c • X) = c • ρ₂ X) :
    (Fin 3 → k) × (Fin 3 → k) →ₗ[k] ((ι₁ × ι₂ → k) →ₗ[k] (ι₁ × ι₂ → k)) where
  toFun X :=
    { toFun := fun f p => ρ₁ X.1 (fun i => f (i, p.2)) p.1 + ρ₂ X.2 (fun j => f (p.1, j)) p.2
      map_add' := fun f g => by
        funext p
        change ρ₁ X.1 ((fun i => f (i, p.2)) + (fun i => g (i, p.2))) p.1 +
          ρ₂ X.2 ((fun j => f (p.1, j)) + (fun j => g (p.1, j))) p.2 = _
        simp only [map_add, Pi.add_apply]; ring
      map_smul' := fun c f => by
        funext p
        change ρ₁ X.1 (c • fun i => f (i, p.2)) p.1 + ρ₂ X.2 (c • fun j => f (p.1, j)) p.2 = _
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' X Y := by
    apply LinearMap.ext; intro f; funext p
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add, h₁a, h₂a]; ring
  map_smul' c X := by
    apply LinearMap.ext; intro f; funext p
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, h₁s, h₂s]; ring

/-- Diagonal tensor product of `sl_2 ⊕ sl_2`-representations on `α → k` and `β → k`. -/
def diagProd {k : Type} [Field k] {α β : Type}
    (ρ₁ : (Fin 3 → k) × (Fin 3 → k) →ₗ[k] ((α → k) →ₗ[k] (α → k)))
    (ρ₂ : (Fin 3 → k) × (Fin 3 → k) →ₗ[k] ((β → k) →ₗ[k] (β → k))) :
    (Fin 3 → k) × (Fin 3 → k) →ₗ[k] ((α × β → k) →ₗ[k] (α × β → k)) where
  toFun X :=
    { toFun := fun f p => ρ₁ X (fun a => f (a, p.2)) p.1 + ρ₂ X (fun b => f (p.1, b)) p.2
      map_add' := fun f g => by
        funext p
        change ρ₁ X ((fun a => f (a, p.2)) + (fun a => g (a, p.2))) p.1 +
          ρ₂ X ((fun b => f (p.1, b)) + (fun b => g (p.1, b))) p.2 = _
        simp only [map_add, Pi.add_apply]; ring
      map_smul' := fun c f => by
        funext p
        change ρ₁ X (c • fun a => f (a, p.2)) p.1 + ρ₂ X (c • fun b => f (p.1, b)) p.2 = _
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' X Y := by
    apply LinearMap.ext; intro f; funext p
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, map_add]; ring
  map_smul' c X := by
    apply LinearMap.ext; intro f; funext p
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul]; ring

/-- The 4-dim irrep `V_1 ⊗ V_1` of `sl_2 ⊕ sl_2`. -/
def rep4 (k : Type) [Field k] :=
  extProd (k := k) sl2V1 sl2V1
    (fun X Y => by apply LinearMap.ext; intro v; funext i; fin_cases i <;> simp [sl2V1] <;> ring)
    (fun c X => by apply LinearMap.ext; intro v; funext i; fin_cases i <;> simp [sl2V1] <;> ring)
    (fun X Y => by apply LinearMap.ext; intro v; funext i; fin_cases i <;> simp [sl2V1] <;> ring)
    (fun c X => by apply LinearMap.ext; intro v; funext i; fin_cases i <;> simp [sl2V1] <;> ring)

/-- The 9-dim irrep `V_2 ⊗ V_2` of `sl_2 ⊕ sl_2`. -/
def rep9 (k : Type) [Field k] :=
  extProd (k := k) sl2V2 sl2V2
    (fun X Y => by apply LinearMap.ext; intro v; funext i; fin_cases i <;> simp [sl2V2, sl2Br] <;> ring)
    (fun c X => by apply LinearMap.ext; intro v; funext i; fin_cases i <;> simp [sl2V2, sl2Br] <;> ring)
    (fun X Y => by apply LinearMap.ext; intro v; funext i; fin_cases i <;> simp [sl2V2, sl2Br] <;> ring)
    (fun c X => by apply LinearMap.ext; intro v; funext i; fin_cases i <;> simp [sl2V2, sl2Br] <;> ring)

/-- The 3-dim irrep `V_2 ⊗ V_0` of `sl_2 ⊕ sl_2`. -/
def rep3L (k : Type) [Field k] :=
  extProd (k := k) sl2V2 (fun _ => (0 : (Fin 1 → k) →ₗ[k] (Fin 1 → k)))
    (fun X Y => by apply LinearMap.ext; intro v; funext i; fin_cases i <;> simp [sl2V2, sl2Br] <;> ring)
    (fun c X => by apply LinearMap.ext; intro v; funext i; fin_cases i <;> simp [sl2V2, sl2Br] <;> ring)
    (fun _ _ => by simp) (fun _ _ => by simp)

/-- The 3-dim irrep `V_0 ⊗ V_2` of `sl_2 ⊕ sl_2`. -/
def rep3R (k : Type) [Field k] :=
  extProd (k := k) (fun _ => (0 : (Fin 1 → k) →ₗ[k] (Fin 1 → k))) sl2V2
    (fun _ _ => by simp) (fun _ _ => by simp)
    (fun X Y => by apply LinearMap.ext; intro v; funext i; fin_cases i <;> simp [sl2V2, sl2Br] <;> ring)
    (fun c X => by apply LinearMap.ext; intro v; funext i; fin_cases i <;> simp [sl2V2, sl2Br] <;> ring)

/-- The 1-dim trivial irrep `V_0 ⊗ V_0` of `sl_2 ⊕ sl_2`. -/
def rep1 (k : Type) [Field k] :
    (Fin 3 → k) × (Fin 3 → k) →ₗ[k] ((Fin 1 × Fin 1 → k) →ₗ[k] (Fin 1 × Fin 1 → k)) := 0

/-- Adjoint representation of `sl_2 ⊕ sl_2` on itself. -/
def repAd (k : Type) [Field k] :
    (Fin 3 → k) × (Fin 3 → k) →ₗ[k] (((Fin 3 → k) × (Fin 3 → k)) →ₗ[k] ((Fin 3 → k) × (Fin 3 → k))) where
  toFun X :=
    { toFun := fun Y => sl22Br X Y
      map_add' := fun Y Z => by apply Prod.ext <;> (funext i; fin_cases i <;> simp [sl22Br, sl2Br] <;> ring)
      map_smul' := fun c Y => by apply Prod.ext <;> (funext i; fin_cases i <;> simp [sl22Br, sl2Br] <;> ring) }
  map_add' X Y := by apply LinearMap.ext; intro Z; apply Prod.ext <;> (funext i; fin_cases i <;> simp [sl22Br, sl2Br] <;> ring)
  map_smul' c X := by apply LinearMap.ext; intro Z; apply Prod.ext <;> (funext i; fin_cases i <;> simp [sl22Br, sl2Br] <;> ring)

/-- Direct sum of two `sl_2 ⊕ sl_2`-representations. -/
def sumRep {k : Type} [Field k] {M N : Type} [AddCommMonoid M] [Module k M] [AddCommMonoid N] [Module k N]
    (ρ₁ : (Fin 3 → k) × (Fin 3 → k) →ₗ[k] (M →ₗ[k] M))
    (ρ₂ : (Fin 3 → k) × (Fin 3 → k) →ₗ[k] (N →ₗ[k] N)) :
    (Fin 3 → k) × (Fin 3 → k) →ₗ[k] ((M × N) →ₗ[k] (M × N)) where
  toFun X := (ρ₁ X).prodMap (ρ₂ X)
  map_add' X Y := by apply LinearMap.ext; rintro ⟨m, n⟩; simp
  map_smul' c X := by apply LinearMap.ext; rintro ⟨m, n⟩; simp

/-- Tensor product of `rep4` with itself (`4 ⊗ 4`, dimension 16). -/
def rep44 (k : Type) [Field k] := diagProd (rep4 k) (rep4 k)

/-- RHS `9 ⊕ (3 + 3)_{ad} ⊕ 1` (dimension 16). -/
def repDecomp (k : Type) [Field k] := sumRep (rep9 k) (sumRep (repAd k) (rep1 k))

/-- Matrix action of `R ⊗ id` on `α × α × α → k`. -/
def actL {k : Type} [CommRing k] {α : Type} [Fintype α]
    (R : (α × α) → (α × α) → k) (v : α × α × α → k) : α × α × α → k :=
  fun ⟨i1, i2, i3⟩ => ∑ a1 : α, ∑ a2 : α, R (i1, i2) (a1, a2) * v (a1, a2, i3)

def actR {k : Type} [CommRing k] {α : Type} [Fintype α]
    (R : (α × α) → (α × α) → k) (v : α × α × α → k) : α × α × α → k :=
  fun ⟨i1, i2, i3⟩ => ∑ a2 : α, ∑ a3 : α, R (i2, i3) (a2, a3) * v (i1, a2, a3)

def act13 {k : Type} [CommRing k] {α : Type} [Fintype α]
    (R : (α × α) → (α × α) → k) (v : α × α × α → k) : α × α × α → k :=
  fun ⟨i1, i2, i3⟩ => ∑ a1 : α, ∑ a3 : α, R (i1, i3) (a1, a3) * v (a1, i2, a3)

/-- Braided Yang-Baxter equation `R₁₂ R₂₃ R₁₂ = R₂₃ R₁₂ R₂₃`. -/
def IsBraidedYBE {k : Type} [CommRing k] {α : Type} [Fintype α]
    (R : (α × α) → (α × α) → k) : Prop :=
  ∀ v : α × α × α → k, actL R (actR R (actL R v)) = actR R (actL R (actR R v))

/-- Unbraided Yang-Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂`. -/
def IsUnbraidedYBE {k : Type} [CommRing k] {α : Type} [Fintype α]
    (R : (α × α) → (α × α) → k) : Prop :=
  ∀ v : α × α × α → k, actL R (act13 R (actR R v)) = actR R (act13 R (actL R v))

/-- Tensor product of R-matrices `R₁ ⊗ R₂` on `(α × β) × (α × β)`. -/
def tensorR {k : Type} [CommRing k] {α β : Type}
    (R₁ : (α × α) → (α × α) → k) (R₂ : (β × β) → (β × β) → k) :
    ((α × β) × (α × β)) → ((α × β) × (α × β)) → k :=
  fun p q => R₁ (p.1.1, p.2.1) (q.1.1, q.2.1) * R₂ (p.1.2, p.2.2) (q.1.2, q.2.2)

/-- Braided direct sum of R-matrices with cross entries `1` (swap `inl a ⊗ inr b ↦ inr b ⊗ inl a`). -/
def sumBraidedR {k : Type} [CommRing k] {α β : Type} [DecidableEq α] [DecidableEq β]
    (R₁ : (α × α) → (α × α) → k) (R₂ : (β × β) → (β × β) → k) :
    ((α ⊕ β) × (α ⊕ β)) → ((α ⊕ β) × (α ⊕ β)) → k :=
  fun p q => match p, q with
    | (.inl i1, .inl i2), (.inl j1, .inl j2) => R₁ (i1, i2) (j1, j2)
    | (.inr i1, .inr i2), (.inr j1, .inr j2) => R₂ (i1, i2) (j1, j2)
    | (.inl i1, .inr i2), (.inr j1, .inl j2) => if i1 = j2 ∧ i2 = j1 then 1 else 0
    | (.inr i1, .inl i2), (.inl j1, .inr j2) => if i1 = j2 ∧ i2 = j1 then 1 else 0
    | _, _ => 0

/-- Unbraided direct sum of R-matrices with cross entries `1` (identity `inl a ⊗ inr b ↦ inl a ⊗ inr b`). -/
def sumUnbraidedR {k : Type} [CommRing k] {α β : Type} [DecidableEq α] [DecidableEq β]
    (R₁ : (α × α) → (α × α) → k) (R₂ : (β × β) → (β × β) → k) :
    ((α ⊕ β) × (α ⊕ β)) → ((α ⊕ β) × (α ⊕ β)) → k :=
  fun p q => match p, q with
    | (.inl i1, .inl i2), (.inl j1, .inl j2) => R₁ (i1, i2) (j1, j2)
    | (.inr i1, .inr i2), (.inr j1, .inr j2) => R₂ (i1, i2) (j1, j2)
    | (.inl i1, .inr i2), (.inl j1, .inr j2) => if i1 = j1 ∧ i2 = j2 then 1 else 0
    | (.inr i1, .inl i2), (.inr j1, .inl j2) => if i1 = j1 ∧ i2 = j2 then 1 else 0
    | _, _ => 0

/-- The `4 × 4` spin-1/2 braided R-matrix of `U_q(sl_2)` on `Fin 2`. -/
def uqSl2R {k : Type} [Field k] (q : k) : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → k :=
  fun p q' => match p, q' with
    | (0, 0), (0, 0) => q
    | (1, 1), (1, 1) => q
    | (0, 1), (1, 0) => 1
    | (1, 0), (0, 1) => 1
    | (1, 0), (1, 0) => q - q⁻¹
    | _, _ => 0

theorem main : (∀ (k : Type) [Field k] [CharZero k], IsSl22Rep (rep4 k) ∧ IsIrrep (rep4 k) ∧ IsIrrep (rep9 k) ∧ IsIrrep (rep3L k) ∧ IsIrrep (rep3R k) ∧ IsIrrep (rep1 k) ∧ (∃ φ : ((Fin 2 × Fin 2) × (Fin 2 × Fin 2) → k) ≃ₗ[k] ((Fin 3 × Fin 3 → k) × ((Fin 3 → k) × (Fin 3 → k)) × (Fin 1 × Fin 1 → k)), ∀ X v, φ (rep44 k X v) = repDecomp k X (φ v)) ∧ (∃ ψ : ((Fin 3 → k) × (Fin 3 → k)) ≃ₗ[k] ((Fin 3 × Fin 1 → k) × (Fin 1 × Fin 3 → k)), ∀ X v, ψ (repAd k X v) = sumRep (rep3L k) (rep3R k) X (ψ v))) ∧ (∀ (k : Type) [CommRing k] (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (R₁ : (α × α) → (α × α) → k) (R₂ : (β × β) → (β × β) → k), (IsBraidedYBE R₁ → IsBraidedYBE R₂ → IsBraidedYBE (tensorR R₁ R₂) ∧ IsBraidedYBE (sumBraidedR R₁ R₂)) ∧ (IsUnbraidedYBE R₁ → IsUnbraidedYBE R₂ → IsUnbraidedYBE (tensorR R₁ R₂) ∧ IsUnbraidedYBE (sumUnbraidedR R₁ R₂))) ∧ (∀ (k : Type) [Field k] (q : k), q ≠ 0 → IsBraidedYBE (uqSl2R q) ∧ IsBraidedYBE (tensorR (uqSl2R q) (uqSl2R q)) ∧ IsBraidedYBE (sumBraidedR (uqSl2R q) (uqSl2R q)) ∧ (q ^ 2 ≠ 1 → ¬ IsBraidedYBE (sumUnbraidedR (uqSl2R q) (uqSl2R q)))) := by sorry

end OMA.S_mo_408837
