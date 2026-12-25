import Mathlib

/-!
# The Hochschild-Serre exact sequence `0 → Pic(X) → Pic(X̄)^G → Br(k) → Br(k(X))`

Source: https://mathoverflow.net/questions/337552
- Question body: Studies a del Pezzo surface `X` over a characteristic-`0` field `k`, the relative
  Brauer group `N := ker(Br(k) → Br(k(X)))`, and the Hochschild-Serre exact sequence
  `0 → Pic(X) → Pic(X̄)^{Gal(k̄/k)} → Br(k) → Br(k(X))` assigning to each Galois-invariant
  divisor class a Brauer class (Tits algebra).

Formalized as the exact algebraic theorem in explicit inhomogeneous group cohomology
(`Z¹, B¹, H¹` and `Z², B², H²`) for any group `G` and any two `G`-equivariant short exact
sequences of additive abelian groups
- `0 → U →[i] M →[q] P → 0` (modeling `0 → k̄ˣ → k̄(X)ˣ → P(X̄) → 0`), and
- `0 → P →[j] D →[π] Pic → 0` (modeling `0 → P(X̄) → Div(X̄) → Pic(X̄) → 0`),
assuming `Z¹(G, U) = B¹(G, U)` (Hilbert 90 over `k`), `Z¹(G, M) = B¹(G, M)` (Hilbert 90 over
`k(X)`), and `Z¹(G, D) = B¹(G, D)` (Shapiro's lemma for the permutation module `Div(X̄)`):
1. `P^G = q(M^G)` (so `P(X) = P(X̄)^G`).
2. There exist canonical connecting homomorphisms `δ₁ : Pic^G →+ H¹(G, P)` and
   `δ₂ : H¹(G, P) →+ H²(G, U)` (explicitly characterized by lifting along `π` and `q`),
   such that `δ₁` is surjective, `δ₂` is injective, `ker(δ₁) = im(D^G → Pic^G)`, and
   `im(δ₂) = N := ker(i_* : H²(G, U) →+ H²(G, M))`.
3. Consequently the composite Tits-algebra homomorphism `τ := δ₂ ∘ δ₁ : Pic^G →+ H²(G, U)`
   satisfies `ker(τ) = im(D^G → Pic^G)` and `im(τ) = N`, inducing an additive equivalence
   `Pic^G ⧸ im(D^G → Pic^G) ≃+ N`, and yielding an injection `D^G ⧸ j(P^G) →+ Pic^G` with
   image `ker(τ)`.
4. For any subgroup `H ≤ G`, restriction `res_H : H²(G, U) →+ H²(H, U)` commutes with the
   corresponding Tits-algebra map `τ_H` and maps `N` into `ker(H²(H, U) →+ H²(H, M))`.

Conventions:
- Additive notation is used for all coefficient `G`-modules.
- `H¹(G, A)` is `Z¹(G, A) ⧸ B¹_sub(G, A)` and `H²(G, A)` is `Z²(G, A) ⧸ B²_sub(G, A)`.

Not formalized: classification of Galois actions on `Pic(X̄)` for specific del Pezzo degrees,
Severi-Brauer varieties `SB(A)`, or when `N` is cyclic for particular fields `k`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_337552

/-- `G`-fixed points of a `G`-module `A`. -/
def fixedSub (G : Type u) [Group G] (A : Type u) [AddCommGroup A] [DistribMulAction G A] :
    AddSubgroup A where
  carrier := {a | ∀ g : G, g • a = a}
  zero_mem' g := smul_zero g
  add_mem' ha hb g := by rw [smul_add, ha g, hb g]
  neg_mem' ha g := by rw [smul_neg, ha g]

/-- Inhomogeneous `1`-cocycles `Z¹(G, A)`. -/
def Z1 (G : Type u) [Group G] (A : Type u) [AddCommGroup A] [DistribMulAction G A] :
    AddSubgroup (G → A) where
  carrier := {c | ∀ g h : G, c (g * h) = g • c h + c g}
  zero_mem' g h := by simp
  add_mem' ha hb g h := by simp only [Pi.add_apply, ha g h, hb g h, smul_add]; abel
  neg_mem' ha g h := by simp only [Pi.neg_apply, ha g h, smul_neg]; abel

/-- Inhomogeneous `1`-coboundaries inside `Z¹(G, A)`. -/
def B1Sub (G : Type u) [Group G] (A : Type u) [AddCommGroup A] [DistribMulAction G A] :
    AddSubgroup (Z1 G A) where
  carrier := {c | ∃ a : A, ∀ g : G, c.1 g = g • a - a}
  zero_mem' := ⟨0, fun g => by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, fun g => ?_⟩
    simp only [AddSubgroup.coe_add, Pi.add_apply, ha g, hb g, smul_add]
    abel
  neg_mem' := by
    rintro _ ⟨a, ha⟩
    refine ⟨-a, fun g => ?_⟩
    simp only [AddSubgroup.coe_neg, Pi.neg_apply, ha g, smul_neg]
    abel

/-- First inhomogeneous group cohomology `H¹(G, A) = Z¹(G, A) ⧸ B¹(G, A)`. -/
abbrev H1 (G : Type u) [Group G] (A : Type u) [AddCommGroup A] [DistribMulAction G A] : Type u :=
  Z1 G A ⧸ B1Sub G A

/-- Inhomogeneous `2`-cocycles `Z²(G, A)`. -/
def Z2 (G : Type u) [Group G] (A : Type u) [AddCommGroup A] [DistribMulAction G A] :
    AddSubgroup (G × G → A) where
  carrier := {c | ∀ g h k : G, g • c (h, k) - c (g * h, k) + c (g, h * k) - c (g, h) = 0}
  zero_mem' g h k := by simp
  add_mem' := by
    intro a b ha hb g h k
    have h1 := ha g h k
    have h2 := hb g h k
    simp only [Pi.add_apply, smul_add]
    calc g • a (h, k) + g • b (h, k) - (a (g * h, k) + b (g * h, k)) +
          (a (g, h * k) + b (g, h * k)) - (a (g, h) + b (g, h))
        = (g • a (h, k) - a (g * h, k) + a (g, h * k) - a (g, h)) +
          (g • b (h, k) - b (g * h, k) + b (g, h * k) - b (g, h)) := by abel
      _ = 0 + 0 := by rw [h1, h2]
      _ = 0 := add_zero 0
  neg_mem' := by
    intro a ha g h k
    have h1 := ha g h k
    simp only [Pi.neg_apply, smul_neg]
    calc -(g • a (h, k)) - -a (g * h, k) + -a (g, h * k) - -a (g, h)
        = -(g • a (h, k) - a (g * h, k) + a (g, h * k) - a (g, h)) := by abel
      _ = -0 := by rw [h1]
      _ = 0 := neg_zero

/-- Inhomogeneous `2`-coboundaries inside `Z²(G, A)`. -/
def B2Sub (G : Type u) [Group G] (A : Type u) [AddCommGroup A] [DistribMulAction G A] :
    AddSubgroup (Z2 G A) where
  carrier := {c | ∃ b : G → A, ∀ g h : G, c.1 (g, h) = g • b h - b (g * h) + b g}
  zero_mem' := ⟨0, fun g h => by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, fun g h => ?_⟩
    simp only [AddSubgroup.coe_add, Pi.add_apply, ha g h, hb g h, smul_add]
    abel
  neg_mem' := by
    rintro _ ⟨a, ha⟩
    refine ⟨-a, fun g h => ?_⟩
    simp only [AddSubgroup.coe_neg, Pi.neg_apply, ha g h, smul_neg]
    abel

/-- Second inhomogeneous group cohomology `H²(G, A) = Z²(G, A) ⧸ B²(G, A)`. -/
abbrev H2 (G : Type u) [Group G] (A : Type u) [AddCommGroup A] [DistribMulAction G A] : Type u :=
  Z2 G A ⧸ B2Sub G A

/-- Pushforward on `Z²` along a `G`-equivariant additive homomorphism. -/
def mapZ2 {G A B : Type u} [Group G] [AddCommGroup A] [AddCommGroup B]
    [DistribMulAction G A] [DistribMulAction G B]
    (f : A →+ B) (hf : ∀ (g : G) (a : A), f (g • a) = g • f a) :
    Z2 G A →+ Z2 G B where
  toFun c := ⟨fun p => f (c.1 p), fun g h k => by
    have h0 := congrArg f (c.2 g h k)
    simp only [map_sub, map_add, map_zero, hf] at h0
    exact h0⟩
  map_zero' := by ext p; simp
  map_add' c₁ c₂ := by ext p; simp

/-- Pushforward on `H²` along a `G`-equivariant additive homomorphism. -/
def mapH2 {G A B : Type u} [Group G] [AddCommGroup A] [AddCommGroup B]
    [DistribMulAction G A] [DistribMulAction G B]
    (f : A →+ B) (hf : ∀ (g : G) (a : A), f (g • a) = g • f a) :
    H2 G A →+ H2 G B :=
  QuotientAddGroup.lift (B2Sub G A) ((QuotientAddGroup.mk' (B2Sub G B)).comp (mapZ2 f hf)) (by
    rintro c ⟨b, hb⟩
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]
    exact ⟨fun g => f (b g), fun g h => by
      change f (c.1 (g, h)) = _
      rw [hb g h, map_add, map_sub, hf]⟩)

/-- Restriction on `Z²` to a subgroup `H ≤ G`. -/
def resZ2 {G A : Type u} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (H : Subgroup G) : Z2 G A →+ Z2 H A where
  toFun c := ⟨fun p => c.1 (p.1.1, p.2.1), fun g h k => c.2 g.1 h.1 k.1⟩
  map_zero' := by ext p; rfl
  map_add' _ _ := by ext p; rfl

/-- Restriction on `H²` to a subgroup `H ≤ G`. -/
def resH2 {G A : Type u} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (H : Subgroup G) : H2 G A →+ H2 H A :=
  QuotientAddGroup.lift (B2Sub G A) ((QuotientAddGroup.mk' (B2Sub H A)).comp (resZ2 H)) (by
    rintro c ⟨b, hb⟩
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]
    exact ⟨fun g => b g.1, fun g h => hb g.1 h.1⟩)

/-- Fixed-point map induced by a `G`-equivariant additive homomorphism. -/
def mapFixed {G A B : Type u} [Group G] [AddCommGroup A] [AddCommGroup B]
    [DistribMulAction G A] [DistribMulAction G B]
    (f : A →+ B) (hf : ∀ (g : G) (a : A), f (g • a) = g • f a) :
    fixedSub G A →+ fixedSub G B where
  toFun a := ⟨f a.1, fun g => by rw [← hf, a.2 g]⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem main : ∀ (G U M P D Pic : Type u) [Group G] [AddCommGroup U] [AddCommGroup M] [AddCommGroup P] [AddCommGroup D] [AddCommGroup Pic] [DistribMulAction G U] [DistribMulAction G M] [DistribMulAction G P] [DistribMulAction G D] [DistribMulAction G Pic] (i : U →+ M) (q : M →+ P) (j : P →+ D) (π : D →+ Pic) (hi : ∀ (g : G) (a : U), i (g • a) = g • i a) (_hq : ∀ (g : G) (a : M), q (g • a) = g • q a) (hj : ∀ (g : G) (a : P), j (g • a) = g • j a) (hπ : ∀ (g : G) (a : D), π (g • a) = g • π a), Function.Injective i → Function.Surjective q → (∀ m, q m = 0 ↔ ∃ u, i u = m) → Function.Injective j → Function.Surjective π → (∀ d, π d = 0 ↔ ∃ p, j p = d) → (∀ c : Z1 G U, c ∈ B1Sub G U) → (∀ c : Z1 G M, c ∈ B1Sub G M) → (∀ c : Z1 G D, c ∈ B1Sub G D) → (∀ p : fixedSub G P, ∃ m : fixedSub G M, q m.1 = p.1) ∧ (∃ (δ₁ : fixedSub G Pic →+ H1 G P) (δ₂ : H1 G P →+ H2 G U) (ι : (fixedSub G D ⧸ (mapFixed j hj).range) →+ fixedSub G Pic), (∀ (x : fixedSub G Pic) (d : D), π d = x.1 → ∃ p : Z1 G P, (∀ g, j (p.1 g) = g • d - d) ∧ δ₁ x = QuotientAddGroup.mk p) ∧ (∀ (p : Z1 G P) (m : G → M), (∀ g, q (m g) = p.1 g) → ∃ u : Z2 G U, (∀ g h, i (u.1 (g, h)) = g • m h - m (g * h) + m g) ∧ δ₂ (QuotientAddGroup.mk p) = QuotientAddGroup.mk u) ∧ Function.Injective ι ∧ ι.range = δ₁.ker ∧ Function.Surjective δ₁ ∧ Function.Injective δ₂ ∧ δ₂.range = (mapH2 i hi).ker ∧ (δ₂.comp δ₁).ker = (mapFixed π hπ).range ∧ (δ₂.comp δ₁).range = (mapH2 i hi).ker ∧ Nonempty ((fixedSub G Pic ⧸ (mapFixed π hπ).range) ≃+ (mapH2 i hi).ker) ∧ ∀ (H : Subgroup G) (x : fixedSub G Pic), resH2 H (δ₂ (δ₁ x)) ∈ (mapH2 (G := H) i (fun g a => hi g.1 a)).ker) := by sorry

end OMA.S_mo_337552
