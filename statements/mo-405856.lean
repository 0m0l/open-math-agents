import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Rat.Defs

namespace OMA.S_mo_405856

/-- Smooth short Weierstrass elliptic curves $y^2 = x^3 + Ax + B$ over a field $F$
(with discriminant $\Delta = -16(4A^3 + 27B^2) \ne 0$). -/
def ShortWeierstrass (F : Type*) [Field F] : Type _ :=
  {p : F × F // 4 * p.1 ^ 3 + 27 * p.2 ^ 2 ≠ 0}

/-- $F$-isomorphism of smooth short Weierstrass elliptic curves over a field of
characteristic $\ne 2, 3$: $(A', B') = (u^4 A, u^6 B)$ for some $u \in F^\times$. -/
def ellipticIso (F : Type*) [Field F] (E₁ E₂ : ShortWeierstrass F) : Prop :=
  ∃ u : Fˣ, E₂.1.1 = (u : F) ^ 4 * E₁.1.1 ∧ E₂.1.2 = (u : F) ^ 6 * E₁.1.2

/-- The setoid of smooth short Weierstrass elliptic curves modulo $F$-isomorphism. -/
def ellipticIsoSetoid (F : Type*) [Field F] : Setoid (ShortWeierstrass F) where
  r := ellipticIso F
  iseqv :=
    { refl := fun E => ⟨1, by simp, by simp⟩
      symm := fun {E₁ E₂} ⟨u, hA, hB⟩ =>
        ⟨u⁻¹,
         by rw [hA, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul],
         by rw [hB, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]⟩
      trans := fun {E₁ E₂ E₃} ⟨u, hA₁, hB₁⟩ ⟨v, hA₂, hB₂⟩ =>
        ⟨v * u,
         by rw [hA₂, hA₁, ← mul_assoc, ← mul_pow, Units.val_mul],
         by rw [hB₂, hB₁, ← mul_assoc, ← mul_pow, Units.val_mul]⟩ }

/-- The set $\mathcal{M}_1(F)$ of $F$-isomorphism classes of elliptic curves
(1-dimensional abelian varieties) over $F$. -/
def EllipticModuli (F : Type*) [Field F] : Type _ :=
  Quotient (ellipticIsoSetoid F)

/-- The cardinality $\#\mathcal{M}_1(F)$ of $F$-isomorphism classes of elliptic curves over $F$. -/
noncomputable def ellipticModuliCard (F : Type*) [Field F] : Nat :=
  Nat.card (EllipticModuli F)

/-- The order $|\mathrm{Aut}_F(E)|$ of the $F$-automorphism group of a smooth short
Weierstrass elliptic curve $E$ over $F$. -/
noncomputable def ellipticAutCard (F : Type*) [Field F] (E : ShortWeierstrass F) : Nat :=
  Nat.card {u : Fˣ // (u : F) ^ 4 * E.1.1 = E.1.1 ∧ (u : F) ^ 6 * E.1.2 = E.1.2}

/-- The order $|\mathrm{Aut}_F(E)|$ descended to the $F$-isomorphism class $[E] \in \mathcal{M}_1(F)$. -/
noncomputable def ellipticClassAutCard (F : Type*) [Field F] :
    EllipticModuli F → Nat :=
  Quotient.lift (ellipticAutCard F) (fun E₁ E₂ ⟨u, hA, hB⟩ => by
    dsimp [ellipticAutCard]
    have hu4 : (u : F) ^ 4 ≠ 0 := pow_ne_zero 4 u.ne_zero
    have hu6 : (u : F) ^ 6 ≠ 0 := pow_ne_zero 6 u.ne_zero
    have hiff : ∀ v : Fˣ,
        ((v : F) ^ 4 * E₁.1.1 = E₁.1.1 ∧ (v : F) ^ 6 * E₁.1.2 = E₁.1.2) ↔
        ((v : F) ^ 4 * E₂.1.1 = E₂.1.1 ∧ (v : F) ^ 6 * E₂.1.2 = E₂.1.2) := by
      intro v
      rw [hA, hB]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [mul_left_comm, h1], by rw [mul_left_comm, h2]⟩
      · rintro ⟨h1, h2⟩
        exact ⟨mul_left_cancel₀ hu4 (by rw [mul_left_comm]; exact h1),
               mul_left_cancel₀ hu6 (by rw [mul_left_comm]; exact h2)⟩
    exact Nat.card_congr (Equiv.subtypeEquivRight hiff))

/-- Exact counts of $\mathbb{F}_q$-isomorphism classes of elliptic curves (abelian varieties of
dimension $g = 1$) over any finite field $F = \mathbb{F}_q$ with $\mathrm{char}(F) \notin \{2, 3\}$:
1. General closed formula: $\#\mathcal{M}_1(\mathbb{F}_q) = 2q - 4 + \gcd(4, q - 1) + \gcd(6, q - 1)$.
2. Explicit congruence pattern modulo $12$: $2q + 6, 2q + 2, 2q + 4, 2q$ according as
   $q \equiv 1, 5, 7, 11 \pmod{12}$.
3. Stacky (groupoid) cardinality of the moduli stack $\mathcal{M}_{1,1}(\mathbb{F}_q)$:
   $\sum_{[E] \in \mathcal{M}_1(\mathbb{F}_q)} \frac{1}{|\mathrm{Aut}_{\mathbb{F}_q}(E)|} = q$.
4. Explicit examples: $\#\mathcal{M}_1(\mathbb{F}_5) = 12$, $\#\mathcal{M}_1(\mathbb{F}_7) = 18$,
   $\#\mathcal{M}_1(\mathbb{F}_{11}) = 22$, and $\#\mathcal{M}_1(\mathbb{F}_{13}) = 32$. -/
theorem main :
    (∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 → (3 : F) ≠ 0 →
      ellipticModuliCard F =
        2 * Fintype.card F - 4 + Nat.gcd 4 (Fintype.card F - 1) +
          Nat.gcd 6 (Fintype.card F - 1)) ∧
    (∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 → (3 : F) ≠ 0 →
      (Fintype.card F % 12 = 1 → ellipticModuliCard F = 2 * Fintype.card F + 6) ∧
      (Fintype.card F % 12 = 5 → ellipticModuliCard F = 2 * Fintype.card F + 2) ∧
      (Fintype.card F % 12 = 7 → ellipticModuliCard F = 2 * Fintype.card F + 4) ∧
      (Fintype.card F % 12 = 11 → ellipticModuliCard F = 2 * Fintype.card F)) ∧
    (∀ (F : Type) [Field F] [Fintype F] [Fintype (EllipticModuli F)],
      (2 : F) ≠ 0 → (3 : F) ≠ 0 →
      ∑ C : EllipticModuli F, (1 : ℚ) / (ellipticClassAutCard F C : ℚ) =
        (Fintype.card F : ℚ)) ∧
    (∀ (F : Type) [Field F] [Fintype F],
      (Fintype.card F = 5 → ellipticModuliCard F = 12) ∧
      (Fintype.card F = 7 → ellipticModuliCard F = 18) ∧
      (Fintype.card F = 11 → ellipticModuliCard F = 22) ∧
      (Fintype.card F = 13 → ellipticModuliCard F = 32)) := by
  sorry

end OMA.S_mo_405856
