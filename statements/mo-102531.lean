import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.GroupTheory.Index

/-!
# MathOverflow 102531: Group of connected components of the global Néron-Raynaud model of a torus

Over a global function field $K = \mathbb{F}_q(C)$ with ring of $\{\infty\}$-integers
$A_\infty$, a $K$-torus $T$ has a global Néron-Raynaud model $\mathcal{T}$ over $A_\infty$
obtained by gluing local models $\mathcal{T}_\mathfrak{p}$ over the local valuation rings
$\mathcal{O}_\mathfrak{p}$ ($\mathfrak{p} \neq \infty$), with identity component
$\mathcal{T}^0(A_\infty) = \mathcal{T}(A_\infty) \cap \bigcap_\mathfrak{p}
\mathcal{T}_\mathfrak{p}^0(\mathcal{O}_\mathfrak{p})$.

The question asks whether the global index $[\mathcal{T}(A_\infty) : \mathcal{T}^0(A_\infty)]$
always equals the product of the local indices
$\prod_{\mathfrak{p} \neq \infty} [\mathcal{T}_\mathfrak{p}(\mathcal{O}_\mathfrak{p}) :
\mathcal{T}_\mathfrak{p}^0(\mathcal{O}_\mathfrak{p})]$.

The answer is **no**:
1. **General divisibility**: For any group $G$ with a finite family of homomorphisms
   $\varphi_i : G \to G_i$ into local groups $G_i$ with normal subgroups $H_i \triangleleft G_i$,
   the global index $[G : \bigcap_i \varphi_i^{-1}(H_i)]$ divides
   $\prod_i [G_i : H_i]$.
2. **Counterexample over every finite field $\mathbb{F}_q$ of odd characteristic**:
   For $A_\infty = \mathbb{F}_q[t]$ and $d = c \cdot t (t - 1)$ with $c \in \mathbb{F}_q^\times$
   a non-square, the norm-1 torus $T = \operatorname{Spec} A_\infty[x, y]/(x^2 - d y^2 - 1)$
   satisfies the global gluing identity
   $T(A_\infty) = T(K) \cap \bigcap_{\mathfrak{p} \neq 0} T(\mathcal{O}_\mathfrak{p})$,
   has local index $2$ at both ramified primes $\mathfrak{p}_1 = (t)$ and
   $\mathfrak{p}_2 = (t - 1)$, yet global index
   $[T(A_\infty) : T^0(A_\infty)] = 2 \neq 2 \cdot 2 = 4$.
-/

namespace OMA.S_mo_102531

open Polynomial

noncomputable section

/-- The group of $R$-points of the affine norm-1 torus $\operatorname{Spec} A[x,y]/(x^2 - d y^2 - 1)$
for a polynomial $d \in k[t]$ and a $k[t]$-algebra $R$. -/
structure NormTorus {k : Type} [Field k] (d : Polynomial k) (R : Type)
    [CommRing R] [Algebra (Polynomial k) R] where
  x : R
  y : R
  norm_eq_one : x ^ 2 - algebraMap (Polynomial k) R d * y ^ 2 = 1

namespace NormTorus

variable {k : Type} [Field k] {d : Polynomial k} {R : Type}
  [CommRing R] [Algebra (Polynomial k) R]

instance : One (NormTorus d R) where
  one := ⟨1, 0, by simp⟩

instance : Mul (NormTorus d R) where
  mul a b :=
    ⟨a.x * b.x + algebraMap (Polynomial k) R d * a.y * b.y,
     a.x * b.y + a.y * b.x,
     by
       have ha := a.norm_eq_one
       have hb := b.norm_eq_one
       calc
         (a.x * b.x + algebraMap (Polynomial k) R d * a.y * b.y) ^ 2 -
             algebraMap (Polynomial k) R d * (a.x * b.y + a.y * b.x) ^ 2
             = (a.x ^ 2 - algebraMap (Polynomial k) R d * a.y ^ 2) *
               (b.x ^ 2 - algebraMap (Polynomial k) R d * b.y ^ 2) := by ring
         _ = 1 * 1 := by rw [ha, hb]
         _ = 1 := one_mul 1⟩

instance : Inv (NormTorus d R) where
  inv a := ⟨a.x, -a.y, by simpa [neg_sq] using a.norm_eq_one⟩

instance : CommGroup (NormTorus d R) where
  mul_assoc a b c := by
    cases a with
    | mk x₁ y₁ h₁ =>
      cases b with
      | mk x₂ y₂ h₂ =>
        cases c with
        | mk x₃ y₃ h₃ =>
          change (⟨(x₁ * x₂ + algebraMap (Polynomial k) R d * y₁ * y₂) * x₃ +
              algebraMap (Polynomial k) R d * (x₁ * y₂ + y₁ * x₂) * y₃,
            (x₁ * x₂ + algebraMap (Polynomial k) R d * y₁ * y₂) * y₃ +
              (x₁ * y₂ + y₁ * x₂) * x₃, _⟩ : NormTorus d R) =
            ⟨x₁ * (x₂ * x₃ + algebraMap (Polynomial k) R d * y₂ * y₃) +
              algebraMap (Polynomial k) R d * y₁ * (x₂ * y₃ + y₂ * x₃),
            x₁ * (x₂ * y₃ + y₂ * x₃) +
              y₁ * (x₂ * x₃ + algebraMap (Polynomial k) R d * y₂ * y₃), _⟩
          congr 1 <;> ring
  one_mul a := by
    cases a with
    | mk x y h =>
      change (⟨1 * x + algebraMap (Polynomial k) R d * 0 * y, 1 * y + 0 * x, _⟩ :
        NormTorus d R) = ⟨x, y, h⟩
      congr 1 <;> ring
  mul_one a := by
    cases a with
    | mk x y h =>
      change (⟨x * 1 + algebraMap (Polynomial k) R d * y * 0, x * 0 + y * 1, _⟩ :
        NormTorus d R) = ⟨x, y, h⟩
      congr 1 <;> ring
  inv_mul_cancel a := by
    cases a with
    | mk x y h =>
      change (⟨x * x + algebraMap (Polynomial k) R d * (-y) * y, x * y + (-y) * x, _⟩ :
        NormTorus d R) = ⟨1, 0, _⟩
      congr 1
      · calc
          x * x + algebraMap (Polynomial k) R d * (-y) * y
              = x ^ 2 - algebraMap (Polynomial k) R d * y ^ 2 := by ring
          _ = 1 := h
      · ring
  mul_comm a b := by
    cases a with
    | mk x₁ y₁ h₁ =>
      cases b with
      | mk x₂ y₂ h₂ =>
        change (⟨x₁ * x₂ + algebraMap (Polynomial k) R d * y₁ * y₂, x₁ * y₂ + y₁ * x₂, _⟩ :
          NormTorus d R) =
          ⟨x₂ * x₁ + algebraMap (Polynomial k) R d * y₂ * y₁, x₂ * y₁ + y₂ * x₁, _⟩
        congr 1 <;> ring

/-- Functoriality of $R \mapsto \mathrm{NormTorus}\, d\, R$ along $k[t]$-algebra homomorphisms. -/
def map {S : Type} [CommRing S] [Algebra (Polynomial k) S]
    (f : R →ₐ[Polynomial k] S) : NormTorus d R →* NormTorus d S where
  toFun a :=
    ⟨f a.x, f a.y, by
      have h := congrArg f a.norm_eq_one
      simpa [map_sub, map_mul, map_pow, map_one, AlgHom.commutes] using h⟩
  map_one' := by
    change (⟨f 1, f 0, _⟩ : NormTorus d S) = ⟨1, 0, _⟩
    congr 1
    · exact map_one f
    · exact map_zero f
  map_mul' a b := by
    cases a with
    | mk x₁ y₁ h₁ =>
      cases b with
      | mk x₂ y₂ h₂ =>
        change (⟨f (x₁ * x₂ + algebraMap (Polynomial k) R d * y₁ * y₂),
          f (x₁ * y₂ + y₁ * x₂), _⟩ : NormTorus d S) =
          ⟨f x₁ * f x₂ + algebraMap (Polynomial k) S d * f y₁ * f y₂,
           f x₁ * f y₂ + f y₁ * f x₂, _⟩
        congr 1
        · simp [map_add, map_mul, AlgHom.commutes]
        · simp [map_add, map_mul]

end NormTorus

/-- The canonical $k[t]$-algebra embedding $\mathcal{O}_\mathfrak{p} \hookrightarrow K$
from the localization at a prime ideal $\mathfrak{p}$ into the fraction field $K = k(t)$. -/
def atPrimeToFrac {k : Type} [Field k] (p : Ideal (Polynomial k)) [p.IsPrime] :
    Localization.AtPrime p →ₐ[Polynomial k] FractionRing (Polynomial k) :=
  IsLocalization.liftAlgHom (M := p.primeCompl)
    (f := Algebra.ofId (Polynomial k) (FractionRing (Polynomial k)))
    fun s =>
      IsLocalization.map_units (FractionRing (Polynomial k))
        ⟨s.1, mem_nonZeroDivisors_of_ne_zero (fun h0 => s.2 (h0 ▸ p.zero_mem))⟩

/-- The prime ideal $\mathfrak{p}_1 = (t)$ of $A_\infty = k[t]$. -/
def primeAtZero (k : Type) [Field k] : Ideal (Polynomial k) :=
  Ideal.span {Polynomial.X}

/-- The prime ideal $\mathfrak{p}_2 = (t - 1)$ of $A_\infty = k[t]$. -/
def primeAtOne (k : Type) [Field k] : Ideal (Polynomial k) :=
  Ideal.span {Polynomial.X - 1}

/-- Local identity component subgroup of `NormTorus d (Localization.AtPrime p)` at a prime `p`:
the points $(x, y)$ reducing to $(1, \cdot)$ modulo the maximal ideal of $\mathcal{O}_\mathfrak{p}$. -/
def localIdentityComponent {k : Type} [Field k] (d : Polynomial k)
    (p : Ideal (Polynomial k)) [p.IsPrime]
    (hd : algebraMap (Polynomial k) (Localization.AtPrime p) d ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime p)) :
    Subgroup (NormTorus d (Localization.AtPrime p)) where
  carrier := {a | a.x - 1 ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p)}
  one_mem' := by
    change (1 : Localization.AtPrime p) - 1 ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p)
    rw [sub_self]
    exact Ideal.zero_mem _
  mul_mem' {a b} ha hb := by
    change a.x * b.x + algebraMap (Polynomial k) (Localization.AtPrime p) d * a.y * b.y - 1 ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime p)
    have h1 : a.x * b.x - 1 = (a.x - 1) * b.x + (b.x - 1) := by ring
    have h2 : a.x * b.x - 1 ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
      rw [h1]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) hb
    have h3 : algebraMap (Polynomial k) (Localization.AtPrime p) d * a.y * b.y ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime p) :=
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hd)
    have h4 : a.x * b.x + algebraMap (Polynomial k) (Localization.AtPrime p) d * a.y * b.y - 1 =
        (a.x * b.x - 1) + algebraMap (Polynomial k) (Localization.AtPrime p) d * a.y * b.y := by
      ring
    rw [h4]
    exact Ideal.add_mem _ h2 h3
  inv_mem' {a} ha := ha

end

/-- Main theorem for MathOverflow 102531:
1. **General divisibility**: For any group $G$ and finite family of local group homomorphisms
   $\varphi_i : G \to G_i$ with normal subgroups $H_i \triangleleft G_i$, the global index
   $[G : \bigcap_i \varphi_i^{-1}(H_i)]$ divides $\prod_i [G_i : H_i]$.
2. **Failure of equality (counterexample over every finite field $\mathbb{F}_q$ of odd
   characteristic)**: For $A_\infty = \mathbb{F}_q[t]$ and $d = c \cdot t(t - 1)$ with
   $c \in \mathbb{F}_q^\times$ a non-square, the norm-1 torus
   $T = \operatorname{Spec} A_\infty[x, y]/(x^2 - d y^2 - 1)$ satisfies the global gluing
   identity $T(A_\infty) = T(K) \cap \bigcap_{\mathfrak{p} \neq 0} T(\mathcal{O}_\mathfrak{p})$,
   has local component indices $[\mathcal{T}_{\mathfrak{p}_1}(\mathcal{O}_{\mathfrak{p}_1}) :
   \mathcal{T}_{\mathfrak{p}_1}^0(\mathcal{O}_{\mathfrak{p}_1})] = 2$ and
   $[\mathcal{T}_{\mathfrak{p}_2}(\mathcal{O}_{\mathfrak{p}_2}) :
   \mathcal{T}_{\mathfrak{p}_2}^0(\mathcal{O}_{\mathfrak{p}_2})] = 2$ at the two distinct
   ramified primes $\mathfrak{p}_1 = (t)$ and $\mathfrak{p}_2 = (t - 1)$, yet global index
   $[\mathcal{T}(A_\infty) : \mathcal{T}^0(A_\infty)] = 2 \neq 2 \cdot 2 = 4$. -/
theorem main :
    (∀ (G : Type) [Group G] (ι : Type) [Fintype ι]
        (L : ι → Type) [∀ i, Group (L i)]
        (φ : ∀ i, G →* L i)
        (H : ∀ i, Subgroup (L i)) [∀ i, (H i).Normal],
        (⨅ i, (H i).comap (φ i)).index ∣ ∏ i : ι, (H i).index) ∧
    (∀ (k : Type) [Field k] [Fintype k], (2 : k) ≠ 0 →
      ∃ (c : k), c ≠ 0 ∧
        let d : Polynomial k := Polynomial.C c * Polynomial.X * (Polynomial.X - 1)
        ∃ (hp1 : (primeAtZero k).IsPrime) (hp2 : (primeAtOne k).IsPrime)
          (hd1 : algebraMap (Polynomial k) (Localization.AtPrime (primeAtZero k)) d ∈
            IsLocalRing.maximalIdeal (Localization.AtPrime (primeAtZero k)))
          (hd2 : algebraMap (Polynomial k) (Localization.AtPrime (primeAtOne k)) d ∈
            IsLocalRing.maximalIdeal (Localization.AtPrime (primeAtOne k))),
          primeAtZero k ≠ primeAtOne k ∧
          (∀ z : NormTorus d (FractionRing (Polynomial k)),
            (∀ (p : Ideal (Polynomial k)) [p.IsPrime], p ≠ ⊥ →
              ∃ w : NormTorus d (Localization.AtPrime p),
                NormTorus.map (atPrimeToFrac p) w = z) →
            ∃ a : NormTorus d (Polynomial k),
              NormTorus.map (Algebra.ofId (Polynomial k) (FractionRing (Polynomial k))) a = z) ∧
          let loc1 := NormTorus.map
            (Algebra.ofId (Polynomial k) (Localization.AtPrime (primeAtZero k)))
          let loc2 := NormTorus.map
            (Algebra.ofId (Polynomial k) (Localization.AtPrime (primeAtOne k)))
          let H1 := localIdentityComponent d (primeAtZero k) hd1
          let H2 := localIdentityComponent d (primeAtOne k) hd2
          let G0 := H1.comap loc1 ⊓ H2.comap loc2
          H1.index = 2 ∧
          H2.index = 2 ∧
          G0.index = 2 ∧
          G0.index ≠ H1.index * H2.index) := by
  sorry

end OMA.S_mo_102531
