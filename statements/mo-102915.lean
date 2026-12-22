import Mathlib.Logic.Basic

namespace OMA.S_mo_102915

/-- Concrete abelian group operations on a carrier type A. -/
structure AbGroupData (A : Type) where
  zero : A
  add : A → A → A
  neg : A → A

/-- Abelian group axioms for AbGroupData. -/
def IsAbGroup {A : Type} (G : AbGroupData A) : Prop :=
  (∀ x y z : A, G.add (G.add x y) z = G.add x (G.add y z)) ∧
  (∀ x : A, G.add G.zero x = x) ∧
  (∀ x : A, G.add x G.zero = x) ∧
  (∀ x y : A, G.add x y = G.add y x) ∧
  (∀ x : A, G.add x (G.neg x) = G.zero)

/-- Group homomorphism predicate between abelian groups. -/
def IsGroupHom {A B : Type} (GA : AbGroupData A) (GB : AbGroupData B) (f : A → B) : Prop :=
  f GA.zero = GB.zero ∧
  (∀ x y : A, f (GA.add x y) = GB.add (f x) (f y)) ∧
  (∀ x : A, f (GA.neg x) = GB.neg (f x))

/-- Natural-number scalar multiplication n * x in an abelian group. -/
def nsmul {A : Type} (G : AbGroupData A) : Nat → A → A
  | 0, _ => G.zero
  | n + 1, x => G.add (nsmul G n x) x

/-- Coset equivalence on Pi2 modulo the image of phi_push : Pi1 -> Pi2,
    representing elements of the maximal intermediate abelian unramified covering group
    G_max = coker(phi_push) = Pi2 / im(phi_push). -/
def CosetRel {P1 P2 : Type} (G2 : AbGroupData P2) (phiPush : P1 → P2) (y1 y2 : P2) : Prop :=
  ∃ x : P1, G2.add y1 (G2.neg y2) = phiPush x

/-- Kernel predicate of the dual pullback phi^* : Hom(Pi2, Mu) -> Hom(Pi1, Mu)
    on characters chi : Pi2 -> Mu. -/
def InDualKer {P1 P2 M : Type} (G2 : AbGroupData P2) (GM : AbGroupData M)
    (phiPush : P1 → P2) (chi : P2 → M) : Prop :=
  IsGroupHom G2 GM chi ∧ ∀ x : P1, chi (phiPush x) = GM.zero

/-- Concrete cyclic 3-isogeny map on Pi = (Z/3Z)^2: phi_*(a, b) = (0, b). -/
def isog3Push (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (0, p.2)

/-- Evaluation of a concrete character (c1, c2) on (Z/3Z)^2 with values in mu_3 = Z/3Z. -/
def char3Eval (c p : Fin 3 × Fin 3) : Fin 3 :=
  c.1 * p.1 + c.2 * p.2

/-- Canonical evaluation map ev : G_max (= Fin 3) -> K^vee (= Fin 3 -> Fin 3)
    for the cyclic 3-isogeny, sending g in G_max to the character (c1 |-> c1 * g) on K. -/
def evIsog3 (g c1 : Fin 3) : Fin 3 :=
  c1 * g

/-- Multiplication in the finite field F_9 = F_3[i] / (i^2 + 1) on Fin 3 x Fin 3. -/
def f9Mul (p q : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

/-- Cubing map x |-> x^3 in F_9 (characteristic p = 3). -/
def f9Cube (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  f9Mul p (f9Mul p p)

/-- Main theorem for mo-102915 (Maximal abelian unramified intermediate covering of curves
    and Cartier dual of K = ker(phi^* : J_2 -> J_1)):
    1. General Jacobian torsion bound and kernel-cokernel Cartier duality:
       (a) Projection formula bound: if phi_* o phi^* = [d] on J_2, then every x in ker(phi^*)
           is d-torsion (nsmul J2 d x = J2.zero);
       (b) Kernel-cokernel duality: for any homomorphism phi_* : Pi_1 -> Pi_2 and target group Mu,
           CosetRel is an equivalence relation defining the covering group G_max = Pi_2 / im(phi_*),
           every character chi in K = InDualKer is constant on CosetRel-classes, and the canonical
           evaluation map y |-> (chi |-> chi y) is a group homomorphism vanishing on im(phi_*);
       (c) Injectivity of canonical evaluation G_max -> K^vee whenever K separates cosets of
           im(phi_*): (forall chi in K, chi y1 = chi y2) <-> CosetRel y1 y2.
    2. Concrete geometric witnesses on Pi = (Z/3Z)^2 with mu_3 = Z/3Z (deg phi = 3, p != 3):
       (a) For the unramified cyclic 3-isogeny phi_*(a, b) = (0, b):
           a character (c1, c2) lies in K = ker(phi^*) iff c2 = 0;
       (b) The canonical evaluation map evIsog3 : G_max (= Fin 3) -> Hom(K, mu_3) preserves
           addition and is a bijection onto all additive homomorphisms Fin 3 -> Fin 3;
       (c) Contrast for a surjective/ramified cover phi_* = id: the kernel K is trivial
           ((c1, c2) in K iff c1 = 0 and c2 = 0).
    3. Characteristic-p inseparable obstruction (why p not dividing deg phi is essential):
       in F_9 of characteristic 3, the only cube root of unity is (1, 0) (mu_3(F_9) is trivial). -/
theorem main :
    ((∀ {J1 J2 : Type} (G1 : AbGroupData J1) (G2 : AbGroupData J2)
        (phiPull : J2 → J1) (phiPush : J1 → J2) (d : Nat),
        IsGroupHom G1 G2 phiPush →
        (∀ x : J2, phiPush (phiPull x) = nsmul G2 d x) →
        ∀ x : J2, phiPull x = G1.zero → nsmul G2 d x = G2.zero) ∧
      (∀ {P1 P2 M : Type} (G1 : AbGroupData P1) (G2 : AbGroupData P2) (GM : AbGroupData M)
        (phiPush : P1 → P2),
        IsAbGroup G2 → IsAbGroup GM →
        IsGroupHom G1 G2 phiPush →
        ((∀ y : P2, CosetRel G2 phiPush y y) ∧
          (∀ y1 y2 : P2, CosetRel G2 phiPush y1 y2 → CosetRel G2 phiPush y2 y1) ∧
          (∀ y1 y2 y3 : P2, CosetRel G2 phiPush y1 y2 → CosetRel G2 phiPush y2 y3 →
            CosetRel G2 phiPush y1 y3)) ∧
        (∀ chi : P2 → M, InDualKer G2 GM phiPush chi →
          ∀ y1 y2 : P2, CosetRel G2 phiPush y1 y2 → chi y1 = chi y2) ∧
        (∀ y1 y2 : P2, ∀ chi : P2 → M, InDualKer G2 GM phiPush chi →
          chi (G2.add y1 y2) = GM.add (chi y1) (chi y2)) ∧
        (∀ x : P1, ∀ chi : P2 → M, InDualKer G2 GM phiPush chi →
          chi (phiPush x) = GM.zero) ∧
        ((∀ y1 y2 : P2, (∀ chi : P2 → M, InDualKer G2 GM phiPush chi → chi y1 = chi y2) →
            CosetRel G2 phiPush y1 y2) →
          ∀ y1 y2 : P2,
            (∀ chi : P2 → M, InDualKer G2 GM phiPush chi → chi y1 = chi y2) ↔
            CosetRel G2 phiPush y1 y2))) ∧
    ((∀ c : Fin 3 × Fin 3, (∀ p : Fin 3 × Fin 3, char3Eval c (isog3Push p) = 0) ↔ c.2 = 0) ∧
      (∀ g1 g2 c1 : Fin 3, evIsog3 (g1 + g2) c1 = evIsog3 g1 c1 + evIsog3 g2 c1) ∧
      (∀ g : Fin 3, ∀ c1 c2 : Fin 3, evIsog3 g (c1 + c2) = evIsog3 g c1 + evIsog3 g c2) ∧
      (∀ g1 g2 : Fin 3, (∀ c1 : Fin 3, evIsog3 g1 c1 = evIsog3 g2 c1) → g1 = g2) ∧
      (∀ f : Fin 3 → Fin 3, (∀ c1 c2 : Fin 3, f (c1 + c2) = f c1 + f c2) →
        ∃ g : Fin 3, ∀ c1 : Fin 3, evIsog3 g c1 = f c1) ∧
      (∀ c : Fin 3 × Fin 3, (∀ p : Fin 3 × Fin 3, char3Eval c p = 0) ↔ c = (0, 0))) ∧
    (∀ x : Fin 3 × Fin 3, f9Cube x = (1, 0) → x = (1, 0)) := by
  sorry

end OMA.S_mo_102915
