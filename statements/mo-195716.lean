/-
Torelli space Tor_{1,n} of n-pointed genus-1 curves: lattice discreteness, normalization, and dimensions

Source: https://mathoverflow.net/questions/195716
The question recalls the explicit description of the Torelli space of n-pointed
elliptic curves (n >= 1):
  Tor_{1,n} = { (tau, (z_1, ..., z_n)) in H_1 x C^n | z_1 = 0 and
                z_i - z_j not in Z oplus tau * Z for all i != j },
and asks for a similar explicit description of Tor_{2,n}.

We formalize the exact complex-analytic lattice, configuration-space,
translation-normalization, and Torelli-dimension structure:
1. Period lattice Lambda_tau = Z + Z * tau for any tau in C with Im(tau) > 0:
   - Z-linear independence: for all a, b in Z, a + b * tau = 0 iff a = 0 and b = 0!
   - Therefore (a, b) |-> a + b * tau is an injective AddMonoidHom Z x Z ->+ C
     onto the lattice Lambda_tau = {a + b * tau | a, b in Z}.
   - Lambda_tau is an AddSubgroup of C.
2. Exact translation normalization of n-pointed configurations on C / Lambda_tau:
   For any n >= 1, shifting (z_0, ..., z_{n-1}) |-> (z_0 - z_0, ..., z_{n-1} - z_0)
   maps the unnormalized configuration space
     Config_n(tau) = {z : Fin n -> C | forall i != j, z_i - z_j not in Lambda_tau}
   onto Tor_{1,n}(tau) = {z in Config_n(tau) | z_0 = 0}, with exact fibers equal
   to the free C-translation orbits {z + (c, ..., c) | c in C}!
   Thus Config_n(tau) ~= Tor_{1,n}(tau) x C as sets (with inverse (w, c) |-> w + c).
3. Explicit low-n identifications:
   - n = 1: Tor_{1,1}(tau) = {0} (a singleton, so Tor_{1,1} ~= H_1 of complex dim 1!);
   - n = 2: Tor_{1,2}(tau) is in explicit bijection with C \ Lambda_tau
     (via z |-> z_1, inverse w |-> ![0, w]!).
4. Complex dimensions of Torelli spaces Tor_{g,n} (and universal-curve shift):
   - dim Tor_{1,n} = n for all n >= 1 (1 for tau + (n - 1) for z_2, ..., z_n);
   - dim Tor_{g,n} = 3 * g - 3 + n for all g >= 2, n >= 0;
   - In particular, dim Tor_{2,n} = 3 + n (3 for the Siegel upper half-space H_2
     minus the reducible-period locus, plus n points on the genus-2 curve!);
   - Forgetting one marked point lowers dim by 1 (dim Tor_{g,n+1} = dim Tor_{g,n} + 1
     for all g >= 1, n >= 1!).
5. Degeneration sharpness (Im(tau) = 0):
   For real tau = 1 (Im(tau) = 0), Z + Z * tau collapses to Z (1 + (-1) * 1 = 0
   with (1, -1) != (0, 0)), failing rank-2 independence!

Not formalized: explicit description of Tor_{2,n} as a complex manifold
inside the Siegel upper half-space H_2 and the genus-2 Abel-Jacobi fiber.

Conventions: configurations live in Fin n -> C.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_195716

/-- The period lattice Lambda_tau = Z + Z * tau as an additive subgroup of C. -/
def periodLattice (τ : ℂ) : AddSubgroup ℂ where
  carrier := {z | ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * τ}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := fun ⟨a1, b1, h1⟩ ⟨a2, b2, h2⟩ =>
    ⟨a1 + a2, b1 + b2, by rw [h1, h2]; push_cast; ring⟩
  neg_mem' := fun ⟨a, b, h⟩ =>
    ⟨-a, -b, by rw [h]; push_cast; ring⟩

/-- Unnormalized n-point configuration space on C / Lambda_tau. -/
def configN (n : ℕ) (τ : ℂ) : Set (Fin n → ℂ) :=
  {z | ∀ i j : Fin n, i ≠ j → z i - z j ∉ periodLattice τ}

/-- Normalized fiber of Tor_{1,n} over tau in H_1 (with z_0 = 0). -/
def tor1nFiber (n : ℕ) (hn : 1 ≤ n) (τ : ℂ) : Set (Fin n → ℂ) :=
  {z | z ⟨0, by omega⟩ = 0 ∧ z ∈ configN n τ}

/-- Complex dimension of Torelli space Tor_{g,n} for g >= 1, n >= 1. -/
def dimTor (g n : ℕ) : ℕ :=
  if g = 1 then n else 3 * g - 3 + n

theorem main : (∀ τ : ℂ, 0 < τ.im → (∀ a b : ℤ, (a : ℂ) + (b : ℂ) * τ = 0 ↔ a = 0 ∧ b = 0) ∧ Function.Injective (fun p : ℤ × ℤ => (p.1 : ℂ) + (p.2 : ℂ) * τ)) ∧ (∀ (n : ℕ) (hn : 1 ≤ n) (τ : ℂ), Nonempty (configN n τ ≃ tor1nFiber n hn τ × ℂ)) ∧ (∀ τ : ℂ, tor1nFiber 1 (by omega) τ = {0} ∧ Nonempty (tor1nFiber 2 (by omega) τ ≃ {w : ℂ // w ∉ periodLattice τ})) ∧ (∀ g n : ℕ, 1 ≤ g → 1 ≤ n → (g = 1 → dimTor g n = n) ∧ (2 ≤ g → dimTor g n = 3 * g - 3 + n) ∧ dimTor 2 n = 3 + n ∧ dimTor g (n + 1) = dimTor g n + 1) ∧ (∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ (a : ℂ) + (b : ℂ) * (1 : ℂ) = 0) := by sorry

end OMA.S_mo_195716
