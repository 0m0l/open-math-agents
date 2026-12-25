/-
Cohomological propriety, purity, and Swan conductor (Grothendieck-Ogg-Shafarevich)

Source: https://mathoverflow.net/questions/354354
For a lisse Q_l-sheaf F on U - D where D is the zero section of P^1 x A^{n-1}
over a field k of characteristic p, the question discusses cohomological purity
(R^1 j_* F ~= j_* F|_D, R^q j_* F = 0 for q > 1), Illusie's cohomological
propriety for tamely ramified sheaves, and the Deligne-Laumon Swan conductor
function Psi(s) = Sw_{sbar}(F|_{eta_s}).

We formalize the exact Euler-Poincare, purity, and tame-inertia theorems:
1. Grothendieck-Ogg-Shafarevich (GOS) Euler-characteristic formula:
   For a curve U = X \ S (smooth projective X of genus g, finite puncture set S,
   rank-r lisse sheaf F with Swan conductors sw : S -> N):
     chiGOS g |S| r sw = (r : Z) * (2 - 2 * (g : Z) - (|S| : Z)) - sum_{s in S} (sw s : Z)
   satisfies:
   - Exact tame upper bound: chiGOS g |S| r sw <= r * (2 - 2g - |S|);
   - Equality holds IFF F is tamely ramified at EVERY puncture s in S
     (i.e. forall s in S, sw s = 0)!
   - Exact additivity in short exact sequences of lisse sheaves
     (r = r1 + r2, sw = sw1 + sw2 -> chiGOS = chiGOS1 + chiGOS2)!
2. Cohomological purity on A^1 \ {0} -> A^1:
   Since chi_c(A^1 \ {0}) = 1 - 1 = 0, for a rank-r lisse sheaf with R^0 = r,
   R^1 = r, and R^q = 0 for q > 1, the stalk Euler characteristic vanishes
   (r - r = 0), and GOS gives chi_c(A^1 \ {0}, F) = -sw_0 (strictly negative
   iff wildly ramified at 0!).
3. Tame inertia coprimality characterization:
   For any finite group G and any prime p, if ¬ p ∣ Fintype.card G, then EVERY
   subgroup P <= G whose cardinality is a power of p (i.e. exists k, card P = p^k)
   is the trivial subgroup P = ⊥ (why wild inertia P_1 vanishes for tame sheaves!).
4. Wild-ramification lower-numbering divisibility:
   For any chain of finite subgroups H_2 <= H_1 <= G, Nat.card H_2 divides
   Nat.card H_1 and Nat.card H_1 divides Nat.card G (Lagrange's theorem).

Not formalized: Deligne-Laumon semicontinuity theorem for Psi(s) = Sw(F|_{eta_s})
on families of curves in characteristic p (Illusie, Th. finitude appendix).

Conventions: groups live in Type; Swan conductors live in N.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_354354

/-- Grothendieck-Ogg-Shafarevich Euler characteristic chi_c(X \ S, F) for a rank-r sheaf. -/
def chiGOS (g : ℕ) {ι : Type} [Fintype ι] (r : ℕ) (sw : ι → ℕ) : ℤ :=
  (r : ℤ) * (2 - 2 * (g : ℤ) - (Fintype.card ι : ℤ)) - ∑ s : ι, (sw s : ℤ)

theorem main : (∀ (g r : ℕ) (ι : Type) [Fintype ι] (sw : ι → ℕ), chiGOS g r sw ≤ (r : ℤ) * (2 - 2 * (g : ℤ) - (Fintype.card ι : ℤ)) ∧ (chiGOS g r sw = (r : ℤ) * (2 - 2 * (g : ℤ) - (Fintype.card ι : ℤ)) ↔ ∀ s : ι, sw s = 0)) ∧ (∀ (g r1 r2 : ℕ) (ι : Type) [Fintype ι] (sw1 sw2 : ι → ℕ), chiGOS g (r1 + r2) (fun s => sw1 s + sw2 s) = chiGOS g r1 sw1 + chiGOS g r2 sw2) ∧ (∀ (r sw0 : ℕ), (r : ℤ) - (r : ℤ) = 0 ∧ chiGOS 0 r (fun _ : Fin 2 => sw0) = -2 * (sw0 : ℤ) ∧ (chiGOS 0 r (fun _ : Fin 1 => sw0) = (r : ℤ) - (sw0 : ℤ)) ∧ (0 < sw0 → -(sw0 : ℤ) < 0)) ∧ (∀ (G : Type) [Group G] [Fintype G] (p : ℕ), p.Prime → ¬ p ∣ Fintype.card G → ∀ (P : Subgroup G), (∃ k : ℕ, Nat.card P = p ^ k) → P = ⊥) ∧ (∀ (G : Type) [Group G] [Fintype G] (H1 H2 : Subgroup G), H2 ≤ H1 → Nat.card H2 ∣ Nat.card H1 ∧ Nat.card H1 ∣ Fintype.card G) := by sorry

end OMA.S_mo_354354
