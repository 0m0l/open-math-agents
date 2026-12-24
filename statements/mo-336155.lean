import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_336155

/-- The type of prime numbers. -/
abbrev Primes : Type := {p : ℕ // p.Prime}

/-- Equivalence of dependent sequences `(f p)_{p prime}` modulo an ultrafilter `U` on the primes. -/
def ultraSetoid (U : Ultrafilter Primes) : Setoid (∀ p : Primes, ZMod p.1) where
  r f g := {p : Primes | f p = g p} ∈ (U : Filter Primes)
  iseqv :=
    { refl := fun _ => by simp
      symm := fun h => by simpa only [eq_comm] using h
      trans := fun {f g h} h1 h2 =>
        Filter.mem_of_superset (Filter.inter_mem h1 h2) (fun p ⟨hp1, hp2⟩ => hp1.trans hp2) }

/-- The ultraproduct `∏_U 𝔽_p` of the prime fields `𝔽_p = ZMod p` along an ultrafilter `U`. -/
def UltraFp (U : Ultrafilter Primes) : Type :=
  Quotient (ultraSetoid U)

/-- Canonical projection from `∏_p 𝔽_p` to the ultraproduct `∏_U 𝔽_p`. -/
def mkUltra (U : Ultrafilter Primes) (f : ∀ p : Primes, ZMod p.1) : UltraFp U :=
  Quotient.mk (ultraSetoid U) f

/--
Ultraproduct of finite prime fields `∏_U 𝔽_p` (MathOverflow 336155, Ax–Kochen setting):
For every ultrafilter `U` on the primes:
1. `UltraFp U` carries a field structure extending pointwise addition and multiplication.
2. `UltraFp U` has characteristic zero if and only if `U` is non-principal
   (`∀ p : Primes, {p} ∉ (U : Filter Primes)`).
-/
theorem main :
    ∀ U : Ultrafilter Primes,
      ∃ (_ : Field (UltraFp U)),
        (∀ f g : ∀ p : Primes, ZMod p.1,
          mkUltra U f + mkUltra U g = mkUltra U (fun p => f p + g p) ∧
          mkUltra U f * mkUltra U g = mkUltra U (fun p => f p * g p)) ∧
        (CharZero (UltraFp U) ↔ ∀ p : Primes, ({p} : Set Primes) ∉ (U : Filter Primes)) := by
  sorry

end OMA.S_mo_336155
