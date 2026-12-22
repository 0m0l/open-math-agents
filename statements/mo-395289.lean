import Mathlib

/-!
Source: https://mathoverflow.net/questions/395289

For the negative Borel of the Lusztig quantum group of `sl₂` over
`A = ℤ[v]_{(v-1,p)}`, where `p` is an odd prime, let `λₘ` be the
one-dimensional Cartan module on which `K` acts by `v^m`.
The question asks how the single summand `λₘ ⊗ A[Uᵇ]_{-λₘ}` in
Andersen–Polo–Wen (2.11) can have the weights `λ_{m+2i}`, `i ≥ 0`, each
with multiplicity one, as asserted in the proof of Proposition 4.2.

The subscript in (2.11) is for precomposition by left multiplication by
the antipode, as in §2.9. The weights in the proof of Proposition 4.2
are for precomposition by right multiplication. We state the
identification and the weight calculation for every `m : ℤ`.
The generator `1` of `λₘ` identifies its tensor product over `A` with
the second factor. In these coordinates the identification is equality
of submodules of the same dual, with the same right translations.

We use the left PBW coordinates `∑ᵢ tᵢ F^(i)`, with `tᵢ ∈ U⁰`.
We use the integral Cartan algebra on page 4 of the cited paper,
including the quantum binomials whose evaluations are given in §4.1.
The Cartan algebra is represented by its evaluations at all integer
weights. This realizes it faithfully: its elements are Laurent
polynomials in `K` over `ℚ(v)`, and the infinitely many `v^m` are
distinct. Its generators are `K`, `K⁻¹`, and the shifted quantum
binomials of §4.1. In these coordinates `F^(i) t = shift(2i,t) F^(i)`.
Thus for a functional `f`, right translation by Cartan element `t`
evaluated on `a F^(i)` is `fᵢ(a · shift(2i,t))`.

The dual coordinates are finitely supported in the divided-power degree.
The condition that high right divided powers kill a functional is
equivalent to this support condition: evaluating the translate by
`F^(r)` on `a F^(i)` gives `[i+r choose r] f_{i+r}(a)`, and setting
`i = 0` gives `f_r(a)`. The restricted dual also requires a finite
sum of right weight vectors, expressed as the supremum of their
submodules. This is the integrable part in §§2.2 and 2.4.

Paper: https://gdz.p.sub.uni-goettingen.de/download/pdf/PPN356556735_0104/LOG_0007.pdf
-/

namespace OMA.S_mo_395289

noncomputable section

def residue (p : ℕ) : Polynomial ℤ →+* ZMod p :=
  Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) 1

def residueIdeal (p : ℕ) : Ideal (Polynomial ℤ) := RingHom.ker (residue p)

instance residueIdealPrime (p : ℕ) [Fact p.Prime] : (residueIdeal p).IsPrime :=
  RingHom.ker_isPrime (residue p)

abbrev Base (p : ℕ) [Fact p.Prime] := Localization.AtPrime (residueIdeal p)

def parameter (p : ℕ) [Fact p.Prime] : (Base p)ˣ :=
  (IsLocalization.map_units (Base p)
    (⟨Polynomial.X, by
      change Polynomial.X ∉ RingHom.ker (residue p)
      rw [RingHom.mem_ker]
      simp [residue]⟩ : (residueIdeal p).primeCompl)).unit

variable {R : Type} [CommRing R]

def power (v : Rˣ) (m : ℤ) : R := ((v ^ m : Rˣ) : R)

def qBinom (v : Rˣ) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 =>
      power v ((k : ℤ) + 1) * qBinom v n (k + 1) +
      power v ((k : ℤ) - n) * qBinom v n k

def intQBinom (v : Rˣ) (n : ℤ) (k : ℕ) : R :=
  if 0 ≤ n then qBinom v n.toNat k
  else (-1 : R) ^ k * qBinom v ((-n).toNat + k - 1) k

def cartanGenerators (v : Rˣ) : Set (ℤ → R) :=
  Set.range (fun sk : ℤ × ℤ => fun x => power v (sk.1 * (x + sk.2))) ∪
    Set.range (fun ck : ℤ × ℕ => fun x => intQBinom v (x + ck.1) ck.2)

def cartan (v : Rˣ) : Subalgebra R (ℤ → R) :=
  Algebra.adjoin R (cartanGenerators v)

abbrev Torus (v : Rˣ) := ↥(cartan v)

def atWeight (v : Rˣ) (m : ℤ) : Torus v →ₐ[R] R :=
  (Pi.evalAlgHom R (fun _ : ℤ => R) m).comp (cartan v).val

def K (v : Rˣ) : Torus v :=
  ⟨power v, Algebra.subset_adjoin (Or.inl ⟨(1, 0), by funext x; simp⟩)⟩

def shift (v : Rˣ) (s : ℤ) (a : Torus v) : Torus v := by
  obtain ⟨a, ha⟩ := a
  refine ⟨fun x => a (x + s), ?_⟩
  change a ∈ Algebra.adjoin R (cartanGenerators v) at ha
  induction ha using Algebra.adjoin_induction with
  | mem f hf =>
    apply Algebra.subset_adjoin
    rcases hf with ⟨⟨k, j⟩, rfl⟩ | ⟨⟨j, k⟩, rfl⟩
    · exact Or.inl ⟨(k, s + j), by funext x; simp [add_assoc]⟩
    · exact Or.inr ⟨(s + j, k), by funext x; simp [add_assoc]⟩
  | algebraMap r => exact (cartan v).algebraMap_mem r
  | add f g _ _ hf hg => exact add_mem hf hg
  | mul f g _ _ hf hg => exact mul_mem hf hg

abbrev PBWDual (v : Rˣ) := ℕ →₀ (Torus v →ₗ[R] R)

def coinduced (v : Rˣ) (m : ℤ) : Submodule R (PBWDual v) where
  carrier := {f | ∀ (i : ℕ) (t a : Torus v),
    f i (t * a) = atWeight v m t * f i a}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg i t a
    change f i (t * a) + g i (t * a) = _
    simpa [Finsupp.add_apply, mul_add] using congrArg₂ (· + ·) (hf i t a) (hg i t a)
  smul_mem' := by
    intro r f hf i t a
    change r * f i (t * a) = atWeight v m t * (r * f i a)
    rw [hf i t a, mul_left_comm]

def leftWeight (v : Rˣ) (l : ℤ) : Submodule R (PBWDual v) :=
  coinduced v (-l)

def rightWeight (v : Rˣ) (w : ℤ) : Submodule R (PBWDual v) where
  carrier := {f | ∀ (i : ℕ) (t a : Torus v),
    f i (a * shift v (2 * (i : ℤ)) t) = atWeight v w t * f i a}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg i t a
    change f i (a * shift v (2 * (i : ℤ)) t) + g i (a * shift v (2 * (i : ℤ)) t) = _
    simpa [Finsupp.add_apply, mul_add] using congrArg₂ (· + ·) (hf i t a) (hg i t a)
  smul_mem' := by
    intro r f hf i t a
    change r * f i (a * shift v (2 * (i : ℤ)) t) = atWeight v w t * (r * f i a)
    rw [hf i t a, mul_left_comm]

def restrictedDual (v : Rˣ) : Submodule R (PBWDual v) :=
  ⨆ w : ℤ, rightWeight v w

theorem main :
    ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 → ∀ m : ℤ,
      letI : Fact p.Prime := ⟨hp⟩
      let v := parameter p
      coinduced v m = restrictedDual v ⊓ leftWeight v (-m) ∧
        (∀ i : ℕ, Nonempty (↥(coinduced v m ⊓ rightWeight v (m + 2 * (i : ℤ))) ≃ₗ[Base p] Base p)) ∧
        (∀ w : ℤ, (¬ ∃ i : ℕ, w = m + 2 * (i : ℤ)) →
          coinduced v m ⊓ rightWeight v w = ⊥) := by
  sorry

end

end OMA.S_mo_395289
