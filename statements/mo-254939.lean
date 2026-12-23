import Mathlib

/-!
# Units of ring spectra and completion

Source: https://mathoverflow.net/questions/254939
Credit: @TeranUpchurch

Question (MathOverflow 254939): Is there a known relation between the space of
units of a ring spectrum (in the sense of Ando-Blumberg-Gepner) and completions
of spectra (in the sense of Bousfield-Kan)? In particular, does completion
commute with `p`-completion at a prime `p`?

The MathOverflow page has no answers. Its only expert comment (Tyler Lawson)
answers the commutation question negatively at the level of ordinary rings:
taking units does not commute with `p`-completion, already for ordinary rings,
since `(R^∧_p)^× ≠ (R^×)^∧_p` as one sees from the example `R = Z`, and the
issue is almost entirely a `π₀`-issue.

Mathematical formulation and reading choices (all built directly from Mathlib):
* Mathlib has no ring spectra, no spaces of units of ring spectra, and no
  Bousfield-Kan completion of spectra. The statement below formalizes exactly
  the ordinary-ring `π₀` content of Lawson's comment, for `R = Z`.
* `PadicInt p` is the `p`-adic completion of `Z` defined directly from Mathlib
  as the inverse-limit subring of `∀ n : ℕ, ZMod (p ^ (n + 1))` along the
  cast-homomorphism transition maps `proj` (compatible families modulo
  `p ^ (n + 1)` for all `n`).
* `toPadic p : Z →+* PadicInt p` is the canonical ring homomorphism.
* `main` asserts that for every prime `p > 2`, the induced map on unit groups
  `Units.map (toPadic p) : Zˣ → (PadicInt p)ˣ` is not surjective: completion of
  `Z` has strictly more units than the completion of its unit group sees.
  The witness in the proof is the unit `1 + p` of `PadicInt p`, which is not
  the image of either unit `±1` of `Z` (already modulo `p ^ 3`).
* The spectral-sequence part of the question and everything about ring spectra
  are not formalized; nothing about them is claimed. Degenerate cases do not
  arise: the assertion is for a fixed prime `p > 2` and the concrete ring `Z`.
-/

namespace OMA.S_mo_254939

/-- Transition homomorphism `ZMod (p ^ (n + 1)) →+* ZMod (p ^ (m + 1))` for
`m ≤ n`, given by casting modulo the smaller power of `p`. -/
def proj {p m n : ℕ} (h : m ≤ n) : ZMod (p ^ (n + 1)) →+* ZMod (p ^ (m + 1)) :=
  ZMod.castHom (pow_dvd_pow p (Nat.add_le_add_right h 1)) _

/-- The `p`-adic integers as an inverse-limit subring: compatible families of
residues modulo `p ^ (n + 1)` for all `n`. -/
def PadicInt (p : ℕ) : Subring (∀ n : ℕ, ZMod (p ^ (n + 1))) where
  carrier := {x | ∀ m n (h : m ≤ n), proj h (x n) = x m}
  mul_mem' := fun hx hy m n h => by simp [Pi.mul_apply, map_mul, hx m n h, hy m n h]
  one_mem' := fun m n h => by simp only [Pi.one_apply]; exact map_one _
  add_mem' := fun hx hy m n h => by simp [Pi.add_apply, map_add, hx m n h, hy m n h]
  zero_mem' := fun m n h => by simp only [Pi.zero_apply]; exact map_zero _
  neg_mem' := fun hx m n h => by simp [Pi.neg_apply, map_neg, hx m n h]

/-- The canonical ring homomorphism from `Z` to its `p`-adic completion
`PadicInt p`, sending an integer to its compatible family of residues. -/
def toPadic (p : ℕ) : ℤ →+* PadicInt p where
  toFun z := ⟨fun k => (z : ZMod (p ^ (k + 1))), fun m n h => by simp [proj]⟩
  map_one' := by ext k; simp
  map_mul' := fun x y => by ext k; simp
  map_zero' := by ext k; simp
  map_add' := fun x y => by ext k; simp

/-- MathOverflow 254939 (Lawson's ordinary-ring `π₀` counterexample): for a
prime `p > 2`, taking units does not commute with `p`-completion of `Z`: the
map `(Zˣ) → (PadicInt p)ˣ` induced by `Z → PadicInt p` is not surjective. -/
theorem main :
    ∀ (p : ℕ), p.Prime → 2 < p →
      ¬ Function.Surjective (Units.map (toPadic p).toMonoidHom) := by
  sorry

end OMA.S_mo_254939
