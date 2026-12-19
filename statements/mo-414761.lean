import Mathlib

/-!
# Are tamely ramified representations $\widehat{\mathbb{Q}_p^{\mathrm{tr}}}$-admissible?

Source: https://mathoverflow.net/questions/414761
Credit: @bufoproover

Let `p` be prime and `K` a finite extension of `ℚ_p`. Write `G_K` for its
absolute Galois group, `I_K` for inertia, and `I_K^(p)` for the pro-`p`
Sylow subgroup of inertia, namely wild inertia. Write `K^nr` and `K^tr`
for the maximal unramified and maximal tamely ramified extensions of `K`.
The hat denotes `p`-adic completion. The unramified case has
`H¹(G_K/I_K, GL_d(ℚ_p^nr completed)) = 0`. Does the analogous vanishing
`H¹(G_K/I_K^(p), GL_d(ℚ_p^tr completed)) = 0` hold?

Realize `K` inside a fixed algebraic closure of `ℚ_p`. In that closure,
`T = ℚ_p^tr` is obtained by adjoining all `n`-th roots of unity and of `p`
for positive `n` prime to `p`. Since `K^tr` is the compositum `KT`,
restriction identifies `G_K/I_K^(p)` with `Gal(T/(K ∩ T))`, equipped with
the Krull topology. Its action on the completion of `T` is the continuous
extension of the action on `T`, applied entrywise to matrices.

For each positive matrix size `d`, with rows and columns indexed by `Fin d`
from `0` to `d - 1`, vanishing means that every entrywise continuous
nonabelian cocycle `c`, satisfying `c(gh) = c(g) · g(c(h))`, has the form
`c(g) = B⁻¹ · g(B)` for a single invertible matrix `B` and every `g`.
-/

namespace OMA.S_mo_414761

noncomputable def tameField (p : ℕ) [Fact p.Prime] : Subfield (PadicAlgCl p) :=
  (IntermediateField.adjoin (Padic p) {x : PadicAlgCl p |
    ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ (x ^ n = 1 ∨ x ^ n = (p : PadicAlgCl p))}).toSubfield

noncomputable def tameBase (p : ℕ) [Fact p.Prime]
    (K : IntermediateField (Padic p) (PadicAlgCl p)) : Subfield ↥(tameField p) :=
  K.toSubfield.comap (tameField p).subtype

abbrev TameGalois (p : ℕ) [Fact p.Prime]
    (K : IntermediateField (Padic p) (PadicAlgCl p)) : Type :=
  AlgEquiv ↥(tameBase p K) ↥(tameField p) ↥(tameField p)

abbrev TameCompletion (p : ℕ) [Fact p.Prime] : Type :=
  UniformSpace.Completion ↥(tameField p)

noncomputable def tameAction (p : ℕ) [Fact p.Prime]
    (K : IntermediateField (Padic p) (PadicAlgCl p)) (g : TameGalois p K) :
    TameCompletion p → TameCompletion p :=
  UniformSpace.Completion.map (fun x : ↥(tameField p) => g x)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime]
      (K : IntermediateField (Padic p) (PadicAlgCl p)) [FiniteDimensional (Padic p) ↥K]
      (d : ℕ), 0 < d →
      ∀ (c : TameGalois p K → Matrix.GeneralLinearGroup (Fin d) (TameCompletion p)),
        (∀ i j : Fin d, Continuous (fun g : TameGalois p K => (c g).val i j)) →
        (∀ g h : TameGalois p K,
          (c (g * h)).val = (c g).val * (c h).val.map (tameAction p K g)) →
        ∃ B : Matrix.GeneralLinearGroup (Fin d) (TameCompletion p),
          ∀ g : TameGalois p K,
            (c g).val = (B⁻¹).val * B.val.map (tameAction p K g) := by
  sorry

end OMA.S_mo_414761
