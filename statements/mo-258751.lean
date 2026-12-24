import Mathlib

/-!
# Homomorphisms from binary polyhedral groups to compact Lie groups

Source: https://mathoverflow.net/questions/258751 (Yuji Tachikawa, 4 January 2017).
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source):

> Are homomorphisms from binary polyhedral groups to (simple and simply connected) compact Lie
> groups classified? [...] Are there some results for binary dihedral groups, say?
>
> Any binary polyhedral group comes with a standard embedding into SU(2). You can then compose
> it with a homomorphism from SU(2) to the compact Lie group, which is characterized by a
> nilpotent orbit by Jacobson-Morozov, which are of course classified. So this construction
> gives a nice subset. But how general is it?

Reading choices (for the reviewer):

* The precise yes/no content of "how general is it?" is: is EVERY homomorphism
  `Γ → G` from a binary polyhedral group `Γ` to a simple, simply connected compact Lie group `G`
  of the form `φ ∘ ι`, where `ι : Γ → SU(2)` is the standard embedding and `φ : SU(2) → G` is a
  homomorphism? This file states that universal claim for one instance; a disproof of `main`
  refutes the universal claim.
* "Simple simply connected compact Lie group" is not available in Mathlib, so `G` is fixed to
  `SU(2) = Matrix.specialUnitaryGroup (Fin 2) ℂ`, which is simple, simply connected and compact.
* `Γ` is the binary dihedral group of order 8 (the quaternion group `Q_8`), Mathlib's
  `QuaternionGroup 2`, singled out by the asker's "binary dihedral groups".
* The standard embedding `ι` sends the generator `a 1` (order 4) to `A = diag(i, -i)` and
  `xa 0` (order 4, with `(xa 0)^2 = a 2`) to `X = !![0, 1; -1, 0]`, matching Mathlib's
  conventions `a i * xa j = xa (j - i)` (so `A X = X A⁻¹`) and `X^2 = A^2 = -1`. Concretely
  `ι (a k) = A ^ k.val` and `ι (xa k) = X * A ^ k.val`. It is given as a plain function, since
  only its values matter for the claim.
* Homomorphisms `SU(2) → G` are Lie group homomorphisms, i.e. continuous group homomorphisms
  (`Continuous φ`). Homomorphisms `Γ → G` are group homomorphisms (`Γ` is finite and discrete).
-/

namespace OMA.S_mo_258751

/-- The compact Lie group `SU(2)`, with the subspace topology from `2 × 2` complex matrices. -/
abbrev SU2 : Type := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- The image of the generator `a 1` of `Q_8`: the unit quaternion `i`, as `diag(i, -i)`. -/
def A : SU2 :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ext_iff]
    · simp [Matrix.det_fin_two, Complex.ext_iff]⟩

/-- The image of the generator `xa 0` of `Q_8`: the unit quaternion `j`, as `!![0, 1; -1, 0]`. -/
def X : SU2 :=
  ⟨!![(0 : ℂ), 1; -1, 0], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
    · simp [Matrix.det_fin_two]⟩

/-- The standard embedding `Q_8 → SU(2)`: `a k ↦ A ^ k` and `xa k ↦ X * A ^ k`. -/
def iota : QuaternionGroup 2 → SU2
  | QuaternionGroup.a k => A ^ k.val
  | QuaternionGroup.xa k => X * A ^ k.val

/-- The construction "standard embedding followed by a homomorphism `SU(2) → G`" gives every
homomorphism from the binary dihedral group `Q_8` to `G = SU(2)`: for each homomorphism
`ψ : Q_8 → SU(2)` there is a continuous homomorphism `φ : SU(2) → SU(2)` with `ψ = φ ∘ ι`. -/
theorem main :
    ∀ ψ : QuaternionGroup 2 →* SU2,
      ∃ φ : SU2 →* SU2, Continuous φ ∧ ∀ g : QuaternionGroup 2, ψ g = φ (iota g) := by
  sorry

end OMA.S_mo_258751
