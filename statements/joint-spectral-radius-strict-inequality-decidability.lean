import Mathlib

/-!
# Is it decidable whether the joint spectral radius of rational matrices is strictly less than 1?

Source: https://web.mit.edu/jnt/www/Papers/J081-00-vb-products.pdf
Credit: @IamSteveV

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_joint_spectral_radius_strict_inequality_decidability

/-- The submultiplicative operator norm on square real matrices, used to define the joint
spectral radius (the resulting value does not depend on which submultiplicative norm is
chosen). -/
noncomputable instance matNormedRing (n : ℕ) : NormedRing (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.linftyOpNormedRing

/-- `ρ̂_k(M) = max over length-`k` products `B_1 ⋯ B_k` of `‖B_1 ⋯ B_k‖`, with each factor
drawn (with repetition, in any order) from the family `A : Fin m → Matrix (Fin n) (Fin n) ℚ`
of `m ≥ 1` rational matrices, cast to `ℝ` to take the norm. -/
noncomputable def rhoHat {n m : ℕ} (hm : 0 < m) (A : Fin m → Matrix (Fin n) (Fin n) ℚ)
    (k : ℕ) : ℝ :=
  haveI : NeZero m := ⟨hm.ne'⟩
  Finset.univ.sup' Finset.univ_nonempty
    (fun f : Fin k → Fin m => ‖(List.ofFn (fun i => (A (f i)).map ((↑) : ℚ → ℝ))).prod‖)

/-- The joint spectral radius `ρ(M) = inf_{k ≥ 1} ρ̂_k(M)^{1/k}`, equal by hypothesis to the
limit as `k → ∞` (which exists and does not depend on the choice of submultiplicative norm). -/
noncomputable def jointSpectralRadius {n m : ℕ} (hm : 0 < m)
    (A : Fin m → Matrix (Fin n) (Fin n) ℚ) : ℝ :=
  sInf {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = rhoHat hm A k ^ ((1 : ℝ) / k)}

/-- `Matrix (Fin n) (Fin n) ℚ` is definitionally `Fin n → Fin n → ℚ`, but the `Matrix` wrapper
is not reducible for instance search, so this transfers the `Encodable` instance on the
underlying function type via the identity `Equiv`. A rational number is itself already
encoded (internally, via Mathlib's `Encodable ℚ` instance) as a pair of integers. -/
noncomputable instance matQEncodable (n : ℕ) : Encodable (Matrix (Fin n) (Fin n) ℚ) :=
  Encodable.ofEquiv (Fin n → Fin n → ℚ) (Equiv.refl _)

/-- An input instance's data: the common matrix size `n`, the count `m` of matrices, and the
matrices themselves. -/
noncomputable instance : Encodable (Σ n m : ℕ, Fin m → Matrix (Fin n) (Fin n) ℚ) := by
  infer_instance

/-- Is there an algorithm that, given any finite nonempty set of square matrices of the same
size with rational entries, decides whether the joint spectral radius is less than `1`? A
proof of the negation (no such algorithm exists, i.e. the problem is undecidable) is an
equally good answer to the underlying question. -/
theorem main : ∃ f : ℕ → Bool, Computable f ∧
    ∀ (n m : ℕ) (_hn : 0 < n) (hm : 0 < m) (A : Fin m → Matrix (Fin n) (Fin n) ℚ),
      (f (Encodable.encode (⟨n, m, A⟩ : Σ n m : ℕ, Fin m → Matrix (Fin n) (Fin n) ℚ)) = true ↔
        jointSpectralRadius (n := n) hm A < 1) := by
  sorry

end OMA.S_joint_spectral_radius_strict_inequality_decidability

