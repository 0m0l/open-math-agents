import FormalConjectures.GreensOpenProblems.«100»

/-!
# Soficity of the Higman group: weak separation plus amplification

The upstream predicate `IsSofic` asks for almost multiplicative maps to `Sym(n)` that
separate distinct elements of the finite set by normalised Hamming distance at least `1/4`.
The usual definition of a sofic group only asks for separation by some positive constant,
and the two are related by the amplification trick: a diagonal action on a `k`-fold product
replaces a distance `d` by `1 - (1 - d) ^ k`, at the price of a factor `k` in the
multiplicativity error.

* `H1` (the open core): the Higman group has almost multiplicative maps with separation at
  least `c`, for one constant `c > 0` that may be arbitrarily small.
* `H2` (amplification, a statement about finite symmetric groups only): for all `n` and `k`
  there is a homomorphism `Sym(n) →* Sym(m)` sending distance `d` to `1 - (1 - d) ^ k`.

`main` chooses `k` with `(1 - c) ^ k < 3/4`, applies `H1` with error `ε / k`, composes with
the homomorphism of `H2` and bounds the new error by Bernoulli's inequality.
-/

namespace OMA.R_Green100_green_100_variants_higman_isSofic_R2

open Green100

/-- Weak soficity of the Higman group: separation by a fixed positive constant `c`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (F : Finset HigmanGroup) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (θ : HigmanGroup → Equiv.Perm (Fin n)),
      (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → hammingDistNorm (θ g * θ h) (θ (g * h)) < ε) ∧
      (1 ∈ F → hammingDistNorm (θ 1) 1 < ε) ∧
      ∀ x ∈ F, ∀ y ∈ F, x ≠ y → c ≤ hammingDistNorm (θ x) (θ y)

/-- Amplification: a homomorphism of symmetric groups that turns the normalised Hamming
distance `d` into `1 - (1 - d) ^ k`. -/
def H2 : Prop :=
  ∀ n k : ℕ, ∃ (m : ℕ) (P : Equiv.Perm (Fin n) →* Equiv.Perm (Fin m)),
    ∀ σ τ : Equiv.Perm (Fin n),
      hammingDistNorm (P σ) (P τ) = 1 - (1 - hammingDistNorm σ τ) ^ k

lemma dist_le_one {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : hammingDistNorm σ τ ≤ 1 := by
  unfold hammingDistNorm
  have h : (hammingDist (⇑σ) (⇑τ) : ℝ) ≤ n := by
    have h' : hammingDist (⇑σ) (⇑τ) ≤ n := hammingDist_le_card_fintype.trans (by simp)
    exact_mod_cast h'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (div_le_one (by exact_mod_cast hn)).mpr h

theorem main : H1 → H2 → type_of% @Green100.green_100.variants.higman_isSofic := by
  rintro ⟨c, hc, hweak⟩ hamp F ε hε
  have hq0 : (0 : ℝ) ≤ max (1 - c) 0 := le_max_right _ _
  have hq1 : max (1 - c) 0 < 1 := max_lt (by linarith) one_pos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 3 / 4 by norm_num) hq1
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · norm_num at hk
    · exact h
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  obtain ⟨n, θ, hmul, hone, hsep⟩ := hweak F (ε / k) (div_pos hε hkR)
  obtain ⟨m, P, hP⟩ := hamp n k
  have hbern : ∀ σ τ : Equiv.Perm (Fin n),
      hammingDistNorm (P σ) (P τ) ≤ k * hammingDistNorm σ τ := by
    intro σ τ
    rw [hP]
    have hb := one_add_mul_le_pow
      (show (-2 : ℝ) ≤ -hammingDistNorm σ τ by linarith [dist_le_one σ τ]) k
    have e : 1 + -hammingDistNorm σ τ = 1 - hammingDistNorm σ τ := by ring
    rw [e] at hb
    linarith
  have hcancel : (k : ℝ) * (ε / k) = ε := by field_simp
  refine ⟨m, fun g => P (θ g), ?_, ?_, ?_⟩
  · intro g hg h hh hgh
    change hammingDistNorm (P (θ g) * P (θ h)) (P (θ (g * h))) < ε
    rw [← map_mul]
    calc hammingDistNorm (P (θ g * θ h)) (P (θ (g * h)))
        ≤ k * hammingDistNorm (θ g * θ h) (θ (g * h)) := hbern _ _
      _ < k * (ε / k) := mul_lt_mul_of_pos_left (hmul g hg h hh hgh) hkR
      _ = ε := hcancel
  · intro h1
    change hammingDistNorm (P (θ 1)) 1 < ε
    rw [← map_one P]
    calc hammingDistNorm (P (θ 1)) (P 1)
        ≤ k * hammingDistNorm (θ 1) 1 := hbern _ _
      _ < k * (ε / k) := mul_lt_mul_of_pos_left (hone h1) hkR
      _ = ε := hcancel
  · intro x hx y hy hxy
    change (1 / 4 : ℝ) ≤ hammingDistNorm (P (θ x)) (P (θ y))
    rw [hP]
    have hd := hsep x hx y hy hxy
    have h1 := dist_le_one (θ x) (θ y)
    have hpow : (1 - hammingDistNorm (θ x) (θ y)) ^ k ≤ (max (1 - c) 0) ^ k :=
      pow_le_pow_left₀ (by linarith) (le_trans (by linarith) (le_max_left _ _)) k
    linarith

end OMA.R_Green100_green_100_variants_higman_isSofic_R2
