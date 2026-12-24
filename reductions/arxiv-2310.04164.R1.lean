import OMAStatements.S_arxiv_2310_04164
import Mathlib

/-!
# Large-prime collisions for the function-field LCM conjecture

In the product of the distinct values, the multiplicity of a prime is the sum
of its multiplicities in those values. In the LCM it is their maximum.
The large-prime loss is the degree removed by taking the maximum in place of
the sum for primes above the cutoff. The small-prime estimate and the
count of coincident values from Entin and Landsberg give H1. For split
differences H2 rules out every large-prime collision above a suitable cutoff.
It suffices to control the large-prime loss for the remaining polynomials.
-/

namespace OMA.R_arxiv_2310_04164_R1

open Filter Polynomial UniqueFactorizationMonoid OMA.S_arxiv_2310_04164
open scoped Classical Topology

noncomputable section

private def monicInput {F : Type} [Field F] {n : ℕ} (c : Fin n → F) : Polynomial F :=
  X ^ n + ∑ i : Fin n, monomial (i : ℕ) (c i)

private theorem monicInput_natDegree_le {F : Type} [Field F] {n : ℕ} (c : Fin n → F) :
    (monicInput c).natDegree ≤ n := by
  refine natDegree_add_le_of_degree_le (by simp) ?_
  exact natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_monomial_le (c i)).trans i.isLt.le

private def splits {F : Type} [Field F] (f : Polynomial (Polynomial F)) : Prop :=
  ∃ forms : List (Polynomial F × Polynomial F × Polynomial F),
    ∀ u v : Polynomial F,
      f.eval u - f.eval v =
        (forms.map (fun a ↦ a.1 * u + a.2.1 * v + a.2.2)).prod

private theorem splits_of_natDegree_two {F : Type} [Field F] {f : Polynomial (Polynomial F)}
    (h : f.natDegree = 2) : splits f := by
  have hf : f = C (f.coeff 0) + C (f.coeff 1) * X + C (f.coeff 2) * X ^ 2 := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow, h]
    simp [Finset.sum_range_succ]
  refine ⟨[(1, -1, 0), (f.coeff 2, f.coeff 2, f.coeff 1)], fun u v ↦ ?_⟩
  have heval (x : Polynomial F) :
      f.eval x = f.coeff 0 + f.coeff 1 * x + f.coeff 2 * x ^ 2 := by
    conv_lhs => rw [hf]
    simp
  simp only [heval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  ring

private def distinctValues {F : Type} [Field F] [Fintype F]
    (f : Polynomial (Polynomial F)) (n : ℕ) : Finset (Polynomial F) :=
  Finset.univ.image (fun c : Fin n → F ↦ f.eval (monicInput c))

private def largeLoss {F : Type} [Field F] [Fintype F]
    (f : Polynomial (Polynomial F)) (b n : ℕ) : ℕ :=
  let values := distinctValues f n
  let primes := values.biUnion (fun z ↦ (normalizedFactors z).toFinset)
  let shared := primes.filter fun p ↦
    n + b < p.natDegree ∧
      ∃ z ∈ values, ∃ w ∈ values, z ≠ w ∧ p ∣ z ∧ p ∣ w
  ∑ p ∈ shared,
    ((∑ z ∈ values, (normalizedFactors z).count p) -
      values.sup (fun z ↦ (normalizedFactors z).count p)) * p.natDegree

private def scale {F : Type} [Field F] [Fintype F]
    (f : Polynomial (Polynomial F)) (n : ℕ) : ℝ :=
  (f.natDegree - 1 : ℝ) * n * (Fintype.card F : ℝ) ^ n / (translationCount f : ℝ)

private theorem largeLoss_eq_zero {F : Type} [Field F] [Fintype F]
    {f : Polynomial (Polynomial F)} {b : ℕ}
    (noCollision : ∀ (n : ℕ) (u v p : Polynomial F), u.natDegree ≤ n → v.natDegree ≤ n →
      Prime p → n + b < p.natDegree → p ∣ f.eval u → p ∣ f.eval v → f.eval u = f.eval v)
    (n : ℕ) : largeLoss f b n = 0 := by
  unfold largeLoss
  apply Finset.sum_eq_zero
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hp, hdeg, z, hz, w, hw, hne, hpz, hpw⟩
  rcases Finset.mem_biUnion.mp hp with ⟨a, _, hpa⟩
  have hprime : Prime p := prime_of_normalized_factor _ (Multiset.mem_toFinset.mp hpa)
  rcases Finset.mem_image.mp hz with ⟨c, _, rfl⟩
  rcases Finset.mem_image.mp hw with ⟨d, _, rfl⟩
  exact (hne (noCollision n _ _ p (monicInput_natDegree_le c) (monicInput_natDegree_le d)
    hprime hdeg hpz hpw)).elim

/-- The prime-polynomial estimates give the LCM asymptotic with the large-prime loss restored. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (f : Polynomial (Polynomial F)),
    Irreducible f → 2 ≤ f.natDegree → ∀ b : ℕ, f.leadingCoeff.natDegree ≤ b →
      Tendsto (fun n : ℕ ↦
        (((valueLCM f n).natDegree : ℝ) + (largeLoss f b n : ℝ)) / scale f n) atTop (𝓝 1)

/-- A split difference precludes any sufficiently large prime shared by two distinct values. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] (f : Polynomial (Polynomial F)), splits f →
    ∃ b : ℕ, f.leadingCoeff.natDegree ≤ b ∧
      ∀ (n : ℕ) (u v p : Polynomial F), u.natDegree ≤ n → v.natDegree ≤ n →
        Prime p → n + b < p.natDegree → p ∣ f.eval u → p ∣ f.eval v →
          f.eval u = f.eval v

/-- The outstanding large-prime estimate only concerns nonsplit polynomials. -/
def H3 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (f : Polynomial (Polynomial F)),
    Irreducible f → 3 ≤ f.natDegree → ¬splits f →
      ∃ b : ℕ, f.leadingCoeff.natDegree ≤ b ∧
        Tendsto (fun n : ℕ ↦ (largeLoss f b n : ℝ) / scale f n) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2310_04164.main := by
  intro smallPrimes splitCase nonsplitCase F _ _ f hirr hdeg
  by_cases hs : splits f
  · obtain ⟨b, hb, hcollision⟩ := splitCase F f hs
    simpa only [largeLoss_eq_zero hcollision, Nat.cast_zero, add_zero, scale] using
      smallPrimes F f hirr hdeg b hb
  · have hthree : 3 ≤ f.natDegree := by
      by_contra! h
      exact hs (splits_of_natDegree_two (by omega))
    obtain ⟨b, hb, hloss⟩ := nonsplitCase F f hirr hthree hs
    simpa only [add_div, add_sub_cancel_right, sub_zero, scale] using
      (smallPrimes F f hirr hdeg b hb).sub hloss

end

end OMA.R_arxiv_2310_04164_R1
