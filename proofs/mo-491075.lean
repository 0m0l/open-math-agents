import OMAStatements.S_mo_491075
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Ring.GeomSum

namespace OMA_Helpers

open MvPolynomial

private lemma mvPoly_eq_zero_of_eval_infinite {K : Type} [Field K] :
    ∀ (d : ℕ) (S : Set K), S.Infinite →
      ∀ (P : MvPolynomial (Fin d) K),
        (∀ x : Fin d → K, (∀ i, x i ∈ S) → MvPolynomial.eval x P = 0) →
        P = 0
  | 0, _, _, P, hP => by
      have h0 := hP Fin.elim0 (fun i => Fin.elim0 i)
      have heq : P = C (P.coeff 0) :=
        ((MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm_apply_apply P).symm
      rw [heq, MvPolynomial.eval_C] at h0
      rw [heq, h0, map_zero]
  | d + 1, S, hS, P, hP => by
      let Q : Polynomial (MvPolynomial (Fin d) K) := MvPolynomial.finSuccEquiv K d P
      suffices hQ : Q = 0 by
        exact (MvPolynomial.finSuccEquiv K d).injective (by simpa [Q] using hQ)
      apply Polynomial.ext
      intro n
      rw [Polynomial.coeff_zero]
      apply mvPoly_eq_zero_of_eval_infinite d S hS (Q.coeff n)
      intro y hy
      let qy : Polynomial K := Q.map (MvPolynomial.eval y)
      have hqy_roots : ∀ t ∈ S, qy.IsRoot t := by
        intro t ht
        rw [Polynomial.IsRoot]
        have heval := MvPolynomial.eval_eq_eval_mv_eval' y t P
        have hcons : ∀ i : Fin (d + 1), Fin.cons (α := fun _ => K) t y i ∈ S := by
          intro i
          refine Fin.cases ht hy i
        have h0 := hP (Fin.cons (α := fun _ => K) t y) hcons
        rw [heval] at h0
        simpa [qy, Q] using h0
      have hqy0 : qy = 0 := by
        classical
        by_contra hne
        have hsub : S ⊆ (qy.roots.toFinset : Set K) := by
          intro t ht
          simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
          exact hqy_roots t ht
        exact hS (Set.Finite.subset (Finset.finite_toSet _) hsub)
      have hc := congrArg (fun f : Polynomial K => f.coeff n) hqy0
      simpa [qy, Polynomial.coeff_map] using hc

private lemma ultrametric_sum_le {K : Type} [NormedField K]
    (hultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖) {ι : Type*} (s : Finset ι) (f : ι → K)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖∑ i ∈ s, f i‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine le_trans (hultra _ _) (max_le (hf a (Finset.mem_insert_self a s)) ?_)
      exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma norm_pow_eq_one_of_root {K : Type} [NormedField K]
    {z : K} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) : ‖z‖ = 1 := by
  have h1 : ‖z‖ ^ n = 1 := by rw [← norm_pow, hz, norm_one]
  have hnonneg : 0 ≤ ‖z‖ := norm_nonneg z
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖z‖ ^ n < 1 ^ n := pow_lt_pow_left₀ hlt hnonneg (ne_of_gt hn)
    simp [h1] at this
  · have : 1 ^ n < ‖z‖ ^ n := pow_lt_pow_left₀ hgt zero_le_one (ne_of_gt hn)
    simp [h1] at this

private lemma prim_p_root_lower_bound (p : ℕ) [hp : Fact p.Prime]
    {K : Type} [NormedField K]
    (hultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (hpnorm : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (hnat : ∀ n : ℕ, ‖(n : K)‖ ≤ 1)
    {ξ : K} (hξp : ξ ^ p = 1) (hξne : ξ ≠ 1) :
    (p : ℝ)⁻¹ ≤ ‖ξ - 1‖ ^ (p - 1) := by
  let t : K := ξ - 1
  have ht_ne : t ≠ 0 := sub_ne_zero.mpr hξne
  have hξ : ξ = t + 1 := by simp [t]
  have h1 : (t + 1) ^ p - 1 = 0 := by rw [← hξ, hξp, sub_self]
  have hbinom : (t + 1) ^ p = ∑ k ∈ Finset.range (p + 1), t ^ k * (p.choose k : K) := by
    simpa [one_pow, mul_one] using add_pow t (1 : K) p
  have hsplit : (t + 1) ^ p - 1 =
      t * ((p : K) + t ^ (p - 1) +
        ∑ k ∈ Finset.Ico 2 p, t ^ (k - 1) * (p.choose k : K)) := by
    rw [hbinom, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
    have hp1 : 1 ≤ p := hp.out.one_le
    have hp2 : 2 ≤ p := hp.out.two_le
    rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive (f := fun k => t ^ k * (p.choose k : K)) (Nat.zero_le 2) hp2]
    have h02 : ∑ k ∈ Finset.Ico 0 2, t ^ k * (p.choose k : K) = 1 + t * (p : K) := by
      have : Finset.Ico 0 2 = {0, 1} := by decide
      rw [this, Finset.sum_pair (by decide)]
      simp [Nat.choose_zero_right, Nat.choose_one_right]
    rw [h02]
    have hpow : t * t ^ (p - 1) = t ^ p := by
      rw [← pow_succ', Nat.sub_add_cancel hp1]
    have hsum : t * ∑ k ∈ Finset.Ico 2 p, t ^ (k - 1) * (p.choose k : K) =
        ∑ k ∈ Finset.Ico 2 p, t ^ k * (p.choose k : K) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk1]
    rw [mul_add, mul_add, hpow, hsum]
    ring
  rw [hsplit] at h1
  have hzero : (p : K) + t ^ (p - 1) + ∑ k ∈ Finset.Ico 2 p, t ^ (k - 1) * (p.choose k : K) = 0 :=
    (mul_eq_zero.mp h1).resolve_left ht_ne
  have hp_eq : (p : K) = -(t ^ (p - 1) + ∑ k ∈ Finset.Ico 2 p, t ^ (k - 1) * (p.choose k : K)) := by
    rw [add_assoc] at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  by_cases ht1 : 1 ≤ ‖t‖
  · have hpow1 : (1 : ℝ) ≤ ‖t‖ ^ (p - 1) := one_le_pow₀ ht1
    have hp_inv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_le)
    exact le_trans hp_inv hpow1
  · push Not at ht1
    have hp_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hp.out.pos)
    have hmid_le : ‖∑ k ∈ Finset.Ico 2 p, t ^ (k - 1) * (p.choose k : K)‖ ≤ (p : ℝ)⁻¹ * ‖t‖ := by
      apply ultrametric_sum_le hultra
      · exact mul_nonneg (le_of_lt hp_pos) (norm_nonneg t)
      · intro k hk
        have hk_ge : 2 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk_lt : k < p := (Finset.mem_Ico.mp hk).2
        have hdvd : p ∣ p.choose k := hp.out.dvd_choose_self (by omega) hk_lt
        rcases hdvd with ⟨q, hq⟩
        rw [norm_mul, norm_pow, hq, Nat.cast_mul, norm_mul, hpnorm]
        have ht_pow : ‖t‖ ^ (k - 1) ≤ ‖t‖ := by
          have hk1 : 1 ≤ k - 1 := by omega
          calc ‖t‖ ^ (k - 1) ≤ ‖t‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg t) (le_of_lt ht1) hk1
            _ = ‖t‖ := pow_one _
        have hq_le : ‖(q : K)‖ ≤ 1 := hnat q
        calc ‖t‖ ^ (k - 1) * ((p : ℝ)⁻¹ * ‖(q : K)‖)
            ≤ ‖t‖ * ((p : ℝ)⁻¹ * 1) := by gcongr
          _ = (p : ℝ)⁻¹ * ‖t‖ := by ring
    have hmid_lt : ‖∑ k ∈ Finset.Ico 2 p, t ^ (k - 1) * (p.choose k : K)‖ < (p : ℝ)⁻¹ := by
      calc ‖∑ k ∈ Finset.Ico 2 p, t ^ (k - 1) * (p.choose k : K)‖
          ≤ (p : ℝ)⁻¹ * ‖t‖ := hmid_le
        _ < (p : ℝ)⁻¹ * 1 := by gcongr
        _ = (p : ℝ)⁻¹ := mul_one _
    have hnorm_p : (p : ℝ)⁻¹ ≤ max (‖t‖ ^ (p - 1)) ‖∑ k ∈ Finset.Ico 2 p, t ^ (k - 1) * (p.choose k : K)‖ := by
      rw [← hpnorm, hp_eq, norm_neg, ← norm_pow]
      exact hultra _ _
    rcases le_max_iff.mp hnorm_p with hle | hle
    · exact hle
    · exact absurd (lt_of_le_of_lt hle hmid_lt) (lt_irrefl _)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_491075.main := by
  constructor
  · intro K _ d S hS P hP
    exact OMA_Helpers.mvPoly_eq_zero_of_eval_infinite d S hS P hP
  · intro p hp K _ hultra hpnorm hnat ζ₁ ζ₂ a b h1 h2 hne
    have hζ₂_ne : ζ₂ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (pow_ne_zero b hp.out.ne_zero)] at h2
      exact zero_ne_one h2
    have hnorm₂ : ‖ζ₂‖ = 1 :=
      OMA_Helpers.norm_pow_eq_one_of_root (pow_pos hp.out.pos b) h2
    let ζ : K := ζ₁ * ζ₂⁻¹
    have hζ_ne : ζ ≠ 1 := by
      intro h
      apply hne
      calc ζ₁ = ζ * ζ₂ := by simp [ζ, hζ₂_ne]
        _ = ζ₂ := by rw [h, one_mul]
    have hdist : ‖ζ₁ - ζ₂‖ = ‖ζ - 1‖ := by
      have : ζ₁ - ζ₂ = (ζ - 1) * ζ₂ := by
        simp only [ζ, sub_mul, one_mul, inv_mul_cancel_right₀ hζ₂_ne]
      rw [this, norm_mul, hnorm₂, mul_one]
    rw [hdist]
    have hex : ∃ m : ℕ, ζ ^ (p ^ m) = 1 := by
      refine ⟨max a b, ?_⟩
      rw [mul_pow, inv_pow]
      have h1' : ζ₁ ^ (p ^ max a b) = 1 := by
        have hle : a ≤ max a b := le_max_left a b
        have : p ^ max a b = p ^ a * p ^ (max a b - a) := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        rw [this, pow_mul, h1, one_pow]
      have h2' : ζ₂ ^ (p ^ max a b) = 1 := by
        have hle : b ≤ max a b := le_max_right a b
        have : p ^ max a b = p ^ b * p ^ (max a b - b) := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        rw [this, pow_mul, h2, one_pow]
      rw [h1', h2', inv_one, mul_one]
    classical
    let m := Nat.find hex
    have hm_spec : ζ ^ (p ^ m) = 1 := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, pow_zero, pow_one] at hm_spec
      exact hζ_ne hm_spec
    let ξ : K := ζ ^ (p ^ (m - 1))
    have hξp : ξ ^ p = 1 := by
      simp only [ξ, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hm_pos, hm_spec]
    have hξne : ξ ≠ 1 := Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
    have hnormζ : ‖ζ‖ = 1 :=
      OMA_Helpers.norm_pow_eq_one_of_root (pow_pos hp.out.pos m) hm_spec
    have hle_diff : ‖ξ - 1‖ ≤ ‖ζ - 1‖ := by
      have hgeom : (∑ i ∈ Finset.range (p ^ (m - 1)), ζ ^ i) * (ζ - 1) = ξ - 1 := by
        simpa [ξ] using geom_sum_mul ζ (p ^ (m - 1))
      rw [← hgeom, norm_mul]
      have hsum_le : ‖∑ i ∈ Finset.range (p ^ (m - 1)), ζ ^ i‖ ≤ 1 := by
        apply OMA_Helpers.ultrametric_sum_le hultra _ _ zero_le_one
        intro i _
        rw [norm_pow, hnormζ, one_pow]
      calc ‖∑ i ∈ Finset.range (p ^ (m - 1)), ζ ^ i‖ * ‖ζ - 1‖
          ≤ 1 * ‖ζ - 1‖ := by gcongr
        _ = ‖ζ - 1‖ := one_mul _
    calc (p : ℝ)⁻¹ ≤ ‖ξ - 1‖ ^ (p - 1) :=
          OMA_Helpers.prim_p_root_lower_bound p hultra hpnorm hnat hξp hξne
      _ ≤ ‖ζ - 1‖ ^ (p - 1) := pow_le_pow_left₀ (norm_nonneg _) hle_diff (p - 1)
