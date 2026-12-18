import OMAReductions.R_mo_293431_R1
import Mathlib
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/604132617e032befc1b9a7001303dba270606fce/proofs/mo-293431.lean (via LTS Wiki)
-- Credit: @pankajarm

open MvPowerSeries

namespace OMA.X293431

open OMA.S_mo_293431

noncomputable section


def gen (n : ℕ) (m : Fin (n+1)) : PS Bool :=
  X false ^ (n - m.val) * X true ^ m.val

abbrev J : Ideal (PS Bool) := Ideal.span {X false, X true}

lemma lowJ (n : ℕ) (p : PS Bool) (hp : p ∈ J ^ n) :
    ∀ d : Bool →₀ ℕ, Finsupp.degree d < n → coeff d p = 0 := by
  have bound : (n : ℕ∞) ≤ p.order := by
    induction n generalizing p with
    | zero => simp
    | succ n ih =>
      rw [pow_succ] at hp
      refine Submodule.mul_induction_on hp (fun a ha b hb => ?_)
        (fun _ _ hx hy => (le_min hx hy).trans min_order_le_add)
      have hJ : J ≤ RingHom.ker constantCoeff := by
        rw [J, Ideal.span_le]
        simp [Set.insert_subset_iff, RingHom.mem_ker]
      rw [Nat.cast_succ]
      exact (add_le_add (ih a ha) (one_le_order_iff_constCoeff_eq_zero.mpr (hJ hb))).trans le_order_mul
  intro d hd
  exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) bound)

def mu (n : ℕ) (b : Fin (n + 1)) : Bool →₀ ℕ :=
  Finsupp.single false (n - (b : ℕ)) + Finsupp.single true (b : ℕ)

lemma gen_eq (n : ℕ) (b : Fin (n + 1)) : gen n b = monomial (mu n b) 1 := by
  rw [gen, mu, X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul]

lemma deg_mu (n : ℕ) (b : Fin (n + 1)) : Finsupp.degree (mu n b) = n := by
  rw [mu, map_add, Finsupp.degree_single, Finsupp.degree_single]
  have := b.isLt
  omega

lemma mu_none (n : ℕ) (b : Fin (n + 1)) : mu n b true = (b : ℕ) := by
  simp [mu]

lemma coeff_gen (n : ℕ) (m b : Fin (n + 1)) :
    coeff (mu n b) (gen n m) = if m = b then 1 else 0 := by
  classical
  rw [gen_eq, coeff_monomial]
  by_cases h : m = b
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro h'
    have := congrArg (fun z => z true) h'
    simp only [mu_none] at this
    exact h (Fin.ext (by omega))

lemma coeff_mul_low (n : ℕ) (a φ : PS (Bool))
    (hφ : ∀ ν : Bool →₀ ℕ, Finsupp.degree ν < n → coeff ν φ = 0)
    (μ : Bool →₀ ℕ) (hμ : Finsupp.degree μ = n) :
    coeff μ (a * φ) = constantCoeff a * coeff μ φ := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, μ)]
  · rw [coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨p1, p2⟩ hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    dsimp only at hp ⊢
    have hd := congrArg Finsupp.degree hp
    rw [map_add] at hd
    by_cases h2 : Finsupp.degree p2 < n
    · rw [hφ p2 h2, mul_zero]
    · exfalso
      have h1 : Finsupp.degree p1 = 0 := by omega
      rw [Finsupp.degree_eq_zero_iff] at h1
      subst h1
      rw [zero_add] at hp
      exact hne (by rw [hp])
  · intro h
    exact absurd (by simp) h

end
end OMA.X293431

open OMA.X293431 OMA.S_mo_293431

theorem OMA.solution : OMA.R_mo_293431_R1.H4 := by
  classical
  intro n a ha S hS
  have divide : ∀ i : PS Bool, ∃ q ∈ J ^ n, i ∈ S → a * q = i := by
    intro i
    by_cases hi : i ∈ S
    · have hi' : i ∈ Ideal.span {a} * J ^ n := hS ▸ Ideal.subset_span hi
      obtain ⟨q,hq,e⟩ := Ideal.mem_span_singleton_mul.mp hi'
      exact ⟨q,hq,fun _ => e⟩
    · exact ⟨0, Ideal.zero_mem _, fun h => (hi h).elim⟩
  choose q hq eq using divide
  let v : PS Bool → (Fin (n + 1) → ℚ) := fun i b => coeff (mu n b) (q i)
  have key : ∀ m : Fin (n + 1), (fun b => if m = b then (1 : ℚ) else 0) ∈
      Submodule.span ℚ ((S.image v : Finset _) : Set (Fin (n + 1) → ℚ)) := by
    intro m
    have hm : a * gen n m ∈ Ideal.span (S : Set (PS Bool)) := by
      rw [hS]
      apply Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
      change gen n m ∈ J ^ n
      have h := Ideal.mul_mem_mul
        (Ideal.pow_mem_pow (show (X false : PS Bool) ∈ J from Ideal.subset_span (by simp)) (n-m.val))
        (Ideal.pow_mem_pow (show (X true : PS Bool) ∈ J from Ideal.subset_span (by simp)) m.val)
      rw [← pow_add, Nat.sub_add_cancel (by omega : m.val ≤ n)] at h
      exact h
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hm
    have hc2 : gen n m = ∑ i ∈ S, c i * q i := by
      apply mul_left_cancel₀ ha
      rw [← hc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [smul_eq_mul, mul_left_comm a, eq i hi]
    have hv : (fun b => if m = b then (1 : ℚ) else 0) =
        ∑ i ∈ S, constantCoeff (c i) • v i := by
      funext b
      rw [← coeff_gen n m b, hc2, map_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro i hi
      rw [coeff_mul_low n _ _ (lowJ n _ (hq i)) _ (deg_mu n b)]
      simp [v]
    rw [hv]
    exact Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem v hi))))
  have htop : Submodule.span ℚ ((S.image v : Finset _) : Set (Fin (n + 1) → ℚ)) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    rw [pi_eq_sum_univ w]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (key i))
  have h1 := finrank_span_finset_le_card (R := ℚ) (S.image v)
  rw [Set.finrank, htop, finrank_top, Module.finrank_fin_fun] at h1
  exact h1.trans Finset.card_image_le
