import OMAStatements.S_mo_79086
import Mathlib

namespace OMA_H_O
open MvPolynomial

def T (k : Type) [CommRing k] (M : AddSubmonoid (Fin 2 →₀ ℕ)) : Subalgebra k (MvPolynomial (Fin 2) k) where
  carrier := {p | ∀ d ∈ p.support, d ∈ M}
  mul_mem' := by
    classical
    intro p q hp hq d hd
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hd)
    exact M.add_mem (hp a ha) (hq b hb)
  add_mem' := by
    classical
    intro p q hp hq d hd
    rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h | h
    · exact hp d h
    · exact hq d h
  algebraMap_mem' := by
    classical
    intro c d hd
    have h : d = 0 := by
      by_contra h
      rw [MvPolynomial.mem_support_iff, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C, if_neg (Ne.symm h)] at hd
      exact hd rfl
    rw [h]; exact M.zero_mem

def U : AddSubmonoid (Fin 2 →₀ ℕ) where
  carrier := {d | d 0 = 0 → d 1 = 0}
  zero_mem' := by intro _; rfl
  add_mem' := by
    intro a b ha hb h
    simp only [Set.mem_setOf_eq, Finsupp.add_apply] at *
    omega

def V (N : ℕ) : AddSubmonoid (Fin 2 →₀ ℕ) where
  carrier := {d | d 1 ≤ N * d 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Finsupp.add_apply, mul_add] at *
    omega

lemma gen (k : Type) [CommRing k] (m : ℕ) : (X 0 : MvPolynomial (Fin 2) k) * X 1 ^ m
    = monomial (Finsupp.single 0 1 + Finsupp.single 1 m) 1 := by
  rw [X_pow_eq_monomial, X, monomial_mul, one_mul]

lemma two (k : Type) [CommRing k] [Nontrivial k] : ¬ (Algebra.adjoin k (Set.range fun m : ℕ => (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) * MvPolynomial.X 1 ^ m)).FG := by
  classical
  rintro ⟨t, ht⟩
  have h1 : Algebra.adjoin k (Set.range fun m : ℕ => (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) * MvPolynomial.X 1 ^ m) ≤ T k U := by
    apply Algebra.adjoin_le
    rintro _ ⟨m, rfl⟩ d hd
    simp only [gen] at hd
    have := Finset.mem_singleton.1 (support_monomial_subset hd)
    subst this
    intro h
    simp at h
  let N := t.sup fun p => p.support.sup fun d => d 1
  have h2 : Algebra.adjoin k (t : Set (MvPolynomial (Fin 2) k)) ≤ T k (V N) := by
    apply Algebra.adjoin_le
    intro p hp d hd
    have hu : d 0 = 0 → d 1 = 0 := h1 (ht ▸ Algebra.subset_adjoin hp) d hd
    have a1 : d 1 ≤ p.support.sup fun d => d 1 := Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d 1) hd
    have a2 : (p.support.sup fun d => d 1) ≤ N :=
      Finset.le_sup (f := fun p : MvPolynomial (Fin 2) k => p.support.sup fun d => d 1) hp
    change d 1 ≤ N * d 0
    rcases Nat.eq_zero_or_pos (d 0) with h | h
    · rw [hu h]; exact Nat.zero_le _
    · exact (a1.trans a2).trans (Nat.le_mul_of_pos_right _ h)
  rw [ht] at h2
  have h3 := h2 (Algebra.subset_adjoin ⟨N + 1, rfl⟩)
  simp only [gen] at h3
  have h4 : (Finsupp.single 0 1 + Finsupp.single 1 (N+1) : Fin 2 →₀ ℕ) 1 ≤ N * (Finsupp.single 0 1 + Finsupp.single 1 (N+1) : Fin 2 →₀ ℕ) 0 := h3 (Finsupp.single 0 1 + Finsupp.single 1 (N+1)) (by
    rw [mem_support_iff, coeff_monomial, if_pos rfl]; exact one_ne_zero)
  simp at h4

lemma key (k : Type) [CommRing k] (n : ℕ) (S : Subalgebra k (MvPolynomial (Fin n) k))
    (hS : ∀ i : Fin n, esymm (Fin n) k (i.val + 1) ∈ S) : Module.Finite S (MvPolynomial (Fin n) k) := by
  have hX : ∀ i : Fin n, IsIntegral S (X i : MvPolynomial (Fin n) k) := by
    intro i
    rw [← neg_neg (X i : MvPolynomial (Fin n) k)]
    apply IsIntegral.neg
    refine ⟨Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (⟨_, hS j⟩ : S) * Polynomial.X ^ (n - (j.val + 1)), ?_, ?_⟩
    · apply Polynomial.monic_X_pow_add
      refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun j _ => ?_)
      refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
      have := j.2
      exact WithBot.coe_lt_coe.2 (by omega : n - (j.val + 1) < n)
    · have h := congrArg (Polynomial.eval (-X i)) (MvPolynomial.prod_C_add_X_eq_sum_esymm k (Fin n))
      rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp), Polynomial.eval_finset_sum,
        Finset.sum_range_succ', Fintype.card_fin, Finset.sum_range] at h
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, esymm_zero, one_mul, Nat.sub_zero] at h
      rw [Polynomial.eval₂_add, Polynomial.eval₂_finset_sum]
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
      rw [add_comm]
      exact h.symm
  haveI : Algebra.IsIntegral S (MvPolynomial (Fin n) k) := ⟨fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => exact isIntegral_algebraMap (x := algebraMap k S a)
    | add p q hp hq => exact hp.add hq
    | mul_X p i hp => exact hp.mul (hX i)⟩
  haveI : Algebra.FiniteType S (MvPolynomial (Fin n) k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k S _
  exact Algebra.IsIntegral.finite

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_79086.main := by
  refine ⟨?_, fun k _ _ => OMA_H_O.two k, ?_⟩
  · intro k _ _ n hn h
    have := (Algebra.IsIntegral.isIntegral (R := Polynomial k) (MvPolynomial.X ⟨0, hn⟩ : MvPolynomial (Fin n) (Polynomial k))).isAlgebraic
    exact MvPolynomial.transcendental_X (Polynomial k) _ this
  · intro k _ n G _ ρ R invG
    have hR : ∀ i : Fin n, MvPolynomial.esymm (Fin n) k (i.val + 1) ∈ R := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
    have hle : R ≤ invG := by
      apply Algebra.adjoin_le
      rintro _ ⟨i, rfl⟩ g
      exact MvPolynomial.rename_esymm (Fin n) k _ (ρ g)
    exact ⟨⟨(Set.finite_range _).toFinset, by rw [Set.Finite.coe_toFinset]⟩, hle,
      OMA_H_O.key k n R hR, OMA_H_O.key k n invG fun i => hle (hR i)⟩
