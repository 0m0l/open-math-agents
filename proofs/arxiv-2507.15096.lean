import OMAStatements.S_arxiv_2507_15096
import Mathlib

open Polynomial Finset

lemma P2507_Q (p : ℕ) [hp : Fact p.Prime] :
    (∏ d : ZMod p, (X + C d) : (ZMod p)[X]) = X ^ p - X := by
  have h1 : (∏ d : ZMod p, (X + C d) : (ZMod p)[X]) = ∏ d : ZMod p, (X - C d) := by
    refine Fintype.prod_equiv (Equiv.neg _) _ _ (fun d => ?_)
    simp [sub_eq_add_neg]
  have hmon : (X ^ p - X : (ZMod p)[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp.out.one_lt)
  have hroots := FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [ZMod.card] at hroots
  have hcard : Multiset.card (X ^ p - X : (ZMod p)[X]).roots =
      (X ^ p - X : (ZMod p)[X]).natDegree := by
    rw [hroots, FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.out.one_lt]
    simp [ZMod.card]
  rw [h1, ← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard, hroots]
  rfl

lemma P2507_D (p : ℕ) [hp : Fact p.Prime] :
    (∑ c : ZMod p, ∏ d ∈ univ.erase c, (X + C d) : (ZMod p)[X]) = -1 := by
  have := congrArg derivative (P2507_Q p)
  rw [derivative_prod_finset] at this
  simp only [derivative_add, derivative_X, derivative_C, add_zero, mul_one] at this
  rw [this, derivative_sub, derivative_X_pow, derivative_X]
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_15096.main := by
  intro p hp K _ _ x y
  have hp1 := hp.out.one_lt
  set φ := ZMod.castHom (dvd_refl p) K with hφ
  have hz : ∀ z : K, ∑ c : ZMod p, ∏ d ∈ univ.erase c, (z + φ d) = -1 := by
    intro z
    have := congrArg (eval₂ φ z) (P2507_D p)
    simpa [eval₂_finsetSum, eval₂_finsetProd] using this
  -- inner product reindexing
  have L1 : ∀ i : ℕ, ∏ j ∈ range (p - 1), (x + (i : K) * y + (j : K) * y) =
      ∏ d ∈ univ.erase ((i : ZMod p) - 1), (x + φ d * y) := by
    intro i
    refine prod_nbij (fun j => ((i + j : ℕ) : ZMod p)) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_range] at hj
      simp only [mem_erase, mem_univ, and_true]
      intro h
      have h2 : ((j + 1 : ℕ) : ZMod p) = 0 := by
        push_cast at h ⊢; linear_combination h
      rw [ZMod.natCast_eq_zero_iff] at h2
      have := Nat.le_of_dvd (by omega) h2
      omega
    · intro a ha b hb hab
      simp only [coe_range, Set.mem_Iio] at ha hb
      have h2 : ((a : ℕ) : ZMod p) = (b : ℕ) := by
        push_cast at hab; linear_combination hab
      have := congrArg ZMod.val h2
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
    · intro d hd
      simp only [coe_erase, coe_univ, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff,
        true_and] at hd
      refine ⟨(d - (i : ZMod p)).val, ?_, ?_⟩
      · simp only [coe_range, Set.mem_Iio]
        have hlt := ZMod.val_lt (d - (i : ZMod p))
        have hne : (d - (i : ZMod p)).val ≠ p - 1 := by
          intro h
          apply hd
          have : ((d - (i : ZMod p)).val : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by rw [h]
          rw [ZMod.natCast_zmod_val, Nat.cast_sub hp1.le, ZMod.natCast_self] at this
          linear_combination this
        omega
      · push_cast
        rw [ZMod.natCast_zmod_val]; ring
    · intro j _
      rw [map_natCast]; push_cast; ring
  -- outer reindexing
  have L2 : ∑ i ∈ range p, ∏ j ∈ range (p - 1), (x + (i : K) * y + (j : K) * y) =
      ∑ c : ZMod p, ∏ d ∈ univ.erase c, (x + φ d * y) := by
    simp only [L1]
    have hs : ∀ F : ZMod p → K, ∑ c, F c = ∑ k ∈ range p, F (k : ZMod p) := by
      intro F
      refine (sum_nbij (fun k : ℕ => (k : ZMod p)) (by simp) ?_ ?_ (fun _ _ => rfl)).symm
      · intro a ha b hb hab
        simp only [coe_range, Set.mem_Iio] at ha hb
        have := congrArg ZMod.val hab
        simp only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
        exact this
      · intro c _
        exact ⟨c.val, by simp [ZMod.val_lt], ZMod.natCast_zmod_val c⟩
    rw [← hs (fun c => ∏ d ∈ univ.erase (c - 1), (x + φ d * y))]
    exact Fintype.sum_equiv (Equiv.subRight 1) _ _ (fun c => rfl)
  rw [L2]
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [mul_zero, add_zero, prod_const, sum_const, card_univ, ZMod.card,
      card_erase_of_mem (mem_univ _)]
    rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, zero_pow (by omega), neg_zero]
  · have : ∀ c : ZMod p, ∏ d ∈ univ.erase c, (x + φ d * y) =
        y ^ (p - 1) * ∏ d ∈ univ.erase c, (x / y + φ d) := by
      intro c
      have hc : (univ.erase c).card = p - 1 := by
        rw [card_erase_of_mem (mem_univ c), card_univ, ZMod.card]
      rw [← hc, ← prod_const, ← prod_mul_distrib]
      refine prod_congr rfl fun d _ => ?_
      field_simp
    simp only [this, ← mul_sum, hz]
    ring
