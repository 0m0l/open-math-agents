import OMAReductions.R_oeis_a205531_R1
import Mathlib.Algebra.Polynomial.SpecificDegree

open Polynomial

namespace P31A205

theorem key (p : ℕ) [hp : Fact p.Prime] (y : ZMod p)
    (hno : ∀ c : ZMod p, c ^ 2 - y * c + 1 ≠ 0) :
    (X ^ 2 - C y * X + 1 : (ZMod p)[X]) ∣ ((X + C 2) ^ (p + 1) - C (5 + 2 * y)) := by
  classical
  set q : (ZMod p)[X] := X ^ 2 - C y * X + 1 with hq
  have hdeg : q.natDegree = 2 := by
    have e : q = C 1 * X ^ 2 + C (-y) * X + C 1 := by
      rw [hq, map_one, one_mul, map_neg]; ring
    rw [e]; exact natDegree_quadratic one_ne_zero
  have hirr : Irreducible q := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hdeg]; decide
    · intro c hc
      apply hno c
      simpa [hq, IsRoot, eval_sub, eval_add, eval_mul] using hc
  have : Fact (Irreducible q) := ⟨hirr⟩
  let α : AdjoinRoot q := AdjoinRoot.root q
  have hα : α ^ 2 - AdjoinRoot.of q y * α + 1 = 0 := by
    have h := AdjoinRoot.eval₂_root q
    simpa [hq, eval₂_sub, eval₂_add, eval₂_mul] using h
  have : CharP (AdjoinRoot q) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AdjoinRoot q)).injective p
  have hfrob : ∀ x : ZMod p, (AdjoinRoot.of q x) ^ p = AdjoinRoot.of q x := by
    intro x; rw [← map_pow, ZMod.pow_card]
  have hroot : (α ^ p) ^ 2 - AdjoinRoot.of q y * α ^ p + 1 = 0 := by
    have e : (α ^ 2 - AdjoinRoot.of q y * α + 1) ^ p =
        (α ^ p) ^ 2 - AdjoinRoot.of q y * α ^ p + 1 := by
      rw [add_pow_char, sub_pow_char, mul_pow, hfrob, one_pow, ← pow_mul, ← pow_mul, mul_comm 2 p]
    rw [← e, hα, zero_pow hp.out.ne_zero]
  have hfac : ∀ z : AdjoinRoot q, z ^ 2 - AdjoinRoot.of q y * z + 1 =
      (z - α) * (z - (AdjoinRoot.of q y - α)) := by
    intro z; linear_combination hα
  rw [hfac] at hroot
  rcases mul_eq_zero.mp hroot with h1 | h1
  · exfalso
    have hαp : α ^ p = α := sub_eq_zero.mp h1
    have hinj : Function.Injective (AdjoinRoot.of q) := (AdjoinRoot.of q).injective
    have hnot : α ∉ Finset.univ.image (AdjoinRoot.of q) := by
      intro hm
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hm
      apply hno a
      apply hinj
      rw [map_zero, map_add, map_sub, map_mul, map_pow, map_one, ha]
      exact hα
    set T : Finset (AdjoinRoot q) := insert α (Finset.univ.image (AdjoinRoot.of q))
    have hT : T.card = p + 1 := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, ZMod.card]
    have hne : (X ^ p - X : (AdjoinRoot q)[X]) ≠ 0 :=
      FiniteField.X_pow_card_sub_X_ne_zero (AdjoinRoot q) hp.out.one_lt
    have hsub : T ⊆ (X ^ p - X : (AdjoinRoot q)[X]).roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
      rcases Finset.mem_insert.mp hx with hx | hx
      · rw [hx]; exact hαp
      · obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hx
        rw [← ha]; exact hfrob a
    have h1 := Finset.card_le_card hsub
    have h2 := Multiset.toFinset_card_le (X ^ p - X : (AdjoinRoot q)[X]).roots
    have h3 := card_roots' (X ^ p - X : (AdjoinRoot q)[X])
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq (AdjoinRoot q) hp.out.one_lt] at h3
    omega
  · have hαp : α ^ p = AdjoinRoot.of q y - α := sub_eq_zero.mp h1
    rw [← AdjoinRoot.mk_eq_zero]
    simp only [map_sub, map_pow, map_add, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
    have e2 : (AdjoinRoot.root q + AdjoinRoot.of q 2) ^ (p + 1) =
        (AdjoinRoot.of q y - α + AdjoinRoot.of q 2) * (α + AdjoinRoot.of q 2) := by
      rw [pow_succ, add_pow_char, hfrob]
      exact congrArg (· * _) (by rw [hαp])
    have h5 : AdjoinRoot.of q (5 : ZMod p) = 5 := map_ofNat _ 5
    have h2' : AdjoinRoot.of q (2 : ZMod p) = 2 := map_ofNat _ 2
    rw [e2, map_mul, h5, h2']
    linear_combination (-1 : AdjoinRoot q) * hα

theorem exists_nonsq (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) :
    ∃ y : ZMod p, ¬ IsSquare (y ^ 2 - 4) := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this
    exact h2 this
  let g : (ZMod p)ˣ → ZMod p := fun u => (u : ZMod p) + ((u⁻¹ : (ZMod p)ˣ) : ZMod p)
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨s, hs⟩ := hall y
    have hprod : ((y + s) / 2) * ((y - s) / 2) = 1 := by
      field_simp
      linear_combination hs
    have hu : (y + s) / 2 ≠ 0 := by
      intro h; rw [h, zero_mul] at hprod; exact zero_ne_one hprod
    refine ⟨Units.mk0 _ hu, ?_⟩
    have hinv : (((Units.mk0 _ hu)⁻¹ : (ZMod p)ˣ) : ZMod p) = (y - s) / 2 := by
      rw [Units.val_inv_eq_inv_val, Units.val_mk0]
      exact inv_eq_of_mul_eq_one_right hprod
    show ((Units.mk0 _ hu : (ZMod p)ˣ) : ZMod p) + _ = y
    rw [hinv, Units.val_mk0]
    field_simp
    ring
  have hc := Fintype.card_le_of_surjective g hsurj
  rw [ZMod.card, ZMod.card_units p] at hc
  have := hp.out.two_le
  omega

theorem witness (p : ℕ) [hp : Fact p.Prime] (y : ZMod p)
    (hk : OMA.S_oeis_a205531.kronecker (((y.val : ℕ) : ℤ) ^ 2 - 4) p = -1)
    (hno1 : ∀ c : ZMod p, c ^ 2 - y * c + 1 ≠ 0)
    (hno2 : ∀ c : ZMod p, c ^ 2 - (-y) * c + 1 ≠ 0) :
    OMA.S_oeis_a205531.IsUnderwoodWitness p y.val := by
  refine ⟨hk, ?_, ?_⟩
  · rw [ZMod.natCast_zmod_val]; exact key p y hno1
  · rw [ZMod.natCast_zmod_val]
    have h := key p (-y) hno2
    have e1 : (X ^ 2 - C (-y) * X + 1 : (ZMod p)[X]) = X ^ 2 + C y * X + 1 := by
      rw [C_neg]; ring
    have e2 : (5 + 2 * -y : ZMod p) = 5 - 2 * y := by ring
    rw [e1, e2] at h
    exact h

theorem noroot_of_nonsq (p : ℕ) [Fact p.Prime] (y : ZMod p) (hy : ¬ IsSquare (y ^ 2 - 4)) :
    ∀ c : ZMod p, c ^ 2 - y * c + 1 ≠ 0 := by
  intro c hc
  exact hy ⟨2 * c - y, by linear_combination (-4 : ZMod p) * hc⟩

end P31A205

theorem OMA.solution : OMA.R_oeis_a205531_R1.H1 := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  by_cases h2 : p = 2
  · subst h2
    refine ⟨(1 : ZMod 2).val, P31A205.witness 2 1 ?_ (by decide +revert) (by decide +revert)⟩
    have hv : (1 : ZMod 2).val = 1 := rfl
    rw [hv]
    norm_num [OMA.S_oeis_a205531.kronecker, OMA.S_oeis_a205531.kroneckerTwo,
      Nat.prime_two.factorization_self, jacobiSym.one_right]
  · obtain ⟨y, hy⟩ := P31A205.exists_nonsq p h2
    refine ⟨y.val, P31A205.witness p y ?_ (P31A205.noroot_of_nonsq p y hy)
      (P31A205.noroot_of_nonsq p (-y) (by rwa [neg_sq]))⟩
    have hodd : ¬ 2 ∣ p := by
      intro hd
      exact h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
    simp only [OMA.S_oeis_a205531.kronecker, if_neg hp.ne_zero,
      Nat.factorization_eq_zero_of_not_dvd hodd, pow_zero, one_mul, Nat.div_one]
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hy
