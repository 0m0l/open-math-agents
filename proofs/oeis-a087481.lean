import OMAStatements.S_oeis_a087481

open OMA.S_oeis_a087481 Polynomial

namespace OMA.P_oeis_a087481

lemma ite_eq_C (b : Bool) : (if b then 1 else -1 : Polynomial ℤ) = C (if b then 1 else -1 : ℤ) := by
  cases b <;> simp

lemma lw_eq (n : ℕ) (s : Fin n → Bool) :
    littlewood n s = X ^ n + ∑ i : Fin n, C (if s i then 1 else -1 : ℤ) * X ^ (i : ℕ) := by
  simp only [littlewood, ite_eq_C]

lemma lw_monic (n : ℕ) (s : Fin n → Bool) : (littlewood n s).Monic := by
  rw [lw_eq]; exact monic_X_pow_add (degree_sum_fin_lt _)

lemma lw_map (n : ℕ) (s : Fin n → Bool) :
    (littlewood n s).map (Int.castRingHom (ZMod 2)) =
      ∑ i ∈ Finset.range (n + 1), (X : (ZMod 2)[X]) ^ i := by
  have h : ∀ b : Bool, ((if b then 1 else -1 : ℤ) : ZMod 2) = 1 := by
    intro b; cases b <;> simp <;> decide
  rw [lw_eq, Finset.sum_range_succ, Polynomial.map_add, Polynomial.map_pow, map_X,
    add_comm (X ^ n)]
  congr 1
  rw [Polynomial.map_sum, ← Fin.sum_univ_eq_sum_range (fun i => (X : (ZMod 2)[X]) ^ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, Int.coe_castRingHom, h, C_1,
    one_mul]

lemma irr_of_order (p : ℕ) (hp : p.Prime) (h2 : 2 < p) (ho : orderOf (2 : ZMod p) = p - 1)
    (s : Fin (p - 1) → Bool) : Irreducible (littlewood (p - 1) s) := by
  have := Fact.mk hp
  refine Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ (lw_monic _ s) ?_
  rw [lw_map, Nat.sub_add_cancel hp.one_lt.le, ← cyclotomic_prime]
  have hpn : ¬ 2 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  refine ZMod.irreducible_of_dvd_cyclotomic_of_natDegree hpn dvd_rfl ?_
  rw [natDegree_cyclotomic, Nat.totient_prime hp, ← orderOf_units, ZMod.coe_unitOfCoprime]
  simpa using ho.symm

lemma count_all (n : ℕ) (h : ∀ s, Irreducible (littlewood n s)) : count n = 2 ^ n := by
  unfold count
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv h)]
  simp [Nat.card_eq_fintype_card]

lemma geom_split (a b : ℕ) :
    (∑ i ∈ Finset.range (a * b), (X : ℤ[X]) ^ i) =
      (∑ i ∈ Finset.range a, (X : ℤ[X]) ^ i) * ∑ j ∈ Finset.range b, ((X : ℤ[X]) ^ a) ^ j := by
  have hX : (X - 1 : ℤ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℤ)
  apply mul_right_cancel₀ hX
  rw [geom_sum_mul, mul_right_comm, geom_sum_mul, mul_comm (X ^ a - 1), geom_sum_mul, pow_mul]

lemma not_unit_geom (a : ℕ) (ha : 2 ≤ a) (x : ℤ[X]) (hx : eval 1 x = a) : ¬ IsUnit x := by
  intro hu
  have := hu.map (evalRingHom 1)
  rw [coe_evalRingHom, hx, Int.isUnit_iff] at this
  omega

def sg (n : ℕ) (s : Fin n → Bool) : Fin n → Bool :=
  fun i => if Even (n + (i : ℕ)) then s i else !s i

lemma sg_invol (n : ℕ) (s : Fin n → Bool) : sg n (sg n s) = s := by
  funext i; simp only [sg]; split_ifs <;> simp

lemma lw_sg (n : ℕ) (s : Fin n → Bool) :
    littlewood n (sg n s) = (-1) ^ n * aeval (-X : ℤ[X]) (littlewood n s) := by
  rw [lw_eq, lw_eq]
  simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C, algebraMap_eq, mul_add,
    Finset.mul_sum]
  congr 1
  · rw [neg_pow (X : ℤ[X]), ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨n, rfl⟩, one_mul]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_pow (X : ℤ[X])]
    have key : ((-1 : ℤ[X])) ^ n * (-1) ^ (i : ℕ) = (-1) ^ (n + (i : ℕ)) := (pow_add _ _ _).symm
    rcases Nat.even_or_odd (n + (i : ℕ)) with he | ho
    · rw [he.neg_one_pow] at key
      rw [show sg n s i = s i from if_pos he]
      linear_combination (-(C (if s i then 1 else -1 : ℤ) * X ^ (i : ℕ))) * key
    · rw [ho.neg_one_pow] at key
      have hneg : (if (!s i) then 1 else -1 : ℤ) = -(if s i then 1 else -1) := by
        cases s i <;> simp
      rw [show sg n s i = !s i from if_neg (Nat.not_even_iff_odd.mpr ho), hneg, map_neg]
      linear_combination (-(C (if s i then 1 else -1 : ℤ) * X ^ (i : ℕ))) * key

noncomputable def negX : ℤ[X] ≃ₐ[ℤ] ℤ[X] :=
  AlgEquiv.ofAlgHom (aeval (-X : ℤ[X])) (aeval (-X : ℤ[X]))
    (algHom_ext (by simp)) (algHom_ext (by simp))

lemma irr_sg (n : ℕ) (s : Fin n → Bool) :
    Irreducible (littlewood n (sg n s)) ↔ Irreducible (littlewood n s) := by
  rw [lw_sg, irreducible_isUnit_mul ((isUnit_neg_one).pow n)]
  exact MulEquiv.irreducible_iff negX (x := littlewood n s)

lemma count_even (n : ℕ) (hn : 0 < n) : 2 ∣ count n := by
  classical
  let j : Fin n := ⟨n - 1, by omega⟩
  have hflip : ∀ s, sg n s j = !s j := by
    intro s
    simp only [sg]
    rw [if_neg]
    rw [Nat.not_even_iff_odd]
    exact ⟨n - 1, by simp [j]; omega⟩
  have hc : count n = (Finset.univ.filter fun s => Irreducible (littlewood n s)).card := by
    unfold count
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun s => Irreducible (littlewood n s)) (fun s => s j = true)
  have heq : (Finset.filter (fun s => s j = true)
      (Finset.univ.filter fun s => Irreducible (littlewood n s))).card =
      (Finset.filter (fun s => ¬ s j = true)
      (Finset.univ.filter fun s => Irreducible (littlewood n s))).card := by
    refine Finset.card_nbij' (sg n) (sg n) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact ⟨(irr_sg n s).mpr hs.1, by rw [hflip, hs.2]; simp⟩
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact ⟨(irr_sg n s).mpr hs.1, by rw [hflip]; simpa using hs.2⟩
    · intro s _; exact sg_invol n s
    · intro s _; exact sg_invol n s
  rw [hc, ← hsum, ← heq]
  exact ⟨_, (two_mul _).symm⟩

end OMA.P_oeis_a087481

open OMA.P_oeis_a087481 in
theorem OMA.solution : type_of% @OMA.S_oeis_a087481.main := by
  refine ⟨count_even, ?_, ?_, ?_⟩
  · intro n hn hc
    by_contra hnp
    obtain ⟨a, ha, ha2, hlt⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ n + 1) hnp
    obtain ⟨b, hb⟩ := ha
    have hb2 : 2 ≤ b := by
      rcases Nat.lt_or_ge b 2 with h | h
      · interval_cases b <;> simp at hb <;> omega
      · exact h
    have hall : ∀ s, Irreducible (littlewood n s) := by
      intro s
      by_contra hs
      have := Finite.card_subtype_lt (p := fun s => Irreducible (littlewood n s)) hs
      rw [show Nat.card {s : Fin n → Bool // Irreducible (littlewood n s)} = count n from rfl,
        hc] at this
      simp [Nat.card_eq_fintype_card] at this
    have hirr := hall (fun _ => true)
    have heq : littlewood n (fun _ => true) = ∑ i ∈ Finset.range (n + 1), (X : ℤ[X]) ^ i := by
      simp [littlewood, Finset.sum_range_succ,
        Fin.sum_univ_eq_sum_range (fun i => (X : ℤ[X]) ^ i), add_comm]
    rw [heq, hb, geom_split] at hirr
    rcases hirr.isUnit_or_isUnit rfl with h | h
    · exact not_unit_geom a ha2 _ (by simp [eval_finsetSum]) h
    · exact not_unit_geom b hb2 _ (by simp [eval_finsetSum]) h
  · intro p hp h2 ho
    exact count_all _ (irr_of_order p hp h2 ho)
  · refine count_all 1 fun s => ?_
    refine Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ (lw_monic 1 s) ?_
    rw [lw_map, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm, ← C_1]
    exact irreducible_of_degree_eq_one (degree_X_add_C 1)
