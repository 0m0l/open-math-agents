import OMAStatements.S_oeis_a237121

-- Reduction oeis-a237121.R1 of A237121: Number of primes p < prime(n)/2 such that P(p) is a primitive root modulo prime(n), where P(.) is the partition function given by
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Fermat primes p > 3 are settled by P(2) = 2 (p = 5) and P(3) = 3 (p ≥ 17, a nonresidue).
For safe primes p = 2r+1 a residue x ≠ -1 is a primitive root iff it is a nonsquare
(Euler test, adapted from the merged reduction oeis-a234972.R1, credit @speech115).
p = 7 uses P(3) = 3, p ≡ 3 (mod 8) uses P(2) = 2, and p ≡ 7 (mod 8) with p ≡ 1, 2, 4 (mod 7)
uses P(5) = 7. The partition numbers are computed in the kernel through count vectors.
-/

namespace OMA.R_oeis_a237121_R1

open OMA.S_oeis_a237121

theorem count_le_n {n : ℕ} (π : Nat.Partition n) (a : ℕ) : π.parts.count a ≤ n := by
  have h1 : π.parts.card • 1 ≤ π.parts.sum :=
    Multiset.card_nsmul_le_sum (fun x hx => π.parts_pos hx)
  have := Multiset.count_le_card a π.parts
  simp at h1
  rw [π.parts_sum] at h1
  omega

theorem count_rep (n : ℕ) (v : Fin n → ℕ) (a : ℕ) :
    (∑ i : Fin n, Multiset.replicate (v i) ((i : ℕ) + 1)).count a =
      ∑ i : Fin n, if (i : ℕ) + 1 = a then v i else 0 := by
  rw [Multiset.count_sum']
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Multiset.count_replicate]

theorem parts_eq {n : ℕ} (π : Nat.Partition n) :
    ∑ i : Fin n, Multiset.replicate (π.parts.count ((i : ℕ) + 1)) ((i : ℕ) + 1) = π.parts := by
  ext a
  rw [count_rep]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Multiset.count_eq_zero.mpr (fun hm => (Nat.lt_irrefl 0) (π.parts_pos hm))]
    simp
  · by_cases han : a ≤ n
    · rw [Finset.sum_eq_single (⟨a - 1, by omega⟩ : Fin n)]
      · simp only [if_pos (show a - 1 + 1 = a by omega)]
        congr 1
        omega
      · intro b _ hb
        rw [if_neg]
        intro h
        exact hb (Fin.ext (by simp; omega))
      · simp
    · rw [Multiset.count_eq_zero.mpr (fun hm => han (Nat.Partition.le_of_mem_parts hm))]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [if_neg]
      omega

theorem count_rep_fin (n : ℕ) (v : Fin n → ℕ) (j : Fin n) :
    (∑ i : Fin n, Multiset.replicate (v i) ((i : ℕ) + 1)).count ((j : ℕ) + 1) = v j := by
  rw [count_rep]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Fin.ext (by omega))
  · simp

theorem card_eq (n : ℕ) : partitionNumber n =
    ((Finset.univ : Finset (Fin n → Fin (n+1))).filter
      (fun v => ∑ i : Fin n, ((i : ℕ) + 1) * (v i : ℕ) = n)).card := by
  unfold partitionNumber
  rw [← Finset.card_univ]
  refine Finset.card_bij'
    (fun π _ => fun i =>
      (⟨π.parts.count ((i : ℕ) + 1), Nat.lt_succ_of_le (count_le_n π _)⟩ : Fin (n+1)))
    (fun v hv => ⟨∑ i : Fin n, Multiset.replicate (v i : ℕ) ((i : ℕ) + 1), ?_, ?_⟩)
    ?_ ?_ ?_ ?_
  · intro i hi
    rw [Multiset.mem_sum] at hi
    obtain ⟨j, _, hj⟩ := hi
    rw [Multiset.eq_of_mem_replicate hj]
    omega
  · rw [Multiset.sum_sum]
    simp only [Multiset.sum_replicate, smul_eq_mul]
    have := (Finset.mem_filter.mp hv).2
    calc _ = ∑ i : Fin n, ((i : ℕ) + 1) * (v i : ℕ) :=
          Finset.sum_congr rfl (fun i _ => Nat.mul_comm _ _)
      _ = n := this
  · intro π _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hs := π.parts_sum
    rw [← parts_eq π, Multiset.sum_sum] at hs
    simp only [Multiset.sum_replicate, smul_eq_mul] at hs
    calc _ = ∑ i : Fin n, π.parts.count ((i : ℕ) + 1) * ((i : ℕ) + 1) :=
          Finset.sum_congr rfl (fun i _ => Nat.mul_comm _ _)
      _ = n := hs
  · intro v _
    simp
  · intro π _
    apply Nat.Partition.ext
    exact parts_eq π
  · intro v _
    funext j
    apply Fin.ext
    simp only
    exact count_rep_fin n (fun i => (v i : ℕ)) j

theorem p2 : partitionNumber 2 = 2 := by rw [card_eq]; decide +kernel
theorem p3 : partitionNumber 3 = 3 := by rw [card_eq]; decide +kernel
theorem p5 : partitionNumber 5 = 7 := by rw [card_eq]; decide +kernel

theorem safe_test {q r : ℕ} [Fact q.Prime] (hr : r.Prime) (hq : q = 2*r+1)
    (x : ZMod q) (hne : x ≠ -1) :
    IsPrimitiveRoot x (q-1) ↔ ¬ IsSquare x := by
  have hr0 := hr.pos
  have hqr : q/2 = r := by omega
  have horder : q-1 = 2*r := by omega
  constructor
  · intro h hs
    have hx : x ≠ 0 := by
      rintro rfl
      have he := h.pow_eq_one
      simp [zero_pow (by omega : q-1 ≠ 0)] at he
    have eq := (ZMod.euler_criterion q hx).mp hs
    rw [hqr] at eq
    have div := h.dvd_of_pow_eq_one r eq
    have := Nat.le_of_dvd hr0 div
    omega
  · intro hs
    have hx : x ≠ 0 := by rintro rfl; exact hs IsSquare.zero
    have hx1 : x ≠ 1 := by rintro rfl; exact hs IsSquare.one
    apply IsPrimitiveRoot.iff_orderOf.mpr
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hx)
    intro d hd hdiv
    rw [horder] at hdiv ⊢
    rcases hd.dvd_mul.mp hdiv with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp h
      subst d
      simpa [hqr] using mt (ZMod.euler_criterion q hx).mpr hs
    · have := (Nat.prime_dvd_prime_iff_eq hd hr).mp h
      subst d
      simpa [Nat.mul_div_cancel _ hr0, sq_eq_one_iff] using
        (show ¬ (x = 1 ∨ x = -1) from fun h => h.elim hx1 hne)

private theorem finiteCheck : ∀ a : ZMod 7, IsSquare a ↔
    a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 4 := by
  change ∀ a : ZMod 7, (∃ y, a = y*y) ↔ _
  decide +kernel

private theorem mod_three_nonsquare (q : ℕ) (hq : q%3 = 2) : ¬ IsSquare (q : ZMod 3) := by
  have table : ∀ a : ZMod 3, a.val = 2 → ¬ ∃ y, a = y*y := by decide +kernel
  exact table _ (by simpa [ZMod.val_natCast] using hq)

private theorem prime_not_multiple_three {q : ℕ} (hq : q.Prime) (h : 3 < q) : ¬3 ∣ q := by
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
  omega

/-- small natural numbers are not `-1` modulo a larger prime -/
theorem small_ne_neg_one {q : ℕ} [Fact q.Prime] (a : ℕ) (ha : a + 1 < q) :
    ((a : ℕ) : ZMod q) ≠ -1 := by
  intro h
  have h' : ((a + 1 : ℕ) : ZMod q) = 0 := by push_cast; rw [h]; ring
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by omega) h'
  omega

theorem seven_safe {q r : ℕ} [Fact q.Prime] (hr : r.Prime) (hq : q = 2*r+1)
    (large : 7 < q) (good : q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4) :
    IsPrimitiveRoot ((7 : ℕ) : ZMod q) (q-1) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [safe_test hr hq _ (small_ne_neg_one 7 (by omega))]
  have odd := hr.eq_two_or_odd
  have hmod : q % 4 = 3 := by omega
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hmod (by decide : 7%4=3) (by omega),
    not_not]
  rw [finiteCheck, ZMod.val_natCast]
  omega

theorem two_safe {q r : ℕ} [Fact q.Prime] (hr : r.Prime) (hq : q = 2*r+1)
    (large : 7 < q) (good : q % 8 = 3) :
    IsPrimitiveRoot ((2 : ℕ) : ZMod q) (q-1) := by
  rw [safe_test hr hq _ (small_ne_neg_one 2 (by omega))]
  rw [Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega)]
  omega

/-- For Fermat primes at least 17 the number 3 is a primitive root. -/
theorem fermat_three {q t : ℕ} [Fact q.Prime] (hq : q = 2^t+1) (large : 5 ≤ q) :
    IsPrimitiveRoot ((3 : ℕ) : ZMod q) (q-1) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ht : 2 ≤ t := by
    by_contra! h
    interval_cases t <;> simp_all
  have hfour : 4 ∣ 2^t := pow_dvd_pow 2 ht
  have h4 : q%4 = 1 := by omega
  have nd := prime_not_multiple_three (Fact.out : q.Prime) (by omega : 3 < q)
  have np : ¬3 ∣ 2^t := fun hd =>
    (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  have ns : ¬IsSquare ((3 : ℕ) : ZMod q) := by
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by decide : 3 ≠ 2)]
    exact mod_three_nonsquare q (by omega)
  have hn : ((3 : ℕ) : ZMod q) ≠ 0 := (ZMod.natCast_eq_zero_iff 3 q).not.mpr
    (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 3) hd; omega)
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hn)
  intro d hd hdiv
  rw [show q-1 = 2^t by omega] at hdiv
  have := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp (hd.dvd_of_dvd_pow hdiv)
  subst d
  rw [show (q-1)/2 = q/2 by omega]
  exact mt (ZMod.euler_criterion q hn).mpr ns

/-- The remaining safe primes need a partition number that is a nonsquare other than `-1`. -/
def H1 : Prop :=
  ∀ p r : ℕ, p.Prime → r.Prime → p = 2*r+1 → 7 < p → p % 8 = 7 →
    p % 7 ≠ 1 → p % 7 ≠ 2 → p % 7 ≠ 4 →
    ∃ q : ℕ, q.Prime ∧ 2 * q < p ∧
      ¬ IsSquare ((partitionNumber q : ℕ) : ZMod p) ∧ ((partitionNumber q : ℕ) : ZMod p) ≠ -1

/-- For other primes whose predecessor has an odd prime factor and is not twice a prime,
it suffices to exclude the subgroups of prime index by modular exponentiation. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → (∀ t : ℕ, p ≠ 2^t+1) → ¬ ((p-1)/2).Prime →
    ∃ q : ℕ, q.Prime ∧ 2 * q < p ∧
      let x : ZMod p := ((partitionNumber q : ℕ) : ZMod p)
      x ≠ 0 ∧ ∀ d : ℕ, d.Prime → d ∣ p-1 → x^((p-1)/d) ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237121.main := by
  intro h₁ h₂ p hp large
  let : Fact p.Prime := ⟨hp⟩
  have conv : ∀ q, IsPrimitiveRoot ((partitionNumber q : ℕ) : ZMod p) (p-1) →
      IsPrimitiveRootMod (partitionNumber q) p := fun q h => h.eq_orderOf.symm
  by_cases hf : ∃ t : ℕ, p = 2^t+1
  · obtain ⟨t, ht⟩ := hf
    by_cases h5 : p = 5
    · subst h5
      refine ⟨2, Nat.prime_two, by norm_num, ?_⟩
      unfold IsPrimitiveRootMod
      rw [p2, orderOf_eq_iff (by norm_num)]
      decide +kernel
    · have ht4 : 4 ≤ t := by
        rcases Nat.lt_or_ge t 4 with h | h
        · exfalso
          interval_cases t <;> first | omega | (rw [ht] at hp; norm_num at hp)
        · exact h
      have h16 : 16 ≤ 2^t := by
        calc 16 = 2^4 := by norm_num
          _ ≤ 2^t := Nat.pow_le_pow_right (by norm_num) ht4
      refine ⟨3, Nat.prime_three, by omega, conv 3 ?_⟩
      rw [p3]
      exact fermat_three ht (by omega)
  have odd := hp.eq_two_or_odd
  have shape : p = 2*((p-1)/2)+1 := by omega
  by_cases hr : ((p-1)/2).Prime
  · by_cases hsmall : p ≤ 7
    · have ne5 : p ≠ 5 := fun h => hf ⟨2, by omega⟩
      have eq7 : p = 7 := by
        have := hr.two_le
        omega
      subst eq7
      refine ⟨3, Nat.prime_three, by norm_num, ?_⟩
      unfold IsPrimitiveRootMod
      rw [p3, orderOf_eq_iff (by norm_num)]
      decide +kernel
    · have r2 := hr.eq_two_or_odd
      have r3 : (p-1)/2 ≠ 3 := by
        intro h
        have : p = 7 := by omega
        omega
      have p8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
      rcases p8 with p8 | p8
      · refine ⟨2, Nat.prime_two, by omega, conv 2 ?_⟩
        rw [p2]
        exact two_safe hr shape (by omega) p8
      · by_cases good : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4
        · refine ⟨5, by norm_num, by omega, conv 5 ?_⟩
          rw [p5]
          exact seven_safe hr shape (by omega) good
        · obtain ⟨q, hq, hqp, hn, hne⟩ :=
            h₁ p _ hp hr shape (by omega) p8 (by tauto) (by tauto) (by tauto)
          exact ⟨q, hq, hqp, conv q ((safe_test hr shape _ hne).mpr hn)⟩
  · obtain ⟨q, hq, hqp, hx, hd⟩ := h₂ p hp large (fun t ht => hf ⟨t, ht⟩) hr
    exact ⟨q, hq, hqp, conv q (IsPrimitiveRoot.iff_orderOf.mpr
      (orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hx) hd))⟩

end OMA.R_oeis_a237121_R1
