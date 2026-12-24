import OMAStatements.S_mo_163448
import Mathlib

/-!
Pick a prime p dividing n with p odd, or p = 2 with 4 dividing n (possible as n is at least 3).
Induct on the prime factors of k. For a prime q, write T^q - 1 = (T - 1) S with S the geometric
sum. If q is not p, S is q modulo p; if q = p, S is p times an operator that is 1 modulo p.
In both cases (T - 1)^m S^m = 0 forces (T - 1)^m = 0, by a p-adic descent on the entries.
-/

open OMA.S_mo_163448 in
theorem OMA.solution : type_of% @OMA.S_mo_163448.main := by
  intro d k m n T hn hk hT hkm
  have mulap : ∀ (X Y : AddMonoid.End (Lattice d)) x, (X * Y) x = X (Y x) := fun _ _ _ => rfl
  have addap : ∀ (X Y : AddMonoid.End (Lattice d)) x, (X + Y) x = X x + Y x :=
    fun _ _ _ => rfl
  have oneap : ∀ x, (1 : AddMonoid.End (Lattice d)) x = x := fun _ => rfl
  have zeroap : ∀ x, (0 : AddMonoid.End (Lattice d)) x = 0 := fun _ => rfl
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, n = M := ⟨n.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hM : 3 ≤ M := by omega
  obtain ⟨p, Q, hp, hPQ, hQM, h4⟩ :
      ∃ p Q : ℕ, p.Prime ∧ p ∣ Q ∧ Q ∣ M ∧ (p = 2 → 4 ∣ Q) := by
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd M with ⟨j, hj⟩ | ⟨p, hp, hpM, hpo⟩
    · refine ⟨2, 4, Nat.prime_two, by norm_num, ?_, fun _ => dvd_rfl⟩
      rcases j with _ | _ | j
      · simp at hj
        omega
      · simp at hj
        omega
      · exact ⟨2 ^ j, by rw [hj]; ring⟩
    · refine ⟨p, p, hp, dvd_rfl, hpM, fun h2 => ?_⟩
      subst h2
      norm_num at hpo
  obtain ⟨r, hr⟩ := hPQ
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hG : ∀ x, ∃ y : Lattice d, T x = x + (Q : ℤ) • y := by
    intro x
    obtain ⟨y, hy⟩ := hT x
    obtain ⟨s, hs⟩ := hQM
    refine ⟨(s : ℤ) • y, ?_⟩
    funext i
    have := hy i
    rw [hs] at this
    push_cast at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination this
  have Gpow : ∀ X : AddMonoid.End (Lattice d), (∀ x, ∃ y : Lattice d, X x = x + (Q : ℤ) • y) →
      ∀ a : ℕ, ∀ x, ∃ y : Lattice d, (X ^ a) x = x + (Q : ℤ) • y := by
    intro X hX a
    induction a with
    | zero => exact fun x => ⟨0, by rw [pow_zero, oneap, smul_zero, add_zero]⟩
    | succ a ih =>
      intro x
      obtain ⟨z, hz⟩ := hX x
      obtain ⟨y, hy⟩ := ih x
      refine ⟨y + (X ^ a) z, ?_⟩
      rw [pow_succ X a, mulap, hz, map_add, map_zsmul, hy, smul_add, add_assoc]
  have Rpow : ∀ (V : AddMonoid.End (Lattice d)) (e c : ℤ),
      (∀ x, ∃ y : Lattice d, V x = e • (c • x + (p : ℤ) • y)) →
      ∀ a : ℕ, ∀ x, ∃ y : Lattice d, (V ^ a) x = e ^ a • (c ^ a • x + (p : ℤ) • y) := by
    intro V e c hV a
    induction a with
    | zero =>
      intro x
      exact ⟨0, by simp only [pow_zero, oneap, one_smul, smul_zero, add_zero]⟩
    | succ a ih =>
      intro x
      obtain ⟨y, hy⟩ := hV x
      obtain ⟨z, hz⟩ := ih x
      obtain ⟨w, hw⟩ := ih y
      refine ⟨c • z + c ^ a • y + (p : ℤ) • w, ?_⟩
      rw [pow_succ V a, mulap, hy]
      simp only [map_add, map_zsmul, hz, hw]
      module
  have K : ∀ (B V : AddMonoid.End (Lattice d)) (e c : ℤ), e ≠ 0 → ¬ (p : ℤ) ∣ c →
      (∀ x, ∃ y : Lattice d, V x = e • (c • x + (p : ℤ) • y)) → B * V = 0 → B = 0 := by
    intro B V e c he hc hV hBV
    have h1 : ∀ x, ∃ y, c • B x = (p : ℤ) • B y := by
      intro x
      obtain ⟨y, hy⟩ := hV x
      have h0 : (B * V) x = 0 := by rw [hBV]; rfl
      rw [mulap, hy, map_zsmul, map_add, map_zsmul, map_zsmul, smul_eq_zero] at h0
      refine ⟨-y, ?_⟩
      rw [map_neg, smul_neg, ← sub_eq_zero, sub_neg_eq_add]
      exact h0.resolve_left he
    have h2 : ∀ j : ℕ, ∀ x i, (p : ℤ) ^ j ∣ B x i := by
      intro j
      induction j with
      | zero => intro x i; rw [pow_zero]; exact one_dvd _
      | succ j ih =>
        intro x i
        obtain ⟨y, hy⟩ := h1 x
        have h3 : c * B x i = (p : ℤ) * B y i := by
          have := congrFun hy i
          simpa only [Pi.smul_apply, smul_eq_mul] using this
        apply hpZ.pow_dvd_of_dvd_mul_left (j + 1) hc
        rw [h3, pow_succ']
        exact mul_dvd_mul_left _ (ih y i)
    have hlt : ∀ N : ℕ, N < p ^ N := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [pow_succ]
        nlinarith [hp.two_le]
    refine AddMonoidHom.ext fun x => funext fun i => ?_
    show B x i = 0
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h2 (B x i).natAbs x i)
      (by rw [Int.natAbs_pow, Int.natAbs_natCast]; exact hlt _)
  have L : ∀ q : ℕ, q.Prime → ∀ X : AddMonoid.End (Lattice d),
      (∀ x, ∃ y : Lattice d, X x = x + (Q : ℤ) • y) → (X ^ q - 1) ^ m = 0 → (X - 1) ^ m = 0 := by
    intro q hq X hX h
    have hc : Commute (X - 1) (∑ i ∈ Finset.range q, X ^ i) := by
      show (X - 1) * _ = _ * (X - 1)
      rw [mul_geom_sum, geom_sum_mul]
    have h' : (X - 1) ^ m * (∑ i ∈ Finset.range q, X ^ i) ^ m = 0 := by
      rw [← hc.mul_pow, mul_geom_sum]
      exact h
    have hsum1 : ∀ k : ℕ, ∀ x, ∃ y : Lattice d,
        (∑ i ∈ Finset.range k, X ^ i) x = (k : ℤ) • x + (p : ℤ) • y := by
      intro k
      induction k with
      | zero => exact fun x => ⟨0, by rw [Finset.sum_range_zero, zeroap]; simp⟩
      | succ k ih =>
        intro x
        obtain ⟨y, hy⟩ := ih x
        obtain ⟨z, hz⟩ := Gpow X hX k x
        refine ⟨y + (r : ℤ) • z, ?_⟩
        rw [Finset.sum_range_succ, addap, hy, hz, hr]
        push_cast
        module
    by_cases hpq : q = p
    · have hSp : ∀ x, ∃ y : Lattice d, (∑ i ∈ Finset.range p, X ^ i) x =
          (p : ℤ) • ((1 : ℤ) • x + (p : ℤ) • y) := by
        rcases hp.eq_two_or_odd' with h2 | hodd
        · subst h2
          obtain ⟨r', hr'⟩ := h4 rfl
          intro x
          obtain ⟨z, hz⟩ := hX x
          refine ⟨(r' : ℤ) • z, ?_⟩
          rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, addap, oneap, hz,
            hr']
          push_cast
          module
        · obtain ⟨t, ht⟩ := hodd
          have hpow2 : ∀ i : ℕ, ∀ x, ∃ y : Lattice d,
              (X ^ i) x = x + (i : ℤ) • (X x - x) + ((p : ℤ) ^ 2) • y := by
            intro i
            induction i with
            | zero => exact fun x => ⟨0, by rw [pow_zero, oneap]; simp⟩
            | succ i ih =>
              intro x
              obtain ⟨z, hz⟩ := hX x
              obtain ⟨w, hw⟩ := hX z
              obtain ⟨y, hy⟩ := ih (X x)
              refine ⟨y + (i : ℤ) • (r : ℤ) ^ 2 • w, ?_⟩
              rw [pow_succ X i, mulap, hy]
              simp only [map_add, map_zsmul, hz, hw, hr]
              push_cast
              module
          have hsum : ∀ k : ℕ, ∀ x, ∃ y : Lattice d, (∑ i ∈ Finset.range k, X ^ i) x =
              (k : ℤ) • x + (∑ i ∈ Finset.range k, (i : ℤ)) • (X x - x) + ((p : ℤ) ^ 2) • y := by
            intro k
            induction k with
            | zero =>
              exact fun x => ⟨0, by
                rw [Finset.sum_range_zero, Finset.sum_range_zero, zeroap]; simp⟩
            | succ k ih =>
              intro x
              obtain ⟨y, hy⟩ := ih x
              obtain ⟨y', hy'⟩ := hpow2 k x
              refine ⟨y + y', ?_⟩
              rw [Finset.sum_range_succ, Finset.sum_range_succ, addap, hy, hy']
              push_cast
              module
          have h2 : ∑ i ∈ Finset.range p, i = p * t := by
            have h := Finset.sum_range_id_mul_two p
            have hp1 : p - 1 = 2 * t := by omega
            rw [hp1] at h
            linarith
          have hs : ∑ i ∈ Finset.range p, (i : ℤ) = (p : ℤ) * (t : ℤ) := by
            rw [← Nat.cast_sum, h2, Nat.cast_mul]
          intro x
          obtain ⟨y, hy⟩ := hsum p x
          obtain ⟨z, hz⟩ := hX x
          refine ⟨(t : ℤ) • (r : ℤ) • z + y, ?_⟩
          rw [hy, hs, hz, hr]
          push_cast
          module
      have hR := Rpow _ (p : ℤ) 1 hSp m
      rw [hpq] at h'
      exact K _ _ _ _ (pow_ne_zero m (by exact_mod_cast hp.ne_zero))
        (by rw [one_pow]; exact hpZ.not_dvd_one) hR h'
    · have hSq : ∀ x, ∃ y : Lattice d, (∑ i ∈ Finset.range q, X ^ i) x =
          (1 : ℤ) • ((q : ℤ) • x + (p : ℤ) • y) := by
        intro x
        obtain ⟨y, hy⟩ := hsum1 q x
        exact ⟨y, by rw [hy, one_smul]⟩
      have hR := Rpow _ 1 (q : ℤ) hSq m
      refine K _ _ _ _ (pow_ne_zero m one_ne_zero) (fun hd => hpq ?_) hR h'
      exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp
        (Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow hd))).symm
  have key : ∀ k : ℕ, 0 < k → ∀ X : AddMonoid.End (Lattice d),
      (∀ x, ∃ y : Lattice d, X x = x + (Q : ℤ) • y) → (X ^ k - 1) ^ m = 0 → (X - 1) ^ m = 0 := by
    refine induction_on_primes ?_ ?_ ?_
    · intro h
      exact absurd h (lt_irrefl 0)
    · intro _ X _ h
      rwa [pow_one] at h
    · intro q a hq ih h0 X hX h
      have ha : 0 < a := by
        rcases Nat.eq_zero_or_pos a with ha | ha
        · subst ha
          simp at h0
        · exact ha
      apply ih ha X hX
      apply L q hq (X ^ a) (Gpow X hX a)
      rw [← pow_mul, mul_comm]
      exact h
  exact key k hk T hG hkm
