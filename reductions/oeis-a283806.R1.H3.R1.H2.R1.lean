import OMAReductions.R_oeis_a283806_R1_H3_R1

/-!
Use a necessary prime-factor bound on each individual order in an
irredundant cover. This restricts the factorization work at each size k
to the exponents supported on primes at most k, with bounded total cost.
-/

namespace OMA.R_oeis_a283806_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≠ 2) →
    (∀ i : ℕ, ∃ q ∈ S, n ≡ 2^i [MOD q]) →
    ∃ T : Finset ℕ, T ⊆ S ∧ (∀ i : ℕ, ∃ q ∈ T, n ≡ 2^i [MOD q]) ∧
      ∀ q ∈ T,
        let d := orderOf (2 : ZMod q)
        (∑ p ∈ d.primeFactors, d.factorization p * (p-1)) < T.card

def H2 : Prop :=
  ∀ k : ℕ, ∀ S : Finset ℕ, S.card ≤ k →
    (∀ q ∈ S, q.Prime ∧ ∃ d : ℕ, 0 < d ∧ d ≤ 2^(k-1) ∧ q ∣ 2^d-1 ∧
      (∑ p ∈ d.primeFactors, d.factorization p * (p-1)) < k) →
    ∀ p ∈ S, ∀ j < (2^(k-1))^k, ∃ i < (2^(k-1))^k, ∀ q ∈ S, ¬ p+2^j ≡ 2^i [MOD q]

theorem main : H1 → H2 → OMA.R_oeis_a283806_R1_H3_R1.H2 := by
  intro trim check S good p pm j small
  by_contra! no
  have chooseD (r : ℕ) (hr : r ∈ S) := (good r hr).2
  choose! d hd using chooseD
  let L := ∏ r ∈ S, d r
  have pos : 0 < L := Finset.prod_pos fun r hr => (hd r hr).1
  have bound : L ≤ (2^(S.card-1))^S.card := by
    have comp : L ≤ ∏ _r ∈ S, 2^(S.card-1) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun r hr => (hd r hr).2.1
    simpa using comp
  have local_period (r : ℕ) (hr : r ∈ S) : 2^(d r) ≡ 1 [MOD r] :=
    ((Nat.modEq_iff_dvd' (by apply Nat.succ_le_of_lt; positivity : 1 ≤ 2^(d r))).mpr
      (hd r hr).2.2).symm
  have all (i : ℕ) : ∃ q ∈ S, p+2^j ≡ 2^i [MOD q] := by
    obtain ⟨r, hr, hit⟩ := no _ ((Nat.mod_lt i pos).trans_le bound)
    have period : 2^L ≡ 1 [MOD r] := by
      obtain ⟨m, hm⟩ := (show d r ∣ L from Finset.dvd_prod_of_mem d hr)
      rw [hm,pow_mul]
      simpa using (local_period r hr).pow m
    have v := (period.pow (i/L)).mul_left (2^(i%L))
    rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at v
    exact ⟨r,hr,hit.trans v.symm⟩
  have pr (r : ℕ) (hr : r ∈ S) : r.Prime ∧ r ≠ 2 := by
    refine ⟨(good r hr).1, ?_⟩
    rintro rfl
    have h := dvd_pow_self 2 (hd _ hr).1.ne'
    exact (by decide : ¬ 0 ≡ 1 [MOD 2]) (h.modEq_zero_nat.symm.trans (local_period _ hr))
  obtain ⟨T,sub,cover,cost⟩ := trim _ S pr all
  have card := Finset.card_le_card sub
  have valid (q : ℕ) (hq : q ∈ T) : q.Prime ∧ ∃ m : ℕ,
      0 < m ∧ m ≤ 2^(S.card-1) ∧ q ∣ 2^m-1 ∧
      (∑ p ∈ m.primeFactors, m.factorization p * (p-1)) < S.card := by
    have h := sub hq
    have ret : (2 : ZMod q)^(d q) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff _ _ q).mpr (local_period q h)
    have finite := isOfFinOrder_iff_pow_eq_one.mpr ⟨d q, (hd q h).1, ret⟩
    have back : 2^(orderOf (2 : ZMod q)) ≡ 1 [MOD q] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa using pow_orderOf_eq_one (2 : ZMod q)
    exact ⟨(pr q h).1, _, finite.orderOf_pos,
      (Nat.le_of_dvd (hd q h).1 (orderOf_dvd_of_pow_eq_one ret)).trans (hd q h).2.1,
      (Nat.modEq_iff_dvd' (by apply Nat.succ_le_of_lt; positivity)).mp back.symm,
      (cost q hq).trans_le card⟩
  obtain ⟨q,hq,eq⟩ := cover j
  have hp : p ∈ T := by
    have div : q ∣ p := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' (2^j)
      (by rw [zero_add]; exact eq))
    rwa [← (Nat.prime_dvd_prime_iff_eq (valid q hq).1 (good p pm).1).mp div]
  obtain ⟨i,_,miss⟩ := check S.card T card valid p hp j small
  obtain ⟨r,hr,hit⟩ := cover i
  exact miss r hr hit

end OMA.R_oeis_a283806_R1_H3_R1_H2_R1
