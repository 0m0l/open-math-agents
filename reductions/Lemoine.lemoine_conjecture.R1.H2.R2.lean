import OMAReductions.R_Lemoine_lemoine_conjecture_R1

-- Credit: @MacChan1203
/-!
# A cube-root sieve for the Lemoine tail

Keep q >= 2 with n - 2q prime and least prime factor of q strictly
above the cube root of n. Any composite survivor has exactly two prime
factors counted with multiplicity. We charge it to the smaller factor d
and the prime cofactor r, including squares on the diagonal.

Both estimates below are open. The first asks for a supply of rough
numbers. The second bounds a sum of prime-pair counts for the linear
forms r and n - 2dr. Only a strict saving over the whole sifted set is
needed. No distribution estimate is assumed in the factorization lemma.
-/
namespace OMA.R_Lemoine_lemoine_conjecture_R1_H2_R2

def H1 : Prop :=
  ∀ n : ℕ, 10001 < n → Odd n →
    let A := (Finset.range n).filter fun q =>
      2 ≤ q ∧ 2*q ≤ n ∧ (n - 2*q).Prime ∧ n < q.minFac ^ 3
    Nat.sqrt n ≤ 2 * A.card

def H2 : Prop :=
  ∀ n : ℕ, 10001 < n → Odd n →
    let A := (Finset.range n).filter fun q =>
      2 ≤ q ∧ 2*q ≤ n ∧ (n - 2*q).Prime ∧ n < q.minFac ^ 3
    let D := (Finset.range n).filter fun d => d.Prime ∧ n < d^3 ∧ 2*d^2 ≤ n
    let B := fun d : ℕ => (Finset.range n).filter fun r =>
      r.Prime ∧ d ≤ r ∧ 2*(d*r) ≤ n ∧ (n - 2*(d*r)).Prime
    3 * (∑ d ∈ D, (B d).card) ≤ 2 * A.card

lemma cofactor_prime {q : ℕ} (hq : 2 ≤ q) (hc : ¬ q.Prime)
    (ht : q < q.minFac ^ 3) : (q / q.minFac).Prime := by
  have hd := Nat.minFac_prime (n := q) (by omega)
  have hr := Nat.minFac_le_div (by omega : 0 < q) hc
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd q)
  have htwo := hd.two_le
  by_contra h
  have hs := Nat.minFac_sq_le_self (by omega : 0 < q / q.minFac) h
  have hp := Nat.minFac_prime (n := q / q.minFac) (by omega)
  have hdiv : q / q.minFac ∣ q := ⟨q.minFac, (Nat.div_mul_cancel (Nat.minFac_dvd q)).symm⟩
  have hle := Nat.minFac_le_of_dvd hp.two_le (dvd_trans (Nat.minFac_dvd _) hdiv)
  apply (not_le_of_gt ht)
  calc
    q.minFac ^ 3 = q.minFac * q.minFac ^ 2 := pow_succ' _ 2
    _ ≤ q.minFac * (q / q.minFac) :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hle 2).trans hs)
    _ = q := he

theorem main : H1 → H2 → OMA.R_Lemoine_lemoine_conjecture_R1.H2 := by
  intro h1 h2 n hn ho
  let A := (Finset.range n).filter fun q =>
    2 ≤ q ∧ 2*q ≤ n ∧ (n - 2*q).Prime ∧ n < q.minFac ^ 3
  let D := (Finset.range n).filter fun d => d.Prime ∧ n < d^3 ∧ 2*d^2 ≤ n
  let B := fun d : ℕ => (Finset.range n).filter fun r =>
    r.Prime ∧ d ≤ r ∧ 2*(d*r) ≤ n ∧ (n - 2*(d*r)).Prime
  have ha : Nat.sqrt n ≤ 2 * A.card := h1 n hn ho
  have hb : 3 * (∑ d ∈ D, (B d).card) ≤ 2 * A.card := h2 n hn ho
  have hs : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  by_contra h
  have cover : A ⊆ D.biUnion (fun d => (B d).image (fun r => d*r)) := by
    intro q hq
    obtain ⟨hlt, htwo, hbound, hprime, ht⟩ := Finset.mem_filter.mp hq
    have hqn := Finset.mem_range.mp hlt
    have hc : ¬ q.Prime := fun hp => h ⟨n-2*q, q, hprime, hp, by omega⟩
    have hd := Nat.minFac_prime (n := q) (by omega)
    have hdq := Nat.minFac_le (by omega : 0 < q)
    have hsquare := Nat.minFac_sq_le_self (by omega : 0 < q) hc
    refine Finset.mem_biUnion.mpr ⟨q.minFac, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hd, ht, by omega⟩, ?_⟩
    have he := Nat.mul_div_cancel' (Nat.minFac_dvd q)
    refine Finset.mem_image.mpr ⟨q / q.minFac, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Nat.div_le_self _ _).trans_lt hqn),
       cofactor_prime htwo hc (hqn.trans ht), Nat.minFac_le_div (by omega) hc,
       ?_, ?_⟩, he⟩
    · rwa [he]
    · rwa [he]
  have upper : A.card ≤ ∑ d ∈ D, (B d).card :=
    (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
  omega

end OMA.R_Lemoine_lemoine_conjecture_R1_H2_R2
