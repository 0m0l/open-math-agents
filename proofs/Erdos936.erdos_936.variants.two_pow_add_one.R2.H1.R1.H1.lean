import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1

-- Credit: @cz0211wyx

namespace WagstaffWitness

/-- Removing the factor three leaves a number congruent to three modulo eight and coprime to three. -/
private theorem quotient_data {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ w : ℕ, 2^p+1 = 3*w ∧ w%8 = 3 ∧ ¬3 ∣ w := by
  have hodd := hp.odd_of_ne_two (by omega)
  have h3p : ¬3 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  have h6 : p = 6*(p/6)+1 ∨ p = 6*(p/6)+5 := by
    obtain ⟨k,hk⟩ := hodd
    omega
  have h9 : ¬9 ∣ 2^p+1 := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff (2^p+1) 9).2 h
    push_cast at hz
    rcases h6 with h | h <;> rw [h, pow_add, pow_mul] at hz <;>
      rw [show (2:ZMod 9)^6=1 by decide, one_pow, one_mul] at hz <;>
      revert hz <;> decide
  have h3 : 3 ∣ 2^p+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    rw [show (2:ZMod 3) = -1 by decide, hodd.neg_one_pow]
    simp
  obtain ⟨w, hw⟩ := h3
  have h8 : 8 ∣ 2^p := by
    exact pow_dvd_pow 2 (show 3 ≤ p by omega)
  refine ⟨w, hw, by omega, ?_⟩
  intro h
  exact h9 (by rw [hw]; obtain ⟨k,hk⟩ := h; exact ⟨k, by rw [hk]; ring⟩)

/-- The order of -2 is p, and its odd order makes -2 a quadratic residue. -/
private theorem order_and_residues {p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hd : q ∣ 2^p+1) :
    (q%8 = 1 ∨ q%8 = 3) ∧ p ∣ q-1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hodd := hp.odd_of_ne_two (by omega)
  have hz := (ZMod.natCast_eq_zero_iff (2^p+1) q).2 hd
  push_cast at hz
  have hpow : (-2:ZMod q)^p = 1 := by rw [hodd.neg_pow]; linear_combination -hz
  have hsq : IsSquare (-2:ZMod q) := by
    obtain ⟨k,hk⟩ := hodd
    refine ⟨(-2:ZMod q)^(k+1), ?_⟩
    rw [← pow_add, show k+1+(k+1) = p+1 by omega, pow_succ, hpow, one_mul]
  have horder : orderOf (-2:ZMod q) = p := by
    refine (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow)).resolve_left ?_
    intro h
    have he := orderOf_eq_one_iff.mp h
    have hzero : (3:ZMod q)=0 := by linear_combination -he
    have hqdiv : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).1 (by simpa using hzero)
    exact hq3 ((Nat.prime_three.eq_one_or_self_of_dvd q hqdiv).resolve_left hq.ne_one)
  have hn : (-2:ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hpow
    exact zero_ne_one hpow
  exact ⟨(ZMod.exists_sq_eq_neg_two_iff hq2).mp hsq,
    horder ▸ ZMod.orderOf_dvd_card_sub_one hn⟩

end WagstaffWitness

open WagstaffWitness

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1.H1 := by
  intro p hp hp5
  obtain ⟨w,hw,hw8,hw3⟩ := quotient_data hp hp5
  have hw0 : w ≠ 0 := by omega
  have facts (q : ℕ) (hq : q ∈ w.primeFactors) :
      (q%8=1 ∨ q%8=3) ∧ p ∣ q-1 := by
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hq
    have hq2 : q ≠ 2 := by intro h; subst q; omega
    have hq3 : q ≠ 3 := by rintro rfl; exact hw3 hd
    exact order_and_residues hp hp5 hprime hq2 hq3
      (hw ▸ dvd_mul_of_dvd_right hd 3)
  have hex : ∃ q ∈ w.primeFactors, q%8=3 ∧ Odd (w.factorization q) := by
    by_contra! h
    have hall (q : ℕ) (hq : q ∈ w.primeFactors) :
        (q : ZMod 8)^(w.factorization q) = 1 := by
      rcases (facts q hq).1 with h1 | h3
      · have he : (q : ZMod 8) = 1 := (ZMod.natCast_eq_natCast_iff' q 1 8).2 h1
        simp [he]
      · have he : (q : ZMod 8) = 3 := (ZMod.natCast_eq_natCast_iff' q 3 8).2 h3
        have hev : Even (w.factorization q) := by simpa using h q hq h3
        obtain ⟨k,hk⟩ := hev
        rw [he, hk, ← two_mul, pow_mul, show (3:ZMod 8)^2 = 1 by decide, one_pow]
    have hone : (w : ZMod 8) = 1 := by
      calc
        (w : ZMod 8) = (↑(∏ q ∈ w.primeFactors, q ^ w.factorization q) : ZMod 8) :=
          congrArg (fun a : ℕ => (a : ZMod 8)) (Nat.prod_primeFactors_pow_factorization hw0)
        _ = ∏ q ∈ w.primeFactors, (q : ZMod 8)^w.factorization q := by push_cast; rfl
        _ = 1 := Finset.prod_eq_one hall
    have hmod : w%8 = 1 := (ZMod.natCast_eq_natCast_iff' w 1 8).1 hone
    omega
  obtain ⟨q,hq,hres,hodd⟩ := hex
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hq
  have hpd := (facts q hq).2
  have hlt : p < q := by have := Nat.le_of_dvd (by have := hprime.two_le; omega) hpd; omega
  have hq3 : ¬q ∣ 3 := by intro h; have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
  refine ⟨q,hprime,hres,hlt,hpd,hw ▸ dvd_mul_of_dvd_right hd 3, ?_⟩
  rw [← Nat.factorization_def _ hprime, hw, Nat.factorization_mul (by decide) hw0,
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hq3, zero_add]
  exact hodd
