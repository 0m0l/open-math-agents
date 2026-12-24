import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H2_R2_H3_R1

-- Credit: @NathanNT
open Finset

namespace FifthLayer

-- If all prime divisors of the quotient were old, each would divide
-- five. The lifting formula allows only one factor of five.
private theorem fresh (x : ℕ) (large : 2 ≤ x) :
    ∃ q : ℕ, q.Prime ∧ q ∣ x ^ 5 + 1 ∧ ¬ q ∣ x + 1 := by
  have div : x + 1 ∣ x ^ 5 + 1 := by
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow x 1 (by decide : Odd 5)
  obtain ⟨m, hm⟩ := div
  have bound : 5 < m := by
    have low : 16 ≤ x ^ 4 := Nat.pow_le_pow_left large 4
    by_contra! h
    have up := Nat.mul_le_mul_left (x+1) h
    rw [show (5:ℕ) = 4+1 by rfl, pow_succ] at hm
    nlinarith [Nat.mul_le_mul_right x low]
  by_contra bad
  have old (q : ℕ) (pq : q.Prime) (qm : q ∣ m) : q ∣ x + 1 := by
    by_contra qn
    exact bad ⟨q, pq, by rw [hm]; exact dvd_mul_of_dvd_right qm _, qn⟩
  have poly : m + (x+1) * (2*x^2 + 4) = (x+1) * (x^3 + 3*x) + 5 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < x+1 by omega)
    rw [mul_add, ← hm]
    ring
  have onlyFive (q : ℕ) (pq : q.Prime) (qm : q ∣ m) : q = 5 := by
    have h := old q pq qm
    have div := dvd_add qm (dvd_mul_of_dvd_left h (2*x^2+4))
    rw [poly, Nat.dvd_add_right (dvd_mul_of_dvd_left h _)] at div
    exact (Nat.prime_dvd_prime_iff_eq pq (by decide)).mp div
  obtain ⟨q, pq, dq⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have := onlyFive q pq dq
  subst q
  have hx := old 5 pq dq
  let _ : Fact (Nat.Prime 5) := ⟨pq⟩
  have h := padicValNat.pow_add_pow (by decide : Odd 5) hx
    (show ¬ 5 ∣ x by
      intro dx
      exact pq.not_dvd_one ((Nat.dvd_add_right dx).mp hx)) (by decide : Odd 5)
  rw [one_pow, hm, padicValNat.mul (show x+1 ≠ 0 by omega) (show m ≠ 0 by omega),
    padicValNat.self pq.one_lt] at h
  obtain ⟨k, hk⟩ := dq
  have big : 1 < k := by omega
  obtain ⟨r, pr, dr⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  have eq := onlyFive r pr (dr.trans (by rw [hk]; exact dvd_mul_left _ _))
  subst r
  have sq : 5^2 ∣ m := by rw [hk, pow_two]; exact mul_dvd_mul (dvd_refl 5) dr
  have lo := (pq.pow_dvd_iff_le_factorization (show m ≠ 0 by omega)).mp sq
  rw [Nat.factorization_def _ pq] at lo
  omega

end FifthLayer

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H2_R2_H3_R1.H1 := by
  intro p e pp he
  let k := e.factorization 5
  let X := p ^ (e / 5^k)
  have exp : X ^ (5 ^ k) = p ^ e := by
    dsimp [X]
    rw [← pow_mul, Nat.div_mul_cancel (Nat.ordProj_dvd e 5)]
  have big : 2 ≤ X := by
    have hp := Nat.div_pos (Nat.le_of_dvd he (Nat.ordProj_dvd e 5)) (by positivity)
    exact pp.two_le.trans (by simpa only [pow_one] using Nat.pow_le_pow_right pp.pos hp)
  let T := (1+p^e).primeFactors.filter (fun q => q % 5 = 1)
  have layer (i : ↥(range k)) : ∃ q : T, orderOf (-(X : ZMod q.val)) = 5^(i.val+1) := by
    obtain ⟨q, pq, new, old⟩ := FifthLayer.fresh (X ^ (5 ^ i.val))
      (big.trans (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < X) (Nat.one_le_pow _ _ (by decide) : 1 ≤ 5 ^ i.val)))
    rw [← pow_mul, ← pow_succ] at new
    let _ : Fact q.Prime := ⟨pq⟩
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have iff (j : ℕ) : (-(X : ZMod q)) ^ (5^j) = 1 ↔ q ∣ X^(5^j)+1 := by
      rw [← ZMod.natCast_eq_zero_iff, ((by decide : Odd 5).pow (n := j)).neg_pow]
      simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
      exact neg_eq_iff_eq_neg.trans eq_neg_iff_add_eq_zero
    have pos := (iff _).mpr new
    have ord : orderOf (-(X : ZMod q)) = 5^(i.val+1) :=
      orderOf_eq_prime_pow (mt (iff i.val).mp old) pos
    have nz : -(X : ZMod q) ≠ 0 := by
      intro h
      rw [h, zero_pow (by positivity)] at pos
      exact zero_ne_one pos
    have rem := ZMod.orderOf_dvd_card_sub_one nz
    rw [ord] at rem
    have d : 5 ∣ q-1 := (dvd_pow_self 5 (Nat.succ_ne_zero i.val)).trans rem
    have endDiv : q ∣ 1 + p^e := by
      rw [add_comm, ← exp, ← iff]
      exact orderOf_dvd_iff_pow_eq_one.mp (by rw [ord]; exact pow_dvd_pow 5 (mem_range.mp i.property))
    have low := pq.two_le
    exact ⟨⟨q, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pq, endDiv, by positivity⟩, by omega⟩⟩, ord⟩
  choose f hf using layer
  have inj : Function.Injective f := by
    intro i j h
    have orders := hf i
    rw [h, hf j] at orders
    exact Subtype.ext (Nat.succ.inj ((pow_right_strictMono₀ (by decide : (1:ℕ) < 5)).injective orders).symm)
  simpa only [card_range] using card_le_card_of_injective inj
