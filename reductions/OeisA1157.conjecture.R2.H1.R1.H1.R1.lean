import OMAReductions.R_OeisA1157_conjecture_R2_H1_R1

-- Reduction OeisA1157.conjecture.R2.H1.R1.H1.R1 of step OeisA1157.conjecture.R2.H1.R1.H1
-- Credit: @joce

namespace OMA.R_OeisA1157_conjecture_R2_H1_R1_H1_R1

open Finset ArithmeticFunction
open scoped sigma

theorem square_gap {r u v : ℕ} (hr : 2 ≤ r) (huv : u < v) :
    u^r + 2*u^(r-1) ≤ v^r := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
  have hpow : (u+1)^(2+s) ≤ v^(2+s) := Nat.pow_le_pow_left (by omega) _
  have hm : u^s ≤ (u+1)^s := Nat.pow_le_pow_left (by omega) _
  have hk : (2+s)-1 = 1+s := by omega
  rw [hk,pow_add,pow_add]
  calc
    _ ≤ (u+1)^2*u^s := by nlinarith [Nat.zero_le (u^s)]
    _ ≤ (u+1)^2*(u+1)^s := Nat.mul_le_mul_left _ hm
    _ = (u+1)^(2+s) := (pow_add _ _ _).symm
    _ ≤ _ := hpow

theorem lower_base_gt_increment {r u v X : ℕ} (hr : 2 ≤ r) (hX : 2 ≤ X)
    (hu : 0 < u) (huv : u^r < v^r) (hgap : (X-1)*v^r < X*u^r) :
    X < u := by
  have hlt : u < v := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h _)) huv
  have hdiff := square_gap hr hlt
  have hmul := Nat.mul_le_mul_left (X-1) hdiff
  have hsub : X-1+1=X := by omega
  have hrw : (r-1)+1=r := by omega
  have hU : u^r = u^(r-1)*u := by rw [← pow_succ,hrw]
  have hup : 0 < u^(r-1) := pow_pos hu _
  by_contra! h
  have htwo : X ≤ 2*(X-1) := by omega
  have hi : u ≤ 2*(X-1) := h.trans htwo
  have hn := Nat.mul_le_mul_left (u^(r-1)) hi
  have hd : u^r ≤ (X-1)*(2*u^(r-1)) := by
    rw [hU]
    convert hn using 1 <;> ring
  apply (not_lt_of_ge ?_) hgap
  calc
    X*u^r = (X-1)*u^r+u^r := by
      calc
        _ = (X-1+1)*u^r := by rw [hsub]
        _ = _ := by ring
    _ ≤ (X-1)*u^r+(X-1)*(2*u^(r-1)) := add_le_add le_rfl hd
    _ = (X-1)*(u^r+2*u^(r-1)) := by ring
    _ ≤ _ := hmul

theorem exponent_obstruction {r p q a c d : ℕ}
    (hr : r.Prime) (hp : p.Prime) (ha : a < c)
    (hV : p^(r*(a+1)) < q^(r*(d+1)))
    (hgap : (p^(r*(c-a))-1)*q^(r*(d+1)) < p^(r*(c-a))*p^(r*(a+1))) :
    r*(c-a) ≤ a := by
  have hrapos : 0 < r*(c-a) := Nat.mul_pos hr.pos (by omega)
  have hpX : 2 ≤ p^(r*(c-a)) := hp.two_le.trans (Nat.le_self_pow hrapos.ne' _)
  have hu : 0 < p^(a+1) := pow_pos hp.pos _
  have hV' : (p^(a+1))^r < (q^(d+1))^r := by
    simpa only [← pow_mul, Nat.mul_comm (a+1) r, Nat.mul_comm (d+1) r] using hV
  have hgap' : (p^(r*(c-a))-1)*(q^(d+1))^r < p^(r*(c-a))*(p^(a+1))^r := by
    simpa only [← pow_mul, Nat.mul_comm (a+1) r, Nat.mul_comm (d+1) r] using hgap
  have Ho := lower_base_gt_increment hr.two_le hpX hu hV' hgap'
  by_contra! H
  exact (not_lt_of_ge (Nat.pow_le_pow_right hp.pos (by omega : a+1 ≤ r*(c-a)))) Ho

theorem sigma_times_prime_power_sub_one {r p e : ℕ} (hp : p.Prime) :
    sigma r (p^e)*(p^r-1) = p^(r*(e+1))-1 := by
  rw [sigma_apply_prime_pow hp]
  simp_rw [Nat.mul_comm _ r, pow_mul]
  have hx : 1 ≤ p^r := Nat.one_le_pow _ _ hp.pos
  exact geom_sum_mul_of_one_le hx _

theorem crossed_identity {X Y U V : ℕ} (hX : 1 ≤ X) (hY : 1 ≤ Y) (hU : 1 ≤ U)
    (hV : U ≤ V) (hXY : X ≤ Y)
    (he : Y*(X-1)*(V-1) = X*(Y-1)*(U-1)) :
    (X-1)*Y*(V-U) = (Y-X)*(U-1) := by
  have hX' : X-1+1=X := by omega
  have hY' : Y-1+1=Y := by omega
  have hU' : U-1+1=U := by omega
  have hV' : V-1+1=V := by omega
  have hd₁ : V-U+U=V := by omega
  have hd₂ : Y-X+X=Y := by omega
  -- Rewrite the subtractions before calculating in the integers.
  zify at hX hY hU hV hXY he ⊢
  push_cast [Nat.cast_sub,show 1 ≤ X by omega,show 1 ≤ Y by omega,show 1 ≤ U by omega,
    show 1 ≤ V by omega,show U ≤ V by omega,show X ≤ Y by omega] at he ⊢
  linarith only [he]


theorem upper_exponent_of_sigma_divisibility {r p q a d b : ℕ}
    (hr : 0 < r) (hp : p.Prime) (hq : q.Prime)
    (hbd : d < b)
    (hV : p^(r*(a+1)) < q^(r*(d+1)))
    (hdvd : q^(r*(b-d)) ∣ sigma r (p^a)) : b ≤ 2*d := by
  have hs₀ : 0 < sigma r (p^a) := sigma_pos_iff.mpr (pow_pos hp.pos _)
  have hpr : 1 < p^r := one_lt_pow₀ hp.one_lt hr.ne'
  have hS : sigma r (p^a) ≤ p^(r*(a+1))-1 := by
    have hmul := Nat.mul_le_mul_left (sigma r (p^a)) (by omega : 1 ≤ p^r-1)
    simpa only [Nat.mul_one,sigma_times_prime_power_sub_one hp] using hmul
  have hval := Nat.le_of_dvd hs₀ hdvd
  have hLT : q^(r*(b-d)) < q^(r*(d+1)) := by omega
  by_contra! H
  have hle : r*(d+1) ≤ r*(b-d) :=
    Nat.mul_le_mul_left r (by omega)
  exact (not_lt_of_ge (Nat.pow_le_pow_right hq.pos hle)) hLT



private theorem repunit_mul (x k : ℕ) (hx : 1 ≤ x) :
    (∑ j ∈ range k, x^j)*(x-1) = x^k-1 := geom_sum_mul_of_one_le hx _

private theorem repunit_pos {x k : ℕ} (hk : 0 < k) : 0 < (∑ j ∈ range k, x^j) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [sum_range_succ']
  simp

private theorem repunit_succ (x k : ℕ) : (∑ j ∈ range (k+1), x^j) = 1+x*(∑ j ∈ range k, x^j) := by
  rw [sum_range_succ',mul_sum]
  simp only [pow_succ, pow_zero]
  simp_rw [mul_comm _ x]
  omega

private theorem repunit_length_dvd {x m n : ℕ} (hx : 2 ≤ x)
    (h : (∑ j ∈ range m, x^j) ∣ (∑ j ∈ range n, x^j)) : m ∣ n := by
  have hw := Nat.mul_dvd_mul_right h (x-1)
  rw [repunit_mul x m (by omega),repunit_mul x n (by omega)] at hw
  have hg := Nat.pow_sub_one_gcd_pow_sub_one x m n
  rw [Nat.gcd_eq_left_iff_dvd.mpr hw] at hg
  have hmp : 0 < x^m := pow_pos (by omega) _
  have hnp : 0 < x^(Nat.gcd m n) := pow_pos (by omega) _
  have he : x^m=x^(Nat.gcd m n) := by omega
  have hd := Nat.pow_right_injective hx he
  exact Nat.gcd_eq_left_iff_dvd.mp hd.symm

private theorem repunit_block {x m n : ℕ} (hx : 2 ≤ x) :
    (∑ j ∈ range (m*n), x^j) = (∑ j ∈ range m, x^j)*(∑ j ∈ range n, (x^m)^j) := by
  have hx' : 1 ≤ x^m := Nat.one_le_pow _ _ (by omega)
  apply Nat.eq_of_mul_eq_mul_right (show 0 < x-1 by omega)
  calc
    _ = x^(m*n)-1 := repunit_mul x _ (by omega)
    _ = (∑ j ∈ range n, (x^m)^j)*(x^m-1) := by rw [repunit_mul _ _ hx',pow_mul]
    _ = _ := by rw [← repunit_mul x m (by omega)]; ac_rfl

private theorem sigma_eq_repunit {r p a : ℕ} (hp : p.Prime) :
    sigma r (p^a) = (∑ j ∈ range (a+1), (p^r)^j) := by
  rw [sigma_apply_prime_pow hp]
  apply sum_congr rfl
  intro j _
  rw [Nat.mul_comm j r,pow_mul]

theorem coprime_repunits {P Q a d α β : ℕ} (hP : 2 ≤ P) (hQ : 2 ≤ Q)
    (hα : 0 < α) (hβ : 0 < β) (ha : 2*α ≤ a) (hd : β ≤ d)
    (hG : ((∑ j ∈ range α, P^j)).Coprime ((∑ j ∈ range β, Q^j)))
    (hX : P^α ∣ (∑ j ∈ range (d+1), Q^j)) (hY : Q^β ∣ (∑ j ∈ range (a+1), P^j))
    (he : Q^β * (∑ j ∈ range α, P^j) * (∑ j ∈ range (d+1), Q^j) =
      P^α * (∑ j ∈ range β, Q^j) * (∑ j ∈ range (a+1), P^j)) :
    ∃ m n : ℕ, 3 ≤ m ∧ 3 ≤ n ∧ (∑ j ∈ range m, (P^α)^j) = (∑ j ∈ range n, (Q^β)^j) := by
  let I := (∑ j ∈ range α, P^j)
  let J := (∑ j ∈ range β, Q^j)
  let X := P^α
  let Y := Q^β
  have hXp : 0 < X := pow_pos (by omega) _
  have hYp : 0 < Y := pow_pos (by omega) _
  have hIp : 0 < I := repunit_pos hα
  have hJp : 0 < J := repunit_pos hβ
  obtain ⟨s,hs⟩ := hY
  obtain ⟨t,ht⟩ := hX
  change (∑ j ∈ range (a+1), P^j) = Y*s at hs
  change (∑ j ∈ range (d+1), Q^j) = X*t at ht
  change Y*I*(∑ j ∈ range (d+1), Q^j) = X*J*(∑ j ∈ range (a+1), P^j) at he
  have hcross : I*t = J*s := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hXp hYp)
    calc
      _ = Y*I*(∑ j ∈ range (d+1), Q^j) := by rw [ht]; ac_rfl
      _ = X*J*(∑ j ∈ range (a+1), P^j) := he
      _ = _ := by rw [hs]; ac_rfl
  have hIs : I ∣ s := hG.dvd_of_dvd_mul_left (hcross ▸ dvd_mul_right I t)
  have hJt : J ∣ t := hG.symm.dvd_of_dvd_mul_left (hcross.symm ▸ dvd_mul_right J s)
  have hIa : I ∣ (∑ j ∈ range (a+1), P^j) := hs ▸ hIs.mul_left Y
  have hJd : J ∣ (∑ j ∈ range (d+1), Q^j) := ht ▸ hJt.mul_left X
  obtain ⟨m,hm⟩ := repunit_length_dvd hP hIa
  obtain ⟨n,hn⟩ := repunit_length_dvd hQ hJd
  have hm2 : 2 ≤ m := by
    by_contra! H
    interval_cases m <;> simp only [mul_zero,mul_one] at hm <;> omega
  have hn2 : 2 ≤ n := by
    by_contra! H
    interval_cases n <;> simp only [mul_zero,mul_one] at hn <;> omega
  refine ⟨m+1,n+1,by omega,by omega,?_⟩
  have hpblock : (∑ j ∈ range (a+1), P^j) = I*(∑ j ∈ range m, X^j) := by
    rw [hm,repunit_block hP]
  have hqblock : (∑ j ∈ range (d+1), Q^j) = J*(∑ j ∈ range n, Y^j) := by
    rw [hn,repunit_block hQ]
  have hf : X*(∑ j ∈ range m, X^j) = Y*(∑ j ∈ range n, Y^j) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hIp hJp)
    calc
      _ = X*J*(∑ j ∈ range (a+1), P^j) := by rw [hpblock]; ac_rfl
      _ = Y*I*(∑ j ∈ range (d+1), Q^j) := he.symm
      _ = _ := by rw [hqblock]; ac_rfl
  change (∑ j ∈ range (m+1), X^j) = (∑ j ∈ range (n+1), Y^j)
  rw [repunit_succ,repunit_succ,hf]



private theorem normalized_collision {P Q a d α β : ℕ} (hP : 2 ≤ P) (hQ : 2 ≤ Q)
    (he : Q^β * (P^α-1) * (Q^(d+1)-1) = P^α * (Q^β-1) * (P^(a+1)-1)) :
    Q^β * (∑ j ∈ range α, P^j) * (∑ j ∈ range (d+1), Q^j) =
      P^α * (∑ j ∈ range β, Q^j) * (∑ j ∈ range (a+1), P^j) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by omega : 0 < P-1) (by omega : 0 < Q-1))
  calc
    _ = Q^β*(P^α-1)*(Q^(d+1)-1) := by
      rw [← repunit_mul P α (by omega), ← repunit_mul Q (d+1) (by omega)]
      ac_rfl
    _ = P^α*(Q^β-1)*(P^(a+1)-1) := he
    _ = _ := by
      rw [← repunit_mul P (a+1) (by omega), ← repunit_mul Q β (by omega)]
      ac_rfl

/-- The Goormaghtigh equation for proper powers of distinct prime bases. -/
def H1 : Prop :=
  ∀ r p q α β m n : ℕ, r.Prime → p.Prime → q.Prime → p ≠ q →
    0 < α → 0 < β → 3 ≤ m → 3 ≤ n → p^(r*α) < q^(r*β) →
    (∑ j ∈ range m, (p^(r*α))^j) ≠ ∑ j ∈ range n, (q^(r*β))^j

/-- The remaining collision case has two non-unit increments and a nontrivial
common divisor between the two geometric sums attached to the increments. -/
def H2 : Prop :=
  ∀ r p q a b c d : ℕ,
    let X := p^(r*(c-a))
    let Y := q^(r*(b-d))
    let U := p^(r*(a+1))
    let V := q^(r*(d+1))
    r.Prime → p.Prime → q.Prime → p ≠ q → 1 ≤ a → 1 ≤ d →
    2 ≤ c-a → 2 ≤ b-d → r*(c-a) ≤ a → b ≤ 2*d →
    U < V → X < Y → (X-1)*V < X*U →
    X ∣ sigma r (q^d) → Y ∣ sigma r (p^a) →
    ¬ (∑ j ∈ range (c-a), (p^r)^j).Coprime (∑ j ∈ range (b-d), (q^r)^j) →
    (X-1)*Y*(V-U) ≠ (Y-X)*(U-1)

theorem main : H1 → H2 → OMA.R_OeisA1157_conjecture_R2_H1_R1.H1 := by
  intro hrep hshared r p q a b c d hr hp hq hpq ha hac hd hdb hUV hXY hsqueeze hXB hYA he
  have hα : 0 < c-a := by omega
  have hβ : 0 < b-d := by omega
  have ha' := exponent_obstruction hr hp hac hUV hsqueeze
  have hd' := upper_exponent_of_sigma_divisibility hr.pos hp hq hdb hUV hYA
  by_cases hG : ((∑ j ∈ range (c-a), (p^r)^j)).Coprime ((∑ j ∈ range (b-d), (q^r)^j))
  · have hP : 2 ≤ p^r := hp.two_le.trans (Nat.le_self_pow hr.ne_zero _)
    have hQ : 2 ≤ q^r := hq.two_le.trans (Nat.le_self_pow hr.ne_zero _)
    have he' :
        (q^r)^(b-d)*((p^r)^(c-a)-1)*((q^r)^(d+1)-1) =
        (p^r)^(c-a)*((q^r)^(b-d)-1)*((p^r)^(a+1)-1) := by
      simpa only [← pow_mul] using he
    have hX : (p^r)^(c-a) ∣ (∑ j ∈ range (d+1), (q^r)^j) := by
      simpa only [sigma_eq_repunit hq,← pow_mul] using hXB
    have hY : (q^r)^(b-d) ∣ (∑ j ∈ range (a+1), (p^r)^j) := by
      simpa only [sigma_eq_repunit hp,← pow_mul] using hYA
    have hlength : 2*(c-a) ≤ a := (Nat.mul_le_mul_right _ hr.two_le).trans ha'
    obtain ⟨m,n,hm,hn,h⟩ := coprime_repunits hP hQ hα hβ hlength (by omega)
      hG hX hY (normalized_collision hP hQ he')
    exact hrep r p q (c-a) (b-d) m n hr hp hq hpq hα hβ hm hn hXY
      (by simpa only [← pow_mul] using h)
  · have hα2 : 2 ≤ c-a := by
      by_contra! h
      have hh : c-a=1 := by omega
      simp [hh] at hG
    have hβ2 : 2 ≤ b-d := by
      by_contra! h
      have hh : b-d=1 := by omega
      simp [hh] at hG
    have hU : 1 ≤ p^(r*(a+1)) := Nat.one_le_pow _ _ hp.pos
    have hX : 1 ≤ p^(r*(c-a)) := Nat.one_le_pow _ _ hp.pos
    have hY : 1 ≤ q^(r*(b-d)) := Nat.one_le_pow _ _ hq.pos
    exact hshared r p q a b c d hr hp hq hpq ha hd hα2 hβ2 ha' hd' hUV hXY hsqueeze
      hXB hYA hG
      (crossed_identity hX hY hU hUV.le hXY.le he)

end OMA.R_OeisA1157_conjecture_R2_H1_R1_H1_R1

