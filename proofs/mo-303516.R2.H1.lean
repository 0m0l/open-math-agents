import OMAReductions.R_mo_303516_R2

/- The first twelve odd primes give a product of p/(p−1) strictly
below four. Hence the odd part of m has at least thirteen different
primes, and the totient gains at least twelve more factors 2 than m.
Reducing the ratio cannot cancel any of those extra factors. -/

namespace OMA.SunDenominator
open Finset

private theorem two_power {m k : ℕ} (ho : Odd m) (hk : k ≤ m.primeFactors.card) :
    2^k ∣ m.totient := by
  have each (p : ℕ) (hp : p ∈ m.primeFactors) : 2 ∣ p-1 := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 2 := by
      intro e
      exact ho.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors hp)
    rw [← Nat.totient_prime prime]
    exact (Nat.totient_even (by have := prime.two_le; omega : 2 < p)).two_dvd
  have dv := Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 2) (fun p => p-1) each
  rw [Finset.prod_const] at dv
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 2 hk) dv) _

private def p (i : ℕ) : ℕ := #[3,5,7,11,13,17,19,23,29,31,37,41][i]!
private def A (k : ℕ) : ℕ := ∏ i ∈ range k, p i
private def B (k : ℕ) : ℕ := ∏ i ∈ range k, (p i-1)

set_option maxRecDepth 16384 in
private theorem rank {q : ℕ} {S : Finset ℕ} (top : ∀ r ∈ S, r < q)
    (pr : ∀ r ∈ S, r.Prime ∧ r≠2) (few : S.card ≤ 11) (hq : q.Prime ∧ q≠2) : p S.card ≤ q := by
  have bound : ∀ i : Fin 12, p i.val ≤ 41 := by decide +kernel
  have table : ∀ i : Fin 12, ∀ x : Fin 41, x.val.Prime ∧ x.val≠2 → x.val < p i.val →
      ((range x.val).filter (fun t => t.Prime ∧ t≠2)).card < i.val := by decide +kernel
  by_contra! lt
  have le : p S.card ≤ 41 := bound ⟨S.card,by omega⟩
  have card : S.card ≤ ((range q).filter (fun t => t.Prime ∧ t≠2)).card :=
    card_le_card (fun x hx => mem_filter.mpr ⟨mem_range.mpr (top x hx),pr x hx⟩)
  exact card.not_gt (table ⟨S.card,by omega⟩ ⟨q,by omega⟩ hq lt)

set_option maxRecDepth 16384 in
private theorem compare (S : Finset ℕ) (pr : ∀ q ∈ S, q.Prime ∧ q≠2) (few : S.card ≤ 12) :
    A S.card ≤ ∏ q ∈ S,q ∧
    B S.card * (∏ q ∈ S,q) ≤ A S.card * (∏ q ∈ S,(q-1)) := by
  induction S using Finset.induction_on_max with
  | empty => simp [A,B]
  | insert q S top ih =>
    have nq : q ∉ S := fun h => (top q h).false
    rw [Finset.card_insert_of_notMem nq] at few ⊢
    have hq := pr q (Finset.mem_insert_self ..)
    have sub (r : ℕ) (hr : r ∈ S) := pr r (Finset.mem_insert_of_mem hr)
    have le := rank top sub (by omega) hq
    have lo : 2 ≤ p S.card := (by decide +kernel : ∀ i : Fin 12, 2 ≤ p i.val)
      ⟨S.card,by omega⟩
    have step : (p S.card-1)*q ≤ p S.card*(q-1) := by
      rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one]
      omega
    obtain ⟨size,ratio⟩ := ih sub (by omega)
    have data := Nat.mul_le_mul ratio step
    rw [mul_mul_mul_comm (B S.card),mul_mul_mul_comm (A S.card)] at data
    rw [show A (S.card+1)=A S.card*p S.card by unfold A; rw [Finset.prod_range_succ],
        show B (S.card+1)=B S.card*(p S.card-1) by unfold B; rw [Finset.prod_range_succ],
        Finset.prod_insert nq, Finset.prod_insert nq, mul_comm q, mul_comm (q-1)]
    exact ⟨Nat.mul_le_mul size le,data⟩

set_option maxRecDepth 16384 in
private theorem small_support {m : ℕ} (hm : 0 < m) (ho : Odd m) (few : m.primeFactors.card ≤ 12) :
    m < 4*m.totient := by
  have ratio := (compare m.primeFactors (fun _ h => ⟨Nat.prime_of_mem_primeFactors h,
    fun e => ho.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors h)⟩)
    (by omega)).2
  have strict : A m.primeFactors.card < 4*B m.primeFactors.card :=
    (by decide +kernel : ∀ i : Fin 13, A i.val < 4*B i.val) ⟨m.primeFactors.card,by omega⟩
  have pos := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd m) (by omega)
  have scaled := Nat.mul_le_mul_left m ratio
  rw [← mul_assoc,mul_comm m (B _),mul_assoc,← mul_assoc m,mul_comm m (A _),
      mul_assoc,← Nat.totient_mul_prod_primeFactors] at scaled
  have rel := Nat.le_of_mul_le_mul_right (by simpa only [mul_assoc] using scaled :
      B m.primeFactors.card * m * (∏ p ∈ m.primeFactors,p) ≤
      A m.primeFactors.card * m.totient * (∏ p ∈ m.primeFactors,p)) pos
  have t := Nat.mul_lt_mul_of_pos_right strict (Nat.totient_pos.mpr (by omega : 0 < m))
  rw [mul_comm 4 _,mul_assoc] at t
  exact lt_of_mul_lt_mul_left (rel.trans_lt t) (Nat.zero_le _)

private theorem many {s : ℕ} (pos : 0 < s) (ho : Odd s) (lo : 4*s.totient ≤ s) :
    8192 ∣ s.totient := by
  apply two_power (k:=13) ho
  by_contra! few
  exact lo.not_gt (small_support pos ho (by omega))

private theorem normal {m u s t : ℕ} (hu : 0 < u)
    (ho : Odd s) (eq : m = u*s) (ef : m.totient = u*t)
    (ht : 4096 ∣ t) : ∃ a b g : ℕ, 0 < g ∧ m = g*a ∧ m.totient = g*b ∧
      a.Coprime b ∧ Odd a ∧ 4096 ∣ b := by
  have hs := ho.pos
  obtain ⟨a,b,cop,sa,tb⟩ := Nat.exists_coprime s t
  have gd := Nat.gcd_pos_of_pos_left t hs
  refine ⟨a,b,u*s.gcd t,Nat.mul_pos hu gd,?_,?_,cop,?_,?_⟩
  · calc
      m = u*s := eq
      _ = u*(a*s.gcd t) := congrArg (u * ·) sa
      _ = _ := by ring
  · calc
      m.totient = u*t := ef
      _ = u*(b*s.gcd t) := congrArg (u * ·) tb
      _ = _ := by ring
  · exact (ho.coprime_two_left.of_dvd_right (show a ∣ s from ⟨_,sa⟩)).odd_of_left
  · have cp := (ho.coprime_two_left.of_dvd_right (Nat.gcd_dvd_left s t)).pow_left 12
    exact cp.dvd_of_dvd_mul_right (tb ▸ ht)

theorem solve : OMA.R_mo_303516_R2.H1 := by
  intro m pos lo
  obtain ⟨e,s,ho,rfl⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  cases e with
  | zero =>
    rw [pow_zero,one_mul] at pos lo ⊢
    have div := many pos ho (by omega)
    exact normal (u:=1) (t:=s.totient) (by decide) ho (by simp) (by simp) (by omega)
  | succ e =>
    have phi : (2^(e+1)*s).totient=2^e*s.totient := by
      rw [Nat.totient_mul (ho.coprime_two_left.pow_left _),
        Nat.totient_prime_pow_succ Nat.prime_two e,show 2-1=(1:ℕ) by decide,mul_one]
    have hp : 0 < (2:ℕ)^e := by positivity
    rw [phi,mul_left_comm,pow_succ,mul_assoc] at lo
    have bound := Nat.le_of_mul_le_mul_left lo hp
    have div := many ho.pos ho (by omega)
    refine normal (t:=s.totient/2) (by positivity) ho rfl ?_ (by omega)
    rw [phi,pow_succ,mul_assoc]
    exact congrArg ((2:ℕ)^e * ·) (by omega : s.totient = 2*(s.totient/2))

end OMA.SunDenominator

theorem OMA.solution : OMA.R_mo_303516_R2.H1 := OMA.SunDenominator.solve
