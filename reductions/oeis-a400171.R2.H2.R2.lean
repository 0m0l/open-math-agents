import OMAReductions.R_oeis_a400171_R2
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Algebra.Polynomial.Roots

/-!
# Uniqueness of squarefree top completions and exclusion of twice a prime power

Credit: @GearoidDC. For the H2 step of @RoaringRagnar's reduction.
The two completed branches are proved here. The three hypotheses below
are open. The proof uses the earlier GearoidDC derivative and comparison
arguments and a new character reflection proof (notes 2547065 and 2547132).
-/
namespace OMA.R_oeis_a400171_R2_H2_R2
open OMA.S_oeis_a400171 Polynomial

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a400171.R1.lean
-- Product and power formulas from @nickLayman. The largest-prime
-- decomposition in the final proof also follows that reduction.

theorem extend_sum {n : ℕ} {s : Finset ℕ} (hs : n.primeFactors ⊆ s) (f : ℕ → ℕ) :
    ∑ p ∈ n.primeFactors, n.factorization p * f p = ∑ p ∈ s, n.factorization p * f p := by
  apply Finset.sum_subset hs
  intro p _ h
  have hz : n.factorization p = 0 := by
    by_contra! hn
    exact h (Finsupp.mem_support_iff.mpr hn)
  simp [hz]

theorem log_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primorialLog (a*b) = primorialLog a + primorialLog b := by
  unfold primorialLog
  rw [extend_sum (s:=a.primeFactors ∪ b.primeFactors) Finset.subset_union_left,
    extend_sum (n:=b) (s:=a.primeFactors ∪ b.primeFactors) Finset.subset_union_right,
    Nat.primeFactors_mul ha hb, Nat.factorization_mul ha hb, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by simp [add_mul])

theorem distribute_term (a b p : ℕ) :
    a.factorization p * (a*b/p) = b * (a.factorization p * (a/p)) := by
  by_cases h : p ∣ a
  · rw [Nat.mul_comm a b, Nat.mul_div_assoc b h]
    ac_rfl
  · simp [Nat.factorization_eq_zero_of_not_dvd h]

theorem derivative_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    arithmeticDerivative (a*b) = b * arithmeticDerivative a + a * arithmeticDerivative b := by
  unfold arithmeticDerivative
  rw [extend_sum (n:=a) (s:=a.primeFactors ∪ b.primeFactors) Finset.subset_union_left,
    extend_sum (n:=b) (s:=a.primeFactors ∪ b.primeFactors) Finset.subset_union_right,
    Nat.primeFactors_mul ha hb, Nat.factorization_mul ha hb, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finsupp.add_apply, add_mul, distribute_term a b p]
  exact congrArg (_ + ·) (by simpa only [Nat.mul_comm b a] using distribute_term b a p)

theorem derivative_prime {p : ℕ} (hp : p.Prime) : arithmeticDerivative p = 1 := by
  simp [arithmeticDerivative, hp, Nat.div_self hp.pos]

theorem derivative_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    arithmeticDerivative (p^e) = e*p^(e-1) := by
  induction e with
  | zero => simp [arithmeticDerivative]
  | succ n ih =>
    rw [pow_succ, derivative_mul (pow_ne_zero _ hp.ne_zero) hp.ne_zero, derivative_prime hp, ih]
    cases n with
    | zero => simp
    | succ a => simp [pow_succ, Nat.add_mul]; ring

theorem log_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    primorialLog (p^e) = e * primorial (p-1) := by
  induction e with
  | zero => simp [primorialLog]
  | succ n ih =>
    rw [pow_succ, log_mul (pow_ne_zero _ hp.ne_zero) hp.ne_zero, ih, Nat.succ_mul]
    simp [primorialLog, hp]

-- GearoidDC. A prime forced by equality and two character comparisons.

theorem top_equation {a q b : ℕ} (ha : a ≠ 0) (hq : q.Prime) (hb : 0 < b)
    (he : arithmeticDerivative (a*q^b) = primorialLog (a*q^b)) :
    q^(b-1) * (q * arithmeticDerivative a + b*a) =
      primorialLog a + b * primorial (q-1) := by
  rw [derivative_mul ha (pow_ne_zero _ hq.ne_zero), derivative_prime_pow hq,
      log_mul ha (pow_ne_zero _ hq.ne_zero), log_prime_pow hq] at he
  rw [← he, mul_add, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hb]
  ring

theorem two_equation {q b : ℕ} (hq : q.Prime) (hb : 0 < b)
    (he : arithmeticDerivative (2*q^b) = primorialLog (2*q^b)) :
    q^(b-1) * (q+2*b) = 1 + b * primorial (q-1) := by
  have h := top_equation (by decide) hq hb he
  rw [derivative_prime Nat.prime_two, mul_one, mul_comm b 2,
    show primorialLog 2 = 1 by simpa using log_prime_pow Nat.prime_two 1] at h
  exact h

theorem reflected_prime {q b : ℕ} (hq : q.Prime) (hlo : 5 ≤ q) (hb : 0 < b) (hu : b < q)
    (he : arithmeticDerivative (2*q^b) = primorialLog (2*q^b)) :
    (q+2*b).Prime := by
  have h := two_equation hq hb he
  by_contra hn
  let r := q+2*b
  let t := r.minFac
  have ht : t.Prime := Nat.minFac_prime (by dsimp [r]; omega)
  have htq : t < q := by
    have low : 0 < r := by dsimp [r]; omega
    have bound : t^2 ≤ r := Nat.minFac_sq_le_self low hn
    dsimp [r] at bound
    nlinarith
  have hd : t ∣ q^(b-1) * (q+2*b) := dvd_mul_of_dvd_right (Nat.minFac_dvd r) _
  rw [h] at hd
  have h1 : t ∣ 1 := (Nat.dvd_add_left (dvd_mul_of_dvd_right
    (ht.dvd_primorial_iff.mpr (by omega : t ≤ q-1)) b)).mp hd
  exact ht.ne_one (Nat.dvd_one.mp h1)

theorem smallChar {N q n : ℕ} (h : N ≡ 1 [MOD primorial (q-1)])
    (hn : 0 < n) (hl : n < q) : jacobiSym N n = 1 := by
  have atp (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : jacobiSym N p = 1 := by
    have le := Nat.le_of_dvd hn hd
    have he := h.of_dvd (hp.dvd_primorial_iff.mpr (by omega))
    have hj := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr he)
    simpa using hj
  rw [← Nat.prod_primeFactorsList hn.ne', jacobiSym.list_prod_right (fun p hp =>
    (Nat.prime_of_mem_primeFactorsList hp).ne_zero)]
  apply List.prod_eq_one
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact atp p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)

theorem signs {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hl : n < p) :
    jacobiSym n p = 1 ∨ jacobiSym n p = -1 := by
  apply jacobiSym.eq_one_or_neg_one
  rw [Int.gcd_natCast_natCast, Nat.gcd_comm]
  exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn hl)

theorem reflect {p n m : ℕ} (h : n + m = p) :
    jacobiSym n p = jacobiSym (-1) p * jacobiSym m p := by
  rw [← jacobiSym.mul_left, neg_one_mul]
  apply jacobiSym.mod_left'
  rw [show (n : ℤ) = -(m : ℤ) + (p : ℤ) by omega, Int.add_emod_right]

theorem half_period_false {q r s : ℕ} (hr : r.Prime) (hs : 0 < s) (h : q + s = r)
    (lo : s+2 < q)
    (period : ∀ n : ℕ, 0 < n → n < q → jacobiSym (↑(n+s)) r = jacobiSym n r) : False := by
  let : Fact r.Prime := ⟨hr⟩
  let P : (ZMod r)[X] := (X + C (s : ZMod r))^(r/2) - X^(r/2)
  let f : Fin (q-1) → ZMod r := fun i => ↑(i.val+1)
  have hi : Function.Injective f := by
    intro i j e
    have he := (ZMod.natCast_eq_natCast_iff (i.val+1) (j.val+1) r).mp e
    apply Fin.ext
    have := he.eq_of_lt_of_lt (by omega) (by omega)
    omega
  have hz (i : Fin (q-1)) : P.eval (f i) = 0 := by
    have e := period (i.val+1) (by omega) (by omega)
    rw [← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym] at e
    have ec := congrArg (fun z : ℤ => (z : ZMod r)) e
    simp only [legendreSym.eq_pow] at ec
    push_cast at ec
    simp only [P, f, eval_sub, eval_pow, eval_add, eval_X, eval_C, Nat.cast_add, Nat.cast_one]
    exact sub_eq_zero.mpr ec
  have deg : P.natDegree < Fintype.card (Fin (q-1)) := by
    rw [Fintype.card_fin]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
    simp only [natDegree_pow, natDegree_X_add_C, natDegree_X, mul_one]
    omega
  have he := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hi hz deg
  have ne : (s : ZMod r) ≠ 0 := by
    intro eh
    have ec := (ZMod.natCast_eq_natCast_iff s 0 r).mp (by simpa using eh)
    have := ec.eq_of_lt_of_lt (by omega) (by omega)
    omega
  have er := congrArg (fun F : (ZMod r)[X] => F.eval 0) he
  simp [P, zero_pow (show r/2 ≠ 0 by omega), ne] at er

theorem char_double (n p : ℕ) :
    jacobiSym (↑(2*n)) p = jacobiSym 2 p * jacobiSym n p := by
  rw [Nat.cast_mul, jacobiSym.mul_left]
  norm_num

theorem odd_agreement_false {q r b : ℕ} (hq : q.Prime) (hr : r.Prime)
    (er : q+2*b=r) (hb : 0 < b) (be : b%2=0) (lo : 2*b+8 < q)
    (agree : ∀ n : ℕ, n%2=1 → n<q → jacobiSym n r = jacobiSym n q) : False := by
  have oq := hq.odd_of_ne_two (by omega)
  have orr := hr.odd_of_ne_two (by omega)
  have qo := Nat.odd_iff.mp oq
  have hneg : jacobiSym (-1) r = jacobiSym (-1) q := by
    rw [jacobiSym.at_neg_one orr, jacobiSym.at_neg_one oq,
        ZMod.χ₄_nat_mod_four r, ZMod.χ₄_nat_mod_four q, show r%4=q%4 by omega]
  have nz : jacobiSym (-1) q ≠ 0 := by
    apply jacobiSym.ne_zero
    simp
  have step (n : ℕ) (hn : n%2=1) (hl : 2*n<q) :
      jacobiSym 2 r * jacobiSym (↑(n+b)) r = jacobiSym 2 q * jacobiSym n q := by
    have e := agree (q-2*n) (by omega) (by omega)
    rw [reflect (p:=r) (m:=2*(n+b)) (by omega), reflect (p:=q) (m:=2*n) (by omega),
      hneg, char_double, char_double] at e
    exact mul_left_cancel₀ nz e
  have two : jacobiSym 2 r = jacobiSym 2 q := by
    obtain ⟨n,hn,hs,hm⟩ : ∃ n : ℕ, n%2=1 ∧ n≤3 ∧ (q-n)%4=2 := by
      by_cases h : q%4=3
      · exact ⟨1,by omega⟩
      · exact ⟨3,by omega⟩
    have h1 := step n hn (by omega)
    have h2 := step (n+b) (by omega) (by omega)
    rw [← agree (n+b) (by omega) (by omega)] at h2
    have h3 : jacobiSym (↑(n+2*b)) r = jacobiSym n q := by
      rw [show n+2*b=n+b+b by omega]
      rcases signs hr (n:=2) (by omega) (by omega) with x|x <;>
        rcases signs hq (n:=2) (by omega) (by omega) with y|y <;>
        norm_num at x y <;> rw [x,y] at h1 h2 <;> linarith
    have ref : jacobiSym (↑(q-n)) r = jacobiSym (↑(q-n)) q := by
      rw [reflect (p:=r) (m:=n+2*b) (by omega), reflect (p:=q) (m:=n) (by omega), hneg,h3]
    rw [show q-n=2*((q-n)/2) by omega, char_double, char_double,
        agree ((q-n)/2) (by omega) (by omega)] at ref
    refine mul_right_cancel₀ ?_ ref
    rcases signs hq (n:=(q-n)/2) (by omega) (by omega) with h|h <;> omega
  have alln (n : ℕ) (hn : 0<n) (hl : n<q) : jacobiSym n r = jacobiSym n q := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases ho : n%2=1
      · exact agree n ho hl
      have hh := ih (n/2) (by omega) (by omega) (by omega)
      rw [show n=2*(n/2) by omega, char_double, char_double, two, hh]
  apply half_period_false hr (by omega : 0 < 2*b) er (by omega)
  intro n hn hl
  have e := alln (q-n) (by omega) (by omega)
  rw [reflect (p:=r) (m:=n+2*b) (by omega), reflect (p:=q) (m:=n) (by omega), hneg] at e
  exact (mul_left_cancel₀ nz e).trans (alln n hn hl).symm

theorem alternating_false {q r b : ℕ} (hr : r.Prime) (er : q+2*b=r)
    (bo : b%2=1) (lo : 2*b+8 < q)
    (alt : ∀ n : ℕ, n%2=1 → n<q → jacobiSym n r = if n%4=3 then -1 else 1) : False := by
  have e : jacobiSym (↑(q-4)) r = jacobiSym (↑(q-8)) r := by
    have := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
    rw [alt _ (by omega) (by omega), alt _ (by omega) (by omega)]
    split_ifs <;> omega
  rw [reflect (p:=r) (m:=2*(b+2)) (by omega), reflect (n:=q-8) (p:=r) (m:=2*(b+4)) (by omega),
      char_double,char_double] at e
  have enz : jacobiSym (-1) r ≠ 0 := jacobiSym.ne_zero (by simp)
  have tn : jacobiSym 2 r ≠ 0 := by
    have h := signs hr (n:=2) (by omega) (by omega)
    norm_num at h
    omega
  have h := mul_left_cancel₀ tn (mul_left_cancel₀ enz e)
  rw [alt _ (by omega) (by omega),alt _ (by omega) (by omega)] at h
  split_ifs at h <;> omega

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem finite_check :
    ∀ q : Fin 64, q.val.Prime → 2 < q.val →
      ∀ b : Fin 64, 2 ≤ b.val → b.val < q.val →
        q.val^(b.val-1)*(q.val+2*b.val) ≠ 1+b.val*primorial (q.val-1) := by
  decide +kernel

theorem height {q b : ℕ} (hq : 64 ≤ q) (hb : 2 ≤ b) (hu : b < q)
    (he : q^(b-1)*(q+2*b) = 1+b*primorial (q-1)) : 2*b+8 < q := by
  have hp := primorial_pos (q-1)
  have heq : q^(b-1)*q < primorial (q-1)*q := by
    have := Nat.mul_le_mul_right (primorial (q-1)) (show b+1 ≤ q by omega)
    rw [add_mul, one_mul] at this
    have hc := Nat.mul_lt_mul_of_pos_left (show q < q+2*b by omega)
      (pow_pos (show 0<q by omega) (b-1))
    rw [mul_comm (primorial (q-1))]
    omega
  have he' := Nat.lt_of_mul_lt_mul_right heq
  have small : 4^(3*(b-1)) < 4^(q-1) := by
    rw [pow_mul]
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (show 4^3 ≤ q by omega) _)
      (he'.trans_le (primorial_le_four_pow _))
  have exp : 3*(b-1) < q-1 := lt_of_not_ge (fun hh =>
    (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<4) hh)) small)
  omega

theorem modfour {q b : ℕ} (hq : 64 ≤ q)
    (he : q^(b-1)*(q+2*b) = 1+b*primorial (q-1)) :
    q^(b-1)*(q+2*b) % 4 = if b%2=0 then 1 else 3 := by
  have h2 := Nat.prime_two.dvd_primorial_iff.mpr (by omega : 2 ≤ q-1)
  have h4 : ¬4 ∣ primorial (q-1) := by
    intro hh
    have := squarefree_primorial (q-1) (2 : ℕ) hh
    norm_num at this
  have hm : primorial (q-1) % 4 = 2 := by omega
  rw [he, Nat.add_mod, Nat.mul_mod, hm]
  split <;> omega

theorem two_exclusion {q b : ℕ} (hq : q.Prime) (hg : 2 < q) (hb : 2 ≤ b) (hu : b < q) :
    arithmeticDerivative (2*q^b) ≠ primorialLog (2*q^b) := by
  intro he
  have eq := two_equation hq (by omega) he
  by_cases sm : q < 64
  · exact finite_check ⟨q,sm⟩ hq hg ⟨b,by omega⟩ hb hu eq
  have lq : 64 ≤ q := by omega
  have hr := reflected_prime hq (by omega) (by omega) hu he
  have lo := height lq hb hu eq
  let N := q^(b-1)*(q+2*b)
  have hm : N % 4 = if b%2=0 then 1 else 3 := modfour lq eq
  have hn : N % 2 = 1 := by split at hm <;> omega
  have loc (m : ℕ) (mo : m%2=1) (ml : m<q) :
      (if m%4=3 ∧ N%4=3 then -(jacobiSym m q ^ (b-1) * jacobiSym m (q+2*b))
       else jacobiSym m q ^ (b-1) * jacobiSym m (q+2*b)) = 1 := by
    have hh : N ≡ 1 [MOD primorial (q-1)] := by
      unfold N
      rw [eq]
      exact Nat.add_modEq_left_iff.mpr (dvd_mul_left _ _)
    have h := smallChar hh (by omega : 0 < m) ml
    rw [← jacobiSym.quadratic_reciprocity_if hn mo] at h
    have hj : jacobiSym m N = jacobiSym m q ^ (b-1) * jacobiSym m (q+2*b) := by
      unfold N
      rw [jacobiSym.mul_right' _ (pow_ne_zero _ hq.ne_zero) hr.ne_zero, jacobiSym.pow_right]
    rw [hj] at h
    simpa [and_comm] using h
  by_cases be : b%2=0
  · rw [if_pos be] at hm
    apply odd_agreement_false hq hr (b:=b) rfl (by omega) be lo
    intro m mo ml
    have h := loc m mo ml
    rw [if_neg (by omega)] at h
    have hsq : jacobiSym m q ^ 2 = 1 := by
      rcases signs hq (n:=m) (by omega) ml with e|e <;> rw [e] <;> norm_num
    rw [show b-1=2*((b-1)/2)+1 by omega, pow_succ, pow_mul, hsq, one_pow, one_mul] at h
    rcases signs hq (n:=m) (by omega) ml with e|e <;> rw [e] at h ⊢ <;> linarith
  · rw [if_neg be] at hm
    apply alternating_false hr (b:=b) (q:=q) rfl (by omega) lo
    intro m mo ml
    have h := loc m mo ml
    have hsq : jacobiSym m q ^ 2 = 1 := by
      rcases signs hq (n:=m) (by omega) ml with e|e <;> rw [e] <;> norm_num
    rw [show b-1=2*((b-1)/2) by omega, pow_mul, hsq, one_pow, one_mul] at h
    split_ifs at h ⊢ <;> omega

/-- The derivative of a nonzero squarefree prefix is a unit modulo it. -/
theorem derivative_coprime {a : ℕ} (ha : Squarefree a) :
    a.Coprime (arithmeticDerivative a) := by
  apply Nat.coprime_of_dvd
  intro p hp hd
  have pm := (Nat.mem_primeFactors_of_ne_zero ha.ne_zero).mpr ⟨hp,hd⟩
  have rest : p ∣ ∑ t ∈ a.primeFactors.erase p, a.factorization t * (a/t) := by
    apply Finset.dvd_sum
    intro t ht
    apply dvd_mul_of_dvd_right
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp ht
    have hz := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hm)
    exact (hp.dvd_mul.mp (show p ∣ a / t * t by rwa [hz])).resolve_right
      (fun h => hne (((Nat.prime_of_mem_primeFactors hm).dvd_iff_eq hp.ne_one).mp h))
  unfold arithmeticDerivative
  rw [← Finset.sum_erase_add _ _ pm, Nat.factorization_eq_one_of_squarefree ha hp hd, one_mul]
  intro d
  have hh : p*p ∣ a := by
    have := mul_dvd_mul_left p ((Nat.dvd_add_right rest).mp d)
    rwa [Nat.mul_div_cancel' hd] at this
  exact hp.ne_one (Nat.isUnit_iff.mp (ha p hh))

/-- Crossed product rules at a common squarefree prefix. -/
theorem prefix_collision {a b c u v : ℕ} (ha : Squarefree a) (hb : b ≠ 0) (hc : c ≠ 0)
    (hlog : primorialLog b ≡ primorialLog c [MOD a])
    (hu : arithmeticDerivative (a*b) = u * primorialLog (a*b))
    (hv : arithmeticDerivative (a*c) = v * primorialLog (a*c)) :
    b*v ≡ c*u [MOD a] := by
  have eqn {d z : ℕ} (hd : d ≠ 0)
      (hz : arithmeticDerivative (a*d) = z * primorialLog (a*d)) :
      arithmeticDerivative a * d ≡ z * (primorialLog a + primorialLog d) [MOD a] := by
    rw [derivative_mul ha.ne_zero hd, log_mul ha.ne_zero hd, mul_comm d] at hz
    rw [← hz]
    exact (Nat.add_mul_mod_self_left _ _ _).symm
  apply Nat.ModEq.cancel_left_of_coprime (derivative_coprime ha).gcd_eq_one
  rw [← mul_assoc, ← mul_assoc]
  refine ((eqn hb hu).mul_right v).trans (Nat.ModEq.trans ?_ ((eqn hc hv).mul_right u).symm)
  rw [mul_right_comm u, mul_right_comm v, mul_comm v u]
  exact (hlog.add_left _).mul_left _

-- Prefix bounds from the GearoidDC extension proof, followed by the new uniqueness theorem.

private theorem product_expansions {a q : ℕ} (ha : Squarefree a) (hq : q.Prime)
    (hmax : ∀ p ∈ a.primeFactors, p < q) :
    arithmeticDerivative (a*q) = q * arithmeticDerivative a + a ∧
      primorialLog (a*q) = primorialLog a + primorial (q-1) := by
  have hn : q ∉ a.primeFactors := fun h => (Nat.lt_irrefl q) (hmax q h)
  have hnd : ¬ q ∣ a := fun h => hn ((Nat.mem_primeFactors_of_ne_zero ha.ne_zero).mpr ⟨hq,h⟩)
  have hs : Squarefree (a*q) :=
    (Nat.squarefree_mul (hq.coprime_iff_not_dvd.mpr hnd).symm).mpr ⟨ha,hq.squarefree⟩
  have hf : (a*q).primeFactors = insert q a.primeFactors := by
    rw [Nat.primeFactors_mul ha.ne_zero hq.ne_zero, hq.primeFactors, Finset.union_comm]
    simp
  have simple {n p : ℕ} (h : Squarefree n) (hm : p ∈ n.primeFactors) :
      n.factorization p = 1 :=
    Nat.factorization_eq_one_of_squarefree h (Nat.prime_of_mem_primeFactors hm)
      (Nat.dvd_of_mem_primeFactors hm)
  have d {n : ℕ} (h : Squarefree n) : arithmeticDerivative n = ∑ p ∈ n.primeFactors, n / p := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [simple h hp, one_mul]
  have l {n : ℕ} (h : Squarefree n) : primorialLog n = ∑ p ∈ n.primeFactors, primorial (p-1) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [simple h hp, one_mul]
  constructor
  · rw [d hs, d ha, hf, Finset.sum_insert hn, Nat.mul_div_cancel _ hq.pos, add_comm,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    rw [mul_comm a q, Nat.mul_div_assoc _ (Nat.dvd_of_mem_primeFactors hp)]
  · rw [l hs, l ha, hf, Finset.sum_insert hn, add_comm]

private theorem squarefree_dvd_primorial {a n : ℕ} (ha : Squarefree a)
    (h : ∀ p ∈ a.primeFactors, p ≤ n) : a ∣ primorial n := by
  calc
    a = ∏ p ∈ a.primeFactors, p := (Nat.prod_primeFactors_of_squarefree ha).symm
    _ ∣ primorial n := by
      apply Finset.prod_dvd_prod_of_subset
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := h p hp; omega),
        Nat.prime_of_mem_primeFactors hp⟩

private theorem derivative_bound {a n : ℕ} (hs : Squarefree a)
    (h : ∀ p ∈ a.primeFactors, p < n) : arithmeticDerivative a ≤ a*n := by
  have hcard : a.primeFactors.card ≤ n := by
    simpa using Finset.card_le_card (show a.primeFactors ⊆ Finset.range n from
      fun p hp => Finset.mem_range.mpr (h p hp))
  calc
    arithmeticDerivative a ≤ ∑ _p ∈ a.primeFactors, a := by
      apply Finset.sum_le_sum
      intro p hp
      rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp), one_mul]
      apply Nat.div_le_self
    _ ≤ a*n := by simpa [mul_comm] using Nat.mul_le_mul_right a hcard

private theorem primorial_exceeds {x : ℕ} (hx : 31 ≤ x) :
    2*x^5 < primorial (x-1) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x ≤ 66
    · calc
        2*x^5 ≤ 2*66^5 := by gcongr
        _ < primorial 30 := by decide
        _ ≤ _ := primorial_mono (by omega)
    let m := (x-1)/2
    have hm : 32 ≤ m := by dsimp [m]; omega
    have hmx : 2*m ≤ x-1 := by dsimp [m]; omega
    have hx2 : x ≤ 2*(m+1) := by dsimp [m]; omega
    obtain ⟨p,hp,hmp,hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
    have hcop := hp.coprime_iff_not_dvd.mpr (fun hd =>
      (not_le.mpr hmp) (hp.dvd_primorial_iff.mp hd))
    have hd := hcop.mul_dvd_of_dvd_of_dvd
      (hp.dvd_primorial_iff.mpr (show p ≤ x-1 by omega))
      (primorial_dvd_primorial (show m ≤ x-1 by omega))
    have hi := ih (m+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hi
    calc
      2*x^5 ≤ 2*(2*(m+1))^5 := by gcongr
      _ = 32*(2*(m+1)^5) := by ring
      _ < 32*primorial m := Nat.mul_lt_mul_of_pos_left hi (by decide)
      _ ≤ p*primorial m := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.le_of_dvd (primorial_pos _) hd

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem tiny_unique : ∀ a ∈ (2310 : ℕ).divisors, ∀ q ∈ Finset.range 31,
    q.Prime → (∀ p ∈ a.primeFactors, p < q) →
    primorialLog a + primorial (q-1) ∣ q * arithmeticDerivative a + a →
    q = if a=1 then 2 else if a=385 then 13 else 5 := by decide +kernel

theorem no_siblings {a q r : ℕ} (ha : Squarefree a)
    (hq : q.Prime) (hr : r.Prime) (hqr : q < r)
    (top : ∀ p ∈ a.primeFactors, p < q)
    (hu : primorialLog (a*q) ∣ arithmeticDerivative (a*q))
    (hv : primorialLog (a*r) ∣ arithmeticDerivative (a*r)) : False := by
  have top' (p) (hp : p ∈ a.primeFactors) := (top p hp).trans hqr
  have az : 0 < a := ha.ne_zero.bot_lt
  obtain ⟨dq,lq⟩ := product_expansions ha hq top
  obtain ⟨dr,lr⟩ := product_expansions ha hr top'
  have aw := squarefree_dvd_primorial ha (n:=q-1) (fun p hp => by have := top p hp; omega)
  have awr := squarefree_dvd_primorial ha (n:=r-1) (fun p hp => by have := top' p hp; omega)
  obtain ⟨u,eu⟩ := hu
  obtain ⟨v,ev⟩ := hv
  rw [mul_comm (primorialLog _)] at eu ev
  have hl : primorialLog q ≡ primorialLog r [MOD a] := by
    have logp {p : ℕ} (hp : p.Prime) : primorialLog p = primorial (p-1) := by
      simp [primorialLog, hp]
    rw [logp hq, logp hr]
    exact aw.modEq_zero_nat.trans awr.zero_modEq_nat
  have co := prefix_collision ha hq.ne_zero hr.ne_zero hl eu ev
  rw [dq,lq] at eu
  rw [dr,lr] at ev
  have pos : 1 ≤ v := by
    by_contra! h
    rw [show v=0 by omega, zero_mul] at ev
    omega
  have gap : q*v < r*u := by
    have step : q*v*(primorialLog a + primorial (q-1)) < r*u*(primorialLog a + primorial (q-1)) := by
      calc
        _ ≤ q*v*(primorialLog a + primorial (r-1)) := Nat.mul_le_mul_left _
            (Nat.add_le_add_left (primorial_mono (by omega)) _)
        _ = q*(r*arithmeticDerivative a+a) := by rw [mul_assoc, ← ev]
        _ < r*(q*arithmeticDerivative a+a) := by
          rw [mul_add,mul_add,mul_left_comm q r]
          exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hqr az) _
        _ = _ := by rw [mul_assoc, ← eu]
    exact Nat.lt_of_mul_lt_mul_right step
  have le : a ≤ r*u := by have := co.add_le_of_lt gap; omega
  have db := derivative_bound ha top
  have w : primorial (q-1) ≤ r*(q^2+1) := by
    apply Nat.le_of_mul_le_mul_left _ az
    calc
      _ ≤ r*u*(primorialLog a + primorial (q-1)) := Nat.mul_le_mul le (by omega)
      _ = r*(q*arithmeticDerivative a+a) := by rw [mul_assoc, ← eu]
      _ ≤ r*(q*(a*q)+a) := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ db) _)
      _ = _ := by ring
  have wa := Nat.le_of_dvd (primorial_pos _) aw
  have wr : primorial (r-1) ≤ a*r^2 := by
    have low := Nat.mul_le_mul_right (primorialLog a+primorial (r-1)) pos
    rw [one_mul, ← ev] at low
    calc
      _ ≤ r*arithmeticDerivative a+a := by omega
      _ ≤ r*(a*q)+a := Nat.add_le_add_right (Nat.mul_le_mul_left _ db) _
      _ = a*(r*q+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)
  have rb : r ≤ 30 := by
    by_contra! h
    apply (not_lt_of_ge (wr.trans (Nat.mul_le_mul_right _ (wa.trans w) |>.trans
      (show r*(q^2+1)*r^2 ≤ 2*r^5 from ?_)))) (primorial_exceeds h)
    have t : q^2+1 ≤ 2*r^2 := by nlinarith
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ t)).trans (by ring_nf; exact le_rfl)
  have qb : q ≤ 16 := by
    by_contra! h
    have x : primorial 16 ≤ primorial (q-1) := primorial_mono (by omega)
    have y : r*(q^2+1) ≤ 30*(29^2+1) := by
      have : q ≤ 29 := by omega
      gcongr
    have z : 30*(29^2+1) < primorial 16 := by decide
    omega
  have cp (p) (hp : p ∈ a.primeFactors) : p ≤ 12 := by
    have ht := top p hp

    have nq : q≠14 ∧ q≠15 ∧ q≠16 := by
      exact ⟨fun e => (by decide : ¬ Nat.Prime 14) (e ▸ hq),
        fun e => (by decide : ¬ Nat.Prime 15) (e ▸ hq),
        fun e => (by decide : ¬ Nat.Prime 16) (e ▸ hq)⟩
    omega
  have sm := squarefree_dvd_primorial ha cp
  rw [show primorial 12 = 2310 by decide] at sm
  have f := tiny_unique a (Nat.mem_divisors.mpr ⟨sm,by decide⟩)
  have x := f q (Finset.mem_range.mpr (by omega)) hq top ⟨u,eu.trans (mul_comm ..)⟩
  have y := f r (Finset.mem_range.mpr (by omega)) hr top' ⟨v,ev.trans (mul_comm ..)⟩
  exact hqr.ne (x.trans y.symm)

/-- Existence transfer only. Given an integral top-prime completion, find
some top-prime completion at equality. No matching of witnesses required. -/
def H1 : Prop := ∀ a : ℕ, 1 < a → Squarefree a →
    (∃ q : ℕ, q.Prime ∧ (∀ p ∈ a.primeFactors, p < q) ∧
      primorialLog a + primorial (q-1) ∣ q * arithmeticDerivative a + a) →
    ∃ r : ℕ, r.Prime ∧ (∀ p ∈ a.primeFactors, p < r) ∧
      r * arithmeticDerivative a + a = primorialLog a + primorial (r-1)

/-- The remaining two-prime equation has odd lower prime and odd top digit. -/
def H2 : Prop := ∀ p q b : ℕ, p.Prime → q.Prime → 2 < p → p < q →
    2 ≤ b → b < q → b % 2 = 1 →
    q^(b-1) * (q+b*p) ≠ primorial (p-1) + b*primorial (q-1)

/-- A composite lower cofactor. Exclude only the equality equation. -/
def H3 : Prop := ∀ a q b : ℕ, 1 < a → ¬a.Prime → q.Prime → 0 < b → b < q →
    (∀ p ∈ a.primeFactors, p < q ∧ a.factorization p < p) →
    (2 ≤ b ∨ ¬ Squarefree a) →
    q^(b-1) * (q * arithmeticDerivative a + b*a) ≠
      primorialLog a + b*primorial (q-1)

theorem transfer (h : H1) {a q : ℕ} (ha : Squarefree a) (ha1 : 1 < a)
    (hq : q.Prime) (top : ∀ p ∈ a.primeFactors, p < q)
    (hd : primorialLog (a*q) ∣ arithmeticDerivative (a*q)) :
    arithmeticDerivative (a*q) = primorialLog (a*q) := by
  obtain ⟨dq,lq⟩ := product_expansions ha hq top
  obtain ⟨r,hr,tr,eq⟩ := h a ha1 ha ⟨q,hq,top,by rwa [← lq,← dq]⟩
  have divr : primorialLog (a*r) ∣ arithmeticDerivative (a*r) := by
    obtain ⟨dr,lr⟩ := product_expansions ha hr tr
    rw [dr,lr,eq]
  rcases lt_trichotomy q r with lt|same|gt
  · exact (no_siblings ha hq hr lt top hd divr).elim
  · rw [dq,lq,same,eq]
  · exact (no_siblings ha hr hq gt tr divr hd).elim

theorem main : H1 → H2 → H3 → OMA.R_oeis_a400171_R2.H2 := by
  intro sf odd composite k hk cap hd rem
  have hk0 : k ≠ 0 := by omega
  have ne := Nat.nonempty_primeFactors.mpr hk
  let q := k.primeFactors.max' ne
  have qm : q ∈ k.primeFactors := Finset.max'_mem _ _
  obtain ⟨qp,qk,_⟩ := Nat.mem_primeFactors.mp qm
  have largest (p : ℕ) (hp : p ∈ k.primeFactors) : p ≤ q := Finset.le_max' _ _ hp
  let b := k.factorization q
  let a := k / q^b
  have pos : 0 < b := qp.factorization_pos_of_dvd hk0 qk
  have small : b < q := lt_of_not_ge (mt (qp.pow_dvd_iff_le_factorization hk0).mpr (cap q qp))
  have a0 : a ≠ 0 := (Nat.ordCompl_pos q hk0).ne'
  have prod : a*q^b = k := Nat.div_mul_cancel (Nat.ordProj_dvd k q)
  have miss : ¬q ∣ a := Nat.not_dvd_ordCompl qp hk0
  have da : a ∣ k := Nat.ordCompl_dvd k q
  have a1 : 1 < a := by
    by_contra! h
    have e : a=1 := Nat.le_antisymm h (Nat.one_le_iff_ne_zero.mpr a0)
    rw [e,one_mul] at prod
    exact rem (Or.inl ((isPrimePow_nat_iff k).mpr ⟨q,b,qp,pos,prod⟩))
  have rest (p : ℕ) (h : p ∈ a.primeFactors) : p < q ∧ a.factorization p < p := by
    have pk := Nat.primeFactors_mono da hk0 h
    have pp := Nat.prime_of_mem_primeFactors h
    have pq : p ≠ q := fun e => miss (e ▸ Nat.dvd_of_mem_primeFactors h)
    have cle := (Nat.factorization_le_iff_dvd a0 hk0).mpr da
    exact ⟨lt_of_le_of_ne (largest p pk) pq, lt_of_le_of_lt (cle p)
      (lt_of_not_ge (mt (pp.pow_dvd_iff_le_factorization hk0).mpr (cap p pp)))⟩
  have join (one : b = 1) (sa : Squarefree a) : Squarefree k := by
    rw [← prod,one,pow_one]
    exact (Nat.squarefree_mul (qp.coprime_iff_not_dvd.mpr miss).symm).mpr ⟨sa,qp.squarefree⟩
  constructor
  · intro one
    have eq : arithmeticDerivative k = primorialLog k := by
      have h := Nat.mul_div_cancel' hd
      rwa [one, mul_one, eq_comm] at h
    have e : arithmeticDerivative (a*q^b) = primorialLog (a*q^b) := by rwa [prod]
    have form := top_equation a0 qp pos e
    by_cases ap : a.Prime
    · by_cases s : b=1
      · exact join s ap.squarefree
      have aq := (rest a (by simp [ap])).1
      by_cases t : a=2
      · rw [t] at e
        exact (two_exclusion qp (by omega) (by omega) small e).elim
      have la : primorialLog a = primorial (a-1) := by simp [primorialLog,ap]
      rw [derivative_prime ap, mul_one, la] at form
      have oddb : b%2=1 := by
        have va := Nat.prime_two.dvd_primorial_iff.mpr (by omega : 2 ≤ a-1)
        have vq := Nat.prime_two.dvd_primorial_iff.mpr (by omega : 2 ≤ q-1)
        have v := Nat.prime_two.dvd_mul.mp (show 2 ∣ q^(b-1)*(q+b*a) by
          rw [form]; exact dvd_add va (dvd_mul_of_dvd_right vq b))
        have no : ¬ 2 ∣ q := fun x => (by omega : q ≠ 2)
          ((qp.dvd_iff_eq (by decide : 2 ≠ 1)).mp x)
        have yes := v.resolve_left (fun x => no (Nat.prime_two.dvd_of_dvd_pow x))
        by_contra! bad
        exact no ((Nat.dvd_add_left (dvd_mul_of_dvd_left (by omega : 2 ∣ b) a)).mp yes)
      exact (odd a q b ap qp (by omega) aq (by omega) small oddb form).elim
    · by_cases s : 2 ≤ b ∨ ¬ Squarefree a
      · exact (composite a q b a1 ap qp pos small rest s form).elim
      push Not at s
      exact join (by omega) s.2
  · intro sk
    have sa := sk.squarefree_of_dvd da
    have eb : b=1 := Nat.factorization_eq_one_of_squarefree sk qp qk
    rw [eb,pow_one] at prod
    have e := transfer sf sa a1 qp (fun p h => (rest p h).1) (by rwa [prod])
    have logpos : 0 < primorialLog (a*q) := by
      rw [(product_expansions sa qp (fun p h => (rest p h).1)).2]
      exact Nat.add_pos_right _ (primorial_pos _)
    rw [← prod,e,Nat.div_self logpos]

end OMA.R_oeis_a400171_R2_H2_R2
