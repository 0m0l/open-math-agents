import OMAReductions.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Pell
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic
/-
A nonfundamental Pell solution with an even square first coordinate is a
pth power of another positive solution for some odd prime p. Its first
coordinate is T_p(a). If T_p(a) is a square, the squarefree part of a is
one or p. Congruences modulo eight restrict the index in both cases.
-/

open Pell Polynomial Polynomial.Chebyshev

namespace OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1_H1_R1

/-- Exclude square values at a positive even square for viable prime indices. -/
def H1 : Prop :=
  ∀ p b x : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 7) → 0 < b → b % 2 = 0 →
    (T ℤ (p : ℤ)).eval ((b : ℤ) ^ 2) ≠ (x : ℤ) ^ 2

/-- At a prime index one modulo four, exclude square values at a positive
even square times the index. -/
def H2 : Prop :=
  ∀ p b x : ℕ, p.Prime → p % 4 = 1 → 0 < b → b % 2 = 0 →
    (T ℤ (p : ℤ)).eval ((p : ℤ) * (b : ℤ) ^ 2) ≠ (x : ℤ) ^ 2

section Proof

private lemma eval_step (a : ℤ) (n : ℕ) :
    (T ℤ ((n+2 : ℕ) : ℤ)).eval a =
      2*a*(T ℤ ((n+1 : ℕ) : ℤ)).eval a - (T ℤ (n : ℤ)).eval a := by
  push_cast
  rw [T_add_two]
  simp

private lemma eval_parity (a : ℤ) (k : ℕ) :
    (T ℤ ((2*k : ℕ) : ℤ)).eval a % 2 = 1 ∧
      (T ℤ ((2*k+1 : ℕ) : ℤ)).eval a % 2 = a % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep (n : ℕ) :
        (T ℤ ((n+2 : ℕ) : ℤ)).eval a % 2 = (T ℤ (n : ℤ)).eval a % 2 := by
      rw [eval_step]
      have hmul : (2*a*(T ℤ ((n+1 : ℕ) : ℤ)).eval a) % 2 = 0 := by
        exact Int.emod_eq_zero_of_dvd ⟨a*(T ℤ ((n+1 : ℕ) : ℤ)).eval a, by ring⟩
      omega
    constructor
    · rw [show 2*(k+1) = 2*k+2 by omega, hstep]
      exact ih.1
    · rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, hstep]
      exact ih.2

private lemma eval_pair (a : ℤ) (k : ℕ) :
    (∃ u : ℤ, (T ℤ ((2*k : ℕ) : ℤ)).eval a = (-1)^k + a^2*u) ∧
    (∃ v : ℤ, (T ℤ ((2*k+1 : ℕ) : ℤ)).eval a =
      a*((-1)^k*(2*(k : ℤ)+1) + a^2*v)) := by
  induction k with
  | zero => exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  | succ k ih =>
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := ih
    let U := 2*((-1)^k*(2*(k : ℤ)+1) + a^2*v) - u
    have he : (T ℤ ((2*(k+1) : ℕ) : ℤ)).eval a = (-1)^(k+1) + a^2*U := by
      rw [show 2*(k+1) = 2*k+2 by omega, eval_step, hu, hv, pow_succ]
      dsimp [U]
      ring
    refine ⟨⟨U, he⟩, ⟨2*U-v, ?_⟩⟩
    have key : (T ℤ ((2*k+1+2 : ℕ) : ℤ)).eval a =
        2*a*(T ℤ ((2*(k+1) : ℕ) : ℤ)).eval a - (T ℤ ((2*k+1 : ℕ) : ℤ)).eval a := by
      rw [eval_step, show 2*k+1+1 = 2*(k+1) by omega]
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega, key, he, hv, pow_succ, pow_succ]
    push_cast
    ring

private lemma pell_trace {d : ℤ} (a : Solution₁ d) (n : ℕ) :
    (a^n).x = (T ℤ (n : ℤ)).eval a.x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k hk hnext =>
    rw [eval_step, ← hk, ← hnext]
    have first : (a^(k+1)).x = (a^k).x*a.x + d*((a^k).y*a.y) := by
      rw [pow_succ, Solution₁.x_mul]
    have hstep : (a^(k+2)).x =
        (a^(k+1)).x*a.x + d*(((a^k).x*a.y + (a^k).y*a.x)*a.y) := by
      rw [pow_succ, Solution₁.x_mul, pow_succ a k, Solution₁.x_mul, Solution₁.y_mul]
    rw [hstep, first]
    linear_combination -(a^k).x * a.prop

private lemma kernel_eq_of_square_mul {a b x : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a*b = x^2) :
    ∃ s u v : ℕ, 0 < u ∧ a = s*u^2 ∧ b = s*v^2 := by
  obtain ⟨s,u,hs,hu,ha',hsf⟩ := Nat.sq_mul_squarefree_of_pos ha
  obtain ⟨t,v,ht,hv,hb',htf⟩ := Nat.sq_mul_squarefree_of_pos hb
  have hsEq : s.factorization = t.factorization := by
    ext q
    have leS := (Nat.squarefree_iff_factorization_le_one hs.ne').mp hsf q
    have leT := (Nat.squarefree_iff_factorization_le_one ht.ne').mp htf q
    have heq := congrArg (fun m : ℕ => m.factorization q) h
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply, ← ha', ← hb',
      Nat.factorization_mul (pow_ne_zero _ hu.ne') hs.ne',
      Nat.factorization_mul (pow_ne_zero _ hv.ne') ht.ne'] at heq
    simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at heq
    omega
  have hst := Nat.dvd_antisymm
    ((Nat.factorization_le_iff_dvd hs.ne' ht.ne').mp hsEq.le)
    ((Nat.factorization_le_iff_dvd ht.ne' hs.ne').mp hsEq.ge)
  subst t
  exact ⟨s,u,v,hu,by rw [← ha', mul_comm],by rw [← hb', mul_comm]⟩

private lemma kernel_eq_one_or_prime {p s u v : ℕ} (hp : p.Prime)
    (k : ℕ) (c : ℤ)
    (h : (s : ℤ)*(v : ℤ)^2 = (-1)^k*(p : ℤ) + ((s : ℤ)*(u : ℤ)^2)^2*c) :
    s = 1 ∨ s = p := by
  have hi : (s : ℤ) ∣ (-1 : ℤ)^k*(p : ℤ) := by
    refine ⟨(v : ℤ)^2 - (s : ℤ)*(u : ℤ)^4*c, ?_⟩
    linear_combination -h
  have hsInt : (s : ℤ) ∣ (p : ℤ) := by
    have hmul := dvd_mul_of_dvd_right hi ((-1 : ℤ)^k)
    rw [← mul_assoc, ← mul_pow] at hmul
    simpa using hmul
  have hsn : s ∣ p := by exact_mod_cast hsInt
  exact (Nat.dvd_prime hp).mp hsn

private lemma int_square_mod8 (a : ℤ) : a^2 % 8 = 0 ∨ a^2 % 8 = 1 ∨ a^2 % 8 = 4 := by
  rw [pow_two, Int.mul_emod]
  have h₀ := Int.emod_nonneg a (by decide : (8 : ℤ) ≠ 0)
  have h₁ := Int.emod_lt_of_pos a (by decide : (0 : ℤ) < 8)
  interval_cases a % 8 <;> norm_num

/-- An even positive base with a square value at an odd prime index is
an even square or the index times an even square. The index is one or
seven modulo eight in the first case, and one modulo four in the second. -/
theorem prime_trace_square {a p x : ℕ} (ha : 0 < a) (hae : a % 2 = 0)
    (hp : p.Prime) (hp2 : p ≠ 2) (hx : 0 < x)
    (h : (T ℤ (p : ℤ)).eval (a : ℤ) = (x : ℤ)^2) :
    (∃ u : ℕ, 0 < u ∧ u % 2 = 0 ∧ a = u^2 ∧ (p % 8 = 1 ∨ p % 8 = 7)) ∨
    (∃ u : ℕ, 0 < u ∧ u % 2 = 0 ∧ a = p*u^2 ∧ p % 4 = 1) := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  let k := p/2
  have hk : p = 2*k+1 := by dsimp [k]; omega
  obtain ⟨c,hc⟩ := (eval_pair (a : ℤ) k).2
  rw [← hk] at hc
  have hpcast : (p : ℤ) = 2*(k : ℤ)+1 := by exact_mod_cast hk
  rw [← hpcast, h] at hc
  let B := (-1 : ℤ)^k*(p : ℤ)+(a : ℤ)^2*c
  have hB : 0 < B := by
    have hx' : (0 : ℤ) < x := by exact_mod_cast hx
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha
    change (x : ℤ)^2 = (a : ℤ)*B at hc
    have ht : (0 : ℤ) < (a : ℤ)*B := hc ▸ sq_pos_of_pos hx'
    exact pos_of_mul_pos_right ht ha'.le
  let b := B.toNat
  have hbcast : (b : ℤ) = B := Int.toNat_of_nonneg hB.le
  have hb : 0 < b := by exact_mod_cast (hbcast.symm ▸ hB)
  have hprod : a*b = x^2 := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [hbcast]
    exact hc.symm
  obtain ⟨s,u,v,hu,has,hbs⟩ := kernel_eq_of_square_mul ha hb hprod
  have hkernel : (s : ℤ)*(v : ℤ)^2 = (-1 : ℤ)^k*(p : ℤ) + ((s : ℤ)*(u : ℤ)^2)^2*c := by
    have hA : (a : ℤ) = (s : ℤ)*(u : ℤ)^2 := by exact_mod_cast has
    have hBs : (b : ℤ) = (s : ℤ)*(v : ℤ)^2 := by exact_mod_cast hbs
    rw [← hA, ← hBs, hbcast]
  have hsplit := kernel_eq_one_or_prime hp k c hkernel
  have he : u % 2 = 0 := by
    have hso : s % 2 = 1 := hsplit.elim (fun e => by simp [e]) (fun e => by simpa [e] using hodd)
    rw [has, Nat.mul_mod, Nat.pow_mod, hso] at hae
    by_contra hu'
    have hu1 : u % 2 = 1 := by omega
    simp [hu1] at hae
  have h8 : (8 : ℤ) ∣ (u : ℤ)^4*c := by
    have hd : (2 : ℤ) ∣ (u : ℤ) := by exact_mod_cast Nat.dvd_iff_mod_eq_zero.mpr he
    obtain ⟨t,ht⟩ := hd
    refine ⟨2*t^4*c, ?_⟩
    rw [ht]
    ring
  have hpz : (p : ℤ)%2 = 1 := by exact_mod_cast hodd
  rcases hsplit with hs1 | hsp
  · refine Or.inl ⟨u,hu,he,by simpa [hs1] using has,?_⟩
    have eq : (v : ℤ)^2 = (-1 : ℤ)^k*(p : ℤ)+(u : ℤ)^4*c := by
      simpa [hs1, ← pow_mul] using hkernel
    have hmod : (v : ℤ)^2 % 8 = ((-1 : ℤ)^k*(p : ℤ)) % 8 := by
      rw [eq, Int.add_emod, Int.emod_eq_zero_of_dvd h8, add_zero, Int.emod_emod]
    have hres := int_square_mod8 (v : ℤ)
    rcases Nat.even_or_odd k with hke | hko
    · left
      rw [hke.neg_one_pow, one_mul] at hmod
      exact_mod_cast (show (p : ℤ) % 8 = 1 by omega)
    · right
      rw [hko.neg_one_pow, neg_one_mul] at hmod
      exact_mod_cast (show (p : ℤ) % 8 = 7 by omega)
  · subst s
    refine Or.inr ⟨u,hu,he,has,?_⟩
    by_contra hp4
    have hkodd : k % 2 = 1 := by omega
    have hsign : (-1 : ℤ)^k = -1 :=
      (Nat.odd_iff.mpr hkodd).neg_one_pow
    have hcancel : (v : ℤ)^2 = -1 + (p : ℤ)*(u : ℤ)^4*c := by
      apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
      rw [hsign] at hkernel
      linear_combination hkernel
    have hd8 : (8 : ℤ) ∣ (p : ℤ)*(u : ℤ)^4*c := by
      rw [mul_assoc]
      exact h8.mul_left _
    have hmod : (v : ℤ)^2 % 8 = 7 := by
      rw [hcancel, Int.add_emod, Int.emod_eq_zero_of_dvd hd8]
      norm_num
    have hres := int_square_mod8 (v : ℤ)
    omega

theorem main : H1 → H2 →
    OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro hS hP x d z hx he hd _ hz h r s hs hPell
  have hD : (0 : ℤ) < d := by exact_mod_cast (show 0 < d by omega)
  have hZ : (0 : ℤ) < z := by exact_mod_cast hz
  have hX : (0 : ℤ) < x := by exact_mod_cast hx
  have hquart : (x : ℤ)^4 = (d : ℤ)*(z : ℤ)^2+1 := by exact_mod_cast h
  let A : Solution₁ (d : ℤ) := Solution₁.mk ((x : ℤ)^2) z (by
    linear_combination hquart)
  have ha₁ : 1 < A.x := by
    change (1 : ℤ) < (x : ℤ)^2
    have hpos : 0 < (d : ℤ)*(z : ℤ)^2 := mul_pos hD (sq_pos_of_pos hZ)
    have hne : (x : ℤ) ≠ 1 := by
      intro e
      rw [e] at hquart
      norm_num at hquart
      omega
    have htwo : 2 ≤ (x : ℤ) := by omega
    nlinarith
  obtain ⟨U,hU⟩ := IsFundamental.exists_of_not_isSquare hD (Solution₁.d_nonsquare_of_one_lt_x ha₁)
  obtain ⟨m,hm⟩ := hU.eq_pow_of_nonneg (show 0 < A.x by omega) (show 0 ≤ (z : ℤ) from hZ.le)
  have haMod : A.x % 2 = 0 := by
    change ((x : ℤ)^2) % 2 = 0
    have hdvd : (2 : ℤ) ∣ (x : ℤ) := by
      exact_mod_cast Nat.dvd_iff_mod_eq_zero.mpr he
    exact Int.emod_eq_zero_of_dvd (dvd_pow hdvd (by decide))
  have hmOdd : m % 2 = 1 := by
    by_contra hm'
    have eq : m = 2*(m/2) := by omega
    apply (show (0:ℤ) ≠ 1 by decide)
    calc
      0 = A.x % 2 := haMod.symm
      _ = 1 := by rw [hm, pell_trace, eq]; exact (eval_parity _ _).1
  have hmOne : m = 1 := by
    by_contra hn
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨k,hk⟩ := hpd
    have hp2 : p ≠ 2 := by intro e; subst p; omega
    let B := U^k
    have hB : 0 < B.x := Solution₁.x_pow_pos hU.x_pos k
    let a := B.x.toNat
    have ha : (a : ℤ) = B.x := Int.toNat_of_nonneg hB.le
    have hapos : 0 < a := by exact_mod_cast (ha.symm ▸ hB)
    have heq : A = B^p := by
      rw [hm,hk,mul_comm,pow_mul]
    have htrace := pell_trace B p
    have hae : a % 2 = 0 := by
      have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
      have heq' : p = 2*(p/2)+1 := by omega
      have heven := (eval_parity B.x (p/2)).2
      rw [← heq', ← htrace, ← heq, haMod, ← ha] at heven
      exact_mod_cast heven.symm
    have hsq : (T ℤ (p : ℤ)).eval (a : ℤ) = (x : ℤ)^2 := by
      rw [ha, ← htrace, ← heq]
      rfl
    rcases prime_trace_square hapos hae hp hp2 hx hsq with
      ⟨u,hu,he,eq,h8⟩ | ⟨u,hu,he,eq,h4⟩
    · have e : (a : ℤ) = (u : ℤ)^2 := by exact_mod_cast eq
      exact hS p u x hp h8 hu he (e ▸ hsq)
    · have e : (a : ℤ) = (p : ℤ)*(u : ℤ)^2 := by exact_mod_cast eq
      exact hP p u x hp h4 hu he (e ▸ hsq)
  have hA : A = U := by simpa [hmOne] using hm
  have hr : 1 < (r : ℤ) := by
    have hs' : (0 : ℤ) < s := by exact_mod_cast hs
    have eq : (r : ℤ)^2 = (d : ℤ)*(s : ℤ)^2+1 := by exact_mod_cast hPell
    have ht : (0 : ℤ) < (d : ℤ)*(s : ℤ)^2 := mul_pos hD (sq_pos_of_pos hs')
    by_contra! hn
    have h0 : (0 : ℤ) ≤ r := by positivity
    interval_cases (r : ℤ) <;> norm_num at eq <;> omega
  let V : Solution₁ (d : ℤ) := Solution₁.mk r s (by exact_mod_cast
    (show (r : ℤ)^2 - (d : ℤ)*(s : ℤ)^2 = 1 by
      have eq : (r : ℤ)^2 = (d : ℤ)*(s : ℤ)^2+1 := by exact_mod_cast hPell
      omega))
  have hmin := hU.2.2 (show 1 < V.x from hr)
  rw [← hA] at hmin
  change (x : ℤ)^2 ≤ (r : ℤ) at hmin
  exact_mod_cast hmin

end Proof

end OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1_H1_R1
namespace Sol_0
/-
Credit: @Dominik-O22

Elementary proof that `T_n(a)` is not a square for `4 ∣ a`, `n > 1`, `n` coprime to 6. The even square
case `a = b ^ 2` is part of Ljunggren's 1942 theorem on `x ^ 4 - D y ^ 2 = 1`.

Write `n = ε + 3 ^ c * q` with `ε = ±1`, `c ≥ 1`, `3 ∤ q`, and put `k = 3 ^ c`, `M = 2 T_k(a) + 1`. Modulo `M`
the sequence `T` has period `3k`, so `T_n ≡ T_{k+1}` or `T_{k-1}`. Let `V_r` be the integers with
`T_{2r+1} = (a + 1) V_r ^ 2 - 1` and `k = 2r + 1`. Then `T_{k±1} ≡ -(a + 1) V_r V_{r∓1} (mod M)`, and quadratic
reciprocity with `D = 4 a ^ 2 - 3` evaluates the Jacobi symbol to `-1` for `k ≡ 3, 9 (mod 24)`,
which every `3 ^ c` satisfies.
-/

open Polynomial Polynomial.Chebyshev

namespace SqCheb

/-- `T_n(a)`. -/
noncomputable def tr (a n : ℤ) : ℤ := (T ℤ n).eval a

lemma tr_zero (a : ℤ) : tr a 0 = 1 := by simp [tr]
lemma tr_one (a : ℤ) : tr a 1 = a := by simp [tr]
lemma tr_neg (a n : ℤ) : tr a (-n) = tr a n := by simp [tr, T_neg]
lemma tr_product (a m n : ℤ) : 2 * tr a m * tr a n = tr a (m + n) + tr a (m - n) := by
  simpa [tr] using congrArg (Polynomial.eval a) (T_mul_T ℤ m n)
lemma tr_step (a n : ℤ) : tr a (n + 2) = 2 * a * tr a (n + 1) - tr a n := by
  have := tr_product a (n + 1) 1
  rw [tr_one, show n + 1 + 1 = n + 2 by ring, show n + 1 - 1 = n by ring] at this
  linarith

/-- Coordinates of the odd powers of `√((a+1)/2) + √((a-1)/2)`, `a = d + 1`. -/
def VW (d : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | r + 1 => ((d + 1) * (VW d r).1 + d * (VW d r).2, (d + 2) * (VW d r).1 + (d + 1) * (VW d r).2)

def V (d r : ℕ) : ℕ := (VW d r).1
def W (d r : ℕ) : ℕ := (VW d r).2

lemma V_succ (d r : ℕ) : V d (r + 1) = (d + 1) * V d r + d * W d r := rfl
lemma W_succ (d r : ℕ) : W d (r + 1) = (d + 2) * V d r + (d + 1) * W d r := rfl
lemma V_zero (d : ℕ) : V d 0 = 1 := rfl
lemma W_zero (d : ℕ) : W d 0 = 1 := rfl

lemma V_pos (d r : ℕ) : 0 < V d r := by
  induction r with
  | zero => simp [V_zero]
  | succ r ih => rw [V_succ]; positivity

lemma V_add_two (d r : ℕ) : (V d (r + 2) : ℤ) = 2 * (d + 1) * V d (r + 1) - V d r := by
  rw [V_succ d (r + 1), W_succ, V_succ]; push_cast; ring

lemma norm_eq (d r : ℕ) : ((d : ℤ) + 2) * V d r ^ 2 - d * W d r ^ 2 = 2 := by
  induction r with
  | zero => simp [V_zero, W_zero]
  | succ r ih => rw [V_succ, W_succ]; push_cast; linear_combination ih

lemma tr_odd (d r : ℕ) :
    tr (d + 1) (2 * r + 1) = (d + 2) * V d r ^ 2 - 1 ∧
    tr (d + 1) (2 * r + 2) = (d + 1) * tr (d + 1) (2 * r + 1) + d * (d + 2) * V d r * W d r := by
  induction r with
  | zero =>
    have h := tr_step (d + 1) 0
    simp only [zero_add, tr_zero, tr_one] at h
    simp only [Nat.cast_zero, mul_zero, zero_add, V_zero, W_zero, tr_one, h]
    push_cast; constructor <;> ring
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih
    have s1 := tr_step (d + 1) (2 * r + 1)
    have s2 := tr_step (d + 1) (2 * r + 2)
    rw [show (2 * r + 1 + 2 : ℤ) = 2 * r + 3 by ring, show (2 * r + 1 + 1 : ℤ) = 2 * r + 2 by ring] at s1
    rw [show (2 * r + 2 + 2 : ℤ) = 2 * r + 4 by ring, show (2 * r + 2 + 1 : ℤ) = 2 * r + 3 by ring] at s2
    have hn := norm_eq d r
    push_cast
    rw [show (2 * ((r : ℤ) + 1) + 1) = 2 * r + 3 by ring, show (2 * ((r : ℤ) + 1) + 2) = 2 * r + 4 by ring]
    rw [V_succ, W_succ]
    push_cast
    constructor
    · rw [s1, h2, h1]; linear_combination ((d : ℤ) * (d + 2)) * hn
    · rw [s2, s1, h2, h1]; linear_combination ((d : ℤ) * (d + 2) * 2 * (d + 1) - d * (d + 2) * (d + 1)) * hn

/-- Modulo `2 T_k + 1` the sequence `T` has period `3k`. -/
lemma period (a k i : ℤ) : 2 * tr a k + 1 ∣ tr a (i + 3 * k) - tr a i := by
  have h1 := tr_product a (i + k) k
  have h2 := tr_product a (i + 2 * k) k
  rw [show i + k + k = i + 2 * k by ring, show i + k - k = i by ring] at h1
  rw [show i + 2 * k + k = i + 3 * k by ring, show i + 2 * k - k = i + k by ring] at h2
  exact ⟨tr a (i + 2 * k) - tr a (i + k), by linear_combination (-1 : ℤ) * h2 + h1⟩

lemma period_mul (a k i : ℤ) (j : ℤ) : 2 * tr a k + 1 ∣ tr a (i + 3 * k * j) - tr a i := by
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih =>
    have := period a k (i + 3 * k * j)
    rw [show i + 3 * k * j + 3 * k = i + 3 * k * (j + 1) by ring] at this
    simpa using dvd_add this ih
  | pred j ih =>
    have := period a k (i + 3 * k * (-j - 1))
    rw [show i + 3 * k * (-j - 1) + 3 * k = i + 3 * k * (-j) by ring] at this
    have := dvd_sub ih this
    simpa using this

/-- `V` modulo 8 has period four. -/
lemma V_mod_eight {d : ℕ} (hd : d % 4 = 3) (r : ℕ) :
    (V d (4 * r) % 8 = 1 ∧ V d (4 * r + 1) % 8 = 7) ∧
    (V d (4 * r + 2) % 8 = 7 ∧ V d (4 * r + 3) % 8 = 1) := by
  have step : ∀ s x y, V d s % 8 = x → V d (s + 1) % 8 = y → ((V d (s + 2) + V d s : ℕ) : ℤ) =
      2 * (d + 1) * V d (s + 1) := by
    intro s x y _ _; push_cast; linarith [V_add_two d s]
  have next : ∀ s, (V d (s + 2) + V d s) % 8 = 0 := by
    intro s
    obtain ⟨q, hq⟩ : ∃ q, d + 1 = 4 * q := ⟨(d + 1) / 4, by omega⟩
    have h := V_add_two d s
    have h' : V d (s + 2) + V d s = 2 * (d + 1) * V d (s + 1) := by zify; linarith
    rw [h', hq, show 2 * (4 * q) * V d (s + 1) = 8 * (q * V d (s + 1)) by ring]; omega
  induction r with
  | zero =>
    have e0 : V d 0 = 1 := rfl
    have e1 : V d 1 = 2 * d + 1 := by rw [V_succ, V_zero, W_zero]; ring
    have := next 0; have := next 1
    norm_num at *; omega
  | succ r ih =>
    have := next (4 * r + 2); have := next (4 * r + 3); have := next (4 * r + 4); have := next (4 * r + 5)
    rw [show 4 * (r + 1) = 4 * r + 4 by ring]
    simp only [Nat.add_assoc] at *
    norm_num at *; omega

lemma V_mod_d (d r : ℕ) : V d r ≡ 1 [MOD d] := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [V_succ, show (d + 1) * V d r + d * W d r = V d r + d * (V d r + W d r) by ring]
    exact (Nat.add_mul_mod_self_left _ _ _).trans ih

/-- `V` modulo `D = 4a² - 3`: antiperiod six. -/
lemma V_mod_D (d r : ℕ) : ((4 * d ^ 2 + 8 * d + 1 : ℕ) : ℤ) ∣ V d (r + 6) + V d r := by
  have h := fun i => V_add_two d (r + i)
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  simp only [Nat.add_assoc] at *
  norm_num at *
  refine ⟨2 * (d + 1) * (4 * (d + 1) ^ 2 - 1) * V d (r + 1) - 4 * (d + 1) ^ 2 * V d r, ?_⟩
  rw [h4, h3, h2, h1, h0]; ring

lemma V_mod_D_mul (d r j : ℕ) : ((4 * d ^ 2 + 8 * d + 1 : ℕ) : ℤ) ∣ V d (12 * j + r) - V d r := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := V_mod_D d (12 * j + r); have h2 := V_mod_D d (12 * j + r + 6)
    rw [show 12 * j + r + 6 + 6 = 12 * (j + 1) + r by ring] at h2
    have := dvd_add (dvd_sub h2 h1) ih
    have e : (V d (12 * (j + 1) + r) - V d r : ℤ) = (V d (12 * (j + 1) + r) + V d (12 * j + r + 6)) - (V d (12 * j + r + 6) + V d (12 * j + r)) + (V d (12 * j + r) - V d r) := by ring
    rw [e]; exact this

lemma V_prev (d r : ℕ) : (V d r : ℤ) = (d + 1) * V d (r + 1) - d * W d (r + 1) := by
  rw [V_succ, W_succ]; push_cast; ring

lemma V_mul (d r : ℕ) : (V d (r + 2) : ℤ) * V d r =
    (4 * d ^ 2 + 8 * d + 1) * V d (r + 1) ^ 2 - 2 * d * (2 * (d + 2) * V d (r + 1) ^ 2 - 1) := by
  rw [V_prev d r, V_succ d (r + 1)]
  push_cast
  linear_combination (d : ℤ) * norm_eq d (r + 1)

lemma V_coprime (d r : ℕ) : Nat.Coprime (V d (r + 1)) (V d r) := by
  induction r with
  | zero => simp [V_zero]
  | succ r ih =>
    have h : V d (r + 2) + V d r = 2 * (d + 1) * V d (r + 1) := by zify; linarith [V_add_two d r]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd' fun p _ hp1 hp2 => ?_)
    have : p ∣ V d r := (Nat.dvd_add_right hp2).mp (h ▸ hp1.mul_left _)
    exact ih ▸ Nat.dvd_gcd hp1 this

/-- The Jacobi symbol computation, with everything the sequences contribute as hypotheses. -/
lemma core {d v G : ℕ} {x : ℤ} {ε : ℤ} (hd : d % 4 = 3) (hv : v % 2 = 1) (hG : G % 8 = 1 ∨ G % 8 = 7)
    (hcop : Nat.Coprime v G) (hGd : G ≡ 1 [MOD d])
    (hrel : (G : ℤ) ∣ 2 * d * (2 * (d + 2) * v ^ 2 - 1) - (4 * d ^ 2 + 8 * d + 1) * v ^ 2)
    (hx : (2 * (d + 2) * v ^ 2 - 1 : ℤ) ∣ x + (d + 2) * v * G)
    (hD : jacobiSym G (4 * d ^ 2 + 8 * d + 1) = ε)
    (hsign : (ZMod.χ₄ v : ℤ) * ZMod.χ₄ G * ε = -1) :
    jacobiSym x (2 * (d + 2) * v ^ 2 - 1) = -1 := by
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = 2 * (d + 2) * v ^ 2 := by
    refine ⟨2 * (d + 2) * v ^ 2 - 1, ?_⟩
    have : 0 < v := by omega
    have : 0 < 2 * (d + 2) * v ^ 2 := by positivity
    omega
  have hmZ : (m : ℤ) = 2 * (d + 2) * v ^ 2 - 1 := by
    have : ((m + 1 : ℕ) : ℤ) = ((2 * (d + 2) * v ^ 2 : ℕ) : ℤ) := by rw [hm]
    push_cast at this; linarith
  have hmN : 2 * (d + 2) * v ^ 2 - 1 = m := by omega
  rw [hmN]
  rw [← hmZ] at hx hrel
  have hm8 : m % 8 = 1 := by
    have hv8 : v ^ 2 % 8 = 1 := by
      have : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
      rcases this with h | h | h | h <;> simp [Nat.pow_mod, h]
    have : (m + 1) % 8 = 2 := by
      rw [hm, Nat.mul_mod, hv8]; omega
    omega
  have hmo : Odd m := Nat.odd_iff.mpr (by omega)
  have hGo : Odd G := Nat.odd_iff.mpr (by omega)
  have hvo : Odd v := Nat.odd_iff.mpr hv
  have hdo : Odd d := Nat.odd_iff.mpr (by omega)
  have neg1 : jacobiSym (-1) m = 1 := by
    rw [jacobiSym.at_neg_one hmo, ZMod.χ₄_nat_one_mod_four (by omega)]
  have e1 : jacobiSym x m = jacobiSym (-1) m * jacobiSym (d + 2 : ℕ) m * jacobiSym v m * jacobiSym G m := by
    rw [← jacobiSym.mul_left, ← jacobiSym.mul_left, ← jacobiSym.mul_left]
    apply jacobiSym.mod_left'
    apply Int.ModEq.symm
    refine (Int.modEq_iff_dvd).mpr ?_
    convert hx using 1; push_cast; ring
  have cong : ∀ q : ℕ, q ∣ m + 1 → jacobiSym (m : ℤ) q = jacobiSym (-1) q := by
    intro q hq
    apply jacobiSym.mod_left'
    apply Int.ModEq.symm
    refine (Int.modEq_iff_dvd).mpr ?_
    have := Int.natCast_dvd_natCast.mpr hq
    push_cast at this; simpa using this
  have e2 : jacobiSym (d + 2 : ℕ) m = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) (by omega),
      cong _ (hm ▸ ⟨2 * v ^ 2, by ring⟩), jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₄_nat_one_mod_four (by omega)]
  have e3 : jacobiSym v m = ZMod.χ₄ v := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hvo (by omega),
      cong _ (hm ▸ ⟨2 * (d + 2) * v, by ring⟩), jacobiSym.at_neg_one hvo]
  have e4 : jacobiSym G m = jacobiSym m G :=
    jacobiSym.quadratic_reciprocity_one_mod_four' hGo (by omega)
  have two : jacobiSym 2 G = 1 := by
    rw [jacobiSym.at_two hGo, ZMod.χ₈_nat_eq_if_mod_eight]
    rcases hG with h | h <;> simp [h] <;> omega
  have dG : jacobiSym d G = ZMod.χ₄ G := by
    have hone : jacobiSym (G : ℤ) d = 1 := by
      have : jacobiSym (G : ℤ) d = jacobiSym 1 d := by
        apply jacobiSym.mod_left'
        exact_mod_cast (Int.natCast_modEq_iff.mpr hGd)
      rw [this, jacobiSym.one_left]
    rcases hG with h | h
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four' hdo (by omega), hone,
        ZMod.χ₄_nat_one_mod_four (by omega)]
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four hd (by omega), hone,
        ZMod.χ₄_nat_three_mod_four (by omega)]
  have e5 : jacobiSym 2 G * jacobiSym d G * jacobiSym m G =
      jacobiSym (4 * d ^ 2 + 8 * d + 1 : ℕ) G * jacobiSym (v ^ 2 : ℤ) G := by
    rw [← jacobiSym.mul_left, ← jacobiSym.mul_left, ← jacobiSym.mul_left]
    apply jacobiSym.mod_left'
    refine (Int.modEq_iff_dvd).mpr ?_
    have e : ((4 * d ^ 2 + 8 * d + 1 : ℕ) : ℤ) * (v : ℤ) ^ 2 - 2 * d * m = -(2 * d * m - (4 * d ^ 2 + 8 * d + 1) * v ^ 2) := by push_cast; ring
    rw [e]; exact (dvd_neg).mpr hrel
  have sqv : jacobiSym (v ^ 2 : ℤ) G = 1 := jacobiSym.sq_one' (by simpa using hcop)
  have DG : jacobiSym (4 * d ^ 2 + 8 * d + 1 : ℕ) G = ε := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hGo]
    exact_mod_cast hD
  have hG4 : (ZMod.χ₄ G : ℤ) * ZMod.χ₄ G = 1 := by
    rcases hG with h | h
    · rw [ZMod.χ₄_nat_one_mod_four (by omega)]; rfl
    · rw [ZMod.χ₄_nat_three_mod_four (by omega)]; rfl
  rw [e1, neg1, e2, e3, e4]
  rw [two, dG, sqv, DG] at e5
  have : jacobiSym m G = ZMod.χ₄ G * ε := by
    calc jacobiSym m G = (ZMod.χ₄ G * ZMod.χ₄ G) * jacobiSym m G := by rw [hG4, one_mul]
      _ = ZMod.χ₄ G * ε := by linear_combination (ZMod.χ₄ G : ℤ) * e5
  rw [this]; linear_combination hsign

lemma V_values (d : ℕ) : V d 0 = 1 ∧ V d 1 = 2 * d + 1 ∧
    (V d 2 : ℤ) = 4 * d ^ 2 + 6 * d + 1 ∧
    (V d 3 : ℤ) = 2 * (d + 1) * (4 * d ^ 2 + 6 * d + 1) - (2 * d + 1) ∧
    (V d 5 : ℤ) = 2 * (d + 1) * V d 4 - V d 3 ∧ (V d 4 : ℤ) = 2 * (d + 1) * V d 3 - V d 2 := by
  have e1 : V d 1 = 2 * d + 1 := by rw [V_succ, V_zero, W_zero]; ring
  have h0 := V_add_two d 0; have h1 := V_add_two d 1; have h2 := V_add_two d 2; have h3 := V_add_two d 3
  norm_num at h0 h1 h2 h3
  rw [e1, V_zero] at h0
  push_cast at h0
  refine ⟨V_zero d, e1, by rw [h0]; ring, ?_, h3, h2⟩
  rw [h1, h0, e1]; push_cast; ring

/-- The symbols `(V_s | D)` at the four residues needed. -/
lemma V_symbol_D {d : ℕ} (hd : d % 4 = 3) (j : ℕ) :
    jacobiSym (V d (12 * j)) (4 * d ^ 2 + 8 * d + 1) = 1 ∧
    jacobiSym (V d (12 * j + 2)) (4 * d ^ 2 + 8 * d + 1) = -1 ∧
    jacobiSym (V d (12 * j + 3)) (4 * d ^ 2 + 8 * d + 1) = -1 ∧
    jacobiSym (V d (12 * j + 5)) (4 * d ^ 2 + 8 * d + 1) = 1 := by
  obtain ⟨v0, v1, v2, v3, v5, v4⟩ := V_values d
  have hD8 : (4 * d ^ 2 + 8 * d + 1) % 8 = 5 := by
    have : d ^ 2 % 2 = 1 := by rw [Nat.pow_mod]; simp [show d % 2 = 1 by omega]
    omega
  have hDo : Odd (4 * d ^ 2 + 8 * d + 1) := Nat.odd_iff.mpr (by omega)
  have neg1 : jacobiSym (-1) (4 * d ^ 2 + 8 * d + 1) = 1 := by
    rw [jacobiSym.at_neg_one hDo, ZMod.χ₄_nat_one_mod_four (by omega)]
  have two : jacobiSym 2 (4 * d ^ 2 + 8 * d + 1) = -1 := by
    rw [jacobiSym.at_two hDo, ZMod.χ₈_nat_eq_if_mod_eight]; simp [hD8]; omega
  have dD : jacobiSym d (4 * d ^ 2 + 8 * d + 1) = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) (by omega)]
    have : jacobiSym ((4 * d ^ 2 + 8 * d + 1 : ℕ) : ℤ) d = jacobiSym 1 d := by
      apply jacobiSym.mod_left'
      refine (Int.modEq_iff_dvd).mpr ⟨-(4 * d + 8), by push_cast; ring⟩
    rw [this, jacobiSym.one_left]
  have key : ∀ (s : ℕ) (y : ℤ), ((4 * d ^ 2 + 8 * d + 1 : ℕ) : ℤ) ∣ V d s - y →
      jacobiSym (V d (12 * j + s)) (4 * d ^ 2 + 8 * d + 1) = jacobiSym y (4 * d ^ 2 + 8 * d + 1) := by
    intro s y hy
    apply jacobiSym.mod_left'
    apply Int.ModEq.symm
    refine (Int.modEq_iff_dvd).mpr ?_
    have e : (V d (12 * j + s) : ℤ) - y = (V d (12 * j + s) - V d s) + (V d s - y) := by ring
    rw [e]; exact dvd_add (V_mod_D_mul d s j) hy
  have m2d : jacobiSym (-1 * 2 * d) (4 * d ^ 2 + 8 * d + 1) = -1 := by
    rw [jacobiSym.mul_left, jacobiSym.mul_left, neg1, two, dD]; rfl
  have p2d : jacobiSym (2 * d) (4 * d ^ 2 + 8 * d + 1) = -1 := by
    rw [jacobiSym.mul_left, two, dD]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 12 * j = 12 * j + 0 by ring, key 0 1 (by rw [v0]; simp), jacobiSym.one_left]
  · rw [key 2 _ ?_, m2d]
    exact ⟨1, by rw [v2]; push_cast; ring⟩
  · rw [key 3 _ ?_, p2d]
    exact ⟨2 * d + 1, by rw [v3]; push_cast; ring⟩
  · rw [key 5 (-1) ?_, neg1]
    exact ⟨2 * (d + 1) * (4 * d ^ 2 + 6 * d + 1), by rw [v5, v4, v3, v2]; push_cast; ring⟩

/-- `T_{k±1}(a)` is a nonresidue modulo `2 T_k(a) + 1` for `k ≡ 3, 9 (mod 24)`. -/
lemma symbol {d r : ℕ} (hd : d % 4 = 3) (hr : r % 12 = 1 ∨ r % 12 = 4) :
    jacobiSym (tr (d + 1) (2 * r + 2)) (2 * (d + 2) * V d r ^ 2 - 1) = -1 ∧
    jacobiSym (tr (d + 1) (2 * r)) (2 * (d + 2) * V d r ^ 2 - 1) = -1 := by
  obtain ⟨R, rfl⟩ : ∃ R, r = R + 1 := ⟨r - 1, by omega⟩
  obtain ⟨ht, ht2⟩ := tr_odd d (R + 1)
  have hstep := tr_step (d + 1) (2 * (R + 1 : ℕ))
  have hprev := V_prev d R
  have hnext : (V d (R + 2) : ℤ) = (d + 1) * V d (R + 1) + d * W d (R + 1) := by
    rw [V_succ d (R + 1)]; push_cast; ring
  have hmul := V_mul d R
  have hcop := V_coprime d R
  have hcop' := V_coprime d (R + 1)
  -- the two divisibility facts
  have dplus : (2 * (d + 2) * (V d (R + 1) : ℤ) ^ 2 - 1) ∣
      tr (d + 1) (2 * (R + 1 : ℕ) + 2) + (d + 2) * V d (R + 1) * V d R :=
    ⟨d + 1, by rw [ht2, ht, hprev]; ring⟩
  have dminus : (2 * (d + 2) * (V d (R + 1) : ℤ) ^ 2 - 1) ∣
      tr (d + 1) (2 * (R + 1 : ℕ)) + (d + 2) * V d (R + 1) * V d (R + 2) :=
    ⟨d + 1, by
      have : tr (d + 1) (2 * (R + 1 : ℕ)) = 2 * (d + 1) * tr (d + 1) (2 * (R + 1 : ℕ) + 1) -
        tr (d + 1) (2 * (R + 1 : ℕ) + 2) := by linarith
      rw [this, ht2, ht, hnext]; ring⟩
  have rel1 : (V d R : ℤ) ∣ 2 * d * (2 * (d + 2) * (V d (R + 1) : ℤ) ^ 2 - 1) -
      (4 * d ^ 2 + 8 * d + 1) * (V d (R + 1) : ℤ) ^ 2 := ⟨-V d (R + 2), by linarith⟩
  have rel2 : (V d (R + 2) : ℤ) ∣ 2 * d * (2 * (d + 2) * (V d (R + 1) : ℤ) ^ 2 - 1) -
      (4 * d ^ 2 + 8 * d + 1) * (V d (R + 1) : ℤ) ^ 2 := ⟨-V d R, by linarith⟩
  rcases hr with hr | hr
  · obtain ⟨j, rfl⟩ : ∃ j, R = 12 * j := ⟨R / 12, by omega⟩
    obtain ⟨s0, s2, s3, s5⟩ := V_symbol_D hd j
    obtain ⟨⟨m0, m1⟩, m2, m3⟩ := V_mod_eight hd (3 * j)
    rw [show 4 * (3 * j) = 12 * j by ring] at m0 m1 m2 m3
    constructor
    · refine core hd (by omega) (Or.inl m0) hcop (V_mod_d d _) rel1 dplus s0 ?_
      rw [ZMod.χ₄_nat_three_mod_four (by omega), ZMod.χ₄_nat_one_mod_four (by omega)]; rfl
    · refine core hd (by omega) (Or.inr m2) hcop'.symm (V_mod_d d _) rel2 dminus s2 ?_
      rw [ZMod.χ₄_nat_three_mod_four (by omega), ZMod.χ₄_nat_three_mod_four (by omega)]; rfl
  · obtain ⟨j, rfl⟩ : ∃ j, R = 12 * j + 3 := ⟨R / 12, by omega⟩
    obtain ⟨s0, s2, s3, s5⟩ := V_symbol_D hd j
    obtain ⟨⟨m0, m1⟩, m2, m3⟩ := V_mod_eight hd (3 * j)
    obtain ⟨⟨m4, m5⟩, m6, m7⟩ := V_mod_eight hd (3 * j + 1)
    rw [show 4 * (3 * j) = 12 * j by ring] at m0 m1 m2 m3
    rw [show 4 * (3 * j + 1) = 12 * j + 3 + 1 by ring] at m4 m5 m6 m7
    constructor
    · refine core hd (by omega) (Or.inl m3) hcop (V_mod_d d _) rel1 dplus s3 ?_
      rw [ZMod.χ₄_nat_one_mod_four (by omega), ZMod.χ₄_nat_one_mod_four (by omega)]; rfl
    · refine core hd (by omega) (Or.inr m5) hcop'.symm (V_mod_d d _) rel2 dminus s5 ?_
      rw [ZMod.χ₄_nat_one_mod_four (by omega), ZMod.χ₄_nat_three_mod_four (by omega)]; rfl

lemma three_pow_mod (c : ℕ) (hc : 0 < c) : 3 ^ c % 24 = 3 ∨ 3 ^ c % 24 = 9 := by
  induction c with
  | zero => omega
  | succ c ih =>
    rcases Nat.eq_zero_or_pos c with rfl | h
    · simp
    · rw [pow_succ]; have := ih h; omega

theorem tr_not_square {d n : ℕ} (hd : d % 4 = 3) (hn1 : 1 < n) (hn2 : n % 2 = 1) (hn3 : n % 3 ≠ 0)
    (x : ℤ) : tr (d + 1) n ≠ x ^ 2 := by
  intro hx
  -- `n = ε + 3 ^ c * q` with `ε = ±1`, `c ≥ 1`, `3 ∤ q`
  obtain ⟨ε, N, hε, hN, hN0, hN3⟩ : ∃ (ε : ℤ) (N : ℕ), (ε = 1 ∨ ε = -1) ∧ (n : ℤ) = ε + N ∧ N ≠ 0 ∧ 3 ∣ N := by
    have : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with h | h
    · exact ⟨1, n - 1, Or.inl rfl, by omega, by omega, by omega⟩
    · exact ⟨-1, n + 1, Or.inr rfl, by omega, by omega, by omega⟩
  obtain ⟨c, q, hq, hNq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 3 (by norm_num)
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · simp at hNq; omega
    · exact h
  have hk := three_pow_mod c hc
  obtain ⟨r, hr⟩ : ∃ r, 3 ^ c = 2 * r + 1 := ⟨3 ^ c / 2, by omega⟩
  have hr12 : r % 12 = 1 ∨ r % 12 = 4 := by omega
  obtain ⟨hp, hm⟩ := symbol hd hr12
  obtain ⟨ht, -⟩ := tr_odd d r
  have hpos : 0 < 2 * (d + 2) * V d r ^ 2 := by have := V_pos d r; positivity
  have hmod : ((2 * (d + 2) * V d r ^ 2 - 1 : ℕ) : ℤ) = 2 * tr (d + 1) (2 * r + 1) + 1 := by
    rw [Nat.cast_sub (by omega), ht]; push_cast; ring
  -- `T_n ≡ T_{k ± 1}`
  have hcase : ∀ i : ℤ, (∃ j : ℤ, (n : ℤ) = i + 3 * (2 * r + 1) * j) →
      jacobiSym (tr (d + 1) i) (2 * (d + 2) * V d r ^ 2 - 1) = -1 → False := by
    rintro i ⟨j, hj⟩ hJ
    have hper := period_mul (d + 1) (2 * r + 1) i j
    rw [← hj, ← hmod, hx] at hper
    have : jacobiSym (x ^ 2) (2 * (d + 2) * V d r ^ 2 - 1) = -1 := by
      rw [← hJ]
      apply jacobiSym.mod_left'
      exact (Int.modEq_iff_dvd.mpr hper).symm
    rw [pow_two, jacobiSym.mul_left] at this
    nlinarith [mul_self_nonneg (jacobiSym x (2 * (d + 2) * V d r ^ 2 - 1))]
  have hm1 : jacobiSym (tr (d + 1) (-(2 * r))) (2 * (d + 2) * V d r ^ 2 - 1) = -1 := by rw [tr_neg]; exact hm
  have hp1 : jacobiSym (tr (d + 1) (-(2 * r + 2))) (2 * (d + 2) * V d r ^ 2 - 1) = -1 := by rw [tr_neg]; exact hp
  have hN' : (N : ℤ) = (2 * r + 1) * q := by rw [hNq, hr]; push_cast; ring
  have hq3 : q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hq3 with h | h <;> rcases hε with rfl | rfl
  · exact hcase (2 * r + 2) ⟨(q / 3 : ℕ), by rw [hN, hN']; have : (q : ℤ) = 3 * (q / 3 : ℕ) + 1 := by omega
                                             rw [this]; push_cast; ring⟩ hp
  · exact hcase (2 * r) ⟨(q / 3 : ℕ), by rw [hN, hN']; have : (q : ℤ) = 3 * (q / 3 : ℕ) + 1 := by omega
                                         rw [this]; push_cast; ring⟩ hm
  · exact hcase (-(2 * r)) ⟨(q / 3 + 1 : ℕ), by rw [hN, hN']; have : (q : ℤ) = 3 * (q / 3 : ℕ) + 2 := by omega
                                                rw [this]; push_cast; ring⟩ hm1
  · exact hcase (-(2 * r + 2)) ⟨(q / 3 + 1 : ℕ), by rw [hN, hN']; have : (q : ℤ) = 3 * (q / 3 : ℕ) + 2 := by omega
                                                    rw [this]; push_cast; ring⟩ hp1

/-- The step `H1`. -/
theorem step : ∀ p b x : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 7) → 0 < b → b % 2 = 0 →
    (T ℤ (p : ℤ)).eval ((b : ℤ) ^ 2) ≠ (x : ℤ) ^ 2 := by
  intro p b x hp hp8 hb hb2
  obtain ⟨e, rfl⟩ : ∃ e, b = 2 * e := ⟨b / 2, by omega⟩
  have he : 0 < e ^ 2 := by have : 0 < e := by omega
                            positivity
  have h := tr_not_square (d := 4 * e ^ 2 - 1) (n := p) (by omega) hp.one_lt (by omega)
    (fun h3 => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h3)
      omega) x
  have hd : (((4 * e ^ 2 - 1 : ℕ) : ℤ) + 1) = ((2 * e : ℕ) : ℤ) ^ 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hd] at h
  exact h

end SqCheb

theorem solution : OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 :=
  SqCheb.step
end Sol_0
namespace Sol_1
/- Odd Chebyshev quotients and a Jacobi-symbol obstruction to square traces. -/

open Polynomial Polynomial.Chebyshev

namespace M6Cheb

noncomputable def tr (a n : ℤ) : ℤ := (T ℤ n).eval a

lemma tr_neg (a n : ℤ) : tr a (-n) = tr a n := by
  simp [tr, T_neg]

lemma tr_two (a : ℤ) : tr a 2 = 2*a^2-1 := by
  simp [tr, T_two]

lemma tr_product (a m n : ℤ) :
    2*tr a m*tr a n = tr a (m+n)+tr a (m-n) := by
  simpa [tr] using congrArg (Polynomial.eval a) (T_mul_T ℤ m n)

def oddTrace (a : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 4*a^2-3
  | k+2 => (4*a^2-2)*oddTrace a (k+1)-oddTrace a k

lemma oddTrace_growth (a : ℤ) (ha : 1 ≤ a) (k : ℕ) :
    1 ≤ oddTrace a k ∧ oddTrace a k ≤ oddTrace a (k+1) := by
  induction k with
  | zero =>
    simp only [oddTrace]
    constructor
    · norm_num
    · nlinarith
  | succ k ih =>
    obtain ⟨hp, hi⟩ := ih
    have hq : 1 ≤ oddTrace a (k+1) := hp.trans hi
    constructor
    · exact hq
    · rw [show k+1+1=k+2 by omega, oddTrace]
      have hm : 0 ≤ (4*a^2-4)*oddTrace a (k+1) :=
        mul_nonneg (by nlinarith) (by linarith)
      nlinarith

lemma oddTrace_residue (a : ℤ) (k : ℕ) :
    ∃ u : ℤ, oddTrace a k = (-1)^k*(2*(k : ℤ)+1)+4*a^2*u := by
  refine Nat.twoStepInduction ?_ ?_ ?_ k
  · exact ⟨0, by simp [oddTrace]⟩
  · refine ⟨1, ?_⟩
    simp only [oddTrace, pow_one, Nat.cast_one]
    ring
  · intro k hk hk1
    obtain ⟨u,hu⟩ := hk
    obtain ⟨v,hv⟩ := hk1
    refine ⟨(4*a^2-2)*v-u-(-1)^k*(2*(k : ℤ)+3), ?_⟩
    rw [oddTrace, hu, hv]
    push_cast
    simp only [pow_add, pow_one, pow_two]
    ring

lemma oddTrace_mod_four (a : ℤ) (k : ℕ) : oddTrace a k % 4 = 1 := by
  refine Nat.twoStepInduction ?_ ?_ ?_ k
  · norm_num [oddTrace]
  · norm_num [oddTrace, Int.sub_emod, Int.mul_emod, pow_two]
  · intro k hk hk1
    rw [oddTrace]
    norm_num [Int.sub_emod, Int.mul_emod, pow_two, hk, hk1]

set_option maxHeartbeats 2000000 in
lemma trace_odd (a : ℤ) (k : ℕ) :
    tr a (2*(k : ℤ)+1) = a*oddTrace a k := by
  refine Nat.twoStepInduction ?_ ?_ ?_ k
  · simp [tr, oddTrace]
  · have h := congrArg (Polynomial.eval a) (T_add_two ℤ 1)
    norm_num [tr, T_one, T_two, oddTrace] at h ⊢
    nlinarith
  · intro k hk hk1
    have h := tr_product a 2 (2*((k+1 : ℕ) : ℤ)+1)
    rw [show 2+(2*((k+1 : ℕ) : ℤ)+1) = 2*((k+2 : ℕ) : ℤ)+1 by push_cast; ring,
      show 2-(2*((k+1 : ℕ) : ℤ)+1) = -(2*(k : ℤ)+1) by push_cast; ring,
      tr_neg, tr_two, hk, hk1] at h
    rw [oddTrace]
    push_cast at h ⊢
    nlinarith

def W (a n : ℕ) : ℕ := (oddTrace (a : ℤ) (n/2)).toNat

lemma W_cast {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    (W a n : ℤ) = oddTrace (a : ℤ) (n/2) := by
  exact Int.toNat_of_nonneg (by
    have := (oddTrace_growth (a : ℤ) (by exact_mod_cast ha) (n/2)).1
    omega)

lemma W_pos {a : ℕ} (ha : 1 ≤ a) (n : ℕ) : 0 < W a n := by
  have h := (oddTrace_growth (a : ℤ) (by exact_mod_cast ha) (n/2)).1
  rw [← W_cast ha n] at h
  omega

lemma W_one (a : ℕ) : W a 1 = 1 := by norm_num [W, oddTrace]

lemma W_mod_four {a : ℕ} (ha : 1 ≤ a) (n : ℕ) : W a n % 4 = 1 := by
  have h := oddTrace_mod_four (a : ℤ) (n/2)
  rw [← W_cast ha n] at h
  omega

lemma trace_factor {a n : ℕ} (ha : 1 ≤ a) (hn : Odd n) :
    tr (a : ℤ) (n : ℤ) = (a : ℤ)*(W a n : ℤ) := by
  have he : (n : ℤ) = 2*((n/2 : ℕ) : ℤ)+1 := by
    obtain ⟨k,hk⟩ := hn
    omega
  rw [he, trace_odd, W_cast ha]

lemma W_index_residue {a n : ℕ} (ha : 1 ≤ a) (hn : n%4=1) :
    ∃ u : ℤ, (W a n : ℤ) = (n : ℤ)+4*(a : ℤ)^2*u := by
  obtain ⟨u,hu⟩ := oddTrace_residue (a : ℤ) (n/2)
  have hk : n/2 = 2*(n/4) := by omega
  have he : 2*((n/2 : ℕ) : ℤ)+1 = n := by omega
  have hs : (-1 : ℤ)^(n/2) = 1 := by rw [hk, pow_mul]; norm_num
  refine ⟨u, ?_⟩
  rw [W_cast ha]
  simpa only [hs, one_mul, he] using hu

lemma W_odd {a : ℕ} (ha : 1 ≤ a) (n : ℕ) : Odd (W a n) := by
  have h := W_mod_four ha n
  exact ⟨W a n/2, by omega⟩

lemma jacobi_add_mul (x k : ℤ) (b : ℕ) :
    jacobiSym (x+k*(b : ℤ)) b = jacobiSym x b := by
  apply jacobiSym.mod_left'
  simp [Int.add_emod]

lemma jacobi_neg_one {b : ℕ} (hb : b%4=1) : jacobiSym (-1) b = 1 := by
  have hbo : Odd b := ⟨b/2, by omega⟩
  rw [jacobiSym.mod_right (-1) hbo]
  norm_num [hb]

lemma jacobi_neg {b : ℕ} (hb : b%4=1) (x : ℤ) :
    jacobiSym (-x) b = jacobiSym x b := by
  rw [show -x=(-1)*x by ring, jacobiSym.mul_left, jacobi_neg_one hb, one_mul]

lemma W_reflect {a n m r : ℕ} (ha : 1 ≤ a)
    (hn : Odd n) (hm : Odd m) (hr : Odd r)
    (he : (n : ℤ)-2*(m : ℤ)=(r : ℤ) ∨
      (n : ℤ)-2*(m : ℤ)=-(r : ℤ)) :
    ∃ c : ℤ, (W a n : ℤ)=-(W a r : ℤ)+c*(W a m : ℤ) := by
  have ht : tr (a : ℤ) ((n : ℤ)-2*(m : ℤ)) = tr (a : ℤ) (r : ℤ) := by
    rcases he with h | h
    · rw [h]
    · rw [h, tr_neg]
  have h := tr_product (a : ℤ) ((n : ℤ)-(m : ℤ)) (m : ℤ)
  rw [show (n : ℤ)-(m : ℤ)+(m : ℤ)=n by ring,
    show (n : ℤ)-(m : ℤ)-(m : ℤ)=(n : ℤ)-2*(m : ℤ) by ring,
    ht, trace_factor ha hn, trace_factor ha hm, trace_factor ha hr] at h
  have heq : (a : ℤ)*((W a n : ℤ)+(W a r : ℤ)) =
      (a : ℤ)*((2*tr (a : ℤ) ((n : ℤ)-(m : ℤ)))*(W a m : ℤ)) := by
    calc
      _ = (a : ℤ)*(W a n : ℤ)+(a : ℤ)*(W a r : ℤ) := by ring
      _ = 2*tr (a : ℤ) ((n : ℤ)-(m : ℤ))*((a : ℤ)*(W a m : ℤ)) := h.symm
      _ = _ := by ring
  have ha0 : (a : ℤ) ≠ 0 := by omega
  have hc := mul_left_cancel₀ ha0 heq
  refine ⟨2*tr (a : ℤ) ((n : ℤ)-(m : ℤ)), ?_⟩
  linarith

lemma W_reflect_jacobi {a n m r : ℕ} (ha : 1 ≤ a)
    (hn : Odd n) (hm : Odd m) (hr : Odd r)
    (he : (n : ℤ)-2*(m : ℤ)=(r : ℤ) ∨
      (n : ℤ)-2*(m : ℤ)=-(r : ℤ)) :
    jacobiSym (W a n : ℤ) (W a m) = jacobiSym (W a r : ℤ) (W a m) := by
  obtain ⟨c,hc⟩ := W_reflect ha hn hm hr he
  rw [hc, jacobi_add_mul, jacobi_neg (W_mod_four ha m)]

set_option maxHeartbeats 2000000 in
lemma W_jacobi (a : ℕ) (ha : 1 ≤ a) (n m : ℕ)
    (hn : Odd n) (hm : Odd m) (hcop : n.Coprime m) :
    jacobiSym (W a n : ℤ) (W a m)=1 := by
  have aux : ∀ s : ℕ, ∀ u v : ℕ, u+v=s → Odd u → Odd v → u.Coprime v →
      jacobiSym (W a u : ℤ) (W a v)=1 := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro u v huv hu hv hcv
      have ordered : ∀ x y : ℕ, x+y=s → Odd x → Odd y → x.Coprime y → y<x →
          jacobiSym (W a x : ℤ) (W a y)=1 := by
        intro x y hxy hx hy hc hlt
        have hx2 : x%2=1 := by obtain ⟨k,hk⟩ := hx; omega
        have hy1 : 1 ≤ y := by obtain ⟨k,hk⟩ := hy; omega
        by_cases h2 : 2*y ≤ x
        · let r := x-2*y
          have hr : Odd r := ⟨r/2, by dsimp [r]; omega⟩
          have hc1 : (x-y).Coprime y :=
            (Nat.coprime_sub_self_left (by omega : y ≤ x)).2 hc
          have hc2 : ((x-y)-y).Coprime y :=
            (Nat.coprime_sub_self_left (by omega : y ≤ x-y)).2 hc1
          have heq : r=(x-y)-y := by dsimp [r]; omega
          have hcr : r.Coprime y := by rwa [heq]
          rw [W_reflect_jacobi ha hx hy hr (Or.inl (by dsimp [r]; omega))]
          exact ih (r+y) (by dsimp [r]; omega) r y rfl hr hy hcr
        · let r := 2*y-x
          have hr : Odd r := ⟨r/2, by dsimp [r]; omega⟩
          have hc1 : (x-y).Coprime y :=
            (Nat.coprime_sub_self_left (by omega : y ≤ x)).2 hc
          have hc2 : (y-(x-y)).Coprime y :=
            (Nat.coprime_self_sub_left (by omega : x-y ≤ y)).2 hc1
          have heq : r=y-(x-y) := by dsimp [r]; omega
          have hcr : r.Coprime y := by rwa [heq]
          rw [W_reflect_jacobi ha hx hy hr (Or.inr (by dsimp [r]; omega))]
          exact ih (r+y) (by dsimp [r]; omega) r y rfl hr hy hcr
      rcases lt_trichotomy u v with h | h | h
      · rw [jacobiSym.quadratic_reciprocity_one_mod_four (W_mod_four ha u) (W_odd ha v)]
        exact ordered v u (by omega) hv hu hcv.symm h
      · subst v
        have hu1 : u=1 := by simpa [Nat.Coprime] using hcv
        subst u
        simp [W_one]
      · exact ordered u v huv hu hv hcv h
  exact aux (n+m) n m rfl hn hm hcop

lemma W_mod_divisor {a n d : ℕ} (ha : 1 ≤ a) (hn : n%4=1) (hd : d ∣ a) :
    Nat.ModEq d (W a n) n := by
  obtain ⟨u,hu⟩ := W_index_residue ha hn
  obtain ⟨c,hc⟩ := hd
  have hi : (W a n : ℤ)%(d : ℤ) = (n : ℤ)%(d : ℤ) := by
    rw [hu, hc]
    push_cast
    simp [Int.add_emod, Int.mul_emod, pow_two]
  change W a n % d = n%d
  exact_mod_cast hi

set_option maxHeartbeats 3000000 in
lemma nonresidue_coprime (p b : ℕ) (hp : p.Prime) (hp4 : p%4=1) (hb : 0 < b) :
    ∃ n : ℕ, n%4=1 ∧ n.Coprime p ∧ n.Coprime b ∧ jacobiSym (n : ℤ) p = -1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  obtain ⟨z,hz⟩ := quadraticChar_exists_neg_one (F := ZMod p) hchar
  have ht : jacobiSym (z.val : ℤ) p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym p]
    simpa [legendreSym] using hz
  let c : ℕ := ∏ q ∈ b.primeFactors.erase p, q
  have hpc : p.Coprime c := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hprime : q.Prime := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2).1
    exact (Nat.coprime_primes hp hprime).2 hqp.symm
  have hpc4 : p.Coprime 4 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < 4) h
    have hpp := hp.two_le
    omega
  let cr := Nat.chineseRemainder (hpc4.mul_right hpc) z.val 1
  let n : ℕ := cr.val
  have hnp : Nat.ModEq p n z.val := cr.prop.1
  have hnc : Nat.ModEq (4*c) n 1 := cr.prop.2
  have hn4 : n%4=1 := by
    have h := hnc.of_dvd (dvd_mul_right 4 c)
    simpa [Nat.ModEq] using h
  have hnJ : jacobiSym (n : ℤ) p = -1 := by
    apply Eq.trans (jacobiSym.mod_left' ?_) ht
    exact_mod_cast (show n%p=z.val%p from hnp)
  have hncp : n.Coprime p := by
    by_contra h
    have hpn : p ∣ n := by
      by_contra hpn
      exact h (hp.coprime_iff_not_dvd.mpr hpn).symm
    have hi : (n : ℤ)%(p : ℤ)=0 :=
      Int.emod_eq_zero_of_dvd (by exact_mod_cast hpn)
    have hj : jacobiSym (n : ℤ) p = 0 := by
      rw [jacobiSym.mod_left, hi, jacobiSym.zero_left hp.one_lt]
    omega
  have hncb : n.Coprime b := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    by_contra h
    obtain ⟨q,hq,hqg⟩ := Nat.exists_prime_and_dvd h
    have hqn : q ∣ n := hqg.trans (Nat.gcd_dvd_left n b)
    have hqb : q ∣ b := hqg.trans (Nat.gcd_dvd_right n b)
    by_cases hqp : q=p
    · subst q
      have hd : p ∣ n.gcd p := Nat.dvd_gcd hqn (dvd_refl p)
      rw [hncp.gcd_eq_one] at hd
      exact hp.not_dvd_one hd
    · have hmem : q ∈ b.primeFactors.erase p :=
        Finset.mem_erase.mpr ⟨hqp, Nat.mem_primeFactors.mpr ⟨hq,hqb,hb.ne'⟩⟩
      have hqc : q ∣ c := Finset.dvd_prod_of_mem (fun q : ℕ => q) hmem
      have hmod := hnc.of_dvd (dvd_mul_of_dvd_right hqc 4)
      have hone : n%q=1 := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hq.one_lt] using hmod
      have hzero : n%q=0 := Nat.mod_eq_zero_of_dvd hqn
      omega
  exact ⟨n,hn4,hncp,hncb,hnJ⟩

set_option maxHeartbeats 3000000 in
lemma prime_square_trace_nonsquare (p b x : ℕ)
    (hp : p.Prime) (hp4 : p%4=1) (hb : 0 < b) :
    tr ((p : ℤ)*(b : ℤ)^2) (p : ℤ) ≠ (x : ℤ)^2 := by
  let a : ℕ := p*b^2
  have ha0 : a ≠ 0 := mul_ne_zero hp.ne_zero (pow_ne_zero 2 hb.ne')
  have ha : 1 ≤ a := by omega
  obtain ⟨n,hn4,hncp,hncb,hnJ⟩ := nonresidue_coprime p b hp hp4 hb
  have hn : Odd n := ⟨n/2, by omega⟩
  have hpo : Odd p := ⟨p/2, by omega⟩
  have hpa : p ∣ a := dvd_mul_right p (b^2)
  have hba : b ∣ a := ⟨p*b, by dsimp [a]; ring⟩
  have hWb := W_mod_divisor ha hn4 hba
  have hWp := W_mod_divisor ha hn4 hpa
  have hcopWb : (W a n).Coprime b := by
    show Nat.gcd (W a n) b=1
    rw [hWb.gcd_eq]
    exact hncb.gcd_eq_one
  have hgb : (b : ℤ).gcd (W a n : ℤ)=1 := by
    simpa [Int.gcd] using hcopWb.symm.gcd_eq_one
  have hpW : jacobiSym (p : ℤ) (W a n)=-1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four hp4 (W_odd ha n)]
    apply Eq.trans (jacobiSym.mod_left' ?_) hnJ
    exact_mod_cast (show W a n % p = n % p from hWp)
  have haW : jacobiSym (a : ℤ) (W a n)=-1 := by
    have he : (a : ℤ)=(p : ℤ)*(b : ℤ)^2 := by simp [a]
    rw [he, jacobiSym.mul_left, jacobiSym.sq_one' hgb, hpW]
    norm_num
  have hpair : jacobiSym (W a p : ℤ) (W a n)=1 :=
    W_jacobi a ha p n hpo hn hncp.symm
  have htrace : jacobiSym (tr (a : ℤ) (p : ℤ)) (W a n)=-1 := by
    rw [trace_factor ha hpo, jacobiSym.mul_left, haW, hpair]
    norm_num
  intro hsq
  have hsq' : tr (a : ℤ) (p : ℤ)=(x : ℤ)^2 := by simpa [a] using hsq
  rw [hsq', jacobiSym.pow_left] at htrace
  nlinarith [sq_nonneg (jacobiSym (x : ℤ) (W a n))]

end M6Cheb

theorem solution : OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro p b x hp hp4 hb _
  exact M6Cheb.prime_square_trace_nonsquare p b x hp hp4 hb
end Sol_1
theorem OMA.solution : OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1.H1 :=
  OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1_H1_R1.main Sol_0.solution Sol_1.solution
