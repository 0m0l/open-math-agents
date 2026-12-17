import OMAReductions.R_OeisA245212_conjecture_R1_H2_R3_H3_R1

/-!
Effective fixed-rank descent for the even part of A245212 with at
least four odd prime bases. The rank-three cutoff in the parent is
by @JaviSoto. The divisor-moment preliminaries below reuse @xJayyman's
lemmas from PR #154403.

The height obligation is purely arithmetic in the prime blocks and
does not need a fixed 2-adic valuation. Its small box has size depending
only on the rank; outside it one prime must divide its own exponent
length and that length strictly dominates all the others.

The two residual tests are finite at each rank but the rank is still
unbounded. They do not choose a 2-adic valuation: the proof below reads
it off by one Euclidean division. The boxes are not intended as practical
enumeration bounds.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H2_R3_H3_R1_H3_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- The weighted divisor sum `∑_{d ∣ n} d τ(d)` as a multiplicative arithmetic function. -/
private lemma moment_spec : ∃ F : ArithmeticFunction ℕ, F.IsMultiplicative ∧
    ∀ n, F n = ∑ d ∈ n.divisors, d * d.divisors.card := by
  refine ⟨(pmul ArithmeticFunction.id (σ 0)) * ArithmeticFunction.zeta, ?_, ?_⟩
  · exact (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta
  · intro n
    rw [← natCoe_nat ArithmeticFunction.zeta, coe_mul_zeta_apply]
    refine sum_congr rfl fun d _ => ?_
    simp [pmul_apply, sigma_zero_apply]

private lemma moment_prime_pow (p e : ℕ) (hp : p.Prime) :
    (∑ d ∈ (p^e).divisors, d * d.divisors.card) = ∑ i ∈ range (e+1), p^i * (i+1) := by
  rw [Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.divisors_prime_pow hp, card_map, card_range]

private lemma moment_mul {u v : ℕ} (hc : u.Coprime v) :
    (∑ d ∈ (u*v).divisors, d * d.divisors.card) =
      (∑ d ∈ u.divisors, d * d.divisors.card) * (∑ d ∈ v.divisors, d * d.divisors.card) := by
  obtain ⟨F, hF, h⟩ := moment_spec
  rw [← h, ← h, ← h, hF.map_mul_of_coprime hc]

private lemma two_moment (k : ℕ) :
    ((∑ i ∈ range (k+1), 2^i * (i+1) : ℕ) : ℤ) = k * 2^(k+1) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    push_cast at ih ⊢
    rw [ih]
    ring

private lemma two_geom (k : ℕ) : ((∑ i ∈ range (k+1), 2^i : ℕ) : ℤ) = 2^(k+1) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    push_cast at ih ⊢
    rw [ih]
    ring

private theorem full_weight (n : ℕ) (hn : n≠0) (h : OeisA245212.a n=(σ 1 n : ℤ)) :
    ((∑ d ∈ n.divisors, d*d.divisors.card : ℕ) : ℤ)+(σ 1 n : ℤ) =
       2*(n:ℤ)*((n.divisors.card:ℕ):ℤ) := by
  have hid : (∑ d ∈ n.divisors, d*d.divisors.card)=
      n*n.divisors.card+∑ d ∈ n.properDivisors, d*d.divisors.card := by
    calc
      _ = ∑ d ∈ insert n n.properDivisors, d*d.divisors.card := by
          rw [Nat.insert_self_properDivisors hn]
      _ = _ := sum_insert Nat.self_notMem_properDivisors
  unfold OeisA245212.a at h
  rw [hid]
  push_cast at *
  linarith only [h]


variable {m k : ℕ}

private theorem odd_balance (hm : Odd m)
    (h : OeisA245212.a (2^k*m)=(σ 1 (2^k*m) : ℤ)) :
    let t := k+1
    let V : ℕ := 2^t-1
    let C : ℕ := t*2^t
    C*(m.divisors.card*m)+V*(∑ d ∈ m.divisors, d*d.divisors.card)=
      C*(∑ d ∈ m.divisors, d*d.divisors.card)+V*(σ 1 m) := by
  have h0 := hm.pos
  have hc := (Nat.coprime_two_left.mpr hm).pow_left k
  have heq := full_weight _ (by positivity) h
  rw [moment_mul hc,moment_prime_pow 2 k Nat.prime_two,
    isMultiplicative_sigma.map_mul_of_coprime hc,
    Nat.Coprime.card_divisors_mul hc,Nat.divisors_prime_pow Nat.prime_two,
    sigma_one_apply_prime_pow Nat.prime_two,card_map,card_range] at heq
  have hA := two_moment k
  have hS := two_geom k
  let V : ℕ := 2^(k+1)-1
  let C : ℕ := (k+1)*2^(k+1)
  have hi : (V:ℤ)=2^(k+1)-1 := by
    unfold V
    rw [Int.ofNat_sub (Nat.one_le_pow _ _ (by decide))]
    push_cast; rfl
  have hh : (C:ℤ)=((k:ℤ)+1)*2^(k+1) := by unfold C; push_cast; rfl
  have he : (C:ℤ)*((m.divisors.card:ℤ)*m)=
      ((C:ℤ)-V)*(∑ d ∈ m.divisors, d*d.divisors.card : ℕ)+(V:ℤ)*(σ 1 m:ℕ) := by
    rw [hi,hh]
    push_cast at heq hA hS ⊢
    rw [hA,hS] at heq
    rw [pow_succ (2:ℤ)] at heq ⊢
    linear_combination -heq
  have hh' : (C:ℤ)*((m.divisors.card:ℤ)*m)+(V:ℤ)*(∑ d ∈ m.divisors,d*d.divisors.card:ℕ)=
      (C:ℤ)*(∑ d ∈ m.divisors,d*d.divisors.card:ℕ)+(V:ℤ)*(σ 1 m:ℕ) := by
    linarith only [he]
  exact_mod_cast hh'

private theorem upper_moment (hm : 1 < m) :
    m.divisors.card*m < (∑ d ∈ m.divisors,d*d.divisors.card) := by
  rw [← Nat.insert_self_properDivisors hm.ne_zero, Finset.sum_insert Nat.self_notMem_properDivisors]
  have hh : 1∈m.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _,hm⟩
  have hl : 1 ≤ ∑ d ∈ m.properDivisors,d*d.divisors.card := by
    have hsing := Finset.single_le_sum (f:=fun d : ℕ => d*d.divisors.card)
      (fun _ _ => Nat.zero_le _) hh
    simpa using hsing
  rw [Nat.insert_self_properDivisors hm.ne_zero,Nat.mul_comm m.divisors.card]
  omega

private theorem support_moment (hm : Odd m) :
    (∏ i ∈ m.primeFactors.attach,
        (∑ j ∈ range (m.factorization i.val+1), i.val^j*(j+1))) =
      ∑ d ∈ m.divisors, d*d.divisors.card := by
  obtain ⟨F, hF, h⟩ := moment_spec
  rw [←h m, hF.multiplicative_factorization _ hm.pos.ne']
  rw [Finset.prod_attach m.primeFactors
    (fun p => ∑ j ∈ range (m.factorization p+1), p^j*(j+1))]
  refine Finset.prod_congr m.support_factorization.symm fun p hp => ?_
  change (∑ j ∈ range (m.factorization p+1), p^j*(j+1)) = F (p^m.factorization p)
  rw [h]
  rw [m.support_factorization] at hp
  exact (moment_prime_pow _ _ (Nat.prime_of_mem_primeFactors hp)).symm

private theorem support_weight (hm : Odd m) :
    (∏ i ∈ m.primeFactors.attach, (∑ j ∈ range (m.factorization i.val+1), i.val^j)) =
      σ 1 m := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm.pos.ne']
  rw [Finset.prod_attach m.primeFactors
    (fun p => ∑ j ∈ range (m.factorization p+1), p^j)]
  simp only [mul_one]

private theorem dyadic_gap {t : ℕ} (ht : 2 ≤ t) : t < 2^t-1 := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ]
    omega

/-- The original dyadic index is a quotient, never a free search parameter. -/
private theorem recover {t P X Y : ℕ} (ht : 2 ≤ t) (hp : P<X)
    (he : (t*2^t)*P + (2^t-1)*X = (t*2^t)*X + (2^t-1)*Y) :
    (X-Y)/(X-P) = t ∧ 0 < (X-Y)%(X-P) ∧
    (2^t-1)*((X-Y)%(X-P)) = t*(X-P) := by
  let V := 2^t-1
  have hV : t < V := dyadic_gap ht
  have hV' : 0 < V := by omega
  have hd : 0 < X-P := by omega
  have hh : V*(X-Y)=t*(V+1)*(X-P) := by
    have h1 : V+1=2^t := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
    rw [h1,Nat.mul_sub,Nat.mul_sub]
    unfold V
    omega
  have hj : (X-Y)/(X-P)=t := by
    apply Nat.div_eq_of_lt_le
    · apply Nat.le_of_mul_le_mul_left _ hV'
      linarith only [hh,Nat.mul_pos (by omega : 0<t) hd]
    · apply lt_of_mul_lt_mul_left _ hV'.le
      linarith only [hh,Nat.mul_lt_mul_of_pos_right hV hd]
  have hd' := Nat.mod_add_div (X-Y) (X-P)
  rw [hj] at hd'
  have hq : V*((X-Y)%(X-P))=t*(X-P) := by
    linarith only [hh,congrArg (fun z => V*z) hd']
  have hd' : 0 < V*((X-Y)%(X-P)) := by rw [hq]; exact Nat.mul_pos (by omega) hd
  exact ⟨hj,Nat.pos_of_mul_pos_left hd',hq⟩

def H1 : Prop :=
  ∀ (S : Finset ℕ) (e : S → ℕ), 2 ≤ S.card →
    (∀ i : S, Nat.Prime i.val ∧ 3 ≤ i.val) → (∀ i : S, 1 ≤ e i) →
    let M := ∏ i ∈ S.attach, i.val^(e i)
    let P := (∏ i ∈ S.attach, (e i+1))*M
    let X := ∏ i ∈ S.attach, (∑ j ∈ range (e i+1), i.val^j*(j+1))
    let Y := ∏ i ∈ S.attach, (∑ j ∈ range (e i+1), i.val^j)
    let r := S.card
    let a := fun d : ℕ => (6*d+9)*6^d
    let h := 4*a r^2
    let J := max h ((4*a (r+2)^6)^a (r+2))
    let L := 2^J * (8*(J*2^J)*4^r*J^r)^((J+3)^r)
    ∀ t : ℕ, 2 ≤ t →
      (t*2^t)*P + (2^t-1)*X = (t*2^t)*X + (2^t-1)*Y →
      2^(t-1)*M ≤ (h^a r)^2 ∨
      (2^(t-1)*M ≤ L ∧ t ≤ J ∧ (∀ i : S, e i+1 ≤ J) ∧
        (∃ i : S, t < i.val ∧ i.val ∣ e i+1 ∧
        ∀ j : S, j ≠ i → e j+3 ≤ i.val))

def H2 : Prop :=
  ∀ (S : Finset ℕ) (e : S → ℕ), 4 ≤ S.card →
    (∀ i : S, Nat.Prime i.val ∧ 3 ≤ i.val) → (∀ i : S, 1 ≤ e i) →
    let M := ∏ i ∈ S.attach, i.val^(e i)
    let P := (∏ i ∈ S.attach, (e i+1))*M
    let X := ∏ i ∈ S.attach, (∑ j ∈ range (e i+1), i.val^j*(j+1))
    let Y := ∏ i ∈ S.attach, (∑ j ∈ range (e i+1), i.val^j)
    let r := S.card
    let a := fun d : ℕ => (6*d+9)*6^d
    let h := 4*a r^2
    let t := (X-Y)/(X-P)
    let d := (X-Y)%(X-P)
    P < X → 2 ≤ t → 0 < d →
    2^(t-1)*M ≤ (h^a r)^2 →
    (2^t-1)*d ≠ t*(X-P)

def H3 : Prop :=
  ∀ (S : Finset ℕ) (e : S → ℕ), 4 ≤ S.card →
    (∀ i : S, Nat.Prime i.val ∧ 3 ≤ i.val) → (∀ i : S, 1 ≤ e i) →
    let M := ∏ i ∈ S.attach, i.val^(e i)
    let P := (∏ i ∈ S.attach, (e i+1))*M
    let X := ∏ i ∈ S.attach, (∑ j ∈ range (e i+1), i.val^j*(j+1))
    let Y := ∏ i ∈ S.attach, (∑ j ∈ range (e i+1), i.val^j)
    let r := S.card
    let a := fun d : ℕ => (6*d+9)*6^d
    let h := 4*a r^2
    let J := max h ((4*a (r+2)^6)^a (r+2))
    let L := 2^J * (8*(J*2^J)*4^r*J^r)^((J+3)^r)
    let t := (X-Y)/(X-P)
    let d := (X-Y)%(X-P)
    P < X → 2 ≤ t → 0 < d →
    (h^a r)^2 < 2^(t-1)*M → 2^(t-1)*M ≤ L →
    t ≤ J → (∀ i : S, e i+1 ≤ J) →
    (∃ i : S, t < i.val ∧ i.val ∣ e i+1 ∧
        ∀ j : S, j ≠ i → e j+3 ≤ i.val) →
    (2^t-1)*d ≠ t*(X-P)

theorem main : H1 → H2 → H3 → OMA.R_OeisA245212_conjecture_R1_H2_R3_H3_R1.H3 := by
  intro bound small large k m hk hm hm' hr h
  let S := m.primeFactors
  let e : S → ℕ := fun i => m.factorization i.val
  let M := ∏ i ∈ S.attach, i.val^(e i)
  let P := (∏ i ∈ S.attach, (e i+1))*M
  let X := ∏ i ∈ S.attach, (∑ j ∈ range (e i+1), i.val^j*(j+1))
  let Y := ∏ i ∈ S.attach, (∑ j ∈ range (e i+1), i.val^j)
  let t := k+1
  have ht : 2 ≤ t := Nat.succ_le_succ hk
  have hp : ∀ i : S, Nat.Prime i.val ∧ 3 ≤ i.val := by
    intro i
    have hpr := Nat.prime_of_mem_primeFactors i.property
    refine ⟨hpr,lt_of_le_of_ne hpr.two_le ?_⟩
    intro hi
    have hd := Nat.dvd_of_mem_primeFactors i.property
    rw [←hi] at hd
    exact Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr hm) hd
  have he : ∀ i : S, 1 ≤ e i := fun i =>
    (hp i).1.factorization_pos_of_dvd hm.pos.ne' (Nat.dvd_of_mem_primeFactors i.property)
  have hM : M=m := by
    unfold M e S
    rw [Finset.prod_attach m.primeFactors (fun p => p^m.factorization p)]
    exact (Nat.prod_primeFactors_pow_factorization hm.pos.ne').symm
  have hP : P=m.divisors.card*m := by
    unfold P
    rw [hM,Nat.card_divisors hm.pos.ne',
        Finset.prod_attach m.primeFactors (fun p => m.factorization p+1)]
  have hX : X=∑ d ∈ m.divisors, d*d.divisors.card := support_moment hm
  have hY : Y=σ 1 m := support_weight hm
  have hPX : P<X := by rw [hP,hX];exact upper_moment hm'
  have h₀ : (t*2^t)*P+(2^t-1)*X=(t*2^t)*X+(2^t-1)*Y := by
    rw [hP,hX,hY]
    exact odd_balance hm h
  obtain ⟨hq,hd,hw⟩ := recover ht hPX h₀
  have hb := bound S e ((by decide : 2 ≤ 4).trans hr) hp he t ht h₀
  have hs := small S e hr hp he hPX (hq.symm ▸ ht) hd
  have hl := large S e hr hp he hPX (hq.symm ▸ ht) hd
  let r := S.card
  let a := fun d : ℕ => (6*d+9)*6^d
  let H := 4*a r^2
  by_cases hu : 2^(t-1)*M ≤ (H^a r)^2
  · exact hs (hq.symm ▸ hu) (hq.symm ▸ hw)
  obtain ⟨hr₁,hr₂,hr₃,hr₄⟩ := hb.resolve_left hu
  exact hl (hq.symm ▸ lt_of_not_ge hu) (hq.symm ▸ hr₁)
    (hq.symm ▸ hr₂) hr₃ (hq.symm ▸ hr₄) (hq.symm ▸ hw)

end OMA.R_OeisA245212_conjecture_R1_H2_R3_H3_R1_H3_R1
