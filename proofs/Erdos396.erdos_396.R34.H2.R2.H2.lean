import OMAReductions.R_Erdos396_erdos_396_R34_H2_R2
import Mathlib

/-!
A finite sieve for every length T. Lifting the prime roots and counting
carry-free digits costs 2 D T times the sum of 2/p^2 and 2^(1-h)/p.
Primes with p^h ≤ T < p^(h+1) have reciprocal sum at most 4, from the
factorization of the largest prime's factorial. Telescoping and summing
the geometric series gives the stated power saving for all sites.
-/

namespace Sharp396
open Finset
open scoped Classical

/-- Distinct lifts of one nonzero root give distinct data modulo p^h.
This is the prime-to-D case of lifting the exponent. -/
private theorem power_lift {p D C x y h : ℕ}
    (pr : p.Prime) (po : Odd p) (hD : ¬ p ∣ D) (hC : ¬ p ∣ C)
    (hy : ¬ p ∣ y) (root : x ≡ y [MOD p])
    (same : C*x^D ≡ C*y^D [MOD p^h]) : x ≡ y [MOD p^h] := by
  have poweq : x^D ≡ y^D [MOD p^h] :=
    Nat.ModEq.cancel_left_of_coprime ((pr.coprime_iff_not_dvd.mpr hC).pow_left h) same
  have dv := Nat.modEq_iff_dvd.mp poweq
  rw [Nat.modEq_iff_dvd]
  push_cast at dv ⊢
  have hy' : ¬ (p : ℤ) ∣ (y : ℤ) := by simpa only [Int.natCast_dvd_natCast] using hy
  rw [pow_dvd_iff_le_emultiplicity,
    Int.emultiplicity_pow_sub_pow pr po (Nat.modEq_iff_dvd.mp root) hy' D,
    emultiplicity_eq_zero.mpr hD, add_zero] at dv
  exact pow_dvd_iff_le_emultiplicity.mpr dv

/-- The first residue is one of at most D roots. Inside each such class
the output residue and the quotient of the parameter determine the row. -/
private theorem row_bound {p D C a i h T : ℕ}
    (pr : p.Prime) (po : Odd p) (hD : ¬ p ∣ D) (hC : ¬ p ∣ C) (dp : 0 < D)
    (ip : i+1 < p) (n : ℕ → ℕ) (shape : ∀ t, n t + 1 = C * (t+a)^D)
    (rows keys : Finset ℕ)
    (valid : ∀ t ∈ rows, t < T ∧ n t % p = i ∧ n t % p^h ∈ keys) :
    rows.card ≤ (T / p^h + 1) * (D * keys.card) := by
  let : Fact p.Prime := ⟨pr⟩
  let r := ((i+1 : ℕ) : ZMod p) / (C : ZMod p)
  let R := (Polynomial.nthRoots D r).toFinset
  have deg : R.card ≤ D :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots D r)
  have c0 : (C : ZMod p) ≠ 0 := fun e => hC ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have i0 : ((i+1 : ℕ) : ZMod p) ≠ 0 := fun e =>
    (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) ip) ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have eq (t : ℕ) (mem : t ∈ rows) :
      ((t+a : ℕ) : ZMod p)^D = r := by
    have cm : n t ≡ i [MOD p] := by
      change n t % p = i % p
      rw [Nat.mod_eq_of_lt (by omega : i < p)]
      exact (valid t mem).2.1
    have named := cm.add_right 1
    rw [shape] at named
    have field := (ZMod.natCast_eq_natCast_iff _ _ _).mpr named
    rw [Nat.cast_mul,Nat.cast_pow] at field
    exact (eq_div_iff c0).mpr (by rw [mul_comm]; exact field)
  have unit (t : ℕ) (mem : t ∈ rows) : ¬ p ∣ t+a := by
    intro div
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr div
    have e := eq t mem
    rw [zero,zero_pow dp.ne'] at e
    exact div_ne_zero i0 c0 e.symm
  let box := range (T/p^h+1) ×ˢ (R ×ˢ keys)
  let key := fun t : ℕ => (t/p^h, (((t+a : ℕ) : ZMod p), n t % p^h))
  have bound : rows.card ≤ box.card := by
    apply card_le_card_of_injOn key
    · intro t mem
      obtain ⟨lt,_,fk⟩ := valid t mem
      have root : ((t+a : ℕ) : ZMod p) ∈ R :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots dp).mpr (eq t mem))
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right lt.le)),
        mem_product.mpr ⟨root,fk⟩⟩
    · intro x hx y hy e
      simp only [key,Prod.mk.injEq] at e
      have root := (ZMod.natCast_eq_natCast_iff _ _ _).mp e.2.1
      have cm : n x ≡ n y [MOD p^h] := e.2.2
      have same := cm.add_right 1
      rw [shape,shape] at same
      have lift := power_lift pr po hD hC (unit y hy) root same
      have low := Nat.ModEq.add_right_cancel' a lift
      calc
        x = x % p^h + p^h * (x/p^h) := (Nat.mod_add_div _ _).symm
        _ = y % p^h + p^h * (y/p^h) := by rw [show x % p^h = y % p^h from low,e.1]
        _ = y := Nat.mod_add_div _ _
  simp only [box,card_product,card_range] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ deg))

-- The digit restriction and recursive box below use the Kummer argument
-- of Erdos396.erdos_396.R4.H2.R3.H2.R1.H1.R2, with a fixed units digit.
private theorem low_digits {p x : ℕ} (hp : p.Prime)
    (no : x.centralBinom.factorization p = 0) (j : ℕ) :
    2 * ((x/p/p^j) % p) < p := by
  by_contra! high
  have digit : p ≤ 2 * ((x/p^(j+1)) % p) := by
    simpa only [Nat.div_div_eq_div_mul,pow_succ'] using high
  let b := j+1+1
  have carry : p^b ≤ 2 * (x % p^b) := by
    dsimp [b]
    rw [pow_succ p (j+1),Nat.mod_mul]
    nlinarith only [Nat.mul_le_mul_left (p^(j+1)) digit,Nat.zero_le (x % p^(j+1))]
  have bound := Nat.le_log_of_pow_le hp.one_lt (carry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le x _)))
  rw [two_mul] at bound
  apply Nat.ne_of_gt _ no
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (x+x))),card_pos]
  exact ⟨b,mem_filter.mpr ⟨mem_Ico.mpr ⟨by dsimp [b]; omega,by omega⟩,by simpa only [two_mul] using carry⟩⟩

private theorem residue_box (p i s : ℕ) (pr : p.Prime) :
    ∃ keys : Finset ℕ, keys.card ≤ ((p+1)/2)^s ∧
      ∀ x : ℕ, x % p = i → x.centralBinom.factorization p = 0 →
        x % p^(s+1) ∈ keys := by
  let F : ℕ → Finset ℕ := Nat.rec {0} fun _ prev =>
    ((range ((p+1)/2)) ×ˢ prev).image (fun z => z.1+p*z.2)
  have size (j : ℕ) : (F j).card ≤ ((p+1)/2)^j := by
    induction j with
    | zero => simp [F]
    | succ j ih =>
      calc
        _ ≤ _ := card_image_le
        _ = _ := card_product _ _
        _ ≤ _ := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [card_range,pow_succ']
  have inside (j y : ℕ) (low : ∀ b : ℕ, 2*((y/p^b)%p) < p) : y % p^j ∈ F j := by
    induction j generalizing y with
    | zero => simp [F,Nat.mod_one]
    | succ j ih =>
      have f := low 0
      simp only [pow_zero,Nat.div_one] at f
      apply mem_image.mpr
      refine ⟨(y%p,y/p%p^j),mem_product.mpr ⟨mem_range.mpr (by omega),ih (y/p) ?_⟩,?_⟩
      · intro b
        simpa only [Nat.div_div_eq_div_mul,pow_succ'] using low (b+1)
      · rw [pow_succ',Nat.mod_mul]
  refine ⟨(F s).image (fun y => i+p*y),card_image_le.trans (size s),?_⟩
  intro x units no
  apply mem_image.mpr
  refine ⟨x/p%p^s,inside s (x/p) (low_digits pr no),?_⟩
  rw [pow_succ',Nat.mod_mul,units]

/-- The extra digit allowed when p is odd costs at most 1/p in
the normalized count, uniformly over all depths. -/
private theorem digit_loss (p : ℝ) (p1 : 1 ≤ p) (s : ℕ) :
    (1/2 + 1/(2*p))^s ≤ (1/2 : ℝ)^s + 1/p := by
  have pp : 0 < p := by linarith
  have small : 1/2 + 1/(2*p) ≤ 1 := by
    field_simp
    linarith
  induction s with
  | zero =>
    rw [pow_zero,pow_zero]
    exact le_add_of_nonneg_right (by positivity)
  | succ s ih =>
    have one := pow_le_one₀ (show 0 ≤ 1/2 + 1/(2*p) by positivity) small (n := s)
    rw [pow_succ,pow_succ,mul_add]
    calc
      _ ≤ ((1/2 : ℝ)^s + 1/p) * (1/2) + 1 * (1/(2*p)) :=
        add_le_add (mul_le_mul_of_nonneg_right ih (by norm_num))
          (mul_le_mul_of_nonneg_right one (by positivity))
      _ = _ := by ring

private theorem total_rows {T p D s a b : ℕ}
    (p3 : 3 ≤ p) (s1 : 1 ≤ s) (cap : p^(s+1) ≤ T)
    (square : a ≤ (T/p^2+1)*D)
    (digits : b ≤ (T/p^(s+1)+1)*(D*((p+1)/2)^s)) :
    ((a : ℝ) + b) ≤ 2 * (D:ℝ) * T * (2 / (p:ℝ)^2 + (1/2:ℝ)^s / p) := by
  have ppos : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have top (r : ℕ) (c : p^r ≤ T) :
      ((T / p^r + 1 : ℕ) : ℝ) * (p:ℝ)^r ≤ 2 * (T:ℝ) := by
    have want : (T / p^r + 1) * p^r ≤ 2 * T := by
      rw [Nat.add_mul,one_mul]
      have := Nat.div_mul_le_self T (p^r)
      omega
    exact_mod_cast want
  let q : ℝ := 1/2 + 1/(2*p)
  have qp : 0 ≤ q := by unfold q; positivity
  have base : (((p+1)/2 : ℕ) : ℝ) ≤ q*p := by
    have b : (2:ℝ) * (((p+1)/2 : ℕ) : ℝ) ≤ (p:ℝ) + 1 := by
      exact_mod_cast (show 2*((p+1)/2) ≤ p+1 by omega)
    have eq : q*p = ((p:ℝ)+1)/2 := by unfold q; field_simp
    rw [eq]
    linarith
  have loss : q^s ≤ (1/2:ℝ)^s + 1/p :=
    digit_loss p (by exact_mod_cast (show 1 ≤ p by omega)) s
  have cap2 : p^2 ≤ T :=
    (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 2 ≤ s+1)).trans cap
  rw [show 2 / (p:ℝ)^2 + (1/2:ℝ)^s / p =
    1 / (p:ℝ)^2 + ((1/2:ℝ)^s + 1/p) / p by ring, mul_add]
  apply add_le_add
  · calc
      _ ≤ ((T/p^2+1 : ℕ) : ℝ) * D := by exact_mod_cast square
      _ = (((T/p^2+1 : ℕ) : ℝ) * (p:ℝ)^2) * D * (1/(p:ℝ)^2) := by field_simp
      _ ≤ (2*(T:ℝ)) * D * (1/(p:ℝ)^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (top 2 cap2) (by positivity)) (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ ((T/p^(s+1)+1 : ℕ) : ℝ) * ((D:ℝ) * (((p+1)/2 : ℕ) : ℝ)^s) := by
        exact_mod_cast digits
      _ ≤ ((T/p^(s+1)+1 : ℕ) : ℝ) * ((D:ℝ) * (q*p)^s) := by gcongr
      _ = (((T/p^(s+1)+1 : ℕ) : ℝ) * (p:ℝ)^(s+1)) * D * (q^s/p) := by
        rw [mul_pow,pow_succ (p:ℝ)]; field_simp
      _ ≤ (2*(T:ℝ)) * D * (q^s/p) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (top (s+1) cap) (by positivity)) (by positivity)
      _ ≤ (2*(T:ℝ)) * D * (((1/2:ℝ)^s + 1/p) / p) := by gcongr
      _ = _ := by ring

/-- An exceptional row at one site has either a repeated prime or no
Kummer carry. The two contributions have different moduli. -/
theorem bad_count_two {k A D B p i h T : ℕ}
    (hA : 0 < A) (hD : 0 < D) (bk : k+1 ≤ B) (ba : A ≤ B) (bd : D ≤ B)
    (b2 : 2 ≤ B) (pr : p.Prime) (bp : B < p) (ik : i ≤ k)
    (h2 : 2 ≤ h) (cap : p ^ h ≤ T) :
    let n := fun t : ℕ => A * (B.factorial ^ (k+1) * (t+k+3)) ^ D - 1
    (((range T).filter (fun t => (n t).centralBinom.factorization p <
      (n t - i).factorization p)).card : ℝ) ≤
        2 * (D:ℝ) * T * (2 / (p:ℝ)^2 + (1 / 2 : ℝ)^(h-1) / p) := by
  intro n
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  let C := A * (B.factorial ^ (k+1)) ^ D
  let a := k+3
  have pos : 0 < C := Nat.mul_pos hA (pow_pos (pow_pos (Nat.factorial_pos _) _) _)
  have clean : ¬ p ∣ C := by
    intro dv
    rcases pr.dvd_mul.mp dv with pa | pow
    · exact Nat.not_dvd_of_pos_of_lt hA (by omega) pa
    · have pf : p ∣ B.factorial := pr.dvd_of_dvd_pow (pr.dvd_of_dvd_pow pow)
      exact bp.not_ge (pr.dvd_factorial.mp pf)
  have po := pr.odd_of_ne_two (by omega)
  have nd : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt hD (by omega)
  have ip : i+1 < p := by omega
  have shape (t : ℕ) : n t + 1 = C * (t+a)^D := by
    have eq : A * (B.factorial ^ (k+1) * (t+k+3)) ^ D = C * (t+a)^D := by
      rw [mul_pow,← Nat.mul_assoc]
      simp only [C,a,Nat.add_assoc]
    dsimp only [n]
    rw [eq,Nat.sub_add_cancel]
    exact Nat.mul_pos pos (pow_pos (by dsimp [a]; omega) _)
  have above (t : ℕ) : i < n t := by
    have big : t+a ≤ C * (t+a)^D :=
      (Nat.le_self_pow hD.ne' (t+a)).trans (Nat.le_mul_of_pos_left _ pos)
    rw [← shape] at big
    dsimp [a] at big
    omega
  let bad := (range T).filter (fun t => (n t).centralBinom.factorization p <
      (n t - i).factorization p)
  have badinfo (t : ℕ) (mem : t ∈ bad) : t < T ∧ n t % p = i := by
    obtain ⟨ht,gap⟩ := mem_filter.mp mem
    have div : p ∣ n t - i := Nat.dvd_of_factorization_pos (by omega)
    have eq := (Nat.modEq_iff_dvd' (above t).le).mpr div
    exact ⟨mem_range.mp ht,(show n t % p = i % p from eq.symm).trans (Nat.mod_eq_of_lt (by omega))⟩
  let sq := bad.filter (fun t => 2 ≤ (n t - i).factorization p)
  let low := bad.filter (fun t => ¬ 2 ≤ (n t - i).factorization p)
  have sqbound : sq.card ≤ (T/p^2+1)*D := by
    have bound := row_bound (h := 2) (T := T) pr po nd clean hD ip n shape sq {i} (by
      intro t mem
      obtain ⟨b,two⟩ := mem_filter.mp mem
      have nz : n t - i ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (above t))
      have div := (pr.pow_dvd_iff_le_factorization nz).mpr two
      have eq := (Nat.modEq_iff_dvd' (above t).le).mpr div
      have ip2 : i < p^2 := lt_of_lt_of_le (by omega : i < p) (Nat.le_self_pow (by decide) p)
      exact ⟨(badinfo t b).1,(badinfo t b).2,mem_singleton.mpr
        ((show n t % p^2 = i % p^2 from eq.symm).trans (Nat.mod_eq_of_lt ip2))⟩)
    simpa using bound
  have lowbound : low.card ≤ (T/p^(s+1)+1)*(D*((p+1)/2)^s) := by
    obtain ⟨keys,size,ok⟩ := residue_box p i s pr
    have bound := row_bound (h := s+1) (T := T) pr po nd clean hD ip n shape low keys (by
      intro t mem
      obtain ⟨b,one⟩ := mem_filter.mp mem
      obtain ⟨ht,unit⟩ := badinfo t b
      have gap : (n t).centralBinom.factorization p < (n t - i).factorization p :=
        (mem_filter.mp b).2
      exact ⟨ht,unit,ok (n t) unit (by omega)⟩)
    exact bound.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size))
  have total : sq.card + low.card = bad.card := card_filter_add_card_filter_not (s := bad) (fun t => 2 ≤ (n t - i).factorization p)
  change (bad.card : ℝ) ≤ _
  rw [← total,Nat.cast_add,Nat.succ_sub_one]
  exact total_rows (by omega : 3 ≤ p) (by omega : 1 ≤ s) cap sqbound lowbound

end Sharp396


private lemma sum_prime_factorial_log (s : Finset ℕ) (N : ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ N) :
    ∑ p ∈ s, (N.factorial.factorization p : ℝ) * Real.log p ≤ N * Real.log N := by
  have inc : s ⊆ N.factorial.primeFactors := by
    intro p hp
    exact (hs p hp).1.mem_primeFactors (Nat.dvd_factorial (hs p hp).1.pos (hs p hp).2)
      N.factorial_ne_zero
  have fac : (N.factorial : ℝ) =
      ∏ p ∈ N.factorial.primeFactors, (p : ℝ) ^ N.factorial.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization N.factorial_ne_zero
  have nz : ∀ p ∈ N.factorial.primeFactors, (p : ℝ) ^ N.factorial.factorization p ≠ 0 := by
    intro p hp
    have pos : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  calc
    _ ≤ ∑ p ∈ N.factorial.primeFactors,
        (N.factorial.factorization p : ℝ) * Real.log p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg inc
      intro p hp _
      exact mul_nonneg (by positivity) (Real.log_nonneg (by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
    _ = Real.log N.factorial := by
      rw [fac, Real.log_prod nz]
      simp only [Real.log_pow]
    _ ≤ Real.log ((N : ℝ) ^ N) :=
      Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
        (by exact_mod_cast Nat.factorial_le_pow N)
    _ = _ := Real.log_pow _ _

private lemma exponent_cost (N p : ℕ) (hp : Nat.Prime p) (lo : p ≤ N) (hi : N ≤ p ^ 2) :
    ((N : ℝ) * Real.log N) * (1 / (p : ℝ)) ≤
      4 * ((N.factorial.factorization p : ℝ) * Real.log p) := by
  have val : N / p ≤ N.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
    simpa only [pow_one] using
      (Finset.single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Finset.Ico 1 (Nat.log p N + 2) by simp))
  have divpos : 1 ≤ N / p := Nat.div_pos lo hp.pos
  have rem := Nat.mod_lt N hp.pos
  have rem' : N % p ≤ p * (N / p) := rem.le.trans (by
    simpa using Nat.mul_le_mul_left p divpos)
  have hn : N ≤ 2 * (N.factorial.factorization p * p) := by
    calc
      _ = N % p + p * (N / p) := (Nat.mod_add_div N p).symm
      _ ≤ p * (N / p) + p * (N / p) := Nat.add_le_add_right rem' _
      _ = 2 * (N / p * p) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ val)
  have hn' : (N : ℝ) ≤ 2 * ((N.factorial.factorization p : ℝ) * p) := by exact_mod_cast hn
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast hp.one_lt.le.trans lo
  have hl : Real.log N ≤ 2 * Real.log p := by
    have t : Real.log N ≤ Real.log ((p : ℝ) ^ 2) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hi)
    simpa only [Real.log_pow, Nat.cast_ofNat] using t
  rw [← mul_div_assoc, mul_one, div_le_iff₀ hp']
  calc
    _ ≤ (2 * ((N.factorial.factorization p : ℝ) * p)) * (2 * Real.log p) :=
      mul_le_mul hn' hl (Real.log_nonneg hN) (by positivity)
    _ = _ := by ring

theorem prime_harmonic_square_set (s : Finset ℕ) (N : ℕ) (hN : 1 < N)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ N ∧ N ≤ p ^ 2) :
    ∑ p ∈ s, (1 : ℝ) / p ≤ 4 := by
  have hN' : 1 < (N : ℝ) := by exact_mod_cast hN
  apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ) * Real.log N from
    mul_pos (by linarith) (Real.log_pos hN'))
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ s, 4 * ((N.factorial.factorization p : ℝ) * Real.log p) :=
      Finset.sum_le_sum fun p hp => exponent_cost N p (hs p hp).1 (hs p hp).2.1 (hs p hp).2.2
    _ ≤ 4 * ((N : ℝ) * Real.log N) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_prime_factorial_log s N (fun p hp =>
        ⟨(hs p hp).1, (hs p hp).2.1⟩)) (by norm_num)
    _ = _ := mul_comm _ _

theorem prime_harmonic_band (s : Finset ℕ) (T h : ℕ) (hh : 1 ≤ h)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p^h ≤ T ∧ T < p^(h+1)) :
    ∑ p ∈ s, (1 : ℝ) / p ≤ 4 := by
  rcases s.eq_empty_or_nonempty with e | nonempty
  · simp [e]
  let N := s.max' nonempty
  have hN := hs N (s.max'_mem nonempty)
  apply prime_harmonic_square_set s N hN.1.one_lt
  intro p hp
  obtain ⟨pr, _, lt⟩ := hs p hp
  refine ⟨pr, s.le_max' p hp, ?_⟩
  have lt' : N ^ h < (p ^ 2) ^ h := by
    rw [← pow_mul]
    exact (hN.2.1.trans_lt lt).trans_le (Nat.pow_le_pow_right pr.pos (by omega))
  by_contra! bad
  exact lt'.not_ge (Nat.pow_le_pow_left bad.le h)

open Finset

-- Dominate a sparse tail by the full telescoping sum.
private lemma sharp_tail396 (s : Finset ℕ) (k : ℕ) (f g : ℕ → ℝ)
    (lo : ∀ n ∈ s, k ≤ n)
    (cost : ∀ n ≥ k, 0 ≤ f n ∧ f n ≤ g n - g (n+1))
    (pos : ∀ n ≥ k, 0 ≤ g n) : ∑ n ∈ s, f n ≤ g k := by
  let M := k + s.sup id + 1
  have km : k ≤ M := by unfold M; omega
  have inc : s ⊆ Ico k M := by
    intro n hn
    have h : n ≤ s.sup id := le_sup (f := id) hn
    exact mem_Ico.mpr ⟨lo n hn, by unfold M; omega⟩
  calc
    _ ≤ ∑ n ∈ Ico k M, f n := sum_le_sum_of_subset_of_nonneg inc
      (fun n hn _ => (cost n (mem_Ico.mp hn).1).1)
    _ ≤ ∑ n ∈ Ico k M, (g n - g (n+1)) :=
      sum_le_sum fun n hn => (cost n (mem_Ico.mp hn).1).2
    _ ≤ g k := by
      rw [sum_Ico_eq_sub _ km, sum_range_sub', sum_range_sub']
      linarith only [pos M km]

theorem sharp_sum396 {T B u : ℕ} (ht : 0 < T) (hu : 2 ≤ u) (hb : 2^u ≤ B)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ B < p ∧ p^u ≤ T) :
    (∑ p ∈ P, (2 / (p : ℝ)^2 + (1/2 : ℝ)^(Nat.log p T - 1) / p)) ≤ 18 / (2:ℝ)^u := by
  have small : (∑ p ∈ P, 2 / (p : ℝ)^2) ≤ 2 / (2:ℝ)^u := by
    let g := fun n : ℕ => 2 / ((n : ℝ) - 1)
    have large (n : ℕ) (hn : 2^u + 1 ≤ n) : 1 < (n : ℝ) := by
      have : 0 < (2:ℕ)^u := by positivity
      exact_mod_cast (show 1 < n by omega)
    have key : ∀ n : ℕ, 2^u + 1 ≤ n → 0 ≤ 2 / (n : ℝ)^2 ∧
        2 / (n : ℝ)^2 ≤ g n - g (n+1) := by
      intro n hn
      have hn' := large n hn
      have hpos : 0 < (n : ℝ) - 1 := by linarith
      have hn0 : 0 < (n : ℝ) := by linarith
      refine ⟨by positivity, ?_⟩
      simp only [g, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      linarith
    have pos (n : ℕ) (hn : 2^u + 1 ≤ n) : 0 ≤ g n :=
      div_nonneg (by norm_num) (sub_nonneg.mpr (large n hn).le)
    have bound := sharp_tail396 P (2^u + 1) (fun n => 2 / (n : ℝ)^2) g
      (fun p hm => Nat.succ_le_of_lt (hb.trans_lt (hp p hm).2.1)) key pos
    simpa only [g, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      add_sub_cancel_right] using bound
  let d := fun p => Nat.log p T
  let H := P.image d
  have lo (h : ℕ) (hh : h ∈ H) : u ≤ h := by
    obtain ⟨p, hm, rfl⟩ := mem_image.mp hh
    exact Nat.le_log_of_pow_le (hp p hm).1.one_lt (hp p hm).2.2
  have tail : (∑ h ∈ H, (1/2 : ℝ)^h) ≤ 2 / (2:ℝ)^u := by
    have cost (n : ℕ) (_ : u ≤ n) : 0 ≤ (1/2 : ℝ)^n ∧
        (1/2 : ℝ)^n ≤ 2 * (1/2 : ℝ)^n - 2 * (1/2 : ℝ)^(n+1) := by
      refine ⟨by positivity, le_of_eq ?_⟩
      rw [pow_succ]
      ring
    have bound := sharp_tail396 H u (fun h => (1/2 : ℝ)^h) (fun h => 2 * (1/2 : ℝ)^h)
      lo cost (fun _ _ => by positivity)
    simpa only [div_pow, one_pow, ← mul_div_assoc, mul_one] using bound
  have geom : (∑ p ∈ P, (1/2 : ℝ)^(d p - 1) / (p : ℝ)) ≤
      8 * ∑ h ∈ H, (1/2 : ℝ)^h := by
    have cover : ∀ p ∈ P, d p ∈ H := fun p hp' => mem_image_of_mem d hp'
    rw [← sum_fiberwise_of_maps_to cover, mul_sum]
    refine sum_le_sum ?_
    intro h hh
    have lh := lo h hh
    let s := P.filter fun p => d p = h
    have sh : ∀ p ∈ s, Nat.Prime p ∧ p^h ≤ T ∧ T < p^(h+1) := by
      intro p hm
      obtain ⟨hm', e⟩ := mem_filter.mp hm
      have pr := (hp p hm').1
      rw [← e]
      exact ⟨pr, Nat.pow_log_le_self p ht.ne', Nat.lt_pow_succ_log_self pr.one_lt T⟩
    calc
      _ = (1/2 : ℝ)^(h-1) * ∑ p ∈ s, (1:ℝ) / p := by
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro p hm
        rw [(mem_filter.mp hm).2, ← mul_div_assoc, mul_one]
      _ ≤ (1/2 : ℝ)^(h-1) * 4 :=
        mul_le_mul_of_nonneg_left (prime_harmonic_band s T h (by omega) sh) (by positivity)
      _ = 8 * (1/2 : ℝ)^h := by
        have e : (1/2 : ℝ)^h = (1/2 : ℝ)^(h-1) * (1/2 : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [e]
        ring
  rw [sum_add_distrib]
  exact (add_le_add small (geom.trans (mul_le_mul_of_nonneg_left tail
    (by norm_num : (0:ℝ) ≤ 8)))).trans (by exact le_of_eq (by ring))

open scoped Classical

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R34_H2_R2.H2 := by
  intro k A D u B T hA hD hu kb ab db ub hT n
  have b2 : 2 ≤ B := (Nat.le_self_pow (show u ≠ 0 by omega) 2).trans ub
  let ε : ℝ := 18 / (2:ℝ)^u
  let P := (range (T+1)).filter fun p : ℕ => p.Prime ∧ B < p ∧ p^u ≤ T
  have hp : ∀ p ∈ P, Nat.Prime p ∧ B < p ∧ p^u ≤ T :=
    fun _ hm => (mem_filter.mp hm).2
  let F := fun (i p : ℕ) => (range T).filter (fun t =>
        (n t).centralBinom.factorization p < (n t - i).factorization p)
  let E := (range T).filter (fun t => ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ u ≤ T ∧
        ∃ i ≤ k, (n t).centralBinom.factorization p < (n t - i).factorization p)
  have cover : E ⊆ (range (k+1)).biUnion (fun i => P.biUnion (F i)) := by
    intro t ht
    obtain ⟨ht', p, pr, bp, pt, i, ik, bad⟩ := mem_filter.mp ht
    have pT := (Nat.le_self_pow (show u ≠ 0 by omega) p).trans pt
    exact mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_biUnion.mpr
      ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), pr, bp, pt⟩, mem_filter.mpr ⟨ht', bad⟩⟩⟩
  have total : E.card ≤ ∑ i ∈ range (k+1), ∑ p ∈ P, (F i p).card := by
    apply ((card_le_card cover).trans card_biUnion_le).trans
    exact sum_le_sum (fun _ _ => card_biUnion_le)
  have bysite (i : ℕ) (hi : i ∈ range (k+1)) :
      (∑ p ∈ P, ((F i p).card : ℝ)) ≤ 2 * (D:ℝ) * T * ε := by
    have ik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    have hs := sharp_sum396 hT hu ub P hp
    apply le_trans _ (mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * (D:ℝ) * T by positivity))
    rw [mul_sum]
    refine sum_le_sum ?_
    intro p hm
    obtain ⟨pr, bp, pt⟩ := hp p hm
    have hlog : 2 ≤ Nat.log p T := hu.trans (Nat.le_log_of_pow_le pr.one_lt pt)
    exact Sharp396.bad_count_two hA hD kb ab db b2
      pr bp ik hlog (Nat.pow_log_le_self p (by omega : T ≠ 0))
  have total' : (E.card : ℝ) ≤ ∑ i ∈ range (k+1), ∑ p ∈ P, ((F i p).card : ℝ) := by
    exact_mod_cast total
  have est := total'.trans (sum_le_sum bysite)
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at est
  have last : (2 : ℝ)^u * E.card ≤ 36 * (D:ℝ) * (k+1 : ℝ) * T := by
    calc
      _ ≤ (2 : ℝ)^u * ((k+1 : ℝ) * (2 * (D:ℝ) * T * ε)) :=
        mul_le_mul_of_nonneg_left est (by positivity)
      _ = _ := by
        unfold ε
        field_simp
        <;> ring
  change 2^u * E.card ≤ 36 * D * (k+1) * T
  exact_mod_cast last
