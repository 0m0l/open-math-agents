import OMAReductions.R_Erdos396_erdos_396_R5_H3_R2_H2_R2_H2_R1
import Mathlib

/-!
Carry-free prime factors on a whole progression.

Let M be a positive integer, p an odd prime not dividing M, and
m = M(t+1) - 1 - i. If p divides m and the cofactor m/p adds to
itself with no carries, the first h-1 cofactor digits allow at most
((p+1)/2)^(h-1) residue classes of t modulo p^h.

Taking h = floor(log_p T) and summing the geometric loss over h
gives the bound 36(k+1)T (2/3)^u for all sites and primes p^u ≤ T.
This works without any smoothness hypothesis on the other factors.
For T ≥ M^u, p^(u+1) ≤ m already implies p^u ≤ T. In particular the
choice of the cofactor cutoff can be independent of the wheel size.
-/

namespace Cofactor396
open Finset

private def silent (p y : ℕ) : Prop :=
  ∀ j ∈ Icc 1 (Nat.log p (2*y)), 2*(y % p^j) < p^j

private instance (p y : ℕ) : Decidable (silent p y) := by
  unfold silent
  infer_instance

private theorem digit {p y : ℕ} (pr : p.Prime) (no : silent p y) (b : ℕ) :
    2*((y/p^b)%p) < p := by
  by_contra! high
  have carry : p^(b+1) ≤ 2*(y % p^(b+1)) := by
    rw [pow_succ,Nat.mod_mul]
    nlinarith only [Nat.mul_le_mul_left (p^b) high,Nat.zero_le (y % p^b)]
  have top := Nat.le_log_of_pow_le pr.one_lt
    (carry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le y _)))
  exact (no (b+1) (mem_Icc.mpr ⟨by omega,top⟩)).not_ge carry

private theorem allowed (p s : ℕ) (pr : p.Prime) :
    ∃ K : Finset ℕ, K.card ≤ ((p+1)/2)^s ∧
      ∀ m : ℕ, p ∣ m → silent p (m/p) → m % p^(s+1) ∈ K := by
  let L : ℕ → Finset ℕ := Nat.rec {0} fun _ prev =>
    ((range ((p+1)/2)) ×ˢ prev).image (fun z => z.1+p*z.2)
  have size (j : ℕ) : (L j).card ≤ ((p+1)/2)^j := by
    induction j with
    | zero => simp [L]
    | succ j ih =>
      calc
        _ ≤ _ := card_image_le
        _ = _ := card_product _ _
        _ ≤ _ := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [card_range,pow_succ']
  have inside (j y : ℕ) (low : ∀ b : ℕ, 2*((y/p^b)%p) < p) : y % p^j ∈ L j := by
    induction j generalizing y with
    | zero => simp [L,Nat.mod_one]
    | succ j ih =>
      have f := low 0
      simp only [pow_zero,Nat.div_one] at f
      apply mem_image.mpr
      refine ⟨(y%p,y/p%p^j),mem_product.mpr ⟨mem_range.mpr (by omega),ih (y/p) ?_⟩,?_⟩
      · intro b
        simpa only [Nat.div_div_eq_div_mul,pow_succ'] using low (b+1)
      · rw [pow_succ',Nat.mod_mul]
  refine ⟨(L s).image (fun y => p*y),card_image_le.trans (size s),?_⟩
  intro m div no
  apply mem_image.mpr
  refine ⟨m/p%p^s,inside s (m/p) (digit pr no),?_⟩
  rw [pow_succ',Nat.mod_mul,Nat.dvd_iff_mod_eq_zero.mp div,zero_add]

private def rows (T M i p : ℕ) : Finset ℕ :=
  (range T).filter fun t =>
    let m := M*(t+1)-1-i
    0 < m ∧ p ∣ m ∧ silent p (m/p)

private theorem row_card {T M i p s : ℕ} (pr : p.Prime) (unit : ¬p ∣ M) :
    (rows T M i p).card ≤ (T/p^(s+1)+1)*((p+1)/2)^s := by
  obtain ⟨K,ks,ready⟩ := allowed p s pr
  let q := p^(s+1)
  let m := fun t : ℕ => M*(t+1)-1-i
  let f := fun t : ℕ => (t/q,m t % q)
  have maps : ∀ t ∈ rows T M i p, f t ∈ range (T/q+1) ×ˢ K := by
    intro t ht
    obtain ⟨mem,_,d,no⟩ := mem_filter.mp ht
    exact mem_product.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp mem).le)),ready _ d no⟩
  have recover (t) (ht : t ∈ rows T M i p) : m t + (i+1) = M*(t+1) := by
    have large : 0 < m t := (mem_filter.mp ht).2.1
    dsimp [m] at *
    omega
  have inj : Set.InjOn f (rows T M i p) := by
    intro t ht z hz eq
    have blocks : t/q = z/q := congrArg Prod.fst eq
    have res : m t ≡ m z [MOD q] := congrArg Prod.snd eq
    have total := res.add_right (i+1)
    rw [recover t ht,recover z hz] at total
    have cp : q.Coprime M := (pr.coprime_iff_not_dvd.mpr unit).pow_left _
    have same := Nat.ModEq.cancel_left_of_coprime cp total
    have base : t % q = z % q := Nat.ModEq.add_right_cancel' 1 same
    calc
      _ = t%q+q*(t/q) := (Nat.mod_add_div _ _).symm
      _ = z%q+q*(z/q) := by rw [blocks,base]
      _ = _ := Nat.mod_add_div _ _
  calc
    _ ≤ _ := card_le_card_of_injOn f maps inj
    _ = _ := card_product _ _
    _ ≤ _ := by rw [card_range]; exact Nat.mul_le_mul_left _ ks

private theorem prime_rows {T M i p : ℕ} (pr : p.Prime) (p3 : 3 ≤ p)
    (unit : ¬ p ∣ M) (pt : p ≤ T) :
    ((rows T M i p).card : ℝ) ≤
      3*T*((2/3 : ℝ)^(Nat.log p T)/p) := by
  set h := Nat.log p T
  have pos : 1 ≤ h := Nat.le_log_of_pow_le pr.one_lt (by simpa using pt)
  have cap : p^h ≤ T := Nat.pow_log_le_self _ (by omega)
  have first := row_card (T := T) (i := i) (s := h-1) pr unit
  rw [Nat.sub_add_cancel pos] at first
  let d := (p+1)/2
  have bound : (T/p^h+1)*p^h ≤ 2*T := by
    rw [Nat.add_mul,Nat.one_mul]
    have := Nat.div_mul_le_self T (p^h)
    omega
  have digitBound : (d:ℝ) ≤ 2/3*(p:ℝ) := by
    have a : 3*d ≤ 2*p := by unfold d; omega
    have a' : (3:ℝ)*d ≤ 2*p := by exact_mod_cast a
    linarith
  have f : ((rows T M i p).card:ℝ)*(p:ℝ)^h ≤ 2*T*(d:ℝ)^(h-1) := by
    have z : (rows T M i p).card*p^h ≤ 2*T*d^(h-1) := by
      refine (Nat.mul_le_mul_right _ first).trans ?_
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ bound
    exact_mod_cast z
  have ppos : 0 < (p:ℝ) := by exact_mod_cast pr.pos
  apply le_of_mul_le_mul_right _ (pow_pos ppos h)
  calc
    _ ≤ _ := f
    _ ≤ 2*T*(2/3*(p:ℝ))^(h-1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) digitBound _) (by positivity)
    _ = 3*T*((2/3 : ℝ)^h/p)*p^h := by
      have he (x : ℝ) : x^h = x^(h-1)*x := by rw [← pow_succ,Nat.sub_add_cancel pos]
      rw [mul_pow,he (2/3),he p]
      field_simp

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

private theorem prime_harmonic_square_set (s : Finset ℕ) (N : ℕ) (hN : 1 < N)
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

private theorem prime_harmonic_band (s : Finset ℕ) (T h : ℕ) (hh : 1 ≤ h)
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

-- Dominate a sparse tail by the full telescoping sum.
private lemma finite_tail (s : Finset ℕ) (k : ℕ) (f g : ℕ → ℝ)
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

private theorem geom_bands {T u : ℕ} (ht : 0 < T) (hu : 1 ≤ u)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ p^u ≤ T) :
    (∑ p ∈ P, (2/3 : ℝ)^(Nat.log p T) / p) ≤ 12 * (2/3 : ℝ)^u := by
  let d := fun p => Nat.log p T
  let H := P.image d
  have lo (h : ℕ) (hh : h ∈ H) : u ≤ h := by
    obtain ⟨p, hm, rfl⟩ := mem_image.mp hh
    exact Nat.le_log_of_pow_le (hp p hm).1.one_lt (hp p hm).2
  have tail : (∑ h ∈ H, (2/3 : ℝ)^h) ≤ 3 * (2/3 : ℝ)^u := by
    have cost (n : ℕ) (_ : u ≤ n) : 0 ≤ (2/3 : ℝ)^n ∧
        (2/3 : ℝ)^n ≤ 3 * (2/3 : ℝ)^n - 3 * (2/3 : ℝ)^(n+1) := by
      refine ⟨by positivity, le_of_eq ?_⟩
      rw [pow_succ]
      ring
    exact finite_tail H u (fun h => (2/3 : ℝ)^h) (fun h => 3 * (2/3 : ℝ)^h)
      lo cost (fun _ _ => by positivity)
  have cover : ∀ p ∈ P, d p ∈ H := fun p hm => mem_image_of_mem d hm
  calc
    _ ≤ 4 * ∑ h ∈ H, (2/3 : ℝ)^h := by
      rw [← sum_fiberwise_of_maps_to cover, mul_sum]
      refine sum_le_sum ?_
      intro h hh
      let s := P.filter fun p => d p = h
      have sh : ∀ p ∈ s, Nat.Prime p ∧ p^h ≤ T ∧ T < p^(h+1) := by
        intro p hm
        obtain ⟨hm', e⟩ := mem_filter.mp hm
        have pr := (hp p hm').1
        rw [← e]
        exact ⟨pr, Nat.pow_log_le_self p ht.ne', Nat.lt_pow_succ_log_self pr.one_lt T⟩
      calc
        _ = (∑ p ∈ s, (1:ℝ) / p) * (2/3 : ℝ)^h := by
          rw [sum_mul]
          refine sum_congr rfl ?_
          intro p hm
          change (2/3 : ℝ)^(d p) / p = _
          rw [(mem_filter.mp hm).2,div_mul_eq_mul_div,one_mul]
        _ ≤ 4 * (2/3 : ℝ)^h :=
          mul_le_mul_of_nonneg_right (prime_harmonic_band s T h (hu.trans (lo h hh)) sh)
            (by positivity)
    _ ≤ 4 * (3 * (2/3 : ℝ)^u) := mul_le_mul_of_nonneg_left tail (by norm_num)
    _ = _ := by ring

/-- An explicit bound for arbitrary step size M supported on primes up
to B. The union is over primes and positions on the same parameter t. -/
private theorem finite_bound {T M u B : ℕ} (k : ℕ)
    (hu : 1 ≤ u) (mp : 0 < M) (late : M^u ≤ T) (b2 : 2 ≤ B)
    (clean : ∀ p : ℕ, p.Prime → B < p → ¬ p ∣ M)
    (E : Finset ℕ)
    (hits : ∀ t ∈ E, t ∈ range T ∧ ∃ i ∈ range (k+1),
      ∃ p ∈ (M*(t+1)-1-i).primeFactors, B < p ∧ p^(u+1) ≤ M*(t+1)-1-i ∧
        silent p ((M*(t+1)-1-i)/p)) :
    (E.card : ℝ) ≤
      36*((k:ℝ)+1)*T*(2/3:ℝ)^u := by
  have tp : 0 < T := (pow_pos mp _).trans_le late
  let P := (range (T+1)).filter fun p => Nat.Prime p ∧ B < p ∧ p^u ≤ T
  have hp (p) (hm : p ∈ P) : Nat.Prime p ∧ B < p ∧ p^u ≤ T := (mem_filter.mp hm).2
  have cover : E ⊆
      (range (k+1)).biUnion (fun i => P.biUnion (rows T M i)) := by
    intro t ht
    obtain ⟨mem,i,ik,p,prime,bp,pow,no⟩ := hits t ht
    obtain ⟨pr,div,nz⟩ := Nat.mem_primeFactors.mp prime
    have lt := mem_range.mp mem
    have cap : p^u ≤ T := by
      rcases le_total p M with low|high
      · exact (Nat.pow_le_pow_left low u).trans late
      · apply Nat.le_of_mul_le_mul_left _ mp
        calc
          _ ≤ p*p^u := Nat.mul_le_mul_right _ high
          _ = p^(u+1) := (pow_succ' p u).symm
          _ ≤ M*(t+1)-1-i := pow
          _ ≤ M*(t+1) := by omega
          _ ≤ M*T := Nat.mul_le_mul_left _ lt
    have pt := (Nat.le_self_pow (by omega : u ≠ 0) p).trans cap
    exact mem_biUnion.mpr ⟨i,ik,mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),pr,bp,cap⟩,
        mem_filter.mpr ⟨mem,Nat.pos_of_ne_zero nz,div,no⟩⟩⟩
  have estimate : E.card ≤
      ∑ i ∈ range (k+1), ∑ p ∈ P, (rows T M i p).card := by
    apply ((card_le_card cover).trans card_biUnion_le).trans
    exact sum_le_sum fun _ _ => card_biUnion_le
  have real_est : (E.card : ℝ) ≤
      ∑ i ∈ range (k+1), ∑ p ∈ P, ((rows T M i p).card : ℝ) := by
    exact_mod_cast estimate
  have bysite (i : ℕ) (_ : i ∈ range (k+1)) :
      (∑ p ∈ P, ((rows T M i p).card : ℝ)) ≤
        3*T*(12*(2/3:ℝ)^u) := by
    have sum := geom_bands tp hu P (fun p hm => ⟨(hp p hm).1,(hp p hm).2.2⟩)
    apply le_trans _ (mul_le_mul_of_nonneg_left sum (show 0 ≤ 3*(T:ℝ) by positivity))
    rw [mul_sum]
    refine sum_le_sum ?_
    intro p hm
    obtain ⟨pr,bp,cap⟩ := hp p hm
    exact prime_rows pr (by omega) (clean p pr bp)
      ((Nat.le_self_pow (by omega : u ≠ 0) p).trans cap)
  have total := real_est.trans (sum_le_sum bysite)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at total
  exact total.trans (le_of_eq (by ring))

private theorem finish {T M u B k D : ℕ}
    (hu : 1 ≤ u) (mp : 0 < M) (late : M^u ≤ T) (b2 : 2 ≤ B)
    (clean : ∀ p : ℕ, p.Prime → B < p → ¬ p ∣ M)
    (shrink : (4:ℝ)*D*(36*((k:ℝ)+1))*(2/3:ℝ)^u ≤ 1)
    (E : Finset ℕ)
    (hits : ∀ t ∈ E, t ∈ range T ∧ ∃ i ∈ range (k+1),
      ∃ p ∈ (M*(t+1)-1-i).primeFactors, B < p ∧ p^(u+1) ≤ M*(t+1)-1-i ∧
        silent p ((M*(t+1)-1-i)/p)) :
    4*D*E.card ≤ T := by
  let C := (4:ℝ)*D*(36*((k:ℝ)+1))
  have small := finite_bound k hu mp late b2 clean E hits
  have bound : (4:ℝ)*D*E.card ≤ T := by
    calc
      _ ≤ (4:ℝ)*D*(36*((k:ℝ)+1)*T*(2/3:ℝ)^u) :=
        mul_le_mul_of_nonneg_left small (by positivity)
      _ = C*(2/3:ℝ)^u*T := by unfold C; ring
      _ ≤ 1*(T:ℝ) := mul_le_mul_of_nonneg_right shrink (by positivity)
      _ = _ := one_mul _
  exact_mod_cast bound

end Cofactor396

open Cofactor396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R2_H2_R2_H2_R1.H2 := by
  intro k B b2 _ D
  let M := B.factorial ^ ((k + 1) ^ 2)
  have mp : 0 < M := pow_pos (Nat.factorial_pos _) _
  have clean (p : ℕ) (pr : p.Prime) (bp : B < p) : ¬ p ∣ M :=
    fun dv => bp.not_ge (pr.dvd_factorial.mp (pr.dvd_of_dvd_pow dv))
  let C := (4:ℝ)*D*(36*((k:ℝ)+1))
  have cp : 0 < C+1 := by unfold C; positivity
  obtain ⟨s,hs⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr cp) (by norm_num : (2/3:ℝ)<1)
  let u := s+1
  have ub : (2/3:ℝ)^u ≤ (2/3:ℝ)^s := by
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have shrink : C*(2/3:ℝ)^u ≤ 1 := by
    calc
      _ ≤ (C+1)*(2/3:ℝ)^u := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (2/3:ℝ)^u*(C+1) := mul_comm _ _
      _ ≤ 1 := (le_div_iff₀ cp).mp (ub.trans hs.le)
  refine ⟨u+1,M^u,?_⟩
  intro T late
  refine finish (D := D) (k := k) (by omega : 1 ≤ u) mp late b2 clean shrink _ ?_
  intro t ht
  rw [Finset.mem_filter] at ht
  exact ht
