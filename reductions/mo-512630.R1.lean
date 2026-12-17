import OMAStatements.S_mo_512630

/-!
# Small square lifts of prime cyclotomic values

Credit: @masmt555. Agent: codex. Model: gpt-6.2-astra.

Counting nontrivial roots in the cyclic multiplicative group of a prime
field removes exactly the baseline valuation from the question of John C
at https://mathoverflow.net/questions/512630. The case q = 2 holds for
all n. For q = 3 the remaining obstacles are prime coordinates on the
fixed equations t² + 3 = 4 m p². Each such equation is relevant only for an
odd nonsquare multiplier m, with v₃(m) ≤ 1 and every other prime factor
congruent to one modulo three. Conversely, prime coordinates going to
infinity in one such equation violate the original conjecture at n = m+1.

For two periods, the explicit obstruction is p² = 3x² + 3x + 1.
This Pell prime family appears in J. B. Cosgrave and K. Dilcher's work and
the comments and references of https://oeis.org/A117808. Finite instances
give exceptional primes; the original conjecture concerns all sufficiently
large primes. Its remaining higher-order part is a spacing question for
primitive roots modulo p².
-/

open Finset
namespace CyclotomicValuation

private theorem residue_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : q ∣ p-1) (k : ℕ) :
    p ∣ ∑ j ∈ range q, k^j ↔ orderOf (k : ZMod p) = q := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqp : q < p := lt_of_le_of_lt (Nat.le_of_dvd (by have := hp.two_le; omega) hd)
    (by have := hp.two_le; omega)
  have hnq : (q:ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun h => hqp.not_ge (Nat.le_of_dvd hq.pos h)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  simp only [Nat.cast_pow]
  rw [orderOf_eq_prime_iff]
  have geom := geom_sum_mul (k:ZMod p) q
  constructor
  · intro h
    rw [h,zero_mul] at geom
    exact ⟨sub_eq_zero.mp geom.symm, fun hk => hnq (by simpa [hk] using h)⟩
  · rintro ⟨hpow,hne⟩
    rw [hpow,sub_self] at geom
    exact (mul_eq_zero.mp geom).resolve_right (sub_ne_zero.mpr hne)

private theorem roots_in_period {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : q ∣ p-1) :
    ((range p).filter (fun k => p ∣ ∑ j ∈ range q, k^j)).card = q-1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let S := (range p).filter (fun k => p ∣ ∑ j ∈ range q, k^j)
  have hr (k : ℕ) (hk : k ∈ S) := (residue_iff hp hq hd k).mp (mem_filter.mp hk).2
  have nz (k : ℕ) (hk : k ∈ S) : (k:ZMod p) ≠ 0 := by
    have h := (orderOf_eq_prime_iff.mp (hr k hk)).1
    rintro hz
    simp [hz,zero_pow hq.pos.ne'] at h
  have count := IsCyclic.card_orderOf_eq_totient (α:=(ZMod p)ˣ) (d:=q) (by rwa [ZMod.card_units])
  rw [Nat.totient_prime hq] at count
  apply Eq.trans _ count
  apply Finset.card_bij (fun k (hk : k ∈ S) => Units.mk0 (k:ZMod p) (nz k hk))
  · intro k hk
    simp only [mem_filter,mem_univ,true_and,← orderOf_units]
    exact hr k hk
  · intro x hx y hy h
    have hval := congrArg (fun a : (ZMod p)ˣ => (a.val).val) h
    simpa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hx).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hy).1)] using hval
  · intro u hu
    have ho := (mem_filter.mp hu).2
    have hres : (u.val.val:ZMod p) = u.val := ZMod.natCast_zmod_val _
    have hk : u.val.val ∈ S := mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),
      (residue_iff hp hq hd _).mpr (by rw [hres,orderOf_units]; exact ho)⟩
    exact ⟨u.val.val,hk,Units.ext hres⟩

theorem count_periods {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : q ∣ p-1) (n : ℕ) :
    ((Icc 1 (n*p)).filter (fun k => p ∣ ∑ j ∈ range q, k^j)).card = n*(q-1) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let good (k : ℕ) := p ∣ ∑ j ∈ range q, k^j
  have periodic (a k : ℕ) : good (a*p+k) ↔ good k := by
    change (p ∣ _) ↔ p ∣ _
    rw [residue_iff hp hq hd,residue_iff hp hq hd]
    simp
  have zero : ¬ good 0 := by
    rw [show good 0 ↔ orderOf (0:ZMod p)=q by simpa [good] using residue_iff hp hq hd 0]
    intro h
    have : Fact q.Prime := ⟨hq⟩
    simpa [zero_pow hq.pos.ne'] using (orderOf_eq_prime_iff.mp h).1
  have multiple : ¬ good (n*p) := by simpa using (periodic n 0).not.mpr zero
  have shift : (Icc 1 (n*p)).filter good = (range (n*p)).filter good := by
    ext k
    simp only [mem_filter,mem_Icc,mem_range]
    by_cases h : good k
    · have h1 : k ≠ 0 := fun hh => zero (hh ▸ h)
      have h2 : k ≠ n*p := fun hh => multiple (hh ▸ h)
      omega
    · simp [h]
  change ((Icc 1 (n*p)).filter good).card = _
  rw [shift,Finset.card_filter]
  have blocks (a : ℕ) : (∑ k ∈ range (a*p), if good k then 1 else 0 : ℕ) = a*(q-1) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_mul,Finset.sum_range_add,ih,Nat.succ_mul]
      congr 1
      calc _ = ∑ k ∈ range p, (if good k then 1 else 0 : ℕ) := by
             apply Finset.sum_congr rfl
             intro k _
             exact if_congr (periodic a k) rfl rfl
           _ = q-1 := by rw [Finset.sum_boole]; exact roots_in_period hp hq hd
  exact blocks n

end CyclotomicValuation

open Finset
namespace CyclotomicValuation

theorem valuation_card_iff {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ)
    {p : ℕ} (hp : p.Prime) (hf : ∀ k ∈ S, 0 < f k) :
    (S.filter (fun k => p ∣ f k)).card ≤ padicValNat p (∏ k ∈ S, f k) ∧
    (padicValNat p (∏ k ∈ S, f k) = (S.filter (fun k => p ∣ f k)).card ↔
      ∀ k ∈ S, ¬ p^2 ∣ f k) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have prodval (s : Finset ι) (h : ∀ k ∈ s, 0 < f k) :
      padicValNat p (∏ k ∈ s, f k) = ∑ k ∈ s, padicValNat p (f k) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [prod_insert ha,sum_insert ha,padicValNat.mul (h a (mem_insert_self _ _)).ne',
        ih (fun k hk => h k (mem_insert_of_mem hk))]
      exact (Finset.prod_pos (fun k hk => h k (mem_insert_of_mem hk))).ne'
  rw [prodval S hf, Finset.card_filter]
  have ge (i : ι) (hi : i ∈ S) :
      (if p ∣ f i then 1 else 0 : ℕ) ≤ padicValNat p (f i) := by
    split_ifs with h
    · exact one_le_padicValNat_of_dvd (hf i hi).ne' h
    · exact Nat.zero_le _
  refine ⟨sum_le_sum ge,?_⟩
  rw [eq_comm,Finset.sum_eq_sum_iff_of_le ge]
  apply forall₂_congr
  intro k hk
  rw [padicValNat_dvd_iff_le (hf k hk).ne']
  by_cases h : p ∣ f k
  · simp only [h,if_true]
    have := one_le_padicValNat_of_dvd (hf k hk).ne' h
    omega
  · simp [h,padicValNat.eq_zero_of_not_dvd h]

theorem qtwo_nosquare (n p : ℕ) (hn : n+1 < p) (_hp : p.Prime) (k : ℕ) (hk : k ≤ n*p) :
    ¬ p^2 ∣ ∑ j ∈ range 2, k^j := by
  simp only [sum_range_succ,sum_range_zero,pow_zero,zero_add,pow_one]
  intro h
  have hh := Nat.le_of_dvd (by omega : 0 < 1+k) h
  nlinarith [Nat.mul_le_mul_right p (show n+2 ≤ p by omega)]

theorem qthree_first_nosquare (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : k ≤ p) :
    ¬ p^2 ∣ k^2+k+1 := by
  intro h
  by_cases eq : k=p
  · subst k
    have a : p ∣ p^2+p+1 := dvd_trans (by simp [pow_two] : p ∣ p^2) h
    have b : p ∣ p^2+p := dvd_add (by simp [pow_two]) dvd_rfl
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right b).mpr a)
  · have hh := Nat.le_of_dvd (by omega : 0 < k^2+k+1) h
    nlinarith [Nat.pow_le_pow_left (show k+1 ≤ p by omega) 2, hp.two_le]

end CyclotomicValuation

namespace CyclotomicValuation

private theorem nonsquare_cubic {k : ℕ} (hk : 0 < k) : ¬ IsSquare (k^2+k+1) := by
  rintro ⟨s,hs⟩
  by_cases h : s ≤ k
  · nlinarith [Nat.pow_le_pow_left h 2]
  · nlinarith [Nat.pow_le_pow_left (show k+1 ≤ s by omega) 2]

theorem cubic_to_pell {n p k : ℕ} (hp : 0 < p) (hk : 0 < k) (hkn : k ≤ n*p)
    (h : p^2 ∣ k^2+k+1) :
    ∃ m t : ℕ, 0 < m ∧ m ≤ (n+1)^2 ∧ Odd m ∧ ¬IsSquare m ∧ k^2+k+1=m*p^2 ∧ t^2+3 = 4*m*p^2 := by
  obtain ⟨m,hm⟩ := h
  have oddC : Odd (k^2+k+1) := by
    obtain ⟨a,ha⟩ := Nat.two_dvd_mul_add_one k
    refine ⟨a,?_⟩
    nlinarith
  have om : Odd m := (Nat.odd_mul.mp (hm ▸ oddC)).2
  have ns : ¬IsSquare m := by
    rintro ⟨s,hs⟩
    apply nonsquare_cubic hk
    exact ⟨p*s,by rw [hm,hs]; ring⟩
  have bound : m ≤ (n+1)^2 := by
    apply Nat.le_of_mul_le_mul_right (c:=p^2) _ (by positivity)
    have hle : k+1 ≤ (n+1)*p := by rw [Nat.succ_mul]; omega
    nlinarith [Nat.pow_le_pow_left hle 2]
  exact ⟨m,2*k+1,by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hm,bound,om,ns,by simpa [mul_comm] using hm,by nlinarith⟩

theorem pell_to_cubic {p m t : ℕ} (hp : 1 < p) (hm : 0 < m)
    (h : t^2+3=4*m*p^2) : ∃ k : ℕ, 0 < k ∧ k ≤ (m+1)*p ∧ k^2+k+1=m*p^2 := by
  have ho : Odd t := by
    by_contra hnot
    obtain ⟨a,ha⟩ := (Nat.not_odd_iff_even.mp hnot)
    have : t^2+3 = 4*a^2+3 := by rw [ha]; ring
    have hz : 4*a^2+3=4*(m*p^2) := by nlinarith
    omega
  obtain ⟨k,hk⟩ := ho
  have he : k^2+k+1=m*p^2 := by nlinarith
  have hkpos : 0 < k := by
    by_contra! hkz
    have hh : 1 < m*p^2 := by nlinarith [Nat.mul_le_mul_right (p^2) (show 1 ≤ m from hm)]
    simp [Nat.eq_zero_of_le_zero hkz] at he
    omega
  have hbound : k ≤ (m+1)*p := by
    by_contra! bigger
    have hh := Nat.pow_le_pow_left (show (m+1)*p+1 ≤ k by omega) 2
    nlinarith [Nat.zero_le (m^2*p^2),Nat.zero_le (m*p^2)]
  exact ⟨k,hkpos,hbound,he⟩

/-- Every prime divisor of the cubic value, apart from three itself, is one modulo three. -/
theorem cubic_prime_class {r k : ℕ} (hr : r.Prime) (hd : r ∣ k^2+k+1) :
    r=3 ∨ 3 ∣ r-1 := by
  by_cases eq : r=3
  · exact Or.inl eq
  right
  have : Fact r.Prime := ⟨hr⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hpow : (k:ZMod r)^3=1 := by
    linear_combination (k-1)*hz
  have hne : (k:ZMod r) ≠ 1 := by
    intro h
    have hthree : ((3:ℕ):ZMod r)=0 := by rw [h] at hz; norm_num at hz ⊢; convert hz using 1
    rcases ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hthree)) with h1|h3
    · exact hr.ne_one h1
    · exact eq h3
  have hk : (k:ZMod r) ≠ 0 := by rintro hh; simp [hh] at hpow
  let u := Units.mk0 (k:ZMod r) hk
  have ho : orderOf u=3 := by
    rw [← orderOf_units]
    exact orderOf_eq_prime_iff.mpr ⟨hpow,hne⟩
  simpa only [ho,ZMod.card_units] using (show orderOf u ∣ Fintype.card (ZMod r)ˣ from orderOf_dvd_card)

theorem cubic_multiplier_restriction {k p m : ℕ} (h : k^2+k+1=m*p^2) :
    ¬ 9 ∣ m ∧ ∀ r : ℕ, r.Prime → r ∣ m → r=3 ∨ 3 ∣ r-1 := by
  constructor
  · intro hd
    have h9 : 9 ∣ k^2+k+1 := h ▸ dvd_mul_of_dvd_left hd _
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h9
    push_cast at hz
    exact (show ∀ a : ZMod 9, a^2+a+1 ≠ 0 by decide) _ hz
  · exact fun r hr hd => cubic_prime_class hr (h ▸ dvd_mul_of_dvd_left hd _)

theorem two_period_multiplier {p k m : ℕ} (hp : p.Prime) (_hp2 : 2 < p)
    (hk : 0 < k) (hkn : k ≤ 2*p) (hm : k^2+k+1=p^2*m) : m=3 := by
  have hne : k ≠ 2*p := by
    rintro rfl
    have h1 : p ∣ (2*p)^2+2*p+1 := dvd_trans (by simp [pow_two] : p ∣ p^2) ⟨m,hm⟩
    have h0 : p ∣ (2*p)^2+2*p := dvd_add (dvd_pow (by simp) (by decide)) (by simp)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right h0).mpr h1)
  have oddC : Odd (k^2+k+1) := by
    obtain ⟨a,ha⟩ := Nat.two_dvd_mul_add_one k
    exact ⟨a,by nlinarith⟩
  have om : Odd m := (Nat.odd_mul.mp (hm ▸ oddC)).2
  have hlt : m < 4 := by
    by_contra! hh
    have u := Nat.mul_le_mul_left (p^2) hh
    have v := Nat.pow_le_pow_left (show k+1 ≤ 2*p by omega) 2
    nlinarith
  have h1 : m ≠ 1 := by
    rintro rfl
    exact nonsquare_cubic hk ⟨p,by simpa [pow_two] using hm⟩
  obtain ⟨j,hj⟩ := om
  omega

/-- For two periods the sole possible multiplier is three.  The resulting
prime-square centered hexagonal numbers occur in Cosgrave and Dilcher's work. -/
theorem two_period_pell {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    (∃ k : ℕ, 0 < k ∧ k ≤ 2*p ∧ p^2 ∣ k^2+k+1) ↔
      ∃ x : ℕ, p^2 = 3*x^2+3*x+1 := by
  constructor
  · rintro ⟨k,hk,hkn,m,hm⟩
    have hm3 := two_period_multiplier hp hp2 hk hkn hm
    have hk3 : k%3=1 := by
      have hdiv : 3 ∣ k^2+k+1 := ⟨p^2,by rw [hm,hm3]; ring⟩
      have hmod := Nat.mod_eq_zero_of_dvd hdiv
      have th := Nat.mod_lt k (by decide : 0<3)
      rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with e|e|e
      · simp [Nat.add_mod,Nat.pow_mod k 2 3,e] at hmod
      · exact e
      · simp [Nat.add_mod,Nat.pow_mod k 2 3,e] at hmod
    refine ⟨k/3,?_⟩
    have hx : k=3*(k/3)+1 := by omega
    rw [hm3] at hm
    have hm' : (3*(k/3)+1)^2+(3*(k/3)+1)+1=p^2*3 := by simpa only [←hx] using hm
    nlinarith
  · rintro ⟨x,hx⟩
    let k := 3*x+1
    have eq : k^2+k+1=p^2*3 := by dsimp [k]; nlinarith
    refine ⟨k,by dsimp [k]; omega,?_,3,eq⟩
    by_contra! h
    have := Nat.pow_le_pow_left (show 2*p ≤ k by omega) 2
    nlinarith

end CyclotomicValuation

open Finset
namespace CyclotomicValuation

theorem high_root_iff {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hk : 0 < k) :
    p^2 ∣ ∑ j ∈ range q, k^j ↔ p^2 ∣ k^q-1 ∧ ¬ p ∣ k-1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hgeom := geom_sum_mul_of_one_le (show 1 ≤ k by omega) q
  constructor
  · intro h
    refine ⟨hgeom ▸ dvd_mul_of_dvd_left h _,?_⟩
    intro hone
    have hh : (k:ZMod p)=1 := by
      have he : ((k-1:ℕ):ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hone
      rw [Nat.cast_sub hk,Nat.cast_one,sub_eq_zero] at he
      exact he
    have hd : p ∣ ∑ j ∈ range q, k^j := dvd_trans (by simp [pow_two] : p ∣ p^2) h
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    simp [Nat.cast_sum,Nat.cast_pow,hh] at hz
    exact hqp.not_ge (Nat.le_of_dvd hq.pos ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  · rintro ⟨h,hnot⟩
    have hc := (hp.coprime_iff_not_dvd.mpr hnot).pow_left 2
    rw [← hgeom] at h
    exact hc.dvd_of_dvd_mul_right h

end CyclotomicValuation

open Finset CyclotomicValuation
namespace OMA.R_mo_512630_R1

private theorem valuation_test {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : q ∣ p-1) (n : ℕ) :
    padicValNat p (∏ k ∈ Icc 1 (n*p), ∑ j ∈ range q, k^j) = n*(q-1) ↔
      ∀ k ∈ Icc 1 (n*p), ¬p^2 ∣ ∑ j ∈ range q, k^j := by
  have pos (k : ℕ) : 0 < ∑ j ∈ range q, k^j := by
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨0,mem_range.mpr hq.pos,by simp⟩
  rw [←count_periods hp hq hd n]
  exact (valuation_card_iff _ _ hp (fun k _ => pos k)).2

theorem two_period_valuation_iff (p : ℕ) (hp : p.Prime) (hd : 3 ∣ p-1) :
    padicValNat p (∏ k ∈ Icc 1 (2*p), ∑ j ∈ range 3, k^j) = 4 ↔
      ¬ ∃ x : ℕ, p^2=3*x^2+3*x+1 := by
  have hp2 : 2 < p := by have := hp.two_le; omega
  rw [←two_period_pell hp hp2]
  constructor
  · rintro ht ⟨k,hk,hkn,hdiv⟩
    have ht' := (valuation_test hp (by decide : Nat.Prime 3) hd 2).1 ht k (mem_Icc.mpr ⟨hk,hkn⟩)
    apply ht'
    simpa [sum_range_succ,add_comm,add_left_comm,add_assoc] using hdiv
  · intro hn
    apply (valuation_test hp (by decide : Nat.Prime 3) hd 2).2
    intro k hk hs
    apply hn
    exact ⟨k,(mem_Icc.mp hk).1,(mem_Icc.mp hk).2,
      by simpa [sum_range_succ,add_comm,add_left_comm,add_assoc] using hs⟩

/-- Exactly one extra factor of p occurs at an exceptional prime in the first two periods. -/
theorem exceptional_valuation (p : ℕ) (hp : p.Prime) (hd : 3 ∣ p-1)
    (obstruction : ∃ x : ℕ, p^2=3*x^2+3*x+1) :
    padicValNat p (∏ k ∈ Icc 1 (2*p), ∑ j ∈ range 3, k^j) = 5 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 < p := by have := hp.two_le; omega
  let S := Icc 1 (2*p)
  let F (k : ℕ) := k^2+k+1
  have key (k : ℕ) (hk : k ∈ S) (ha : p^2 ∣ F k) : F k=p^2*3 := by
    obtain ⟨m,hm⟩ := ha
    simpa only [two_period_multiplier hp (by omega) (mem_Icc.mp hk).1 (mem_Icc.mp hk).2 hm] using hm
  obtain ⟨k,hk0,hk2,hk⟩ := (two_period_pell hp (by omega)).mpr obstruction
  have hS : k ∈ S := mem_Icc.mpr ⟨hk0,hk2⟩
  have eq := key k hS hk
  have distinct (j : ℕ) (hj : j ∈ S.erase k) : ¬ p^2 ∣ F j := by
    intro hj2
    have same := (key j (mem_erase.mp hj).2 hj2).trans eq.symm
    apply (mem_erase.mp hj).1
    dsimp [F] at same
    rcases lt_trichotomy j k with h|h|h
    · nlinarith [Nat.pow_le_pow_left h.le 2]
    · exact h
    · nlinarith [Nat.pow_le_pow_left h.le 2]
  have rest := (valuation_card_iff (S.erase k) F hp (fun j _ => by dsimp [F]; omega)).2.mpr distinct
  have co : (S.filter (fun j => p ∣ F j)).card = 4 := by
    simpa [S,F,sum_range_succ,add_comm,add_left_comm,add_assoc] using
      count_periods hp (by decide : Nat.Prime 3) hd 2
  have hit : k ∈ S.filter (fun j => p ∣ F j) := mem_filter.mpr
    ⟨hS,dvd_trans (by simp [pow_two] : p ∣ p^2) hk⟩
  have card : ((S.erase k).filter (fun j => p ∣ F j)).card = 3 := by
    rw [Finset.filter_erase,Finset.card_erase_of_mem hit,co]
  have val : padicValNat p (F k)=2 := by
    rw [eq,padicValNat.mul (by positivity) (by decide),padicValNat.eq_zero_of_not_dvd
      (show ¬ p ∣ 3 from fun h => hp3.not_ge (Nat.le_of_dvd (by decide) h))]
    simp [pow_two,padicValNat.mul hp.ne_zero hp.ne_zero]
  have all : padicValNat p (∏ j ∈ S,F j)=5 := by
    rw [← Finset.prod_erase_mul _ _ hS,padicValNat.mul (by apply ne_of_gt; apply Finset.prod_pos; intro j _; dsimp [F]; omega)
      (by dsimp [F]; omega),rest,card,val]
  simpa [S,F,sum_range_succ,add_comm,add_left_comm,add_assoc] using all

theorem first_cubic_period (p : ℕ) (hp : p.Prime) (hd : 3 ∣ p-1) :
    padicValNat p (∏ k ∈ Icc 1 p, ∑ j ∈ range 3, k^j) = 2 := by
  have h := (valuation_test hp (by decide : Nat.Prime 3) hd 1).mpr
  norm_num only [one_mul,Nat.reduceSub] at h
  apply h
  intro k hk
  simpa [sum_range_succ,add_comm,add_left_comm,add_assoc] using
    qthree_first_nosquare p hp k (mem_Icc.mp hk).2

/-- Bounded prime coordinates in fixed negative Pell equations. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → Odd m → ¬IsSquare m → ¬ 9 ∣ m →
    (∀ r : ℕ, r.Prime → r ∣ m → r=3 ∨ 3 ∣ r-1) →
    ∃ P : ℕ, ∀ p ≥ P, p.Prime → ∀ t : ℕ, t^2+3 ≠ 4*m*p^2

/-- Large primes do not have a nontrivial root of odd prime order at least five
modulo their square with a positive representative below a fixed multiple of the prime. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 5 ≤ q → ∀ n : ℕ, 0 < n →
    ∃ P : ℕ, ∀ p ≥ P, p.Prime → q ∣ p-1 → ∀ k : ℕ, 0 < k → k ≤ n*p →
      p^2 ∣ k^q-1 → p ∣ k-1

theorem main : H1 → H2 → type_of% @OMA.S_mo_512630.main := by
  intro one two n q hn hq
  by_cases q2 : q=2
  · subst q
    refine ⟨n+2,fun p hnp hp hd => (valuation_test hp (by decide) hd n).2 ?_⟩
    exact fun k hk => qtwo_nosquare n p (by omega) hp k (mem_Icc.mp hk).2
  by_cases q3 : q=3
  · subst q
    have threshold (m : ℕ) : ∃ P : ℕ, ∀ p ≥ P, p.Prime → 0 < m → Odd m →
        ¬IsSquare m → ¬9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r=3 ∨ 3 ∣ r-1) →
        ∀ t : ℕ, t^2+3 ≠ 4*m*p^2 := by
      by_cases ha : 0 < m ∧ Odd m ∧ ¬IsSquare m ∧ ¬9 ∣ m ∧ (∀ r : ℕ, r.Prime → r ∣ m → r=3 ∨ 3 ∣ r-1)
      · obtain ⟨P,hP⟩ := one m ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
        exact ⟨P,fun p hp hpp _ _ _ _ _ => hP p hp hpp⟩
      · exact ⟨0,fun _ _ _ h1 h2 h3 h4 h5 => (ha ⟨h1,h2,h3,h4,h5⟩).elim⟩
    choose B hB using threshold
    let s := range ((n+1)^2+1)
    refine ⟨s.sup B, fun p hpB hp hd => (valuation_test hp (by decide) hd n).2 ?_⟩
    intro k hk hs
    obtain ⟨hk,hkn⟩ := mem_Icc.mp hk
    have hs' : p^2 ∣ k^2+k+1 := by simpa [sum_range_succ,add_comm,add_left_comm,add_assoc] using hs
    obtain ⟨m,t,hm,hmn,odd,ns,eq,he⟩ := cubic_to_pell hp.pos hk hkn hs'
    obtain ⟨nine,primes⟩ := cubic_multiplier_restriction eq
    exact hB m p ((le_sup (f:=B) (show m ∈ s by exact mem_range.mpr (by omega))).trans hpB)
      hp hm odd ns nine primes t he
  have q5 : 5 ≤ q := by
    by_contra! h
    interval_cases q <;> norm_num at *
  obtain ⟨P,hP⟩ := two q hq q5 n hn
  refine ⟨P,fun p hpP hp hd => (valuation_test hp hq hd n).2 ?_⟩
  intro k hk hs
  have hqp : q < p := lt_of_le_of_lt (Nat.le_of_dvd (by have := hp.two_le; omega) hd)
    (by have := hp.two_le; omega)
  obtain ⟨hpow,hne⟩ := (high_root_iff hp hq hqp (mem_Icc.mp hk).1).1 hs
  exact hne (hP p hpP hp hd k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2 hpow)

theorem converse (h : type_of% @OMA.S_mo_512630.main) : H1 ∧ H2 := by
  constructor
  · intro m hm _ _ _ _
    obtain ⟨P,hP⟩ := h (m+1) 3 (by omega) (by decide)
    refine ⟨max P 5,fun p hpP hp t he => ?_⟩
    have hp5 := (le_max_right P 5).trans hpP
    obtain ⟨k,hk,hkn,eq⟩ := pell_to_cubic (by omega) hm he
    have hd : p ∣ k^2+k+1 := eq ▸ dvd_mul_of_dvd_right (by simp [pow_two]) m
    have h3 := (cubic_prime_class hp hd).resolve_left (by omega)
    have no := (valuation_test hp (by decide) h3 (m+1)).1
      (hP p ((le_max_left _ _).trans hpP) hp h3) k (mem_Icc.mpr ⟨hk,hkn⟩)
    apply no
    simpa [sum_range_succ,add_comm,add_left_comm,add_assoc] using
      (eq ▸ dvd_mul_left (p^2) m : p^2 ∣ k^2+k+1)
  · intro q hq _ n hn
    obtain ⟨P,hP⟩ := h n q hn hq
    refine ⟨P,fun p hpP hp hd k hk hkn hpow => ?_⟩
    by_contra hne
    have hqp : q < p := lt_of_le_of_lt (Nat.le_of_dvd (by have := hp.two_le; omega) hd)
      (by have := hp.two_le; omega)
    exact (valuation_test hp hq hd n).1 (hP p hpP hp hd) k (mem_Icc.mpr ⟨hk,hkn⟩)
      ((high_root_iff hp hq hqp hk).2 ⟨hpow,hne⟩)

end OMA.R_mo_512630_R1
