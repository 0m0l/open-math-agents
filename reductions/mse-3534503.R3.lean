import OMAStatements.S_mse_3534503
import Mathlib

/-! A common odd prime dividing every local exponent length forces the
prime itself into the support. Restricting to that prime and the residue
class one modulo it gives a closed support for a single fixed cyclotomic
index. Conversely a finite closed support yields a counterexample in
which every exponent is exactly that index minus one. This is a two-way
reduction of the entire common-index branch, not an assumption about
the largest prime.
Credit: Pollack and Pomerance for the prime-perfect context;
@perturbedmuffin for the preceding bounded-length reduction; and @faddat
(commit 271fe9fd) for the previously checked prime-length local divisor
lemma reproduced below. -/
namespace OMA.R_mse_3534503_R3
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

private lemma L0 (p r q : ℕ) (hdvd : q ∣ ∑ i ∈ Finset.range r, p ^ i) :
    (∑ i ∈ Finset.range r, (p : ZMod q) ^ i) = 0 ∧ (p : ZMod q) ^ r = 1 := by
  have hS : ∑ i ∈ Finset.range r, (p : ZMod q) ^ i = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    push_cast at this
    exact this
  refine ⟨hS, ?_⟩
  have := geom_sum_mul (p : ZMod q) r
  rw [hS, zero_mul] at this
  exact (sub_eq_zero.mp this.symm)

private lemma L1 (p r q : ℕ) (hr : r.Prime) (hq : q.Prime)
    (hdvd : q ∣ ∑ i ∈ Finset.range r, p ^ i) : q = r ∨ r < q := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨hS, hpow⟩ := L0 p r q hdvd
  rcases hr.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h | h
  · left
    rw [orderOf_eq_one_iff] at h
    rw [h] at hS
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hS
    have : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp hS
    exact (Nat.prime_dvd_prime_iff_eq hq hr).mp this
  · right
    have ha0 : (p : ZMod q) ≠ 0 := by
      intro h0; rw [h0, zero_pow hr.ne_zero] at hpow; exact zero_ne_one hpow
    have h1 := ZMod.orderOf_dvd_card_sub_one ha0
    rw [h] at h1
    have h2 := hq.two_le
    have := Nat.le_of_dvd (by omega) h1
    omega

private theorem larger (p r : ℕ) (_hp : p.Prime) (hp2 : 2 < p)
    (hr : r.Prime) (hr2 : 2 < r) :
    ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ range r, p^i) ∧ r < q := by
  set S := ∑ i ∈ Finset.range r, p ^ i with hSdef
  have hSr : r < S := by
    obtain ⟨s, hs⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
    rw [hSdef, hs, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : s + 1 < p ^ (s + 1) := Nat.lt_pow_self (by omega)
    have h2 : 0 < p ^ s := by positivity
    omega
  have hS1 : S ≠ 1 := by omega
  by_cases hrS : r ∣ S
  · let _ : Fact r.Prime := ⟨hr⟩
    have hp1 : r ∣ p - 1 := by
      obtain ⟨_, hpow⟩ := L0 p r r hrS
      rw [ZMod.pow_card] at hpow
      have : ((p - 1 : ℕ) : ZMod r) = 0 := by
        rw [Nat.cast_sub (by omega), hpow]; simp
      exact (ZMod.natCast_eq_zero_iff _ r).mp this
    have hnd : ¬ r ∣ p := by
      intro h
      have : r ∣ p - (p - 1) := Nat.dvd_sub h hp1
      rw [show p - (p - 1) = 1 by omega] at this
      exact hr.one_lt.ne' (Nat.dvd_one.mp this)
    have hgeom : p ^ r - 1 = S * (p - 1) := by
      have h := geom_sum_mul (p : ℤ) r
      have hp1' : 1 ≤ p ^ r := Nat.one_le_pow _ _ (by omega)
      zify [hp1', (by omega : 1 ≤ p)]
      rw [hSdef]
      push_cast
      exact h.symm
    have hv : padicValNat r S = 1 := by
      have hlte := padicValNat.pow_sub_pow (p := r) (hr.odd_of_ne_two (by omega))
        (x := p) (y := 1) (by omega) hp1 hnd (n := r) hr.ne_zero
      rw [one_pow, hgeom, padicValNat.mul (by omega) (by omega), padicValNat_self] at hlte
      omega
    set T := S / r with hTdef
    have hST : S = r * T := (Nat.mul_div_cancel' hrS).symm
    have hT1 : T ≠ 1 := by intro h; rw [h] at hST; omega
    have hrT : ¬ r ∣ T := by
      intro h
      have h2 : r ^ 2 ∣ S := by rw [hST, pow_two]; exact Nat.mul_dvd_mul_left r h
      have := (padicValNat_dvd_iff_le (by omega)).mp h2
      omega
    have hqS : T.minFac ∣ S := by rw [hST]; exact Dvd.dvd.mul_left (Nat.minFac_dvd T) r
    refine ⟨T.minFac, Nat.minFac_prime hT1, hqS, ?_⟩
    rcases L1 p r _ hr (Nat.minFac_prime hT1) hqS with h | h
    · exfalso; apply hrT; rw [← h]; exact Nat.minFac_dvd T
    · exact h
  · refine ⟨S.minFac, Nat.minFac_prime hS1, Nat.minFac_dvd S, ?_⟩
    rcases L1 p r _ hr (Nat.minFac_prime hS1) (Nat.minFac_dvd S) with h | h
    · exfalso; apply hrS; rw [← h]; exact Nat.minFac_dvd S
    · exact h

private theorem residue_one {p r q : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hqr : r < q) (hdvd : q ∣ ∑ i ∈ range r,p^i) : r ∣ q-1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨hs,hpow⟩ := L0 p r q hdvd
  rcases hr.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h | h
  · rw [orderOf_eq_one_iff] at h
    rw [h] at hs
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hs
    have hdiv := (ZMod.natCast_eq_zero_iff r q).mp hs
    exact (not_le_of_gt hqr (Nat.le_of_dvd hr.pos hdiv)).elim
  · have hp0 : (p : ZMod q) ≠ 0 := by
      intro hz
      rw [hz,zero_pow hr.ne_zero] at hpow
      exact zero_ne_one hpow
    simpa only [h] using ZMod.orderOf_dvd_card_sub_one hp0

private def Uniform (b r : ℕ) : Prop :=
  ∀ p ∈ b.primeFactors, r ∣ 2*b.factorization p+1

private theorem local_sum_dvd {b p r : ℕ} (hp : p ∈ b.primeFactors)
    (hr : r ∣ 2*b.factorization p+1) : (∑ i ∈ range r,p^i) ∣ σ 1 (b^2) := by
  obtain ⟨j,he⟩ := hr
  have hg (k : ℕ) : (∑ i ∈ range r,p^i) ∣ (∑ i ∈ range (r*k), p^i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,sum_range_add]
      apply dvd_add ih
      simp_rw [pow_add]
      rw [← mul_sum]
      exact dvd_mul_left _ _
  have hn := (Nat.mem_primeFactors.mp hp).2.2
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 hn),
    Nat.primeFactors_pow b (by decide : 2≠0)]
  simp only [mul_one]
  have := Finset.dvd_prod_of_mem (fun q : ℕ => ∑ i ∈ range ((b^2).factorization q+1),q^i) hp
  apply Dvd.dvd.trans _ this
  rw [Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul]
  change (∑ i ∈ range r, p^i) ∣ ∑ i ∈ range (2*b.factorization p+1),p^i
  rw [he]
  exact hg j

private theorem closed {b m r : ℕ} (hn : b≠0) (hu : Uniform b r)
    (hd : σ 1 (b^2) ∣ (b^2)^m) {p q : ℕ} (hp : p ∈ b.primeFactors)
    (hq : q.Prime) (hqdiv : q ∣ ∑ i ∈ range r,p^i) : q ∈ b.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hq,
    hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow (hqdiv.trans ((local_sum_dvd hp (hu p hp)).trans hd))),hn⟩

/-- If a prime index is common to all the local exponent lengths, that prime
itself must divide the base. The primitive factor supplied by any local sum
has base residue one in its own local sum modulo the common index. -/
private theorem uniform_forces_index {b m r : ℕ} (hb : 1 < b) (ho : Odd b)
    (hr : r.Prime) (hr2 : 2 < r) (hu : Uniform b r) (hd : σ 1 (b^2) ∣ (b^2)^m) :
    r ∈ b.primeFactors := by
  obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr hb
  have hpp := (Nat.mem_primeFactors.mp hp).1
  have hp2 : 2 < p := by
    by_contra! he
    have eq : p=2 := by have := hpp.two_le; omega
    have h2 := (Nat.mem_primeFactors.mp hp).2.1
    rw [eq] at h2
    obtain ⟨z,hz⟩ := ho
    omega
  obtain ⟨q,hq,hqd,hrq⟩ := larger p r hpp hp2 hr hr2
  have hqin := closed (by omega) hu hd hp hq hqd
  have hv := residue_one hr hq hrq hqd
  have hq1 : (q : ZMod r) = 1 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ r).mpr hv
    rw [Nat.cast_sub (by omega)] at h0
    simpa only [Nat.cast_one,sub_eq_zero] using h0
  have hsum : r ∣ ∑ i ∈ range r,q^i := by
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    push_cast
    simp [hq1]
  exact closed (by omega) hu hd hqin hr hsum



/-- A finite closed graph at a fixed cyclotomic index, containing its
necessary starting prime and no irrelevant residue classes. -/
private def Core (r : ℕ) : Prop :=
  ∃ S : Finset ℕ, r∈S ∧
    (∀ p∈S, p.Prime ∧ 2 < p ∧ (p=r ∨ r ∣ p-1)) ∧
    (∀ p∈S, ∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ range r,p^i → q∈S)

private theorem odd_support {b p : ℕ} (ho : Odd b) (hp : p∈b.primeFactors) :
    2 < p := by
  have hpp := (Nat.mem_primeFactors.mp hp).1
  have hdiv := (Nat.mem_primeFactors.mp hp).2.1
  by_contra! h
  have eq : p=2 := by have := hpp.two_le; omega
  rw [eq] at hdiv
  obtain ⟨z,hz⟩ := ho
  omega

private theorem core_of_uniform {b m r : ℕ} (hb : 1 < b) (ho : Odd b)
    (hr : r.Prime) (hr2 : 2 < r) (hu : Uniform b r) (hd : σ 1 (b^2) ∣ (b^2)^m) :
    Core r := by
  let S := b.primeFactors.filter fun p => p=r ∨ r ∣ p-1
  have hrS : r∈S := Finset.mem_filter.mpr
    ⟨uniform_forces_index hb ho hr hr2 hu hd, Or.inl rfl⟩
  refine ⟨S,hrS,?_,?_⟩
  · intro p hp
    obtain ⟨hp',hc⟩ := Finset.mem_filter.mp hp
    exact ⟨(Nat.mem_primeFactors.mp hp').1,odd_support ho hp',hc⟩
  · intro p hp q hq hqd
    have hpin := (Finset.mem_filter.mp hp).1
    have hqin := closed (by omega) hu hd hpin hq hqd
    have hc := L1 p r q hr hq hqd
    exact Finset.mem_filter.mpr ⟨hqin,hc.imp id (fun h => residue_one hr hq h hqd)⟩

private theorem uniform_of_core {r : ℕ} (hr : r.Prime) (hr2 : 2 < r) (h : Core r) :
    ∃ b m : ℕ, 1 < b ∧ Odd b ∧ Uniform b r ∧ σ 1 (b^2) ∣ (b^2)^m := by
  classical
  obtain ⟨S,hrS,hp,hclosed⟩ := h
  let u := ∏ p ∈ S,p
  let a := (r-1)/2
  let b := u^a
  have ho := hr.odd_of_ne_two (by omega)
  have hidx : r=2*a+1 := by
    have hmod := Nat.odd_iff.mp ho
    dsimp [a]
    omega
  have ha : 0 < a := by omega
  have hu0 : 0 < u := Finset.prod_pos (fun p hp' => (hp p hp').1.pos)
  have hurd : r ∣ u := Finset.dvd_prod_of_mem _ hrS
  have hu1 : 1 < u := (by omega : 1<r).trans_le (Nat.le_of_dvd hu0 hurd)
  have hb1 : 1 < b := one_lt_pow₀ hu1 ha.ne'
  have oddProd (T : Finset ℕ) (hT : ∀ p ∈ T, Odd p) : Odd (∏ p ∈ T,p) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hpm ih =>
      rw [Finset.prod_insert hpm]
      exact (hT p (mem_insert_self _ _)).mul (ih (fun q hq => hT q (mem_insert_of_mem hq)))
  have hodd : Odd u := oddProd S (fun p hp' => (hp p hp').1.odd_of_ne_two
    (by have := (hp p hp').2.1; omega))
  have hb0 : b ≠ 0 := by omega
  have hfac (q : ℕ) : u.factorization q = if q∈S then 1 else 0 := by
    dsimp [u]
    rw [Nat.factorization_prod_apply (fun p hp' => (hp p hp').1.ne_zero)]
    calc
      _ = ∑ p ∈ S, if q=p then 1 else 0 := by
        apply sum_congr rfl
        intro p hp'
        rw [(hp p hp').1.factorization,Finsupp.single_apply]
        by_cases e : q=p
        · simp [e]
        · simp [e,Ne.symm e]
      _ = _ := by simp
  have hS : u.primeFactors=S := by
    ext q
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,hfac]
    by_cases hc : q∈S <;> simp [hc]
  have hSb : b.primeFactors=S := by
    dsimp [b]
    rwa [Nat.primeFactors_pow _ ha.ne']
  have hunif : Uniform b r := by
    intro p' hpin
    have hps : p'∈S := hSb ▸ hpin
    change r ∣ 2*(u^a).factorization p'+1
    rw [Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul,hfac,if_pos hps,mul_one]
    change r ∣ 2*a+1
    rw [← hidx]
  have hsig : σ 1 (b^2) = ∏ p ∈ S, (∑ i ∈ range r,p^i) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
        (pow_ne_zero _ hb0),Nat.primeFactors_pow _ (by decide : 2≠0),hSb]
    simp only [mul_one]
    apply prod_congr rfl
    intro p hp'
    have e : (b^2).factorization p+1=r := by
      dsimp [b]
      rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,
        Finsupp.smul_apply,nsmul_eq_mul,nsmul_eq_mul,hfac,if_pos hp',mul_one]
      change 2*a+1=r
      exact hidx.symm
    rw [e]
  have hsig0 : σ 1 (b^2) ≠ 0 := (sigma_pos 1 _ (pow_ne_zero _ hb0)).ne'
  have hb20 : b^2≠0 := pow_ne_zero _ hb0
  have hsubset : (σ 1 (b^2)).primeFactors ⊆ (b^2).primeFactors := by
    intro q hq
    obtain ⟨hqp,hqd,_⟩ := Nat.mem_primeFactors.mp hq
    rw [hsig] at hqd
    obtain ⟨p,hp',hD⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hqd
    rw [Nat.primeFactors_pow _ (by decide : 2≠0),hSb]
    exact hclosed p hp' q hqp hD
  obtain ⟨m,hm⟩ := (Nat.exists_dvd_pow_iff hsig0 hb20).mpr hsubset
  exact ⟨b,m,hb1,hodd.pow,hunif,hm⟩

theorem fixed_index_equivalence {r : ℕ} (hr : r.Prime) (hr2 : 2 < r) :
    Core r ↔ ∃ b m : ℕ, 1 < b ∧ Odd b ∧ Uniform b r ∧ σ 1 (b^2) ∣ (b^2)^m := by
  constructor
  · exact uniform_of_core hr hr2
  · rintro ⟨b,m,hb,ho,hU,hd⟩
    exact core_of_uniform hb ho hr hr2 hU hd

private def Common (b : ℕ) : Prop := ∃ r : ℕ, r.Prime ∧ 2 < r ∧ Uniform b r

/-- The residual mixed-index family has no prime common to all local lengths. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ Common (2*k+1) → ∀ m : ℕ,
    ¬ σ 1 ((2*k+1)^2) ∣ ((2*k+1)^2)^m

/-- Each single-index divisor trajectory from its own index prime is infinite.
Equivalently, there is no finite set closed under its prime-factor steps. -/
def H2 : Prop :=
  ∀ r : ℕ, r.Prime → 2 < r → ¬ Core r

theorem main : H1 → H2 → type_of% @OMA.S_mse_3534503.main := by
  intro h1 h2 k hk m hd
  by_cases hc : Common (2*k+1)
  · obtain ⟨r,hr,hr2,h⟩ := hc
    exact h2 r hr hr2 (core_of_uniform (by omega) ⟨k,by omega⟩ hr hr2 h hd)
  · exact h1 k hk hc m hd

end OMA.R_mse_3534503_R3
