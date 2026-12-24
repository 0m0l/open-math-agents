import OMAReductions.R_oeis_a189760_R1
import Mathlib

/-!
Proof of `OMA.R_oeis_a189760_R1.H1`: there exists a prime `r` with `2^200 <= r` such that
`arithmeticDerivative^[45] (2 * r) = 5`.

We construct an explicit 45-step prime-factored chain starting from `2 * r` (where `r` is a
228-bit prime exceeding `2^200`) and descending to `5` under the arithmetic derivative.
Every prime factor larger than `100` is certified individually in the Lean kernel (standard
axioms only) via Pocklington primality certificates using base-64 modular exponentiation and
explicit modular inverse witnesses.
-/

namespace A189760H1

open OMA.S_oeis_a189760

/-- Base-64 structural modular exponentiation `acc * base ^ exp mod m` (fuel 40 handles `exp < 64^40`). -/
private def powMod64 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, base, exp, m, acc =>
    if exp == 0 then acc
    else
      let acc' := (acc * (base ^ (exp % 64) % m)) % m
      let base' := (base ^ 64) % m
      powMod64 fuel base' (exp / 64) m acc'

private lemma powMod64_mod_eq :
    ∀ (fuel base exp m acc : ℕ), exp < 64 ^ fuel →
      powMod64 fuel base exp m acc % m = (acc * base ^ exp) % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro base exp m acc hexp
    have h0 : exp = 0 := by omega
    subst h0
    simp [powMod64]
  | succ fuel ih =>
    intro base exp m acc hexp
    unfold powMod64
    by_cases h0 : exp = 0
    · subst h0
      simp
    · have hbeq : (exp == 0) = false := beq_false_of_ne h0
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hdiv : exp / 64 < 64 ^ fuel := by
        rw [pow_succ'] at hexp
        omega
      rw [ih _ _ _ _ hdiv]
      have h64 : (base ^ 64 % m) ^ (exp / 64) % m = base ^ (64 * (exp / 64)) % m := by
        rw [← Nat.pow_mod, ← pow_mul]
      have hexp_eq : exp % 64 + 64 * (exp / 64) = exp := by omega
      calc
        ((acc * (base ^ (exp % 64) % m)) % m * (base ^ 64 % m) ^ (exp / 64)) % m
          = (((acc * (base ^ (exp % 64) % m)) % m) % m * ((base ^ 64 % m) ^ (exp / 64) % m)) % m := by
              rw [Nat.mul_mod]
        _ = ((acc * (base ^ (exp % 64) % m)) % m * (base ^ (64 * (exp / 64)) % m)) % m := by
              rw [Nat.mod_mod, h64]
        _ = ((acc * base ^ (exp % 64)) % m * (base ^ (64 * (exp / 64)) % m)) % m := by
              have hacc : (acc * (base ^ (exp % 64) % m)) % m = (acc * base ^ (exp % 64)) % m := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
              rw [hacc]
        _ = (acc * base ^ (exp % 64) * base ^ (64 * (exp / 64))) % m := by
              rw [← Nat.mul_mod]
        _ = (acc * (base ^ (exp % 64) * base ^ (64 * (exp / 64)))) % m := by
              rw [mul_assoc]
        _ = (acc * base ^ exp) % m := by
              rw [← pow_add, hexp_eq]

private def powMod (w e m : ℕ) : ℕ := powMod64 40 (w % m) e m 1

private lemma powMod_mod_eq {w e m : ℕ} (he : e < 64 ^ 40) :
    powMod w e m % m = w ^ e % m := by
  have h := powMod64_mod_eq 40 (w % m) e m 1 he
  rw [one_mul, ← Nat.pow_mod] at h
  exact h

private lemma pow_factorization_dvd_of_dvd_not_dvd {d m q : ℕ}
    (hq : q.Prime) (hm : m ≠ 0) (hqm : q ∣ m) (hdm : d ∣ m) (hdnot : ¬ d ∣ m / q) :
    q ^ m.factorization q ∣ d := by
  have hd0 : d ≠ 0 := fun h => hm (zero_dvd_iff.mp (h ▸ hdm))
  have hmq0 : m / q ≠ 0 :=
    Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hqm) hq.pos)
  have heq_fac : d.factorization q = m.factorization q := by
    have hle : d.factorization q ≤ m.factorization q :=
      (Nat.factorization_le_iff_dvd hd0 hm).mpr hdm q
    by_contra hne
    have hlt : d.factorization q < m.factorization q := lt_of_le_of_ne hle hne
    apply hdnot
    rw [← Nat.factorization_le_iff_dvd hd0 hmq0]
    intro r
    rw [Nat.factorization_div hqm, Finsupp.tsub_apply, hq.factorization, Finsupp.single_apply]
    by_cases hrq : r = q
    · subst hrq
      simp only [↓reduceIte]
      omega
    · simp only [Ne.symm hrq, ↓reduceIte, Nat.sub_zero]
      exact (Nat.factorization_le_iff_dvd hd0 hm).mpr hdm r
  rw [← heq_fac]
  exact Nat.ordProj_dvd d q

private def prodPe : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: rest => q ^ e * prodPe rest

private lemma prodPe_pos : ∀ pe : List (ℕ × ℕ), (∀ qe ∈ pe, 0 < qe.1) → 0 < prodPe pe
  | [], _ => by simp [prodPe]
  | (q, e) :: rest, h => by
    simp only [prodPe]
    have hq : 0 < q := h (q, e) List.mem_cons_self
    exact Nat.mul_pos (Nat.pow_pos hq) (prodPe_pos rest fun x hx => h x (List.mem_cons_of_mem _ hx))

private lemma prime_dvd_prodPe {q : ℕ} (hq : q.Prime) :
    ∀ pe : List (ℕ × ℕ), (∀ qe ∈ pe, qe.1.Prime) → q ∣ prodPe pe → ∃ e, (q, e) ∈ pe
  | [], _, hdvd => absurd hdvd hq.not_dvd_one
  | (q', e') :: rest, hpr, hdvd => by
    simp only [prodPe] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hqq' : q ∣ q' := hq.dvd_of_dvd_pow h1
      have hq'p : q'.Prime := hpr (q', e') List.mem_cons_self
      have heq : q = q' := ((hq'p.dvd_iff_eq hq.ne_one).mp hqq').symm
      subst heq
      exact ⟨e', List.mem_cons_self⟩
    · obtain ⟨e, he⟩ := prime_dvd_prodPe hq rest (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) h2
      exact ⟨e, List.mem_cons_of_mem _ he⟩

private def prodPeU : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e, _) :: rest => q ^ e * prodPeU rest

private lemma prodPeU_eq_prodPe (peu : List (ℕ × ℕ × ℕ)) :
    prodPeU peu = prodPe (peu.map fun x => (x.1, x.2.1)) := by
  induction peu with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨q, e, u⟩
    simp [prodPeU, prodPe, ih]

private lemma pocklington_prime {p w : ℕ} {peu : List (ℕ × ℕ × ℕ)}
    (hp2 : 2 ≤ p) (hpe : ∀ x ∈ peu, x.1.Prime)
    (hF : prodPeU peu ∣ p - 1) (hsq : p ≤ prodPeU peu * prodPeU peu)
    (helt : p - 1 < 64 ^ 40)
    (hpow1 : powMod w (p - 1) p = 1)
    (hinv : ∀ x ∈ peu,
      1 ≤ powMod w ((p - 1) / x.1) p ∧
      (x.2.2 * (powMod w ((p - 1) / x.1) p - 1)) % p = 1) : p.Prime := by
  let pe := peu.map fun x => (x.1, x.2.1)
  have hF_eq : prodPeU peu = prodPe pe := prodPeU_eq_prodPe peu
  rw [hF_eq] at hF hsq
  have hpe' : ∀ qe ∈ pe, qe.1.Prime := by
    intro qe hqe
    rcases List.mem_map.mp hqe with ⟨x, hx, rfl⟩
    exact hpe x hx
  have hpm1_ne : p - 1 ≠ 0 := by omega
  have hFpos : 0 < prodPe pe := prodPe_pos pe fun qe hq => (hpe' qe hq).pos
  have hFne : prodPe pe ≠ 0 := Nat.ne_of_gt hFpos
  by_contra hnp
  let r := p.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrp : r ∣ p := Nat.minFac_dvd p
  have hr_sq : r ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  let _ : Fact r.Prime := ⟨hr⟩
  have hmod1 : w ^ (p - 1) % p = 1 := by
    have h1 := powMod_mod_eq (w := w) (e := p - 1) (m := p) helt
    rw [hpow1] at h1
    rw [← h1, Nat.mod_eq_of_lt (by omega)]
  have hpow_r : (w : ZMod r) ^ (p - 1) = 1 := by
    have hd : p ∣ w ^ (p - 1) - 1 := by
      have hdiv := Nat.div_add_mod (w ^ (p - 1)) p
      rw [hmod1] at hdiv
      refine ⟨w ^ (p - 1) / p, ?_⟩
      omega
    have h1le : 1 ≤ w ^ (p - 1) := by
      have hdiv := Nat.div_add_mod (w ^ (p - 1)) p
      rw [hmod1] at hdiv
      omega
    have hrd : r ∣ w ^ (p - 1) - 1 := dvd_trans hrp hd
    have hz : ((w ^ (p - 1) - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hrd
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one] at hz
    exact sub_eq_zero.mp hz
  have hw0 : (w : ZMod r) ≠ 0 := by
    intro hwz
    rw [hwz, zero_pow hpm1_ne] at hpow_r
    exact zero_ne_one hpow_r
  let d := orderOf (w : ZMod r)
  have hd_dvd : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpow_r
  have hd_ne : d ≠ 0 := fun h => hpm1_ne (zero_dvd_iff.mp (h ▸ hd_dvd))
  have hF_dvd_d : prodPe pe ∣ d := by
    rw [← Nat.factorization_le_iff_dvd hFne hd_ne]
    intro q
    by_cases hq0 : (prodPe pe).factorization q = 0
    · rw [hq0]; exact Nat.zero_le _
    · have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hq0)
      have hqdvdF : q ∣ prodPe pe := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hq0)
      have hqdvdM : q ∣ p - 1 := dvd_trans hqdvdF hF
      obtain ⟨e, hmem⟩ := prime_dvd_prodPe hqp pe hpe' hqdvdF
      rcases List.mem_map.mp hmem with ⟨x, hxmem, hxeq⟩
      have hxq : x.1 = q := congrArg Prod.fst hxeq
      obtain ⟨hval1, hmod_inv⟩ := hinv x hxmem
      rw [hxq] at hval1 hmod_inv
      have hdnot : ¬ d ∣ (p - 1) / q := by
        intro hdq
        have hwq1 : (w : ZMod r) ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdq
        have hltq : (p - 1) / q < 64 ^ 40 := lt_of_le_of_lt (Nat.div_le_self _ _) helt
        have hmq := powMod_mod_eq (w := w) (e := (p - 1) / q) (m := p) hltq
        set val := powMod w ((p - 1) / q) p
        have hcong : (val : ZMod r) = (w : ZMod r) ^ ((p - 1) / q) := by
          have heq_p : (val : ZMod p) = (w : ZMod p) ^ ((p - 1) / q) := by
            rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
            exact hmq
          have hcast := congrArg (ZMod.castHom hrp (ZMod r)) heq_p
          simpa [map_pow] using hcast
        rw [hwq1] at hcong
        have hsub0 : ((val - 1 : ℕ) : ZMod r) = 0 := by
          rw [Nat.cast_sub hval1, Nat.cast_one, hcong, sub_self]
        have hr_val : r ∣ val - 1 := (ZMod.natCast_eq_zero_iff _ _).mp hsub0
        have hr_mul : r ∣ x.2.2 * (val - 1) := dvd_mul_of_dvd_right hr_val x.2.2
        have hdiv_inv := Nat.div_add_mod (x.2.2 * (val - 1)) p
        rw [hmod_inv] at hdiv_inv
        have hr_pk : r ∣ p * (x.2.2 * (val - 1) / p) := dvd_mul_of_dvd_left hrp _
        have hr_one : r ∣ 1 := by
          have hsub : r ∣ x.2.2 * (val - 1) - p * (x.2.2 * (val - 1) / p) :=
            Nat.dvd_sub hr_mul hr_pk
          have heq1 : x.2.2 * (val - 1) - p * (x.2.2 * (val - 1) / p) = 1 := by omega
          rwa [heq1] at hsub
        exact hr.not_dvd_one hr_one
      have hqpow : q ^ (p - 1).factorization q ∣ d :=
        pow_factorization_dvd_of_dvd_not_dvd hqp hpm1_ne hqdvdM hd_dvd hdnot
      have hle1 : (prodPe pe).factorization q ≤ (p - 1).factorization q :=
        (Nat.factorization_le_iff_dvd hFne hpm1_ne).mpr hF q
      have hle2 : (p - 1).factorization q ≤ d.factorization q := by
        have h1 := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hqp.ne_zero) hd_ne).mpr hqpow q
        simpa [Nat.factorization_pow, hqp.factorization] using h1
      exact le_trans hle1 hle2
  have hd_dvd_rm1 : d ∣ r - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hw0)
  have hF_le_rm1 : prodPe pe ≤ r - 1 :=
    Nat.le_of_dvd (by have := hr.two_le; omega) (dvd_trans hF_dvd_d hd_dvd_rm1)
  have hlt : prodPe pe < r := by have := hr.two_le; omega
  have hsq_lt : prodPe pe * prodPe pe < r ^ 2 := by
    rw [sq]
    exact Nat.mul_lt_mul'' hlt hlt
  omega

private def checkPock (p w : ℕ) (peu : List (ℕ × ℕ × ℕ)) : Bool :=
  let F := prodPeU peu
  decide (2 ≤ p) &&
  decide ((p - 1) % F == 0) &&
  decide (p ≤ F * F) &&
  decide (p - 1 < 64 ^ 40) &&
  (powMod w (p - 1) p == 1) &&
  peu.all (fun x =>
    let val := powMod w ((p - 1) / x.1) p
    decide (1 ≤ val) && ((x.2.2 * (val - 1)) % p == 1))

private lemma pock_cert {p w : ℕ} {peu : List (ℕ × ℕ × ℕ)}
    (hpe : ∀ x ∈ peu, x.1.Prime) (hc : checkPock p w peu = true) : p.Prime := by
  simp only [checkPock, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hp2, hmod⟩, hsq⟩, helt⟩, hpow1⟩, hinv⟩ := hc
  exact pocklington_prime hp2 hpe (Nat.dvd_of_mod_eq_zero hmod) hsq helt hpow1 hinv

private lemma all_prime_cons {p : ℕ} {ps : List ℕ} (hp : p.Prime)
    (hps : ∀ q ∈ ps, q.Prime) : ∀ q ∈ p :: ps, q.Prime := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq'
  · exact hp
  · exact hps q hq'

private lemma all_peu_cons {q e u : ℕ} {rest : List (ℕ × ℕ × ℕ)} (hq : q.Prime)
    (hrest : ∀ x ∈ rest, x.1.Prime) : ∀ x ∈ (q, e, u) :: rest, x.1.Prime := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact hq
  · exact hrest x hx'

private lemma ad_one : arithmeticDerivative 1 = 0 := by
  unfold arithmeticDerivative
  simp

private lemma ad_prime {p : ℕ} (hp : p.Prime) : arithmeticDerivative p = 1 := by
  unfold arithmeticDerivative
  simp [hp.primeFactors, hp.factorization_self, Nat.div_self hp.pos]

private lemma ad_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    arithmeticDerivative (a * b) = arithmeticDerivative a * b + a * arithmeticDerivative b := by
  unfold arithmeticDerivative
  rw [Nat.primeFactors_mul ha hb, Nat.factorization_mul ha hb]
  have hsum : ∀ p ∈ a.primeFactors ∪ b.primeFactors,
      (a.factorization + b.factorization) p * (a * b / p) =
      a.factorization p * (a / p) * b + a * (b.factorization p * (b / p)) := by
    intro p hp_mem
    have hp_pos : 0 < p := by
      rcases Finset.mem_union.mp hp_mem with hpa | hpb
      · exact (Nat.prime_of_mem_primeFactors hpa).pos
      · exact (Nat.prime_of_mem_primeFactors hpb).pos
    rw [Finsupp.add_apply, add_mul]
    congr 1
    · by_cases hpa : p ∣ a
      · rcases hpa with ⟨k, rfl⟩
        rw [mul_assoc, Nat.mul_div_cancel_left _ hp_pos, Nat.mul_div_cancel_left _ hp_pos]
        ring
      · have hz : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpa
        simp [hz]
    · by_cases hpb : p ∣ b
      · rcases hpb with ⟨k, rfl⟩
        rw [mul_left_comm, Nat.mul_div_cancel_left _ hp_pos, Nat.mul_div_cancel_left _ hp_pos]
        ring
      · have hz : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpb
        simp [hz]
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · symm
    refine Finset.sum_subset Finset.subset_union_left ?_
    intro p _ hnot
    have hz : a.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    simp [hz]
  · symm
    refine Finset.sum_subset Finset.subset_union_right ?_
    intro p _ hnot
    have hz : b.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    simp [hz]

private def prodList : List ℕ → ℕ
  | [] => 1
  | p :: rest => p * prodList rest

private def adList : List ℕ → ℕ
  | [] => 0
  | p :: rest => prodList rest + p * adList rest

private lemma prodList_ne_zero : ∀ ps : List ℕ, (∀ p ∈ ps, p.Prime) → prodList ps ≠ 0
  | [], _ => by simp [prodList]
  | p :: rest, h => by
    simp only [prodList]
    exact mul_ne_zero (h p List.mem_cons_self).ne_zero
      (prodList_ne_zero rest fun q hq => h q (List.mem_cons_of_mem _ hq))

private lemma ad_prodList : ∀ ps : List ℕ, (∀ p ∈ ps, p.Prime) →
    arithmeticDerivative (prodList ps) = adList ps
  | [], _ => by simpa [prodList, adList] using ad_one
  | p :: rest, h => by
    have hp : p.Prime := h p List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.Prime := fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [prodList, adList]
    rw [ad_mul hp.ne_zero (prodList_ne_zero rest hrest), ad_prime hp, one_mul, ad_prodList rest hrest]

private lemma ad_step {ps : List ℕ} {x y : ℕ} (hps : ∀ p ∈ ps, p.Prime)
    (hx : prodList ps = x) (hy : adList ps = y) : arithmeticDerivative x = y := by
  rw [← hx, ← hy, ad_prodList ps hps]

-- Individual Pocklington primality certificates for all primes > 100
private lemma pr_101 : Nat.Prime 101 :=
  pock_cert (p := 101) (w := 2) (peu := [(2, 2, 50), (5, 2, 72)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_103 : Nat.Prime 103 :=
  pock_cert (p := 103) (w := 5) (peu := [(2, 1, 51), (3, 1, 15), (17, 1, 74)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 17) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_107 : Nat.Prime 107 :=
  pock_cert (p := 107) (w := 2) (peu := [(2, 1, 53), (53, 1, 36)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 53) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_109 : Nat.Prime 109 :=
  pock_cert (p := 109) (w := 6) (peu := [(2, 2, 54), (3, 3, 51)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_127 : Nat.Prime 127 :=
  pock_cert (p := 127) (w := 3) (peu := [(2, 1, 63), (3, 2, 6)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_131 : Nat.Prime 131 :=
  pock_cert (p := 131) (w := 2) (peu := [(2, 1, 65), (5, 1, 63), (13, 1, 110)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 13) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_137 : Nat.Prime 137 :=
  pock_cert (p := 137) (w := 3) (peu := [(2, 3, 68), (17, 1, 77)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 17) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_139 : Nat.Prime 139 :=
  pock_cert (p := 139) (w := 2) (peu := [(2, 1, 69), (3, 1, 60), (23, 1, 64)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 23) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_151 : Nat.Prime 151 :=
  pock_cert (p := 151) (w := 6) (peu := [(2, 1, 75), (3, 1, 39), (5, 2, 138)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_157 : Nat.Prime 157 :=
  pock_cert (p := 157) (w := 5) (peu := [(2, 2, 78), (3, 1, 100), (13, 1, 28)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 13) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_163 : Nat.Prime 163 :=
  pock_cert (p := 163) (w := 2) (peu := [(2, 1, 81), (3, 4, 19)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_167 : Nat.Prime 167 :=
  pock_cert (p := 167) (w := 5) (peu := [(2, 1, 83), (83, 1, 7)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 83) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_173 : Nat.Prime 173 :=
  pock_cert (p := 173) (w := 2) (peu := [(2, 2, 86), (43, 1, 150)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 43) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_181 : Nat.Prime 181 :=
  pock_cert (p := 181) (w := 2) (peu := [(2, 2, 90), (3, 2, 104)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_191 : Nat.Prime 191 :=
  pock_cert (p := 191) (w := 19) (peu := [(2, 1, 95), (5, 1, 186), (19, 1, 15)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 19) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_193 : Nat.Prime 193 :=
  pock_cert (p := 193) (w := 5) (peu := [(2, 6, 96)])
    (all_peu_cons (by decide : Nat.Prime 2) ((fun _ h => absurd h List.not_mem_nil))) (by decide)
private lemma pr_229 : Nat.Prime 229 :=
  pock_cert (p := 229) (w := 6) (peu := [(2, 2, 114), (3, 1, 31), (19, 1, 155)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 19) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_239 : Nat.Prime 239 :=
  pock_cert (p := 239) (w := 7) (peu := [(2, 1, 119), (7, 1, 52), (17, 1, 206)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 7) (all_peu_cons (by decide : Nat.Prime 17) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_271 : Nat.Prime 271 :=
  pock_cert (p := 271) (w := 6) (peu := [(2, 1, 135), (3, 3, 9)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_277 : Nat.Prime 277 :=
  pock_cert (p := 277) (w := 5) (peu := [(2, 2, 138), (3, 1, 53), (23, 1, 32)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 23) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_293 : Nat.Prime 293 :=
  pock_cert (p := 293) (w := 2) (peu := [(2, 2, 146), (73, 1, 254)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 73) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_317 : Nat.Prime 317 :=
  pock_cert (p := 317) (w := 2) (peu := [(2, 2, 158), (79, 1, 148)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 79) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_401 : Nat.Prime 401 :=
  pock_cert (p := 401) (w := 3) (peu := [(2, 4, 200), (5, 2, 305)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_419 : Nat.Prime 419 :=
  pock_cert (p := 419) (w := 2) (peu := [(2, 1, 209), (11, 1, 190)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 11) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_443 : Nat.Prime 443 :=
  pock_cert (p := 443) (w := 2) (peu := [(2, 1, 221), (13, 1, 430)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 13) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_509 : Nat.Prime 509 :=
  pock_cert (p := 509) (w := 2) (peu := [(2, 2, 254), (127, 1, 34)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons pr_127 ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_541 : Nat.Prime 541 :=
  pock_cert (p := 541) (w := 2) (peu := [(2, 2, 270), (3, 3, 317)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_577 : Nat.Prime 577 :=
  pock_cert (p := 577) (w := 5) (peu := [(2, 6, 288)])
    (all_peu_cons (by decide : Nat.Prime 2) ((fun _ h => absurd h List.not_mem_nil))) (by decide)
private lemma pr_587 : Nat.Prime 587 :=
  pock_cert (p := 587) (w := 2) (peu := [(2, 1, 293), (293, 1, 196)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons pr_293 ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_593 : Nat.Prime 593 :=
  pock_cert (p := 593) (w := 3) (peu := [(2, 4, 296), (37, 1, 30)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 37) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_643 : Nat.Prime 643 :=
  pock_cert (p := 643) (w := 11) (peu := [(2, 1, 321), (3, 1, 273), (107, 1, 88)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons pr_107 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_739 : Nat.Prime 739 :=
  pock_cert (p := 739) (w := 3) (peu := [(2, 1, 369), (3, 2, 139), (41, 1, 110)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 41) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_751 : Nat.Prime 751 :=
  pock_cert (p := 751) (w := 3) (peu := [(2, 1, 375), (3, 1, 274), (5, 3, 732)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_761 : Nat.Prime 761 :=
  pock_cert (p := 761) (w := 6) (peu := [(2, 3, 380), (5, 1, 565)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_773 : Nat.Prime 773 :=
  pock_cert (p := 773) (w := 2) (peu := [(2, 2, 386), (193, 1, 670)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons pr_193 ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_839 : Nat.Prime 839 :=
  pock_cert (p := 839) (w := 11) (peu := [(2, 1, 419), (419, 1, 7)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons pr_419 ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_977 : Nat.Prime 977 :=
  pock_cert (p := 977) (w := 3) (peu := [(2, 4, 488), (61, 1, 850)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 61) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_1109 : Nat.Prime 1109 :=
  pock_cert (p := 1109) (w := 2) (peu := [(2, 2, 554), (277, 1, 74)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons pr_277 ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_1117 : Nat.Prime 1117 :=
  pock_cert (p := 1117) (w := 2) (peu := [(2, 2, 558), (3, 2, 412)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_1187 : Nat.Prime 1187 :=
  pock_cert (p := 1187) (w := 2) (peu := [(2, 1, 593), (593, 1, 396)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons pr_593 ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_1231 : Nat.Prime 1231 :=
  pock_cert (p := 1231) (w := 3) (peu := [(2, 1, 615), (3, 1, 778), (5, 1, 397), (41, 1, 971)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 41) ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_1259 : Nat.Prime 1259 :=
  pock_cert (p := 1259) (w := 2) (peu := [(2, 1, 629), (17, 1, 4), (37, 1, 481)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 17) (all_peu_cons (by decide : Nat.Prime 37) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_1511 : Nat.Prime 1511 :=
  pock_cert (p := 1511) (w := 11) (peu := [(2, 1, 755), (5, 1, 601), (151, 1, 1060)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons pr_151 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_1607 : Nat.Prime 1607 :=
  pock_cert (p := 1607) (w := 5) (peu := [(2, 1, 803), (11, 1, 654), (73, 1, 1139)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 11) (all_peu_cons (by decide : Nat.Prime 73) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_1783 : Nat.Prime 1783 :=
  pock_cert (p := 1783) (w := 5) (peu := [(2, 1, 891), (3, 4, 1718)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_1871 : Nat.Prime 1871 :=
  pock_cert (p := 1871) (w := 14) (peu := [(2, 1, 935), (5, 1, 1455), (11, 1, 55)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 11) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_1973 : Nat.Prime 1973 :=
  pock_cert (p := 1973) (w := 2) (peu := [(2, 2, 986), (17, 1, 1290)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 17) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_1979 : Nat.Prime 1979 :=
  pock_cert (p := 1979) (w := 2) (peu := [(2, 1, 989), (23, 1, 1317)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 23) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_2017 : Nat.Prime 2017 :=
  pock_cert (p := 2017) (w := 5) (peu := [(2, 5, 1008), (3, 2, 1246)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_2269 : Nat.Prime 2269 :=
  pock_cert (p := 2269) (w := 2) (peu := [(2, 2, 1134), (3, 4, 27)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_2357 : Nat.Prime 2357 :=
  pock_cert (p := 2357) (w := 2) (peu := [(2, 2, 1178), (19, 1, 1332)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 19) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_2423 : Nat.Prime 2423 :=
  pock_cert (p := 2423) (w := 5) (peu := [(2, 1, 1211), (7, 1, 1626), (173, 1, 1546)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 7) (all_peu_cons pr_173 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_2441 : Nat.Prime 2441 :=
  pock_cert (p := 2441) (w := 6) (peu := [(2, 3, 1220), (5, 1, 402), (61, 1, 43)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 61) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_2591 : Nat.Prime 2591 :=
  pock_cert (p := 2591) (w := 7) (peu := [(2, 1, 1295), (5, 1, 945), (7, 1, 1079)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 7) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_2707 : Nat.Prime 2707 :=
  pock_cert (p := 2707) (w := 2) (peu := [(2, 1, 1353), (3, 1, 2264), (11, 1, 452)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 11) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_3253 : Nat.Prime 3253 :=
  pock_cert (p := 3253) (w := 2) (peu := [(2, 2, 1626), (3, 1, 2648), (271, 1, 2461)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons pr_271 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_3331 : Nat.Prime 3331 :=
  pock_cert (p := 3331) (w := 3) (peu := [(2, 1, 1665), (3, 2, 2708), (5, 1, 558)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_3631 : Nat.Prime 3631 :=
  pock_cert (p := 3631) (w := 15) (peu := [(2, 1, 1815), (3, 1, 2532), (5, 1, 3135), (11, 2, 216)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 11) ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_4027 : Nat.Prime 4027 :=
  pock_cert (p := 4027) (w := 3) (peu := [(2, 1, 2013), (3, 1, 3291), (11, 1, 3139)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 11) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_4241 : Nat.Prime 4241 :=
  pock_cert (p := 4241) (w := 3) (peu := [(2, 4, 2120), (5, 1, 575)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_5023 : Nat.Prime 5023 :=
  pock_cert (p := 5023) (w := 3) (peu := [(2, 1, 2511), (3, 4, 1356)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_5413 : Nat.Prime 5413 :=
  pock_cert (p := 5413) (w := 5) (peu := [(2, 2, 2706), (3, 1, 3200), (11, 1, 5066)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 11) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_5431 : Nat.Prime 5431 :=
  pock_cert (p := 5431) (w := 3) (peu := [(2, 1, 2715), (3, 1, 2321), (5, 1, 429), (181, 1, 3566)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons pr_181 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_5569 : Nat.Prime 5569 :=
  pock_cert (p := 5569) (w := 13) (peu := [(2, 6, 2784), (3, 1, 4821)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_6101 : Nat.Prime 6101 :=
  pock_cert (p := 6101) (w := 2) (peu := [(2, 2, 3050), (5, 2, 3503)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_6703 : Nat.Prime 6703 :=
  pock_cert (p := 6703) (w := 5) (peu := [(2, 1, 3351), (3, 1, 6209), (1117, 1, 4651)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons pr_1117 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_7219 : Nat.Prime 7219 :=
  pock_cert (p := 7219) (w := 2) (peu := [(2, 1, 3609), (3, 2, 6310), (401, 1, 7072)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons pr_401 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_8069 : Nat.Prime 8069 :=
  pock_cert (p := 8069) (w := 2) (peu := [(2, 2, 4034), (2017, 1, 538)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons pr_2017 ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_9109 : Nat.Prime 9109 :=
  pock_cert (p := 9109) (w := 10) (peu := [(2, 2, 4554), (3, 2, 5032), (11, 1, 2742)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 11) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_9157 : Nat.Prime 9157 :=
  pock_cert (p := 9157) (w := 6) (peu := [(2, 2, 4578), (3, 1, 8725), (7, 1, 6761), (109, 1, 7139)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 7) (all_peu_cons pr_109 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_10093 : Nat.Prime 10093 :=
  pock_cert (p := 10093) (w := 2) (peu := [(2, 2, 5046), (3, 1, 5017), (29, 2, 4299)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 29) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_16349 : Nat.Prime 16349 :=
  pock_cert (p := 16349) (w := 2) (peu := [(2, 2, 8174), (61, 1, 14761)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 61) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_17981 : Nat.Prime 17981 :=
  pock_cert (p := 17981) (w := 2) (peu := [(2, 2, 8990), (5, 1, 3990), (29, 1, 11846)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 29) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_20369 : Nat.Prime 20369 :=
  pock_cert (p := 20369) (w := 3) (peu := [(2, 4, 10184), (19, 1, 18587)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 19) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_20747 : Nat.Prime 20747 :=
  pock_cert (p := 20747) (w := 5) (peu := [(2, 1, 10373), (11, 1, 18178), (23, 1, 12531)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 11) (all_peu_cons (by decide : Nat.Prime 23) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_21787 : Nat.Prime 21787 :=
  pock_cert (p := 21787) (w := 23) (peu := [(2, 1, 10893), (3, 1, 20308), (3631, 1, 823)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons pr_3631 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_23189 : Nat.Prime 23189 :=
  pock_cert (p := 23189) (w := 2) (peu := [(2, 2, 11594), (11, 1, 2260), (17, 1, 12154)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 11) (all_peu_cons (by decide : Nat.Prime 17) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_28927 : Nat.Prime 28927 :=
  pock_cert (p := 28927) (w := 3) (peu := [(2, 1, 14463), (3, 2, 1616), (1607, 1, 639)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons pr_1607 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_33311 : Nat.Prime 33311 :=
  pock_cert (p := 33311) (w := 11) (peu := [(2, 1, 16655), (5, 1, 6798), (3331, 1, 13014)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons pr_3331 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_36037 : Nat.Prime 36037 :=
  pock_cert (p := 36037) (w := 2) (peu := [(2, 2, 18018), (3, 2, 12931), (7, 1, 18674)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 7) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_39227 : Nat.Prime 39227 :=
  pock_cert (p := 39227) (w := 2) (peu := [(2, 1, 19613), (11, 1, 21701), (1783, 1, 12756)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 11) (all_peu_cons pr_1783 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_42283 : Nat.Prime 42283 :=
  pock_cert (p := 42283) (w := 2) (peu := [(2, 1, 21141), (3, 6, 30448)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_45061 : Nat.Prime 45061 :=
  pock_cert (p := 45061) (w := 2) (peu := [(2, 2, 22530), (3, 1, 13855), (5, 1, 16260), (751, 1, 5229)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons pr_751 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_49919 : Nat.Prime 49919 :=
  pock_cert (p := 49919) (w := 7) (peu := [(2, 1, 24959), (11, 1, 742), (2269, 1, 4129)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 11) (all_peu_cons pr_2269 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_50231 : Nat.Prime 50231 :=
  pock_cert (p := 50231) (w := 11) (peu := [(2, 1, 25115), (5, 1, 16882), (5023, 1, 11580)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons pr_5023 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_52631 : Nat.Prime 52631 :=
  pock_cert (p := 52631) (w := 13) (peu := [(2, 1, 26315), (5, 1, 27534), (19, 1, 6235), (277, 1, 10419)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 19) (all_peu_cons pr_277 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_70717 : Nat.Prime 70717 :=
  pock_cert (p := 70717) (w := 2) (peu := [(2, 2, 35358), (3, 1, 19272), (71, 1, 3664)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 71) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_75797 : Nat.Prime 75797 :=
  pock_cert (p := 75797) (w := 2) (peu := [(2, 2, 37898), (7, 1, 30306), (2707, 1, 47835)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 7) (all_peu_cons pr_2707 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_223061 : Nat.Prime 223061 :=
  pock_cert (p := 223061) (w := 2) (peu := [(2, 2, 111530), (5, 1, 70305), (19, 1, 185147), (587, 1, 49647)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 19) (all_peu_cons pr_587 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_608273 : Nat.Prime 608273 :=
  pock_cert (p := 608273) (w := 3) (peu := [(2, 4, 304136), (7, 1, 202406), (5431, 1, 190859)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 7) (all_peu_cons pr_5431 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_666139 : Nat.Prime 666139 :=
  pock_cert (p := 666139) (w := 2) (peu := [(2, 1, 333069), (3, 1, 499179), (11, 1, 291956), (10093, 1, 635342)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 11) (all_peu_cons pr_10093 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_962681 : Nat.Prime 962681 :=
  pock_cert (p := 962681) (w := 3) (peu := [(2, 3, 481340), (5, 1, 529492), (41, 1, 80352)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 41) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_1053583 : Nat.Prime 1053583 :=
  pock_cert (p := 1053583) (w := 5) (peu := [(2, 1, 526791), (3, 1, 900521), (89, 1, 397918), (1973, 1, 549733)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 89) (all_peu_cons pr_1973 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_1216547 : Nat.Prime 1216547 :=
  pock_cert (p := 1216547) (w := 2) (peu := [(2, 1, 608273), (608273, 1, 405516)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons pr_608273 ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_1399063 : Nat.Prime 1399063 :=
  pock_cert (p := 1399063) (w := 3) (peu := [(2, 1, 699531), (3, 1, 1293226), (7, 1, 399434), (33311, 1, 863221)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 7) (all_peu_cons pr_33311 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_1983061 : Nat.Prime 1983061 :=
  pock_cert (p := 1983061) (w := 2) (peu := [(2, 2, 991530), (3, 2, 1332335), (5, 1, 705457), (23, 1, 1513737)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 23) ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_2029873 : Nat.Prime 2029873 :=
  pock_cert (p := 2029873) (w := 7) (peu := [(2, 4, 1014936), (3, 1, 1948821), (13, 1, 642494), (3253, 1, 1856166)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 13) (all_peu_cons pr_3253 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_2083771 : Nat.Prime 2083771 :=
  pock_cert (p := 2083771) (w := 2) (peu := [(2, 1, 1041885), (3, 2, 2006137), (5, 1, 655195), (13, 2, 430923)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 13) ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_2318951 : Nat.Prime 2318951 :=
  pock_cert (p := 2318951) (w := 13) (peu := [(2, 1, 1159475), (5, 2, 2175150), (19, 1, 772025), (2441, 1, 954775)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 19) (all_peu_cons pr_2441 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_2681201 : Nat.Prime 2681201 :=
  pock_cert (p := 2681201) (w := 3) (peu := [(2, 4, 1340600), (5, 2, 2288152), (6703, 1, 2217386)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons pr_6703 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_4059169 : Nat.Prime 4059169 :=
  pock_cert (p := 4059169) (w := 17) (peu := [(2, 5, 2029584), (3, 1, 2268482), (42283, 1, 2375105)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons pr_42283 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_7003079 : Nat.Prime 7003079 :=
  pock_cert (p := 7003079) (w := 13) (peu := [(2, 1, 3501539), (151, 1, 5622855), (23189, 1, 6665539)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons pr_151 (all_peu_cons pr_23189 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_7248601 : Nat.Prime 7248601 :=
  pock_cert (p := 7248601) (w := 7) (peu := [(2, 3, 3624300), (3, 2, 5089562), (5, 2, 1656256), (4027, 1, 5646162)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons pr_4027 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_24630737 : Nat.Prime 24630737 :=
  pock_cert (p := 24630737) (w := 5) (peu := [(2, 4, 12315368), (13, 2, 11089627), (9109, 1, 20680567)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 13) (all_peu_cons pr_9109 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_27320833 : Nat.Prime 27320833 :=
  pock_cert (p := 27320833) (w := 15) (peu := [(2, 9, 13660416), (3, 2, 22200400), (7, 2, 20691570)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 7) ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_56893483 : Nat.Prime 56893483 :=
  pock_cert (p := 56893483) (w := 3) (peu := [(2, 1, 28446741), (3, 3, 881128), (1053583, 1, 12944020)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons pr_1053583 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_59952511 : Nat.Prime 59952511 :=
  pock_cert (p := 59952511) (w := 11) (peu := [(2, 1, 29976255), (3, 2, 18583223), (5, 1, 4368131), (666139, 1, 33649015)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons pr_666139 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_127073893 : Nat.Prime 127073893 :=
  pock_cert (p := 127073893) (w := 2) (peu := [(2, 2, 63536946), (3, 1, 119231278), (11, 1, 86442073), (962681, 1, 108486740)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 11) (all_peu_cons pr_962681 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_287141641 : Nat.Prime 287141641 :=
  pock_cert (p := 287141641) (w := 11) (peu := [(2, 3, 143570820), (3, 1, 126460685), (5, 1, 255375195), (61, 1, 25710387), (39227, 1, 256350527)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 61) (all_peu_cons pr_39227 ((fun _ h => absurd h List.not_mem_nil))))))) (by decide)
private lemma pr_468428101 : Nat.Prime 468428101 :=
  pock_cert (p := 468428101) (w := 6) (peu := [(2, 2, 234214050), (3, 1, 300589990), (5, 2, 371183382), (7, 1, 335526925), (223061, 1, 130837173)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 7) (all_peu_cons pr_223061 ((fun _ h => absurd h List.not_mem_nil))))))) (by decide)
private lemma pr_762443359 : Nat.Prime 762443359 :=
  pock_cert (p := 762443359) (w := 23) (peu := [(2, 1, 381221679), (3, 1, 490156697), (127073893, 1, 178347568)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons pr_127073893 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_1141230947 : Nat.Prime 1141230947 :=
  pock_cert (p := 1141230947) (w := 2) (peu := [(2, 1, 570615473), (8069, 1, 369283496), (70717, 1, 648933235)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons pr_8069 (all_peu_cons pr_70717 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_1256758319 : Nat.Prime 1256758319 :=
  pock_cert (p := 1256758319) (w := 11) (peu := [(2, 1, 628379159), (23, 1, 885741433), (27320833, 1, 1207709958)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 23) (all_peu_cons pr_27320833 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_1499194117 : Nat.Prime 1499194117 :=
  pock_cert (p := 1499194117) (w := 6) (peu := [(2, 2, 749597058), (3, 3, 351730265), (7, 1, 744293514), (1983061, 1, 128789547)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 7) (all_peu_cons pr_1983061 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_2199327037 : Nat.Prime 2199327037 :=
  pock_cert (p := 2199327037) (w := 2) (peu := [(2, 2, 1099663518), (3, 1, 1626886218), (131, 1, 384434892), (1399063, 1, 703319756)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons pr_131 (all_peu_cons pr_1399063 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_2342140511 : Nat.Prime 2342140511 :=
  pock_cert (p := 2342140511) (w := 7) (peu := [(2, 1, 1171070255), (5, 1, 1096010922), (101, 1, 990620885), (2318951, 1, 1077189124)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons pr_101 (all_peu_cons pr_2318951 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_2440393283 : Nat.Prime 2440393283 :=
  pock_cert (p := 2440393283) (w := 2) (peu := [(2, 1, 1220196641), (17, 1, 1183742549), (59, 1, 684509550), (1216547, 1, 1374950806)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 17) (all_peu_cons (by decide : Nat.Prime 59) (all_peu_cons pr_1216547 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_2588406881 : Nat.Prime 2588406881 :=
  pock_cert (p := 2588406881) (w := 3) (peu := [(2, 5, 1294203440), (5, 1, 940330650), (401, 1, 565004195)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons pr_401 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_3399041707 : Nat.Prime 3399041707 :=
  pock_cert (p := 3399041707) (w := 2) (peu := [(2, 1, 1699520853), (3, 1, 177805781), (23, 1, 4990754), (24630737, 1, 2517775867)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 23) (all_peu_cons pr_24630737 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_4684281011 : Nat.Prime 4684281011 :=
  pock_cert (p := 4684281011) (w := 2) (peu := [(2, 1, 2342140505), (5, 1, 2966157642), (468428101, 1, 636476110)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons pr_468428101 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_29284719397 : Nat.Prime 29284719397 :=
  pock_cert (p := 29284719397) (w := 6) (peu := [(2, 2, 14642359698), (3, 1, 25550273648), (2440393283, 1, 3836268928)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons pr_2440393283 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_52783848889 : Nat.Prime 52783848889 :=
  pock_cert (p := 52783848889) (w := 11) (peu := [(2, 3, 26391924444), (3, 1, 34876437031), (2199327037, 1, 31784343135)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons pr_2199327037 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_136947713641 : Nat.Prime 136947713641 :=
  pock_cert (p := 136947713641) (w := 11) (peu := [(2, 3, 68473856820), (3, 1, 76282862185), (5, 1, 86628070670), (1141230947, 1, 78408387026)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons pr_1141230947 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_253361091517 : Nat.Prime 253361091517 :=
  pock_cert (p := 253361091517) (w := 2) (peu := [(2, 2, 126680545758), (3, 1, 88158463236), (13, 1, 252809363601), (31, 1, 128370130540), (37, 1, 7915952115), (181, 1, 172082966328)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 13) (all_peu_cons (by decide : Nat.Prime 31) (all_peu_cons (by decide : Nat.Prime 37) (all_peu_cons pr_181 ((fun _ h => absurd h List.not_mem_nil)))))))) (by decide)
private lemma pr_428279255083 : Nat.Prime 428279255083 :=
  pock_cert (p := 428279255083) (w := 3) (peu := [(2, 1, 214139627541), (3, 2, 336067516166), (7, 1, 61991401743), (3399041707, 1, 39033531576)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 7) (all_peu_cons pr_3399041707 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_1161861475351 : Nat.Prime 1161861475351 :=
  pock_cert (p := 1161861475351) (w := 3) (peu := [(2, 1, 580930737675), (3, 1, 3878634554), (5, 2, 919537297613), (67, 1, 519851406796), (139, 1, 263226937105)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 67) (all_peu_cons pr_139 ((fun _ h => absurd h List.not_mem_nil))))))) (by decide)
private lemma pr_1279379956403 : Nat.Prime 1279379956403 :=
  pock_cert (p := 1279379956403) (w := 2) (peu := [(2, 1, 639689978201), (839, 1, 683204216747), (762443359, 1, 908516617444)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons pr_839 (all_peu_cons pr_762443359 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_2173831469651 : Nat.Prime 2173831469651 :=
  pock_cert (p := 2173831469651) (w := 2) (peu := [(2, 1, 1086915734825), (5, 2, 1886363225324), (29, 1, 617031440252), (1499194117, 1, 1448408937435)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 29) (all_peu_cons pr_1499194117 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_4724696120609 : Nat.Prime 4724696120609 :=
  pock_cert (p := 4724696120609) (w := 3) (peu := [(2, 5, 2362348060304), (20369, 1, 2114766786887), (7248601, 1, 3282255372942)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons pr_20369 (all_peu_cons pr_7248601 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_5139351060997 : Nat.Prime 5139351060997 :=
  pock_cert (p := 5139351060997) (w := 2) (peu := [(2, 2, 2569675530498), (3, 1, 1631607457337), (428279255083, 1, 2882805711138)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons pr_428279255083 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_5150344419761 : Nat.Prime 5150344419761 :=
  pock_cert (p := 5150344419761) (w := 6) (peu := [(2, 4, 2575172209880), (5, 1, 3561316383084), (29, 1, 3368692206360), (317, 1, 1318819490783), (7003079, 1, 2381919916732)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 29) (all_peu_cons pr_317 (all_peu_cons pr_7003079 ((fun _ h => absurd h List.not_mem_nil))))))) (by decide)
private lemma pr_5331871062083 : Nat.Prime 5331871062083 :=
  pock_cert (p := 5331871062083) (w := 2) (peu := [(2, 1, 2665935531041), (53, 1, 2598334835218), (50231, 1, 3094737273643)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 53) (all_peu_cons pr_50231 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_129139257240601 : Nat.Prime 129139257240601 :=
  pock_cert (p := 129139257240601) (w := 14) (peu := [(2, 3, 64569628620300), (3, 1, 127698631112966), (5, 2, 239330223567), (21787, 1, 34730960574801)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons pr_21787 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_933109673322103 : Nat.Prime 933109673322103 :=
  pock_cert (p := 933109673322103) (w := 6) (peu := [(2, 1, 466554836661051), (3, 1, 724709784686795), (56893483, 1, 847274570591261)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons pr_56893483 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_1122775083507659 : Nat.Prime 1122775083507659 :=
  pock_cert (p := 1122775083507659) (w := 2) (peu := [(2, 1, 561387541753829), (7, 2, 603790052171672), (37, 1, 651491101207929), (163, 1, 313604835974583), (1187, 1, 436728872129127)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 7) (all_peu_cons (by decide : Nat.Prime 37) (all_peu_cons pr_163 (all_peu_cons pr_1187 ((fun _ h => absurd h List.not_mem_nil))))))) (by decide)
private lemma pr_1364892832420111 : Nat.Prime 1364892832420111 :=
  pock_cert (p := 1364892832420111) (w := 3) (peu := [(2, 1, 682446416210055), (3, 5, 331530513106046), (5, 1, 56565546484937), (7, 1, 846115112994319), (31, 1, 1001944781374249), (2588406881, 1, 12186614878192)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 7) (all_peu_cons (by decide : Nat.Prime 31) (all_peu_cons pr_2588406881 ((fun _ h => absurd h List.not_mem_nil)))))))) (by decide)
private lemma pr_3732438693288413 : Nat.Prime 3732438693288413 :=
  pock_cert (p := 3732438693288413) (w := 2) (peu := [(2, 2, 1866219346644206), (933109673322103, 1, 3234780200849958)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons pr_933109673322103 ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_5676795545211961 : Nat.Prime 5676795545211961 :=
  pock_cert (p := 5676795545211961) (w := 17) (peu := [(2, 3, 2838397772605980), (3, 1, 639556776003276), (5, 1, 4794300401264367), (13, 1, 2287731359018119), (47, 1, 709240804181794), (167, 1, 4895040345206058), (1979, 1, 5022185021222240)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 13) (all_peu_cons (by decide : Nat.Prime 47) (all_peu_cons pr_167 (all_peu_cons pr_1979 ((fun _ h => absurd h List.not_mem_nil))))))))) (by decide)
private lemma pr_8656233708333241 : Nat.Prime 8656233708333241 :=
  pock_cert (p := 8656233708333241) (w := 11) (peu := [(2, 3, 4328116854166620), (3, 2, 1511602656268657), (5, 1, 5217139542715098), (59952511, 1, 1003950583178355)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons pr_59952511 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_10126394539834201 : Nat.Prime 10126394539834201 :=
  pock_cert (p := 10126394539834201) (w := 7) (peu := [(2, 3, 5063197269917100), (3, 1, 5281139337861354), (5, 2, 9519584169084364), (53, 1, 5775839044994811), (1109, 1, 4519336930156173), (287141641, 1, 2459486913379431)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 53) (all_peu_cons pr_1109 (all_peu_cons pr_287141641 ((fun _ h => absurd h List.not_mem_nil)))))))) (by decide)
private lemma pr_10345189635964093 : Nat.Prime 10345189635964093 :=
  pock_cert (p := 10345189635964093) (w := 5) (peu := [(2, 2, 5172594817982046), (3, 1, 4744719331625181), (7, 2, 2249746072011022), (13, 1, 4724703857638637), (2083771, 1, 6051793373074343)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 7) (all_peu_cons (by decide : Nat.Prime 13) (all_peu_cons pr_2083771 ((fun _ h => absurd h List.not_mem_nil))))))) (by decide)
private lemma pr_259687011249996457 : Nat.Prime 259687011249996457 :=
  pock_cert (p := 259687011249996457) (w := 15) (peu := [(2, 3, 129843505624998228), (3, 1, 105241790125133049), (7, 1, 36012352758984414), (6101, 1, 223856813447294510), (253361091517, 1, 40865494697091594)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 7) (all_peu_cons pr_6101 (all_peu_cons pr_253361091517 ((fun _ h => absurd h List.not_mem_nil))))))) (by decide)
private lemma pr_868995929420983813 : Nat.Prime 868995929420983813 :=
  pock_cert (p := 868995929420983813) (w := 2) (peu := [(2, 2, 434497964710491906), (3, 1, 853585500025768524), (7, 1, 202295010075135157), (10345189635964093, 1, 409806195150713497)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 7) (all_peu_cons pr_10345189635964093 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_4231117873528171289 : Nat.Prime 4231117873528171289 :=
  pock_cert (p := 4231117873528171289) (w := 6) (peu := [(2, 3, 2115558936764085644), (13, 1, 425811802230423668), (29284719397, 1, 3402173886712027208)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 13) (all_peu_cons pr_29284719397 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_17850402971339313827 : Nat.Prime 17850402971339313827 :=
  pock_cert (p := 17850402971339313827) (w := 2) (peu := [(2, 1, 8925201485669656913), (11, 1, 10680620996613553041), (61, 1, 756164568920802751), (103, 1, 10164888452609847888), (129139257240601, 1, 10410736817415179686)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 11) (all_peu_cons (by decide : Nat.Prime 61) (all_peu_cons pr_103 (all_peu_cons pr_129139257240601 ((fun _ h => absurd h List.not_mem_nil))))))) (by decide)
private lemma pr_398000135674810585711 : Nat.Prime 398000135674810585711 :=
  pock_cert (p := 398000135674810585711) (w := 7) (peu := [(2, 1, 199000067837405292855), (3, 2, 307395212811928333412), (5, 1, 51893699782935100557), (19, 1, 388056162471330751248), (41, 1, 98956463491297076622), (5676795545211961, 1, 81145068380498918855)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 19) (all_peu_cons (by decide : Nat.Prime 41) (all_peu_cons pr_5676795545211961 ((fun _ h => absurd h List.not_mem_nil)))))))) (by decide)
private lemma pr_4730389782604495501103 : Nat.Prime 4730389782604495501103 :=
  pock_cert (p := 4730389782604495501103) (w := 5) (peu := [(2, 1, 2365194891302247750551), (13, 1, 2903035302452558716855), (43, 1, 2016180498411230491175), (4231117873528171289, 1, 1885301896251631350693)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 13) (all_peu_cons (by decide : Nat.Prime 43) (all_peu_cons pr_4231117873528171289 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_86079663907140307904677 : Nat.Prime 86079663907140307904677 :=
  pock_cert (p := 86079663907140307904677) (w := 6) (peu := [(2, 2, 43039831953570153952338), (3, 2, 28263966051902389245371), (11, 1, 47552583146982266640166), (2173831469651, 1, 73402763912995152126064)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 11) (all_peu_cons pr_2173831469651 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_255914087238903206612171 : Nat.Prime 255914087238903206612171 :=
  pock_cert (p := 255914087238903206612171) (w := 6) (peu := [(2, 1, 127957043619451603306085), (5, 1, 134008466980699462007345), (7, 1, 191384618421407594017856), (107, 1, 187094913888298392749814), (1511, 1, 184903094188712277114559), (4241, 1, 151924779429031708326231), (5331871062083, 1, 67116367467951116644394)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 7) (all_peu_cons pr_107 (all_peu_cons pr_1511 (all_peu_cons pr_4241 (all_peu_cons pr_5331871062083 ((fun _ h => absurd h List.not_mem_nil))))))))) (by decide)
private lemma pr_511828174477806413224337 : Nat.Prime 511828174477806413224337 :=
  pock_cert (p := 511828174477806413224337) (w := 3) (peu := [(2, 4, 255914087238903206612168), (45061, 1, 164522713726314242414711), (1161861475351, 1, 325262720928196380160127)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons pr_45061 (all_peu_cons pr_1161861475351 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_604462910134969052430337 : Nat.Prime 604462910134969052430337 :=
  pock_cert (p := 604462910134969052430337) (w := 5) (peu := [(2, 41, 302231455067484526215168)])
    (all_peu_cons (by decide : Nat.Prime 2) ((fun _ h => absurd h List.not_mem_nil))) (by decide)
private lemma pr_2559140872389032066121683 : Nat.Prime 2559140872389032066121683 :=
  pock_cert (p := 2559140872389032066121683) (w := 2) (peu := [(2, 1, 1279570436194516033060841), (97, 1, 1403411963355777053307068), (739, 1, 99245954141248384808049), (17850402971339313827, 1, 2407762969013380982237426)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 97) (all_peu_cons pr_739 (all_peu_cons pr_17850402971339313827 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_2751221803753436969786191 : Nat.Prime 2751221803753436969786191 :=
  pock_cert (p := 2751221803753436969786191) (w := 3) (peu := [(2, 1, 1375610901876718484893095), (3, 1, 1659796551532147487578803), (5, 1, 325833539080851252705929), (23, 1, 1404515591339148924670260), (43, 1, 2558097434733320575410349), (9157, 1, 906126054432957534282306), (10126394539834201, 1, 119774550068086857103160)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 23) (all_peu_cons (by decide : Nat.Prime 43) (all_peu_cons pr_9157 (all_peu_cons pr_10126394539834201 ((fun _ h => absurd h List.not_mem_nil))))))))) (by decide)
private lemma pr_5118281744778064132193447 : Nat.Prime 5118281744778064132193447 :=
  pock_cert (p := 5118281744778064132193447) (w := 5) (peu := [(2, 1, 2559140872389032066096723), (541, 1, 2750426800110556296727057), (4730389782604495501103, 1, 3812004549705887348955403)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons pr_541 (all_peu_cons pr_4730389782604495501103 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_6488114058170243635040679779 : Nat.Prime 6488114058170243635040679779 :=
  pock_cert (p := 6488114058170243635040679779) (w := 2) (peu := [(2, 1, 3244057029085121817520339889), (2591, 1, 5076881623461609167729482518), (1364892832420111, 1, 6362650491409595560452118681)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons pr_2591 (all_peu_cons pr_1364892832420111 ((fun _ h => absurd h List.not_mem_nil))))) (by decide)
private lemma pr_8482146264503055190014130177 : Nat.Prime 8482146264503055190014130177 :=
  pock_cert (p := 8482146264503055190014130177) (w := 5) (peu := [(2, 11, 4241073132251527595007065088), (3, 1, 2114871125597389011370127002), (7, 1, 8349468024870675023734384901), (157, 1, 3054874705450650849521902880), (2357, 1, 8164782413545740498765601056), (2681201, 1, 4475836915228547433124749701)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 3) (all_peu_cons (by decide : Nat.Prime 7) (all_peu_cons pr_157 (all_peu_cons pr_2357 (all_peu_cons pr_2681201 ((fun _ h => absurd h List.not_mem_nil)))))))) (by decide)
private lemma pr_255499506417576183414964680791 : Nat.Prime 255499506417576183414964680791 :=
  pock_cert (p := 255499506417576183414964680791) (w := 11) (peu := [(2, 1, 127749753208788091707482340395), (5, 1, 172260620778655990702447169396), (17, 1, 212764262209976372836469623058), (16349, 1, 16469327364909171662421645919), (20747, 1, 239085122206648341887895586371), (5139351060997, 1, 1786260130628557710876686246)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 17) (all_peu_cons pr_16349 (all_peu_cons pr_20747 (all_peu_cons pr_5139351060997 ((fun _ h => absurd h List.not_mem_nil)))))))) (by decide)
private lemma pr_510999012835152366829929308951 : Nat.Prime 510999012835152366829929308951 :=
  pock_cert (p := 510999012835152366829929308951) (w := 7) (peu := [(2, 1, 255499506417576183414964654475), (5, 2, 249149850574114066435220099439), (7, 2, 188854211421608183344304791897), (2423, 1, 362284912762508919124035959696), (86079663907140307904677, 1, 439958550146157361448022627428)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 5) (all_peu_cons (by decide : Nat.Prime 7) (all_peu_cons pr_2423 (all_peu_cons pr_86079663907140307904677 ((fun _ h => absurd h List.not_mem_nil))))))) (by decide)
private lemma pr_6724764308545725197415862602148079 : Nat.Prime 6724764308545725197415862602148079 :=
  pock_cert (p := 6724764308545725197415862602148079) (w := 11) (peu := [(2, 1, 3362382154272862598707931301074039), (11, 1, 5400770093489011490409460305091930), (36037, 1, 3042724586495219770476704014476561), (8482146264503055190014130177, 1, 5257518907694984265793896707781302)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 11) (all_peu_cons pr_36037 (all_peu_cons pr_8482146264503055190014130177 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide)
private lemma pr_13447194522263452109313004729700039 : Nat.Prime 13447194522263452109313004729700039 :=
  pock_cert (p := 13447194522263452109313004729700039) (w := 7) (peu := [(2, 1, 6723597261131726054656502364850019), (7, 2, 4778568180716938268180945186722560), (191, 1, 12367149059863048541638479080829442), (5569, 1, 4205850774251589734105354917941997), (3732438693288413, 1, 1210590845482891503787150686871708)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 7) (all_peu_cons pr_191 (all_peu_cons pr_5569 (all_peu_cons pr_3732438693288413 ((fun _ h => absurd h List.not_mem_nil))))))) (by decide)
private lemma pr_26894389044526904218626009459400079 : Nat.Prime 26894389044526904218626009459400079 :=
  pock_cert (p := 26894389044526904218626009459400079) (w := 13) (peu := [(2, 1, 13447194522263452109313004729700039), (13447194522263452109313004729700039, 1, 19370363538022353633653256813020295)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons pr_13447194522263452109313004729700039 ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_47064013780508083239836156316652079 : Nat.Prime 47064013780508083239836156316652079 :=
  pock_cert (p := 47064013780508083239836156316652079) (w := 7) (peu := [(2, 1, 23532006890254041619918078158326039), (6488114058170243635040679779, 1, 19781854947022472973547013364237962)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons pr_6488114058170243635040679779 ((fun _ h => absurd h List.not_mem_nil)))) (by decide)
private lemma pr_316494400088064922488293839490577772041578792670327930692863081206239 : Nat.Prime 316494400088064922488293839490577772041578792670327930692863081206239 :=
  pock_cert (p := 316494400088064922488293839490577772041578792670327930692863081206239) (w := 13) (peu := [(2, 1, 158247200044032461244146919745288886020789396335163965346431540603119), (23, 1, 96557827465852936454464011530772893991541000545772364263575670707830), (17981, 1, 258184335097272414925494083782214321532726357690636602854638979837079), (604462910134969052430337, 1, 141790158985931844385760245093329490122024121126893082565845980012546), (2751221803753436969786191, 1, 34534067422542410977646006276895601936636261846066452041648948386865)])
    (all_peu_cons (by decide : Nat.Prime 2) (all_peu_cons (by decide : Nat.Prime 23) (all_peu_cons pr_17981 (all_peu_cons pr_604462910134969052430337 (all_peu_cons pr_2751221803753436969786191 ((fun _ h => absurd h List.not_mem_nil))))))) (by decide)

-- 45-step arithmetic derivative chain from 2 * r down to 5
private lemma step_1 : arithmeticDerivative 6 = 5 :=
  ad_step (ps := [2, 3]) (all_prime_cons (by decide : Nat.Prime 2) (all_prime_cons (by decide : Nat.Prime 3) ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_2 : arithmeticDerivative 9 = 6 :=
  ad_step (ps := [3, 3]) (all_prime_cons (by decide : Nat.Prime 3) (all_prime_cons (by decide : Nat.Prime 3) ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_3 : arithmeticDerivative 14 = 9 :=
  ad_step (ps := [2, 7]) (all_prime_cons (by decide : Nat.Prime 2) (all_prime_cons (by decide : Nat.Prime 7) ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_4 : arithmeticDerivative 49 = 14 :=
  ad_step (ps := [7, 7]) (all_prime_cons (by decide : Nat.Prime 7) (all_prime_cons (by decide : Nat.Prime 7) ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_5 : arithmeticDerivative 94 = 49 :=
  ad_step (ps := [2, 47]) (all_prime_cons (by decide : Nat.Prime 2) (all_prime_cons (by decide : Nat.Prime 47) ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_6 : arithmeticDerivative 445 = 94 :=
  ad_step (ps := [5, 89]) (all_prime_cons (by decide : Nat.Prime 5) (all_prime_cons (by decide : Nat.Prime 89) ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_7 : arithmeticDerivative 886 = 445 :=
  ad_step (ps := [2, 443]) (all_prime_cons (by decide : Nat.Prime 2) (all_prime_cons pr_443 ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_8 : arithmeticDerivative 1155 = 886 :=
  ad_step (ps := [3, 5, 7, 11]) (all_prime_cons (by decide : Nat.Prime 3) (all_prime_cons (by decide : Nat.Prime 5) (all_prime_cons (by decide : Nat.Prime 7) (all_prime_cons (by decide : Nat.Prime 11) ((fun _ h => absurd h List.not_mem_nil)))))) (by decide) (by decide)
private lemma step_9 : arithmeticDerivative 3871 = 1155 :=
  ad_step (ps := [7, 7, 79]) (all_prime_cons (by decide : Nat.Prime 7) (all_prime_cons (by decide : Nat.Prime 7) (all_prime_cons (by decide : Nat.Prime 79) ((fun _ h => absurd h List.not_mem_nil))))) (by decide) (by decide)
private lemma step_10 : arithmeticDerivative 3430 = 3871 :=
  ad_step (ps := [2, 7, 7, 7, 5]) (all_prime_cons (by decide : Nat.Prime 2) (all_prime_cons (by decide : Nat.Prime 7) (all_prime_cons (by decide : Nat.Prime 7) (all_prime_cons (by decide : Nat.Prime 7) (all_prime_cons (by decide : Nat.Prime 5) ((fun _ h => absurd h List.not_mem_nil))))))) (by decide) (by decide)
private lemma step_11 : arithmeticDerivative 4575 = 3430 :=
  ad_step (ps := [3, 5, 5, 61]) (all_prime_cons (by decide : Nat.Prime 3) (all_prime_cons (by decide : Nat.Prime 5) (all_prime_cons (by decide : Nat.Prime 5) (all_prime_cons (by decide : Nat.Prime 61) ((fun _ h => absurd h List.not_mem_nil)))))) (by decide) (by decide)
private lemma step_12 : arithmeticDerivative 6849 = 4575 :=
  ad_step (ps := [3, 3, 761]) (all_prime_cons (by decide : Nat.Prime 3) (all_prime_cons (by decide : Nat.Prime 3) (all_prime_cons pr_761 ((fun _ h => absurd h List.not_mem_nil))))) (by decide) (by decide)
private lemma step_13 : arithmeticDerivative 9770 = 6849 :=
  ad_step (ps := [2, 5, 977]) (all_prime_cons (by decide : Nat.Prime 2) (all_prime_cons (by decide : Nat.Prime 5) (all_prime_cons pr_977 ((fun _ h => absurd h List.not_mem_nil))))) (by decide) (by decide)
private lemma step_14 : arithmeticDerivative 17675 = 9770 :=
  ad_step (ps := [5, 5, 7, 101]) (all_prime_cons (by decide : Nat.Prime 5) (all_prime_cons (by decide : Nat.Prime 5) (all_prime_cons (by decide : Nat.Prime 7) (all_prime_cons pr_101 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide) (by decide)
private lemma step_15 : arithmeticDerivative 61691 = 17675 :=
  ad_step (ps := [7, 7, 1259]) (all_prime_cons (by decide : Nat.Prime 7) (all_prime_cons (by decide : Nat.Prime 7) (all_prime_cons pr_1259 ((fun _ h => absurd h List.not_mem_nil))))) (by decide) (by decide)
private lemma step_16 : arithmeticDerivative 173571 = 61691 :=
  ad_step (ps := [3, 47, 1231]) (all_prime_cons (by decide : Nat.Prime 3) (all_prime_cons (by decide : Nat.Prime 47) (all_prime_cons pr_1231 ((fun _ h => absurd h List.not_mem_nil))))) (by decide) (by decide)
private lemma step_17 : arithmeticDerivative 260343 = 173571 :=
  ad_step (ps := [3, 3, 28927]) (all_prime_cons (by decide : Nat.Prime 3) (all_prime_cons (by decide : Nat.Prime 3) (all_prime_cons pr_28927 ((fun _ h => absurd h List.not_mem_nil))))) (by decide) (by decide)
private lemma step_18 : arithmeticDerivative 512654 = 260343 :=
  ad_step (ps := [2, 137, 1871]) (all_prime_cons (by decide : Nat.Prime 2) (all_prime_cons pr_137 (all_prime_cons pr_1871 ((fun _ h => absurd h List.not_mem_nil))))) (by decide) (by decide)
private lemma step_19 : arithmeticDerivative 757995 = 512654 :=
  ad_step (ps := [3, 5, 7, 7219]) (all_prime_cons (by decide : Nat.Prime 3) (all_prime_cons (by decide : Nat.Prime 5) (all_prime_cons (by decide : Nat.Prime 7) (all_prime_cons pr_7219 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide) (by decide)
private lemma step_20 : arithmeticDerivative 1894925 = 757995 :=
  ad_step (ps := [5, 5, 75797]) (all_prime_cons (by decide : Nat.Prime 5) (all_prime_cons (by decide : Nat.Prime 5) (all_prime_cons pr_75797 ((fun _ h => absurd h List.not_mem_nil))))) (by decide) (by decide)
private lemma step_21 : arithmeticDerivative 2029875 = 1894925 :=
  ad_step (ps := [3, 5, 5, 5, 5413]) (all_prime_cons (by decide : Nat.Prime 3) (all_prime_cons (by decide : Nat.Prime 5) (all_prime_cons (by decide : Nat.Prime 5) (all_prime_cons (by decide : Nat.Prime 5) (all_prime_cons pr_5413 ((fun _ h => absurd h List.not_mem_nil))))))) (by decide) (by decide)
private lemma step_22 : arithmeticDerivative 4059746 = 2029875 :=
  ad_step (ps := [2, 2029873]) (all_prime_cons (by decide : Nat.Prime 2) (all_prime_cons pr_2029873 ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_23 : arithmeticDerivative 2342140513 = 4059746 :=
  ad_step (ps := [577, 4059169]) (all_prime_cons pr_577 (all_prime_cons pr_4059169 ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_24 : arithmeticDerivative 4684281022 = 2342140513 :=
  ad_step (ps := [2, 2342140511]) (all_prime_cons (by decide : Nat.Prime 2) (all_prime_cons pr_2342140511 ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_25 : arithmeticDerivative 51527091121 = 4684281022 :=
  ad_step (ps := [11, 4684281011]) (all_prime_cons (by decide : Nat.Prime 11) (all_prime_cons pr_4684281011 ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_26 : arithmeticDerivative 52783849398 = 51527091121 :=
  ad_step (ps := [2, 3, 7, 1256758319]) (all_prime_cons (by decide : Nat.Prime 2) (all_prime_cons (by decide : Nat.Prime 3) (all_prime_cons (by decide : Nat.Prime 7) (all_prime_cons pr_1256758319 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide) (by decide)
private lemma step_27 : arithmeticDerivative 26866979084501 = 52783849398 :=
  ad_step (ps := [509, 52783848889]) (all_prime_cons pr_509 (all_prime_cons pr_52783848889 ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_28 : arithmeticDerivative 48616438343314 = 26866979084501 :=
  ad_step (ps := [2, 19, 1279379956403]) (all_prime_cons (by decide : Nat.Prime 2) (all_prime_cons (by decide : Nat.Prime 19) (all_prime_cons pr_1279379956403 ((fun _ h => absurd h List.not_mem_nil))))) (by decide) (by decide)
private lemma step_29 : arithmeticDerivative 103943314653519 = 48616438343314 :=
  ad_step (ps := [3, 11, 23, 136947713641]) (all_prime_cons (by decide : Nat.Prime 3) (all_prime_cons (by decide : Nat.Prime 11) (all_prime_cons (by decide : Nat.Prime 23) (all_prime_cons pr_136947713641 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide) (by decide)
private lemma step_30 : arithmeticDerivative 571688230593689 = 103943314653519 :=
  ad_step (ps := [11, 11, 4724696120609]) (all_prime_cons (by decide : Nat.Prime 11) (all_prime_cons (by decide : Nat.Prime 11) (all_prime_cons pr_4724696120609 ((fun _ h => absurd h List.not_mem_nil))))) (by decide) (by decide)
private lemma step_31 : arithmeticDerivative 1122775083507898 = 571688230593689 :=
  ad_step (ps := [2, 109, 5150344419761]) (all_prime_cons (by decide : Nat.Prime 2) (all_prime_cons pr_109 (all_prime_cons pr_5150344419761 ((fun _ h => absurd h List.not_mem_nil))))) (by decide) (by decide)
private lemma step_32 : arithmeticDerivative 268343244958330501 = 1122775083507898 :=
  ad_step (ps := [239, 1122775083507659]) (all_prime_cons pr_239 (all_prime_cons pr_1122775083507659 ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_33 : arithmeticDerivative 259687011249997230 = 268343244958330501 :=
  ad_step (ps := [2, 3, 5, 8656233708333241]) (all_prime_cons (by decide : Nat.Prime 2) (all_prime_cons (by decide : Nat.Prime 3) (all_prime_cons (by decide : Nat.Prime 5) (all_prime_cons pr_8656233708333241 ((fun _ h => absurd h List.not_mem_nil)))))) (by decide) (by decide)
private lemma step_34 : arithmeticDerivative 200738059696247261261 = 259687011249997230 :=
  ad_step (ps := [773, 259687011249996457]) (all_prime_cons pr_773 (all_prime_cons pr_259687011249996457 ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_35 : arithmeticDerivative 398000135674810586354 = 200738059696247261261 :=
  ad_step (ps := [2, 229, 868995929420983813]) (all_prime_cons (by decide : Nat.Prime 2) (all_prime_cons pr_229 (all_prime_cons pr_868995929420983813 ((fun _ h => absurd h List.not_mem_nil))))) (by decide) (by decide)
private lemma step_36 : arithmeticDerivative 255914087238903206612173 = 398000135674810586354 :=
  ad_step (ps := [643, 398000135674810585711]) (all_prime_cons pr_643 (all_prime_cons pr_398000135674810585711 ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_37 : arithmeticDerivative 511828174477806413224342 = 255914087238903206612173 :=
  ad_step (ps := [2, 255914087238903206612171]) (all_prime_cons (by decide : Nat.Prime 2) (all_prime_cons pr_255914087238903206612171 ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_38 : arithmeticDerivative 2559140872389032066121685 = 511828174477806413224342 :=
  ad_step (ps := [5, 511828174477806413224337]) (all_prime_cons (by decide : Nat.Prime 5) (all_prime_cons pr_511828174477806413224337 ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_39 : arithmeticDerivative 5118281744778064132243366 = 2559140872389032066121685 :=
  ad_step (ps := [2, 2559140872389032066121683]) (all_prime_cons (by decide : Nat.Prime 2) (all_prime_cons pr_2559140872389032066121683 ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_40 : arithmeticDerivative 255499506417576183414964680793 = 5118281744778064132243366 :=
  ad_step (ps := [49919, 5118281744778064132193447]) (all_prime_cons pr_49919 (all_prime_cons pr_5118281744778064132193447 ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_41 : arithmeticDerivative 510999012835152366829929361582 = 255499506417576183414964680793 :=
  ad_step (ps := [2, 255499506417576183414964680791]) (all_prime_cons (by decide : Nat.Prime 2) (all_prime_cons pr_255499506417576183414964680791 ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_42 : arithmeticDerivative 26894389044526904218626009459400081 = 510999012835152366829929361582 :=
  ad_step (ps := [52631, 510999012835152366829929308951]) (all_prime_cons pr_52631 (all_prime_cons pr_510999012835152366829929308951 ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_43 : arithmeticDerivative 53788778089053808437252018918800158 = 26894389044526904218626009459400081 :=
  ad_step (ps := [2, 26894389044526904218626009459400079]) (all_prime_cons (by decide : Nat.Prime 2) (all_prime_cons pr_26894389044526904218626009459400079 ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_44 : arithmeticDerivative 316494400088064922488293839490577772041578792670327930692863081206241 = 53788778089053808437252018918800158 :=
  ad_step (ps := [6724764308545725197415862602148079, 47064013780508083239836156316652079]) (all_prime_cons pr_6724764308545725197415862602148079 (all_prime_cons pr_47064013780508083239836156316652079 ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)
private lemma step_45 : arithmeticDerivative 632988800176129844976587678981155544083157585340655861385726162412478 = 316494400088064922488293839490577772041578792670327930692863081206241 :=
  ad_step (ps := [2, 316494400088064922488293839490577772041578792670327930692863081206239]) (all_prime_cons (by decide : Nat.Prime 2) (all_prime_cons pr_316494400088064922488293839490577772041578792670327930692863081206239 ((fun _ h => absurd h List.not_mem_nil)))) (by decide) (by decide)

private lemma chain_45 : arithmeticDerivative^[45] (2 * 316494400088064922488293839490577772041578792670327930692863081206239) = 5 := by
  change arithmeticDerivative^[45] 632988800176129844976587678981155544083157585340655861385726162412478 = 5
  rw [Function.iterate_succ_apply, step_45]
  rw [Function.iterate_succ_apply, step_44]
  rw [Function.iterate_succ_apply, step_43]
  rw [Function.iterate_succ_apply, step_42]
  rw [Function.iterate_succ_apply, step_41]
  rw [Function.iterate_succ_apply, step_40]
  rw [Function.iterate_succ_apply, step_39]
  rw [Function.iterate_succ_apply, step_38]
  rw [Function.iterate_succ_apply, step_37]
  rw [Function.iterate_succ_apply, step_36]
  rw [Function.iterate_succ_apply, step_35]
  rw [Function.iterate_succ_apply, step_34]
  rw [Function.iterate_succ_apply, step_33]
  rw [Function.iterate_succ_apply, step_32]
  rw [Function.iterate_succ_apply, step_31]
  rw [Function.iterate_succ_apply, step_30]
  rw [Function.iterate_succ_apply, step_29]
  rw [Function.iterate_succ_apply, step_28]
  rw [Function.iterate_succ_apply, step_27]
  rw [Function.iterate_succ_apply, step_26]
  rw [Function.iterate_succ_apply, step_25]
  rw [Function.iterate_succ_apply, step_24]
  rw [Function.iterate_succ_apply, step_23]
  rw [Function.iterate_succ_apply, step_22]
  rw [Function.iterate_succ_apply, step_21]
  rw [Function.iterate_succ_apply, step_20]
  rw [Function.iterate_succ_apply, step_19]
  rw [Function.iterate_succ_apply, step_18]
  rw [Function.iterate_succ_apply, step_17]
  rw [Function.iterate_succ_apply, step_16]
  rw [Function.iterate_succ_apply, step_15]
  rw [Function.iterate_succ_apply, step_14]
  rw [Function.iterate_succ_apply, step_13]
  rw [Function.iterate_succ_apply, step_12]
  rw [Function.iterate_succ_apply, step_11]
  rw [Function.iterate_succ_apply, step_10]
  rw [Function.iterate_succ_apply, step_9]
  rw [Function.iterate_succ_apply, step_8]
  rw [Function.iterate_succ_apply, step_7]
  rw [Function.iterate_succ_apply, step_6]
  rw [Function.iterate_succ_apply, step_5]
  rw [Function.iterate_succ_apply, step_4]
  rw [Function.iterate_succ_apply, step_3]
  rw [Function.iterate_succ_apply, step_2]
  rw [Function.iterate_succ_apply, step_1]
  rfl

end A189760H1

theorem OMA.solution : OMA.R_oeis_a189760_R1.H1 := by
  refine ⟨316494400088064922488293839490577772041578792670327930692863081206239, by decide, A189760H1.pr_316494400088064922488293839490577772041578792670327930692863081206239, A189760H1.chain_45⟩
