import FormalConjectures.ErdosProblems.«700»
import Mathlib.Data.Nat.ChineseRemainder

/-! A criterion using minimal divisors above the largest prime factor and local digit conditions. -/

namespace OMA
open Finset

def radix (n p : ℕ) : ℕ := p ^ (Nat.log p n + 1)

def borrows (n p r : ℕ) : ℕ :=
  ((Ico 1 (Nat.log p n + 1)).filter (fun j => n % p ^ j < r % p ^ j)).card

lemma radix_gt {n p : ℕ} (hp : p.Prime) : n < radix n p :=
  Nat.lt_pow_succ_log_self hp.one_lt n

lemma radix_pair (n d : ℕ) :
    (↑d.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime (radix n)) := by
  intro p hp q hq hpq
  exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).2 hpq).pow _ _

lemma radix_ne (n d : ℕ) : ∀ p ∈ d.primeFactors, radix n p ≠ 0 := by
  intro p hp
  exact ((Nat.zero_le n).trans_lt (radix_gt (Nat.prime_of_mem_primeFactors hp))).ne'

noncomputable def combine (n d : ℕ) (r : ℕ → ℕ) : ℕ :=
  Nat.chineseRemainderOfFinset r (radix n) d.primeFactors (radix_ne n d) (radix_pair n d)

noncomputable def critical (n d : ℕ) : Prop :=
  d ∣ n ∧ n.primeFactors.sup id < d ∧ ∀ e, e ∣ d → e < d → e ≤ n.primeFactors.sup id

lemma borrow_test {n k m : ℕ} (hk : k ≤ n) (hm : 0 < m) :
    m ≤ k % m + (n-k) % m ↔ n % m < k % m := by
  have hj := Nat.add_mod_add_ite k (n-k) m
  rw [Nat.add_sub_of_le hk] at hj
  have ha := Nat.mod_lt k hm
  have hb := Nat.mod_lt (n-k) hm
  by_cases hh : m ≤ k % m + (n-k) % m
  · rw [if_pos hh] at hj
    constructor <;> intro _ <;> omega
  · rw [if_neg hh, Nat.add_zero] at hj
    constructor <;> intro _ <;> omega

lemma borrow_eq {n k p : ℕ} (hk : k ≤ n) (hp : p.Prime) :
    (n.choose k).factorization p = borrows n p k := by
  rw [Nat.factorization_choose hp hk (Nat.lt_succ_self (Nat.log p n)), borrows]
  congr 1
  ext j
  simp only [mem_filter, borrow_test hk (pow_pos hp.pos j)]

lemma borrows_modEq {n p k l : ℕ} (hh : k ≡ l [MOD radix n p]) :
    borrows n p k = borrows n p l := by
  unfold borrows
  congr 1
  ext j
  simp only [mem_filter, mem_Ico]
  apply and_congr_right
  intro hj
  have hh' := hh.of_dvd (pow_dvd_pow p hj.2.le)
  rw [show k % p ^ j = l % p ^ j from hh']

lemma combine_modEq (n d : ℕ) (r : ℕ → ℕ) {p : ℕ} (hp : p ∈ d.primeFactors) :
    combine n d r ≡ r p [MOD radix n p] :=
  (Nat.chineseRemainderOfFinset r (radix n) d.primeFactors (radix_ne n d) (radix_pair n d)).property p hp

lemma modEq_prod {s : Finset ℕ} {m : ℕ → ℕ} {a b : ℕ}
    (hc : (↑s : Set ℕ).Pairwise (Function.onFun Nat.Coprime m))
    (he : ∀ p ∈ s, a ≡ b [MOD m p]) : a ≡ b [MOD s.prod m] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hc' : (m p).Coprime (s.prod m) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact hc (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hq) (fun h => hp (h ▸ hq))
    apply (Nat.modEq_and_modEq_iff_modEq_mul hc').mp
    exact ⟨he _ (Finset.mem_insert_self _ _), ih (fun a ha b hb hab =>
      hc (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab)
      (fun q hq => he q (Finset.mem_insert_of_mem hq))⟩

lemma combine_eq {n d t : ℕ} (hd : d ≠ 1) (hd0 : d ≠ 0) (ht : t ≤ n) :
    combine n d (fun p => t % radix n p) = t := by
  have hc : combine n d (fun p => t % radix n p) ≡ t [MOD d.primeFactors.prod (radix n)] := by
    apply modEq_prod (radix_pair n d)
    intro p hp
    exact (combine_modEq n d _ hp).trans (Nat.mod_modEq _ _)
  have hb : combine n d (fun p => t % radix n p) < d.primeFactors.prod (radix n) :=
    Nat.chineseRemainderOfFinset_lt_prod _ _ (radix_ne n d) (radix_pair n d)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
  have hpm : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩
  have hpos : 0 < d.primeFactors.prod (radix n) :=
    Finset.prod_pos (fun q hq => Nat.pos_of_ne_zero (radix_ne n d q hq))
  have hle := Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem (radix n) hpm)
  exact hc.eq_of_lt_of_lt hb (ht.trans_lt ((radix_gt hp).trans_le hle))

lemma local_iff {n k d : ℕ} (hn : n ≠ 0) (hk : k ≤ n) (hd : d ≠ 0) :
    d * n.gcd (n.choose k) ∣ n ↔
      ∀ p ∈ d.primeFactors, borrows n p k + d.factorization p ≤ n.factorization p := by
  have hc := (Nat.choose_pos hk).ne'
  have hg := (Nat.gcd_pos_of_pos_left (n.choose k) (Nat.pos_of_ne_zero hn)).ne'
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hd hg) hn, Nat.factorization_mul hd hg,
    Nat.factorization_gcd hn hc]
  change (∀ p, d.factorization p + min (n.factorization p) ((n.choose k).factorization p) ≤
    n.factorization p) ↔ _
  constructor
  · intro h p hp
    have hpos : d.factorization p ≠ 0 := by simpa [← Nat.support_factorization] using hp
    rw [← borrow_eq hk (Nat.prime_of_mem_primeFactors hp)]
    have h' := h p
    omega
  · intro h p
    by_cases hp : p ∈ d.primeFactors
    · have h' := h p hp
      rw [← borrow_eq hk (Nat.prime_of_mem_primeFactors hp)] at h'
      omega
    · have hz : d.factorization p = 0 := by simpa [← Nat.support_factorization] using hp
      simp [hz]

lemma index_dvd {n k d : ℕ} (hn : n ≠ 0) (hk : k ≤ n) (hk0 : k ≠ 0) (hd : d ≠ 0)
    (h : d * n.gcd (n.choose k) ∣ n) : d ∣ k := by
  apply (Nat.factorization_le_iff_dvd hd hk0).mp
  intro p
  by_cases hp : p ∈ d.primeFactors
  · have h₁ := (local_iff hn hk hd).mp h p hp
    rw [← borrow_eq hk (Nat.prime_of_mem_primeFactors hp)] at h₁
    have h₂ := Nat.factorization_le_factorization_choose_add (p := p) hk hk0
    omega
  · have hz : d.factorization p = 0 := by simpa [← Nat.support_factorization] using hp
    simp [hz]

lemma max_prime {n : ℕ} (hn : 1 < n) : (Erdos700.P n).Prime ∧ Erdos700.P n ∣ n := by
  have hne : n.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩⟩
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup n.primeFactors hne id
  change Erdos700.P n = p at he
  rw [he]
  exact ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩

lemma choose_prime_bound {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hpkn : p ≤ n) :
    (n.choose p).factorization p + 1 = n.factorization p := by
  have hn0 : n ≠ 0 := by have := hp.pos; omega
  have hadd := Nat.add_one_mul_choose_eq (n-1) (p-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hp.one_lt.le] at hadd
  have hnodvd : ¬ p ∣ (n-1).choose (p-1) := by
    let : Fact p.Prime := ⟨hp⟩
    have hm : (n-1).choose (p-1) ≡ ((n-1) % p).choose ((p-1) % p) *
      ((n-1) / p).choose ((p-1) / p) [MOD p] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have hlt : p-1 < p := by have := hp.pos; omega
    have hr : (n-1) % p = p-1 := by
      have hs := Nat.add_mod_add_ite (n-1) 1 p
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_eq_zero_of_dvd hpn,
        Nat.mod_eq_of_lt hp.one_lt] at hs
      split at hs <;> omega
    rw [hr, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, Nat.choose_self,
      Nat.choose_zero_right, one_mul] at hm
    intro hd
    have hz := (Nat.modEq_zero_iff_dvd.mpr hd)
    have h := hm.symm.trans hz
    simp [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at h
  have hfac : ((n-1).choose (p-1)).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hnodvd
  have hpos := (Nat.choose_pos (show p-1 ≤ n-1 by omega)).ne'
  have he := congrArg (fun m : ℕ => m.factorization p) hadd
  change (n * (n-1).choose (p-1)).factorization p = (n.choose p * p).factorization p at he
  rw [Nat.factorization_mul hn0 hpos, Nat.factorization_mul (Nat.choose_pos hpkn).ne' hp.ne_zero] at he
  simpa [hfac, hp.factorization_self] using he.symm

lemma f_upper {n : ℕ} (hn : 1 < n) (hnc : ¬ n.Prime) : Erdos700.f n ≤ n / Erdos700.P n := by
  obtain ⟨hp, hpn⟩ := max_prime hn
  have hmul := Nat.div_mul_cancel hpn
  have hm : 1 < n / Erdos700.P n := by
    have hp0 := hp.pos
    by_contra! h
    interval_cases n / Erdos700.P n <;> simp at hmul
    · omega
    · exact hnc (Eq.mp (congrArg Nat.Prime hmul) hp)
  have hk2 : Erdos700.P n ≤ n / 2 := by
    have h' := Nat.mul_le_mul_right (Erdos700.P n) (show 2 ≤ n / Erdos700.P n by omega)
    omega
  have hkn : Erdos700.P n ≤ n := by omega
  refine (Erdos700.f_le n (Erdos700.P n) hp.one_lt hk2).trans ?_
  have hd := (local_iff (by omega) hkn hp.ne_zero).mpr (by
    intro q hq
    have he : q = Erdos700.P n :=
      (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) hp).mp
        (Nat.dvd_of_mem_primeFactors hq)
    subst q
    rw [← borrow_eq hkn hp, hp.factorization_self, choose_prime_bound hp hpn hkn])
  apply (Nat.le_div_iff_mul_le hp.pos).mpr
  rw [mul_comm]
  exact Nat.le_of_dvd (by omega) hd

end OMA

/-- For each divisibility-minimal divisor above the largest prime, form the local
residue lists by counting borrows. No CRT representative of their product may lie
strictly between zero and the complementary divisor. -/
noncomputable def OMA.answer : Set ℕ :=
  {n | ¬ n.Prime ∧ 1 < n ∧ ∀ d, OMA.critical n d → ∀ r : ℕ → ℕ,
    (∀ p ∈ d.primeFactors, r p < OMA.radix n p ∧
      OMA.borrows n p (d * r p) + d.factorization p ≤ n.factorization p) →
      OMA.combine n d r = 0 ∨ n / d ≤ OMA.combine n d r}

theorem OMA.solution : Erdos700.erdos_700.parts.i.answer = OMA.answer → type_of% @Erdos700.erdos_700.parts.i := by
  intro h
  rw [h]
  ext n
  change (¬ n.Prime ∧ 1 < n ∧ Erdos700.f n = n / Erdos700.P n) ↔
    (¬ n.Prime ∧ 1 < n ∧ ∀ d, OMA.critical n d → ∀ r : ℕ → ℕ,
      (∀ p ∈ d.primeFactors, r p < OMA.radix n p ∧
        OMA.borrows n p (d * r p) + d.factorization p ≤ n.factorization p) →
        OMA.combine n d r = 0 ∨ n / d ≤ OMA.combine n d r)
  constructor
  · rintro ⟨hnc, hn, hf⟩
    refine ⟨hnc, hn, ?_⟩
    rintro d ⟨hdn, hPd, _⟩ r hr
    change Erdos700.P n < d at hPd
    have hp := (OMA.max_prime hn).1.one_lt
    set t := OMA.combine n d r
    by_contra! ht
    have hd2 : 2 ≤ d := by omega
    let k := d * t
    have hkm : k + d ≤ n := by
      have hh := Nat.mul_le_mul_left d (show t + 1 ≤ n / d by omega)
      rw [Nat.mul_add, mul_one, Nat.mul_comm d (n / d), Nat.div_mul_cancel hdn] at hh
      exact hh
    have hk1 : 1 < k := by
      have hh := Nat.mul_le_mul_left d (show 1 ≤ t by omega)
      rw [mul_one] at hh
      change d ≤ k at hh
      omega
    have hk : k ≤ n := by omega
    let g := n.gcd (n.choose k)
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    have hdg : d * g ∣ n := (OMA.local_iff (by omega) hk (by omega)).mpr (by
      intro p hp'
      have hh := (OMA.combine_modEq n d r hp').mul_left d
      change OMA.borrows n p (d * t) + _ ≤ _
      rw [OMA.borrows_modEq hh]
      exact (hr p hp').2)
    have hle : Erdos700.f n ≤ g := by
      by_cases hhalf : k ≤ n / 2
      · exact Erdos700.f_le n k hk1 hhalf
      · have hh := Erdos700.f_le n (n-k) (by omega) (by omega)
        rwa [Nat.choose_symm hk] at hh
    have hbound := Nat.le_of_dvd (show 0 < n by omega) hdg
    have hmul := Nat.div_mul_cancel (OMA.max_prime hn).2
    rw [hf] at hle
    nlinarith [Nat.mul_lt_mul_of_pos_right hPd hg, Nat.mul_le_mul_left (Erdos700.P n) hle]
  · rintro ⟨hnc, hn, htest⟩
    refine ⟨hnc, hn, le_antisymm (OMA.f_upper hn hnc) ?_⟩
    by_contra! hf
    have hp := (OMA.max_prime hn).1
    have hpn := (OMA.max_prime hn).2
    have hmul := Nat.div_mul_cancel hpn
    have h4 : 4 ≤ n := by
      by_contra! h
      interval_cases n <;> norm_num at hnc
    obtain ⟨k, hk1, hk2, hkf⟩ := Nat.sInf_mem
      (⟨_, Erdos700.f_mem n 2 (by omega) (by omega)⟩ : (Erdos700.fSet n).Nonempty)
    have hk : k ≤ n := by omega
    let g := n.gcd (n.choose k)
    have hfg : Erdos700.f n = g := (Erdos700.f_eq n).trans hkf
    have hgn : g ∣ n := Nat.gcd_dvd_left _ _
    have hprod := Nat.div_mul_cancel hgn
    have hex : ∃ d, Erdos700.P n < d ∧ d * g ∣ n := by
      refine ⟨n / g, ?_, by rw [hprod]⟩
      by_contra! hbad
      rw [hfg] at hf
      nlinarith [Nat.mul_le_mul_right g hbad, Nat.mul_lt_mul_of_pos_right hf hp.pos]
    let d := Nat.find hex
    have hdsp : Erdos700.P n < d ∧ d * g ∣ n := Nat.find_spec hex
    obtain ⟨hdP, hdg⟩ := hdsp
    have hdn : d ∣ n := (dvd_mul_right d g).trans hdg
    have hp1 := hp.one_lt
    have hd0 : 0 < d := by omega
    have hcrit : OMA.critical n d := by
      refine ⟨hdn, hdP, ?_⟩
      intro e he hlt
      change e ≤ Erdos700.P n
      by_contra! hPe
      exact (not_lt_of_ge (Nat.find_min' hex ⟨hPe, (Nat.mul_dvd_mul_right he g).trans hdg⟩)) hlt
    have hdk := OMA.index_dvd (by omega) hk (by omega) hd0.ne' hdg
    obtain ⟨t, hkt⟩ := hdk
    have ht0 : t ≠ 0 := by rintro rfl; simp at hkt; omega
    have htn : t < n / d := by
      apply Nat.lt_of_mul_lt_mul_left (a := d)
      rw [← hkt, Nat.mul_comm d (n / d), Nat.div_mul_cancel hdn]
      omega
    have htn' : t ≤ n := htn.le.trans (Nat.div_le_self _ _)
    have hh := htest d hcrit (fun p => t % OMA.radix n p) (by
      intro p hpd
      have hmod := (Nat.mod_modEq t (OMA.radix n p)).mul_left d
      refine ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero (OMA.radix_ne n d p hpd)), ?_⟩
      rw [OMA.borrows_modEq hmod, ← hkt]
      exact (OMA.local_iff (by omega) hk hd0.ne').mp hdg p hpd)
    rw [OMA.combine_eq (by omega) hd0.ne' htn'] at hh
    omega