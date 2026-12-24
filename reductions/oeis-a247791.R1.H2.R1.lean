import OMAReductions.R_oeis_a247791_R1

/-!
An odd square with prime double divisor sum would produce either a nontrivial repunit
power in an odd prime base or two equal prime repunits in distinct odd prime bases.
The exceptional repunit 1+3+9+27+81=121 gives 133 at the next iteration.

H1 restricts the Nagell–Ljunggren equation to odd prime bases, odd lengths, and
prime-power values. The digit count is proved prime and divides the output prime minus one,
by lifting the exponent and taking a multiplicative order. H2 restricts the Goormaghtigh equation to prime values and
two odd prime bases. The prime-power extraction and the base-two sum below
are from the merged reduction for A247790, by Value-DD.
-/
namespace OMA.R_oeis_a247791_R1_H2_R1

open Finset

/-- The restricted Nagell–Ljunggren equation at a prime digit count. -/
def H1 : Prop := ∀ b a m j : ℕ, b.Prime → Odd b → a.Prime → Odd a →
    m.Prime → 2 < m → m ∣ a-1 → 2 ≤ j →
    (∑ i ∈ range m, b^i) = a^j → b = 3 ∧ m = 5 ∧ a = 11

/-- The restricted Goormaghtigh equation with different prime digit counts. -/
def H2 : Prop := ∀ b c a m n : ℕ, b.Prime → c.Prime → Odd b → Odd c → a.Prime →
    m.Prime → n.Prime → 2 < m → 2 < n → m ≠ n → m ∣ a-1 → n ∣ a-1 →
    (∑ i ∈ range m, b^i) = a → (∑ i ∈ range n, c^i) = a → False

lemma rep_succ (b n : ℕ) : (∑ i ∈ range (n+1), b^i)=(∑ i ∈ range n, b^i)+b^n := sum_range_succ _ _
lemma rep_add (b n k : ℕ) : (∑ i ∈ range (n+k), b^i)=(∑ i ∈ range n, b^i)+b^n*(∑ i ∈ range k, b^i) := by
  simp [Finset.sum_range_add, pow_add, Finset.mul_sum]
lemma rep_mul (b m k : ℕ) : (∑ i ∈ range (m*k), b^i)=(∑ i ∈ range m, b^i)*(∑ i ∈ range k, (b^m)^i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, rep_add, ih, rep_succ, pow_mul]
    ring

lemma rep_ge {b : ℕ} (hb : 0 < b) (n : ℕ) : n ≤ (∑ i ∈ range n, b^i) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [rep_succ]
    have h := pow_pos hb n
    omega

lemma rep_gt {b n : ℕ} (hb : 1 < b) (hn : 2 ≤ n) : n < (∑ i ∈ range n, b^i) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [rep_succ]
  have h := Nat.le_self_pow (by omega : k ≠ 0) b
  have h' := rep_ge (by omega : 0 < b) k
  omega

lemma geom_id {b : ℕ} (hb : 1 < b) (n : ℕ) : (b-1)*(∑ i ∈ range n, b^i)+1=b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rep_succ, mul_add, ← Nat.add_right_comm, ih, pow_succ]
    have hh : b-1+1=b := by omega
    nlinarith only [congrArg (fun t : ℕ => t*b^n) hh]

lemma prime_dvd_base_power_sub {b n a j : ℕ} (hb : 1 < b) (hj : 0 < j)
    (hg : (∑ i ∈ range n, b^i)=a^j) : a ∣ b^n-1 := by
  have he := geom_id hb n
  have : b^n-1=(b-1)*(∑ i ∈ range n, b^i) := by omega
  rw [this,hg]
  exact dvd_mul_of_dvd_right (dvd_pow_self a hj.ne') _

/-- A repunit that is a pure odd prime power cannot have base 1 modulo that prime. -/
theorem no_base_one {b n a j : ℕ} (hb : 1 < b) (hn : 2 ≤ n) (ha : a.Prime) (hao : Odd a)
    (hg : (∑ i ∈ range n, b^i)=a^j) : ¬ a ∣ b-1 := by
  intro hd
  have hnd : ¬ a ∣ b := by
    intro hab
    have h := Nat.dvd_sub hab hd
    have h1 : b-(b-1)=1 := by omega
    exact ha.not_dvd_one (h1 ▸ h)
  have ht := Nat.emultiplicity_pow_sub_pow ha hao (y:=1) hd hnd n
  have h := geom_id hb n
  have hi : b^n-1=(b-1)*(∑ i ∈ range n, b^i) := by omega
  rw [one_pow,hi,emultiplicity_mul ha.prime,hg,emultiplicity_pow_self ha.ne_zero ha.prime.not_isUnit] at ht
  have hf : FiniteMultiplicity a (b-1) := Nat.finiteMultiplicity_iff.mpr ⟨ha.ne_one, by omega⟩
  have hj : (j : ℕ∞) = emultiplicity a n :=
    WithTop.add_left_cancel (finiteMultiplicity_iff_emultiplicity_ne_top.mp hf) ht
  have hd' : a^j ∣ n := pow_dvd_iff_le_emultiplicity.mpr hj.le
  have hle := Nat.le_of_dvd (by omega : 0 < n) hd'
  have hg' := rep_gt hb hn
  omega

/-- The digit count of a proper repunit whose sole prime factor is odd must be prime. -/
theorem length_prime {b n a j : ℕ} (hb : 1 < b) (hn : 2 ≤ n) (ha : a.Prime) (hao : Odd a)
    (hg : (∑ i ∈ range n, b^i)=a^j) : n.Prime := by
  by_contra hc
  obtain ⟨u,hu,hu1,hun⟩ := Nat.exists_dvd_of_not_prime hn hc
  obtain ⟨v, hv⟩ := hu
  have hu2 : 2 ≤ u := by by_contra! h; interval_cases u <;> simp_all
  have hv2 : 2 ≤ v := by by_contra! h; interval_cases v <;> simp_all
  rw [hv,rep_mul] at hg
  have hdu : (∑ i ∈ range u, b^i) ∣ a^j := hg ▸ dvd_mul_right _ _
  have hdv : (∑ i ∈ range v, (b^u)^i) ∣ a^j := hg ▸ dvd_mul_left _ _
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow ha).mp hdu
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow ha).mp hdv
  have hi0 : 0 < i := by
    have hh := rep_gt hb hu2
    by_contra! h; rw [show i=0 by omega, pow_zero] at hi; omega
  exact no_base_one (Nat.one_lt_pow (by omega : u≠0) hb) hv2 ha hao hk (prime_dvd_base_power_sub hb hi0 hi)

/-- Every such length divides one less than the unique prime factor. -/
theorem length_dvd {b n a j : ℕ} (hb : 1 < b) (hn : 2 ≤ n) (ha : a.Prime) (hao : Odd a)
    (hg : (∑ i ∈ range n, b^i)=a^j) : n ∣ a-1 := by
  have hj : 0 < j := by
    have h := rep_gt hb hn
    by_contra! h'; rw [show j=0 by omega,pow_zero] at hg; omega
  have hnp := length_prime hb hn ha hao hg
  have hnd := no_base_one hb hn ha hao hg
  have hbd := prime_dvd_base_power_sub hb hj hg
  let : Fact a.Prime := ⟨ha⟩
  let z : ZMod a := b
  have hob : 0 < b^n := pow_pos (by omega) n
  have ho : z^n=1 := by
    change (b : ZMod a)^n=1
    rw [←Nat.cast_pow, ←Nat.cast_one (R:=ZMod a)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.modEq_iff_dvd' hob).mpr hbd).symm
  have hne : z ≠ 1 := by
    intro hz
    apply hnd
    apply (Nat.modEq_iff_dvd' (show 1 ≤ b by omega)).mp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa [z] using hz.symm
  have hnz : z ≠ 0 := by
    intro h; rw [h,zero_pow (by omega : n≠0)] at ho; exact zero_ne_one ho
  have hord : orderOf z = n :=
    ((Nat.dvd_prime hnp).mp (orderOf_dvd_of_pow_eq_one ho)).resolve_left (fun h => hne (orderOf_eq_one_iff.mp h))
  rw [←hord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnz)

lemma fixed_length {n : ℕ} (hn : 2 ≤ n) :
    StrictMono (fun b : ℕ => ∑ i ∈ range n, b^i) := by
  intro b c h
  apply Finset.sum_lt_sum (by intro i _; exact Nat.pow_le_pow_left h.le i)
  exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using h⟩

lemma block_length {b v a j : ℕ} (hb : b.Prime) (hv : 0 < v) (ha : a.Prime) (hao : Odd a)
    (h : ArithmeticFunction.sigma 1 (b^(2*v))=a^j) :
    (2*v+1).Prime ∧ (2*v+1) ∣ a-1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hb] at h
  exact ⟨length_prime hb.one_lt (by omega) ha hao h, length_dvd hb.one_lt (by omega) ha hao h⟩

lemma block_ge {b v : ℕ} (hb : 3 ≤ b) (hv : 0 < v) (hp : b.Prime) :
    13 ≤ ArithmeticFunction.sigma 1 (b ^ (2*v)) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have inc : Finset.range 3 ⊆ Finset.range (2*v+1) := Finset.range_mono (by omega)
  have small : 13 ≤ ∑ i ∈ Finset.range 3, b ^ i := by
    simp [Finset.sum_range_succ]
    have hprod := Nat.mul_le_mul hb hb
    nlinarith
  exact small.trans (Finset.sum_le_sum_of_subset_of_nonneg inc (by intros; exact Nat.zero_le _))

lemma odd_prime_ge {p : ℕ} (hp : p.Prime) (ho : Odd p) : 3 ≤ p := by
  have h := hp.two_le
  obtain ⟨u, hu⟩ := ho
  omega

lemma classify (hpower : H1) (hunique : H2) {a : ℕ} (ha : a.Prime) (hao : Odd a)
    (x : ℕ) : Odd x → 1 < x → ∀ e, ArithmeticFunction.sigma 1 (x^2) ∣ a^e →
    ∃ b v : ℕ, b.Prime ∧ Odd b ∧ 0 < v ∧ x = b^v ∧
      (ArithmeticFunction.sigma 1 (b^(2*v)) = a ∨ (b = 3 ∧ v = 2 ∧ a = 11)) := by
  induction x using Nat.recOnPrimeCoprime with
  | zero => intro _ h; omega
  | prime_pow b v hb =>
    intro ho hx e hd
    have hv : 0 < v := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hx
    have hbo := ho.of_dvd_nat (dvd_pow_self b hv.ne')
    have heq : (b^v)^2 = b^(2*v) := by rw [← pow_mul, Nat.mul_comm v 2]
    rw [heq] at hd
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow ha).mp hd
    refine ⟨b, v, hb, hbo, hv, rfl, ?_⟩
    have hmin := block_ge (odd_prime_ge hb hbo) hv hb
    rcases j with _ | j
    · rw [pow_zero] at hj; omega
    · cases j with
      | zero => exact Or.inl (by simpa using hj)
      | succ k =>
        obtain ⟨hm,hdm⟩ := block_length hb hv ha hao hj
        rw [ArithmeticFunction.sigma_one_apply_prime_pow hb] at hj
        obtain ⟨h3,h5,h11⟩ := hpower b a (2*v+1) (k+2) hb hbo ha hao hm (by omega) hdm (by omega) hj
        exact Or.inr ⟨h3, by omega, h11⟩
  | coprime u v hu hv hcop ihu ihv =>
    intro ho _ e hd
    rw [mul_pow, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((hcop.pow_left 2).pow_right 2)] at hd
    obtain ⟨hou, hov⟩ := Nat.odd_mul.mp ho
    obtain ⟨b, i, hb, hbo, hi, hui, hbval⟩ := ihu hou hu e ((dvd_mul_right _ _).trans hd)
    obtain ⟨c, j, hc, hco, hj, hvj, hcval⟩ := ihv hov hv e ((dvd_mul_left _ _).trans hd)
    have hne : b ≠ c := by
      rintro rfl
      exact hb.not_dvd_one (hcop ▸ Nat.dvd_gcd (hui ▸ dvd_pow_self b hi.ne') (hvj ▸ dvd_pow_self b hj.ne'))
    have hbl := block_ge (odd_prime_ge hb hbo) hi hb
    have hcl := block_ge (odd_prime_ge hc hco) hj hc
    exfalso
    rcases hbval with hbval | ⟨hb3, _, ha11⟩ <;> rcases hcval with hcval | ⟨hc3, _, ha11'⟩
    · obtain ⟨hmp, hmd⟩ := block_length hb hi ha hao (show _ = a^1 by simpa using hbval)
      obtain ⟨hnp, hnd⟩ := block_length hc hj ha hao (show _ = a^1 by simpa using hcval)
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hb] at hbval
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hc] at hcval
      by_cases eq : 2*i+1=2*j+1
      · rw [←eq] at hcval
        exact hne ((fixed_length (n:=2*i+1) (by omega)).injective (hbval.trans hcval.symm))
      · exact hunique b c a (2*i+1) (2*j+1) hb hc hbo hco ha hmp hnp (by omega) (by omega)
          eq hmd hnd hbval hcval
    · omega
    · omega
    · exact hne (hb3.trans hc3.symm)

/-- If `σ(s)` is prime then `s` is a prime power `p ^ v` with `v ≥ 1`. -/
lemma sigma_prime_pow (s : ℕ) (h : (ArithmeticFunction.sigma 1 s).Prime) :
    ∃ p v : ℕ, p.Prime ∧ 0 < v ∧ s = p ^ v := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at h
    exact Nat.not_prime_zero h
  have hs1 : s ≠ 1 := by
    rintro rfl
    rw [ArithmeticFunction.sigma_one] at h
    exact Nat.not_prime_one h
  have hp : s.minFac.Prime := Nat.minFac_prime hs1
  obtain ⟨v, t, hpt, hst⟩ := Nat.exists_eq_pow_mul_and_not_dvd hs0 s.minFac hp.one_lt.ne'
  have hcop : Nat.Coprime (s.minFac ^ v) t :=
    Nat.Coprime.pow_left v ((Nat.Prime.coprime_iff_not_dvd hp).2 hpt)
  have h' := h
  rw [hst, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    Nat.prime_mul_iff] at h'
  rcases h' with ⟨_, ht⟩ | ⟨_, hv⟩
  · rw [ArithmeticFunction.sigma_eq_one_iff] at ht
    rw [ht, mul_one] at hst
    refine ⟨s.minFac, v, hp, ?_, hst⟩
    rcases Nat.eq_zero_or_pos v with hv | hv
    · exfalso
      rw [hv, pow_zero] at hst
      exact hs1 hst
    · exact hv
  · rw [ArithmeticFunction.sigma_eq_one_iff] at hv
    exfalso
    apply hpt
    rw [hv, one_mul] at hst
    rw [← hst]
    exact Nat.minFac_dvd s

/-- `1 + 2 + ... + 2 ^ (n - 1) + 1 = 2 ^ n`. -/
lemma geom2 (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega


theorem main : H1 → H2 → OMA.R_oeis_a247791_R1.H2 := by
  intro hpowers hunique q hq hsquare hprime
  simp only [← ArithmeticFunction.sigma_one_apply] at hprime ⊢
  obtain ⟨x, hx⟩ := hsquare
  have hx' : 2*q-1 = x^2 := by simpa [pow_two] using hx
  rw [hx'] at hprime ⊢
  have hq2 := hq.two_le
  have hxo : Odd x := by
    have ht : Odd (2*q-1) := ⟨q-1, by omega⟩
    rw [hx', pow_two] at ht
    exact (Nat.odd_mul.mp ht).1
  have hx1 : 1 < x := by
    by_contra! h
    have h2 := Nat.pow_le_pow_left h 2
    omega
  obtain ⟨a, e, ha, _, heq⟩ := sigma_prime_pow _ hprime
  rcases ha.eq_two_or_odd' with rfl | hao
  · refine ⟨e+1, ?_⟩
    rw [heq, ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    have h := geom2 (e+1)
    omega
  obtain ⟨b,v,hb,_,_,hxb,hcase⟩ := classify hpowers hunique ha hao x hxo hx1 e (dvd_of_eq heq)
  rw [hxb, ← pow_mul, Nat.mul_comm v 2] at hprime
  exfalso
  rcases hcase with h | ⟨rfl,rfl,rfl⟩
  · rw [h] at hprime
    have hv : ArithmeticFunction.sigma 1 a = a+1 := by
      simpa [Finset.sum_range_succ, Nat.add_comm] using
        (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) ha)
    rw [hv] at hprime
    obtain ⟨k,hk⟩ := hao
    have hd : 2 ∣ a+1 := ⟨k+1, by omega⟩
    have he := (Nat.dvd_prime hprime).mp hd
    have h3 := ha.two_le
    omega
  · have hin : ArithmeticFunction.sigma 1 (3^(2*2)) = 11^2 := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
      decide
    rw [hin, ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 11)] at hprime
    exact (by decide : ¬ (∑ k ∈ Finset.range (2+1), 11^k).Prime) hprime

end OMA.R_oeis_a247791_R1_H2_R1
