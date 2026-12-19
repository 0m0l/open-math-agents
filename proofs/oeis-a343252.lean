import OMAStatements.S_oeis_a343252

/- Extends the first proof in PR #34674 of the A343252 cutoff conjecture.
We evaluate the denominator for every finite divisor-closed set of positive
indices, and specialize the resulting prime-power test at the first full cutoff. -/
namespace BinomialLCD
open OMA.S_oeis_a343252 Finset
private lemma rat_den_dvd_of_nat_div (a b : ℕ) :
    ((a : ℚ) / (b : ℚ)).den ∣ b := by
  have h : (a : ℚ) / (b : ℚ) = Rat.divInt (a : ℤ) (b : ℤ) := by
    rw [Rat.divInt_eq_div]; simp
  rw [h]
  exact Int.ofNat_dvd.mp (Rat.den_dvd (a : ℤ) (b : ℤ))

private lemma den_choose_div_dvd_gcd {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((Nat.choose n k : ℚ) / (n : ℚ)).den ∣ Nat.gcd n k := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdvd_n : ((Nat.choose n k : ℚ) / (n : ℚ)).den ∣ n :=
    rat_den_dvd_of_nat_div _ _
  have hdvd_k : ((Nat.choose n k : ℚ) / (n : ℚ)).den ∣ k := by
    have hid : k * Nat.choose n k = n * Nat.choose (n - 1) (k - 1) := by
      cases n with
      | zero => omega
      | succ n' =>
        cases k with
        | zero => omega
        | succ k' =>
          have h := Nat.add_one_mul_choose_eq n' k'
          simp only [Nat.add_sub_cancel]
          rw [mul_comm, ← h]
    have hq : ((Nat.choose n k : ℚ) / (n : ℚ)) = ((Nat.choose (n - 1) (k - 1) : ℕ) : ℚ) / (k : ℚ) := by
      have hidQ : (k : ℚ) * (Nat.choose n k : ℚ) = (n : ℚ) * (Nat.choose (n - 1) (k - 1) : ℚ) := by
        exact_mod_cast hid
      rw [div_eq_div_iff hn0 hk0, mul_comm, hidQ, mul_comm]
    rw [hq]
    exact rat_den_dvd_of_nat_div _ _
  exact Nat.dvd_gcd hdvd_n hdvd_k

private lemma last_digits {q : ℕ} (hq : q.Prime) (e a : ℕ) (ha : 0 < a) :
    (q^e*a-1).choose (q^e-1) ≡ 1 [MOD q] := by
  let : Fact q.Prime := ⟨hq⟩
  have step (u : ℕ) (hu : 0 < u) : q*u-1 = q-1 + (u-1)*q := by
    cases u with
    | zero => omega
    | succ u => simp [Nat.mul_succ, Nat.mul_comm]; have := hq.pos; omega
  have hlt : q-1 < q := by have := hq.pos; omega
  induction e with
  | zero => simp [Nat.ModEq]
  | succ e ih =>
    rw [pow_succ',Nat.mul_assoc,step _ (Nat.mul_pos (pow_pos hq.pos _) ha),step _ (pow_pos hq.pos _)]
    apply Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans
    simpa [Nat.add_mul_div_right, Nat.mod_eq_of_lt hlt,Nat.div_eq_of_lt hlt,hq.pos] using ih

private lemma exact_den {q e n : ℕ} (hq : q.Prime) (hn : 0 < n) (hd : q^e ∣ n) :
    ((n.choose (q^e) : ℚ)/n).den = q^e := by
  obtain ⟨a,rfl⟩ := hd
  have ha : 0 < a := Nat.pos_of_mul_pos_left hn
  have hk : 0 < q^e := pow_pos hq.pos _
  have u := last_digits hq e a ha
  have cop : ((q^e*a-1).choose (q^e-1)).Coprime (q^e) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    exact hq.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (u.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
  have den := Rat.den_div_eq_of_coprime (a := (((q^e*a-1).choose (q^e-1) : ℕ) : ℤ))
    (b := ((q^e : ℕ) : ℤ)) (by positivity) (by simpa using cop)
  have identity (n k : ℕ) : ((n+1).choose (k+1) : ℚ)/(n+1) = (n.choose k : ℚ)/(k+1) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm.trans (Nat.mul_comm ..)
  rw [show (( (q^e*a).choose (q^e) : ℚ)/(q^e*a : ℕ)) = (((q^e*a-1).choose (q^e-1) : ℚ)/(q^e : ℕ)) by
    simpa only [← Nat.cast_add_one, Nat.sub_add_cancel hk, Nat.sub_add_cancel hn] using identity (q^e*a-1) (q^e-1)]
  exact Int.ofNat_inj.mp (by simpa only [Int.cast_natCast] using den)

private lemma hits {S : Finset ℕ} {q e : ℕ} (hq : q.Prime) (he : 0 < e)
    (pos : ∀ j ∈ S, 0 < j) (hd : q^e ∣ S.lcm id) : ∃ j ∈ S, q^e ∣ j := by
  induction S using Finset.induction_on with
  | empty => simp [hq.ne_one,he.ne'] at hd
  | @insert a S ha ih =>
    have hS (j) (hj : j ∈ S) := pos j (mem_insert_of_mem hj)
    have h0 : S.lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun j hj => (hS j hj).ne')
    have ha0 := (pos _ (mem_insert_self ..)).ne'
    rw [lcm_insert, id_eq] at hd
    have h := (hq.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha0 h0)).mp hd
    rw [Nat.factorization_lcm ha0 h0, Finsupp.sup_apply] at h
    rcases le_max_iff.mp h with h|h
    · exact ⟨a, mem_insert_self ..,(hq.pow_dvd_iff_le_factorization ha0).mpr h⟩
    · obtain ⟨j,hj,h⟩ := ih hS ((hq.pow_dvd_iff_le_factorization h0).mpr h)
      exact ⟨j,mem_insert_of_mem hj,h⟩

/-- The LCD over any divisor-closed finite set of positive indices. -/
theorem denominator {n : ℕ} (hn : 0 < n) (S : Finset ℕ) (pos : ∀ j ∈ S, 0 < j)
    (closed : ∀ j ∈ S, ∀ d, d ∣ j → d ∈ S) :
    S.lcm (fun j => ((n.choose j : ℚ)/n).den) = n.gcd (S.lcm id) := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro j hj
    have hd := den_choose_div_dvd_gcd hn (pos j hj)
    exact Nat.dvd_gcd (hd.trans (Nat.gcd_dvd_left ..)) ((hd.trans (Nat.gcd_dvd_right ..)).trans (dvd_lcm hj (f := id)))
  · apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
    intro q e hq hd
    rcases e with _|e
    · simp
    have hd₁ := hd.trans (Nat.gcd_dvd_left ..)
    obtain ⟨j,hj,hd₂⟩ := hits hq (Nat.succ_pos e) pos (hd.trans (Nat.gcd_dvd_right ..))
    rw [← exact_den hq hn hd₁]
    exact dvd_lcm (closed j hj _ hd₂)

private def indices (p k : ℕ) := (Icc 1 k).filter fun j => ¬p ∣ j

private lemma LCD {p k n : ℕ} (hn : 0 < n) : L p k n = n.gcd ((indices p k).lcm id) := by
  apply denominator hn
  · exact fun j hj => (mem_Icc.mp (mem_filter.mp hj).1).1
  · intro j hj d hd
    obtain ⟨hj,hp⟩ := mem_filter.mp hj
    obtain ⟨hj,hk⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hj,(Nat.le_of_dvd hj hd).trans hk⟩,fun h => hp (h.trans hd)⟩

/-- A whole prime power occurs exactly when it divides n and is an allowed index. -/
theorem power_test {p k n q e : ℕ} (hn : 0 < n) (hq : q.Prime) (he : 0 < e) :
    q^e ∣ L p k n ↔ q^e ∣ n ∧ q^e ≤ k ∧ ¬p ∣ q^e := by
  rw [LCD hn,Nat.dvd_gcd_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_,fun ⟨hk,hp⟩ => ?_⟩
  · obtain ⟨j,hj,hd⟩ := hits hq he (fun j hj => (mem_Icc.mp (mem_filter.mp hj).1).1) h
    obtain ⟨hj,hp⟩ := mem_filter.mp hj
    obtain ⟨hj,hk⟩ := mem_Icc.mp hj
    exact ⟨(Nat.le_of_dvd hj hd).trans hk,fun h => hp (h.trans hd)⟩
  · apply dvd_lcm (f := id) (b := q^e)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pow_pos hq.pos _,hk⟩,hp⟩

/-- Removing all multiples of an integer with two different prime divisors
leaves every prefix denominator unchanged. `L 0` includes all positive indices. -/
theorem two_prime_exclusion {a b d k n : ℕ} (hn : 0 < n) (ha : a.Prime) (hb : b.Prime)
    (hab : a ≠ b) (ad : a ∣ d) (bd : b ∣ d) : L d k n = L 0 k n := by
  have same (q e : ℕ) (hq : q.Prime) : q^e ∣ L d k n ↔ q^e ∣ L 0 k n := by
    cases e with
    | zero => simp
    | succ e =>
      have nd : ¬ d ∣ q^(e+1) := by
        intro h
        have x := (Nat.prime_dvd_prime_iff_eq ha hq).mp (ha.dvd_of_dvd_pow (ad.trans h))
        have y := (Nat.prime_dvd_prime_iff_eq hb hq).mp (hb.dvd_of_dvd_pow (bd.trans h))
        exact hab (x.trans y.symm)
      simp [power_test hn hq (Nat.succ_pos e), nd, hq.ne_zero]
  exact Nat.dvd_antisymm ((Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr fun q e hq => (same q e hq).mp)
    ((Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr fun q e hq => (same q e hq).mpr)

private theorem full {p k n : ℕ} (hp : p.Prime) (hn : 0 < n) (hk : 0 < k) :
    L p k n * p^(n.factorization p) = n ↔ maxOtherPrimePow p n ≤ k := by
  let m := n / p^(n.factorization p)
  have hm : m * p^(n.factorization p) = n := Nat.div_mul_cancel (Nat.ordProj_dvd ..)
  have hnd : ¬p ∣ m := Nat.not_dvd_ordCompl hp hn.ne'
  have hmn : m ∣ n := Nat.ordCompl_dvd ..
  have hL : L p k n ∣ m := by
    apply Finset.lcm_dvd
    intro j hj
    obtain ⟨hj,hp⟩ := mem_filter.mp hj
    have hd := den_choose_div_dvd_gcd hn (mem_Icc.mp hj).1
    exact Nat.dvd_ordCompl_of_dvd_not_dvd (hd.trans (Nat.gcd_dvd_left ..)) fun h => hp (h.trans (hd.trans (Nat.gcd_dvd_right ..)))
  have cancel : L p k n * p^n.factorization p = n ↔ L p k n = m := by
    constructor
    · exact fun h => Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (h.trans hm.symm)
    · exact fun h => h ▸ hm
  rw [cancel]
  constructor
  · intro eq
    apply sup_le _ hk
    apply Finset.sup_le
    intro q hq
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    obtain ⟨pq,qd,_⟩ := Nat.mem_primeFactors.mp hq
    have he : 1 ≤ n.factorization q := (pq.pow_dvd_iff_le_factorization hn.ne').mp (by simpa using qd)
    have hother : ¬p ∣ q^(n.factorization q) := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp pq).mp (hp.dvd_of_dvd_pow h)).symm
    have hd : q^(n.factorization q) ∣ m := Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.ordProj_dvd ..) hother
    exact ((power_test hn pq he).mp (eq ▸ hd)).2.1
  · intro cut
    apply Nat.dvd_antisymm hL
    apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
    intro q e pq hd
    cases e with
    | zero => simp
    | succ e =>
      have hdn := hd.trans hmn
      have hqd := (dvd_pow_self q (Nat.succ_ne_zero e)).trans hd
      have hne : q ≠ p := fun eq => hnd (eq ▸ hqd)
      have mem := mem_erase.mpr ⟨hne,Nat.mem_primeFactors.mpr ⟨pq,hqd.trans hmn,hn.ne'⟩⟩
      have bound : q^(n.factorization q) ≤ maxOtherPrimePow p n := (le_sup (f := fun q => q^(n.factorization q)) mem).trans le_sup_left
      exact (power_test hn pq (by omega)).mpr ⟨hdn,(Nat.pow_le_pow_right pq.pos ((pq.pow_dvd_iff_le_factorization hn.ne').mp hdn)).trans (bound.trans cut), fun h => hnd (h.trans hd)⟩

end BinomialLCD
open BinomialLCD OMA.S_oeis_a343252 in
theorem OMA.solution : type_of% @OMA.S_oeis_a343252.main := by
  intro n hn
  dsimp only
  have lo : 1 ≤ maxOtherPrimePow 7 n := le_sup_right
  have hi : maxOtherPrimePow 7 n ≤ n := sup_le (Finset.sup_le fun q _ => Nat.le_of_dvd hn (Nat.ordProj_dvd ..)) hn
  exact ⟨lo,hi,(full (by decide) hn lo).mpr le_rfl,fun k hk ht eq => ht.not_ge ((full (by decide) hn hk).mp eq)⟩
