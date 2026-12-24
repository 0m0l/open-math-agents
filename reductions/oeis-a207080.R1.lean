import OMAStatements.S_oeis_a207080
import Mathlib

-- Reduction oeis-a207080.R1
-- Credit: @para1lel
/-!
For a squarefree Carmichael product m, write C_i for the number of prime
factors p with r^i dividing p−1. A skipped exponent gives a prime r and
a = v_r(m−1) > 0 with sum v_r(p−1) > (n+1)a. Korselt bounds each summand
by a. Thus C_1 ≥ n+2, and if a ≥ 2 then C_1+C_2 > 2(n+1).

The conclusion is unconditional for n = 1 through 8 and n = 10. The OEIS
A207080 entries provide comparison products, all checked here. The search
below each comparison uses increasing primes. At a partial product P it
tracks T = phi(P) and L = lcm(p−1). If T divides L^(n+1−j), a skip needs
more than j additional primes. The last cofactor, possibly composite, must
lie in one residue class modulo L. For n = 9 the comparison gives an upper
bound only.

H1 is a necessary comparison between the two classes modulo 4. A failure
would yield a counterexample at exponent k−2 for an odd k ≥ 11, as shown
by counterexample_of_not_H1. H2 and H3 are sufficient descent inequalities
for the other class. All three comparisons remain conjectural.
-/
namespace OMA.R_oeis_a207080_R1
open Finset OMA.S_oeis_a207080

/-- Comparison between the two possible residue classes of the products.
For a product of k primes in the 3 mod 4 case, seek a smaller product in
1 mod 4 whose local exponent ratio exceeds k-2. -/
def H1 : Prop :=
  ∀ m : ℕ, IsCarmichael m → ¬ 4 ∣ m-1 → 11 ≤ m.primeFactors.card →
    ∃ y < m, IsCarmichael y ∧ 4 ∣ y-1 ∧
      ∃ r : ℕ, r.Prime ∧ (m.primeFactors.card-2) * (y-1).factorization r <
        ∑ p ∈ y.primeFactors, (p-1).factorization r

/-- Descent from a single progression modulo an odd prime, with no second layer. -/
def H2 : Prop :=
  ∀ n m r : ℕ, 9 ≤ n → n ≠ 10 → (n = 9 → m ≤ 330019822807208371201) →
    IsCarmichael m → 4 ∣ m-1 → r.Prime → r ≠ 2 → ¬ r^2 ∣ m-1 →
    n+2 ≤ (m.primeFactors.filter (fun p => r ∣ p-1)).card →
    ∃ y < m, IsCarmichael y ∧ ∃ s : ℕ, s.Prime ∧ ¬ s^2 ∣ y-1 ∧
      n < (y.primeFactors.filter (fun p => s ∣ p-1)).card

/-- Descent from the first two nested progressions for a prime power.
The input uses only the counts modulo r and r², even for larger powers. -/
def H3 : Prop :=
  ∀ n m r : ℕ, 9 ≤ n → n ≠ 10 → (n = 9 → m ≤ 330019822807208371201) →
    IsCarmichael m → 4 ∣ m-1 → r.Prime → r^2 ∣ m-1 →
    2*(n+1) < (m.primeFactors.filter (fun p => r ∣ p-1)).card +
      (m.primeFactors.filter (fun p => r^2 ∣ p-1)).card →
    ∃ y < m, IsCarmichael y ∧ ∃ s : ℕ, s.Prime ∧ ¬ s^2 ∣ y-1 ∧
      n < (y.primeFactors.filter (fun p => s ∣ p-1)).card

-- Korselt necessity, from @Volkopat (A212843), and totient, from @El-Mallakh (A254576).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/efd9f219734fd1719e0741ccba32058836d4cb1f/proofs/oeis-a212843.lean#L14-L73 (via LTS Wiki)
lemma carmichael_not_sq_dvd {n p : ℕ} (hc : IsCarmichael n) (hp : p.Prime) :
    ¬ (p ^ 2 ∣ n) := by
  intro hsq
  have hn0 : n ≠ 0 := by have := hc.1; omega
  set k := n.factorization p
  have hk2 : 2 ≤ k := by
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hn0).mpr hsq p
    rw [hp.factorization_pow, Finsupp.single_eq_same] at hle
    exact hle
  set m := n / p ^ k
  have hnm : p ^ k * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hcop : Nat.Coprime (p ^ k) m := by
    have hndp : ¬ (p ∣ m) := by
      intro hpm; rcases hpm with ⟨t, ht⟩
      have hdiv : p ^ (k + 1) ∣ n := ⟨t, by rw [← hnm, ht, pow_succ]; ring⟩
      have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hn0).mpr hdiv p
      rw [hp.factorization_pow, Finsupp.single_eq_same] at hle; omega
    exact (hp.coprime_iff_not_dvd.mpr hndp).pow_left k
  obtain ⟨a, ha1, ha2⟩ := Nat.chineseRemainder hcop (p + 1) 1
  have hcop_a_pk : Nat.Coprime a (p ^ k) := by
    rw [Nat.Coprime, Nat.ModEq.gcd_eq ha1]
    have hnd : ¬ (p ∣ p + 1) := fun h => by
      have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp h
      exact hp.not_dvd_one h1
    exact (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right k
  have hcop_a_m : Nat.Coprime a m := by
    rw [Nat.Coprime, Nat.ModEq.gcd_eq ha2]
    exact Nat.coprime_one_left m
  have hcop_a_n : Nat.Coprime a n := by
    rw [← hnm]; exact hcop_a_pk.mul_right hcop_a_m
  have hflt : a ^ (n - 1) ≡ 1 [MOD n] := hc.2.2 a hcop_a_n
  have hmod_p2 : a ^ (n - 1) ≡ 1 [MOD p ^ 2] := hflt.of_dvd hsq
  have ha_p2 : a ≡ p + 1 [MOD p ^ 2] := ha1.of_dvd (Nat.pow_dvd_pow p hk2)
  have hpow_p2 : (p + 1) ^ (n - 1) ≡ 1 [MOD p ^ 2] := (ha_p2.pow (n - 1)).symm.trans hmod_p2
  -- Expand (1 + p)^(n - 1) mod p^2: (p + 1)^r ≡ 1 + r * p (mod p^2)
  have hlin : ∀ r : ℕ, (p + 1) ^ r ≡ 1 + r * p [MOD p ^ 2] := by
    intro r
    induction r with
    | zero => simp [Nat.ModEq]
    | succ r ih =>
      calc (p + 1) ^ (r + 1) = (p + 1) ^ r * (p + 1) := by rw [pow_succ]
        _ ≡ (1 + r * p) * (p + 1) [MOD p ^ 2] := ih.mul_right (p + 1)
        _ = 1 + (r + 1) * p + r * p ^ 2 := by ring
        _ ≡ 1 + (r + 1) * p [MOD p ^ 2] := by
          rw [Nat.ModEq, Nat.add_mul_mod_self_right]
  have hcongr : 1 + (n - 1) * p ≡ 1 [MOD p ^ 2] := (hlin (n - 1)).symm.trans hpow_p2
  have hdvd : p ^ 2 ∣ (n - 1) * p := by
    have h2 : 1 + (n - 1) * p ≡ 1 + 0 [MOD p ^ 2] := by simpa [add_zero] using hcongr
    have h3 : (n - 1) * p ≡ 0 [MOD p ^ 2] := Nat.ModEq.add_left_cancel' 1 h2
    exact Nat.dvd_of_mod_eq_zero h3
  have hp_dvd_nm1 : p ∣ n - 1 := by
    rcases hdvd with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have : (n - 1) * p = (p * t) * p := by rw [ht]; ring
    exact Nat.eq_of_mul_eq_mul_right hp.pos this
  have hp_dvd_n : p ∣ n := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hsq
  have h1 : p ∣ 1 := by
    have : n - 1 + 1 = n := by have := hc.1; omega
    exact (Nat.dvd_add_right hp_dvd_nm1).mp (by rwa [this])
  exact hp.not_dvd_one h1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/efd9f219734fd1719e0741ccba32058836d4cb1f/proofs/oeis-a212843.lean#L75-L111 (via LTS Wiki)
private lemma carmichael_pred_dvd {n p : ℕ} (hc : IsCarmichael n) (hp : p.Prime) (hpn : p ∣ n) :
    (p - 1) ∣ (n - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn0 : n ≠ 0 := by have := hc.1; omega
  have hnsq : ¬ (p ^ 2 ∣ n) := carmichael_not_sq_dvd hc hp
  set m := n / p
  have hpm : p * m = n := Nat.mul_div_cancel' hpn
  have hcop_pm : Nat.Coprime p m := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hdiv; rcases hdiv with ⟨t, ht⟩
    exact hnsq ⟨t, by rw [← hpm, ht]; ring⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  set r := (g : ZMod p).val
  have hr_cop : Nat.Coprime r p := by
    have hu : IsUnit (r : ZMod p) := by
      have : ((r : ℕ) : ZMod p) = (g : ZMod p) := ZMod.natCast_zmod_val (g : ZMod p)
      rw [this]; exact Units.isUnit g
    exact (ZMod.isUnit_iff_coprime r p).mp hu
  obtain ⟨a, ha1, ha2⟩ := Nat.chineseRemainder hcop_pm r 1
  have hcop_a_p : Nat.Coprime a p := by
    rw [Nat.Coprime, Nat.ModEq.gcd_eq ha1]; exact hr_cop
  have hcop_a_m : Nat.Coprime a m := by
    rw [Nat.Coprime, Nat.ModEq.gcd_eq ha2]; exact Nat.coprime_one_left m
  have hcop_a_n : Nat.Coprime a n := by rw [← hpm]; exact hcop_a_p.mul_right hcop_a_m
  have hflt : a ^ (n - 1) ≡ 1 [MOD n] := hc.2.2 a hcop_a_n
  have hmod_p : a ^ (n - 1) ≡ 1 [MOD p] := hflt.of_dvd hpn
  have ha_zmod : (a : ZMod p) = (g : ZMod p) := by
    have h1 : (a : ZMod p) = (r : ZMod p) := (ZMod.natCast_eq_natCast_iff a r p).mpr ha1
    rw [h1]; exact ZMod.natCast_zmod_val (g : ZMod p)
  have hgpow : g ^ (n - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, ← ha_zmod, ← Nat.cast_pow]
    simpa using (ZMod.natCast_eq_natCast_iff (a ^ (n - 1)) 1 p).mpr hmod_p
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one hgpow

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/efd9f219734fd1719e0741ccba32058836d4cb1f/proofs/oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean#L157-L163 (via LTS Wiki)
private lemma phi_eq_prod_pred (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2


-- A finite collection of primes can be tested without factoring its product.
private theorem competing {n m : ℕ} (S : Finset ℕ) (q : ℕ)
    (hm : 1 < m) (he : ∏ p ∈ S, p = m) (hq : q ∈ S ∧ q < m)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p - 1 ∣ m - 1)
    (hb : ¬ (∏ p ∈ S, (p - 1)) ∣ (m - 1)^n) :
    IsCarmichael m ∧ ¬ m.totient ∣ (m - 1)^n := by
  have hd (p : ℕ) (hp : p ∈ S) : p ∣ m := he ▸ dvd_prod_of_mem (fun i => i) hp
  have hpf : m.primeFactors = S := he ▸ Nat.primeFactors_prod (fun p hp => (hs p hp).1)
  have hphi := Nat.totient_mul_prod_primeFactors m
  rw [hpf, he, mul_comm m] at hphi
  have ht := Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) hphi
  refine ⟨⟨hm, ?_, ?_⟩, ht.symm ▸ hb⟩
  · intro h
    exact hq.2.ne ((Nat.prime_dvd_prime_iff_eq (hs q hq.1).1 h).mp (hd _ hq.1))
  intro b hcop
  have hpos : 0 < b := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.coprime_zero_left] at hcop
    omega
  have hpow : 1 ≤ b^(m - 1) := Nat.one_le_pow _ _ hpos
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hpow]
  conv_lhs => rw [← he]
  apply prod_dvd_of_isRelPrime
  · intro p hp r hr hpr
    exact Nat.coprime_iff_isRelPrime.mp ((hs p hp).1.coprime_iff_not_dvd.mpr
      fun h => hpr ((Nat.prime_dvd_prime_iff_eq (hs p hp).1 (hs r hr).1).mp h))
  intro p hp
  have hp' := (hs p hp).1
  have : Fact p.Prime := ⟨hp'⟩
  have hb' := (ZMod.isUnit_iff_coprime b p).mpr (hcop.of_dvd_right (hd p hp))
  rw [← Nat.modEq_iff_dvd' hpow]
  apply (ZMod.natCast_eq_natCast_iff 1 _ p).mp
  obtain ⟨t, ht'⟩ := (hs p hp).2
  rw [Nat.cast_one, Nat.cast_pow, ht', pow_mul, ZMod.pow_card_sub_one_eq_one hb'.ne_zero, one_pow]

private theorem squareFree {m : ℕ} (hc : IsCarmichael m) : Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp
  simpa [sq] using carmichael_not_sq_dvd hc hp

private theorem certificate {n m : ℕ} (hc : IsCarmichael m)
    (hn : ¬ m.totient ∣ (m - 1)^n) :
    ∃ r : ℕ, r.Prime ∧ 0 < (m - 1).factorization r ∧
      n * (m - 1).factorization r < ∑ p ∈ m.primeFactors, (p - 1).factorization r := by
  have hm := hc.1
  rw [← Nat.factorization_le_iff_dvd (Nat.totient_pos.mpr (by omega : 0 < m)).ne'
    (pow_ne_zero _ (by omega : m - 1 ≠ 0)), Nat.factorization_pow] at hn
  have hz (p : ℕ) (hp : p ∈ m.primeFactors) : p - 1 ≠ 0 := by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  obtain ⟨r, hr⟩ := not_forall.mp (show ¬ ∀ r : ℕ, m.totient.factorization r ≤
      (n • (m - 1).factorization) r from hn)
  rw [phi_eq_prod_pred m (by omega) (squareFree hc), Nat.factorization_prod_apply hz,
    Finsupp.smul_apply, smul_eq_mul, not_le] at hr
  have hpos : 0 < ∑ p ∈ m.primeFactors, (p - 1).factorization r := lt_of_le_of_lt (Nat.zero_le _) hr
  obtain ⟨p, hp, hpr⟩ : ∃ p ∈ m.primeFactors, 0 < (p - 1).factorization r := by
    by_contra! hf
    exact hpos.ne' (sum_eq_zero fun p hp => Nat.eq_zero_of_le_zero (hf p hp))
  have he := mt (Nat.factorization_eq_zero_iff (p - 1) r).mpr hpr.ne'
  push Not at he
  exact ⟨r, he.1, he.1.factorization_pos_of_dvd (by omega)
    (he.2.1.trans (carmichael_pred_dvd hc (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp))), hr⟩

-- Enumerate increasing prime prefixes P as in the Pinch / Webster search.
-- The last, possibly composite, cofactor lies in one class modulo L = lcm(p-1).
private def visit (B : ℕ) (cost : ℕ → ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => decide (B < cost a) || f a
  | e+1, a => decide (B < cost a) ||
      (visit B cost f e a && visit B cost f e (a + 2^e))

private def sweep (e a B : ℕ) (cost : ℕ → ℕ) (f : ℕ → Bool) : Bool :=
  decide (B < cost (a + 2^e)) && visit B cost f e a

private theorem sweep_ok {e a B i : ℕ} {cost : ℕ → ℕ} {f : ℕ → Bool}
    (h : sweep e a B cost f) (hm : Monotone cost) (ha : a ≤ i) (hi : cost i ≤ B) : f i := by
  simp only [sweep, Bool.and_eq_true, decide_eq_true_eq] at h
  have ht : i < a + 2^e := lt_of_not_ge (fun hh => h.1.not_ge ((hm hh).trans hi))
  suffices ∀ e a : ℕ, visit B cost f e a → a ≤ i → i < a + 2^e → f i from
    this _ _ h.2 ha ht
  intro k
  induction k with
  | zero =>
    intro b hb h1 h2
    have he : i = b := by simp at h2; omega
    subst b
    simpa [visit, hi.not_gt] using hb
  | succ k ih =>
    intro b hb h1 h2
    have hu := ((hm h1).trans hi).not_gt
    simp only [visit, decide_eq_false hu, Bool.false_or, Bool.and_eq_true] at hb
    rw [pow_succ] at h2
    by_cases hd : i < b + 2^k
    · exact ih _ hb.1 h1 hd
    · exact ih _ hb.2 (le_of_not_gt hd) (by omega)

-- Euclidean inverse proposal. The verifier checks the result before using it.
private def propose : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | j+1, x, y => if x ≤ 1 then x else (1 + y * (x - propose j (y%x) x)) / x

private def tailOK (n B P L T a : ℕ) : Bool :=
  let u := propose 96 (P % L) L % L
  decide (P*u % L = 1 % L) &&
    sweep 12 0 B (fun j => P*(u+L*j)) fun j =>
      let R := u+L*j
      decide (R < a) || decide (R.minFac < a) || decide (¬ (R.minFac-1) ∣ P*R-1) ||
      decide (¬ ∀ p ∈ R.primeFactors, a ≤ p ∧ p-1 ∣ P*R-1) ||
      decide (T * (∏ p ∈ R.primeFactors, (p-1)) ∣ (P*R-1)^n)

private theorem tail_ok {n B P L T a R : ℕ} (h : tailOK n B P L T a)
    (hB : P*R ≤ B) (hm : 1 < P*R) (hl : L ∣ P*R-1) (ha : a ≤ R) (hR : 1 < R)
    (hs : ∀ p ∈ R.primeFactors, a ≤ p ∧ p-1 ∣ P*R-1) :
    T * (∏ p ∈ R.primeFactors, (p-1)) ∣ (P*R-1)^n := by
  let u := propose 96 (P % L) L % L
  have hc : L.Coprime P := by
    have hz := (Nat.coprime_self_sub_right (by omega : 1 ≤ P*R)).mpr (Nat.coprime_one_right _)
    exact (hz.of_dvd_right hl).symm.of_dvd_right (dvd_mul_right P R)
  simp only [tailOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have hi : P*u ≡ 1 [MOD L] := h.1
  have he : u = R % L := by
    have hu := Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
      (hi.trans ((Nat.modEq_iff_dvd' hm.le).mpr hl))
    exact (Nat.mod_mod _ _).symm.trans hu
  have hj : u + L * (R/L) = R := by rw [he, Nat.mod_add_div]
  have htest := sweep_ok (i := R/L) h.2
    (fun i j hij => Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hij) _))
    (Nat.zero_le _) (by change P*(u+L*(R/L)) ≤ B; rwa [hj])
  have hmin := hs _ (Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime hR.ne', Nat.minFac_dvd R, by omega⟩)
  unfold u at he
  rw [he, Nat.mod_add_div] at htest
  simp only [Bool.or_eq_true, decide_eq_true_eq] at htest
  rcases htest with (((h|h)|h)|h)|h
  · exact False.elim (ha.not_gt h)
  · exact False.elim (hmin.1.not_gt h)
  · exact False.elim (h hmin.2)
  · exact False.elim (h hs)
  · exact h

-- If T divides L^(n-k), then k more factors cannot give an obstruction:
-- each supplies just one divisor of m-1. Recompute this bound at every node.
private def need (L T : ℕ) : ℕ → ℕ
  | 0 => if T ∣ 1 then 1 else 0
  | e+1 => if T ∣ L^(e+1) then need L T e + 1 else 0

private theorem need_spec (L T e k : ℕ) (h : k < need L T e) : k ≤ e ∧ T ∣ L^(e-k) := by
  induction e generalizing k with
  | zero =>
    rw [need] at h
    split at h
    · have : k = 0 := by omega
      simpa [this] using ‹T ∣ 1›
    · omega
  | succ e ih =>
    rw [need] at h
    split at h
    · cases k with
      | zero => simpa using ‹T ∣ L^(e+1)›
      | succ k =>
        obtain ⟨hle, hd⟩ := ih k (by omega)
        exact ⟨Nat.succ_le_succ hle, by simpa using hd⟩
    · omega

private theorem too_few {S : Finset ℕ} {n m T L : ℕ} (hs : ∀ p ∈ S, p-1 ∣ m-1)
    (hl : L ∣ m-1) (h : S.card < need L T n) :
    T * (∏ p ∈ S, (p-1)) ∣ (m-1)^n := by
  obtain ⟨hle, hd⟩ := need_spec L T n S.card h
  have hT := hd.trans (pow_dvd_pow_of_dvd hl (n - S.card))
  have hp := prod_dvd_prod_of_dvd (fun p : ℕ => p-1) (fun _ => m-1) hs
  rw [prod_const] at hp
  have hh := mul_dvd_mul hT hp
  rwa [← pow_add, Nat.sub_add_cancel hle] at hh

private def width (a B : ℕ) (cost : ℕ → ℕ) : ℕ :=
  if B < cost (a+4) then 2 else if B < cost (a+32) then 5 else 14

private def scan (n B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, P, L, T, a => decide (B < P*a^(need L T n)) || tailOK n B P L T a
  | d+1, P, L, T, a =>
    let cost := fun p : ℕ => P * p^(max (d+2) (need L T n))
    sweep (width a B cost) a B cost fun p =>
      decide (P.gcd (p-1) ≠ 1) || decide (¬ p.Prime) ||
      scan n B d (P*p) (L.lcm (p-1)) (T*(p-1)) (p+1)

private theorem scan_ok {n B m : ℕ} (hm : 1 < m) (hB : m ≤ B)
    (d P L T a : ℕ) (S : Finset ℕ) (h : scan n B d P L T a)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ a ≤ p ∧ p-1 ∣ m-1)
    (hd : d+1 ≤ S.card) (he : P*(∏ p ∈ S, p) = m) (hl : L ∣ m-1) :
    T * (∏ p ∈ S, (p-1)) ∣ (m-1)^n := by
  induction d generalizing P L T a S
  all_goals
    have hs' : S.Nonempty := card_pos.mp (by omega)
    let q := S.min' hs'
    have hq : q ∈ S := S.min'_mem hs'
    have hmin (p) (hp : p ∈ S) : q ≤ p := S.min'_le p hp
    have hq2 := (hs q hq).1.two_le
    have hpow : q ^ S.card ≤ ∏ p ∈ S, p := by
      simpa only [prod_const] using prod_le_prod (s := S) (f := fun _ => q) (g := fun p => p)
        (fun _ _ => Nat.zero_le _) hmin
    have heq := (hs q hq).2
  case zero =>
    by_cases hneed : need L T n ≤ S.card
    case neg => exact too_few (fun p hp => (hs p hp).2.2) hl (lt_of_not_ge hneed)
    let R := ∏ p ∈ S, p
    have hr : 1 < R := lt_of_lt_of_le (by omega : 1 < q)
      (le_trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < q) hd) hpow)
    have hpf : R.primeFactors = S := Nat.primeFactors_prod fun p hp => (hs p hp).1
    have hcost : P*a^(need L T n) ≤ B := by
      refine (Nat.mul_le_mul_left P ?_).trans (he.le.trans hB)
      exact (Nat.pow_le_pow_left heq.1 _).trans
        ((Nat.pow_le_pow_right (by omega : 0 < q) hneed).trans hpow)
    simp only [scan, decide_eq_false hcost.not_gt, Bool.false_or] at h
    change P * R = m at he
    have hh := tail_ok (R := R) h (by rwa [he]) (by rwa [he]) (by rwa [he])
      (heq.1.trans (Nat.le_of_dvd (by omega : 0 < R) (dvd_prod_of_mem (fun i => i) hq))) hr
      (by rw [hpf, he]; exact fun p hp => (hs p hp).2)
    rwa [hpf, he] at hh
  case succ d ih =>
    by_cases hneed : need L T n ≤ S.card
    case neg => exact too_few (fun p hp => (hs p hp).2.2) hl (lt_of_not_ge hneed)
    rw [scan] at h
    have hle := Nat.pow_le_pow_right (by omega : 0 < q) (max_le hd hneed)
    have hp := sweep_ok (i := q) h (fun i j hij => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hij _))
      heq.1 ((Nat.mul_le_mul_left P (hle.trans hpow)).trans (he.le.trans hB))
    have hc : P.Coprime (q-1) := by
      have hn := (Nat.coprime_self_sub_right hm.le).mpr (Nat.coprime_one_right _)
      exact (hn.of_dvd_left (he ▸ dvd_mul_right P (∏ p ∈ S, p))).of_dvd_right heq.2
    simp only [hc.gcd_eq_one, ne_eq, not_true_eq_false, (hs q hq).1, decide_false, Bool.false_or] at hp
    rw [← mul_prod_erase S _ hq, ← mul_assoc]
    apply ih _ _ _ _ (S.erase q) hp _ _ _ (Nat.lcm_dvd hl heq.2)
    · intro p hmem
      obtain ⟨hneq, hmem'⟩ := mem_erase.mp hmem
      exact ⟨(hs p hmem').1, Nat.succ_le_of_lt (lt_of_le_of_ne (hmin p hmem') (Ne.symm hneq)),
        (hs p hmem').2.2⟩
    · rw [card_erase_of_mem hq]; omega
    · rwa [mul_assoc, mul_prod_erase S (fun p => p) hq]

-- A local excess forces many primes in the same residue class, even when
-- the obstruction is a higher prime power.
private theorem marked {m n : ℕ} (hc : IsCarmichael m) (hf : ¬ m.totient ∣ (m-1)^n) :
    ∃ r : ℕ, r.Prime ∧ 0 < (m-1).factorization r ∧
      n < (m.primeFactors.filter (fun p => r ∣ p-1)).card ∧
      n * (m-1).factorization r < ∑ p ∈ m.primeFactors, (p-1).factorization r := by
  obtain ⟨r, hr, ha, h⟩ := certificate hc hf
  refine ⟨r, hr, ha, ?_, h⟩
  by_contra! hn
  apply h.not_ge
  refine le_trans ?_ (Nat.mul_le_mul_right _ hn)
  rw [← smul_eq_mul, ← sum_const, sum_filter]
  apply sum_le_sum
  intro p hp
  split_ifs with hd
  · have hp' := Nat.prime_of_mem_primeFactors hp
    have hpd := carmichael_pred_dvd hc hp' (Nat.dvd_of_mem_primeFactors hp)
    have := hp'.two_le
    have hm := hc.1
    exact (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hpd r
  · exact le_of_eq (Nat.factorization_eq_zero_of_not_dvd hd)

private theorem finite_case {n B m : ℕ} (hb : IsCarmichael B ∧ ¬ B.totient ∣ (B-1)^n)
    (hcheck : scan (n+1) B (n+1) 1 1 1 2)
    (hle : IsLeast {z | IsCarmichael z ∧ ¬ z.totient ∣ (z-1)^n} m) :
    m.totient ∣ (m-1)^(n+1) := by
  have hc := hle.1.1
  have hm := hc.1
  by_contra h
  obtain ⟨r, _, _, hr, _⟩ := marked hc h
  have hd := Nat.succ_le_of_lt (lt_of_lt_of_le hr (card_filter_le _ _))
  have hv := scan_ok hm (hle.2 hb) _ _ _ _ _ m.primeFactors hcheck (fun p hp => by
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact ⟨hp', hp'.two_le, carmichael_pred_dvd hc hp' (Nat.dvd_of_mem_primeFactors hp)⟩) hd
    (by rw [one_mul, Nat.prod_primeFactors_of_squarefree (squareFree hc)]) (one_dvd _)
  rw [one_mul, ← phi_eq_prod_pred m (by omega) (squareFree hc)] at hv
  exact h hv

-- Allow separate kernel checks for disjoint ranges of the smallest prime.
private def Piece (e B d L a b : ℕ) : Prop :=
  ∀ q ∈ Ico a b, q.Prime → q^(d+2) ≤ B → scan e B d q (L.lcm (q-1)) (q-1) (q+1)

private instance (e B d L a b : ℕ) : Decidable (Piece e B d L a b) := by
  unfold Piece
  infer_instance

private theorem piece_join {e B d L a b c : ℕ} (h : Piece e B d L a b)
    (k : Piece e B d L b c) : Piece e B d L a c := by
  intro q hq
  obtain ⟨ha, hc⟩ := mem_Ico.mp hq
  rcases lt_or_ge q b with hl|hl
  · exact h q (mem_Ico.mpr ⟨ha,hl⟩)
  · exact k q (mem_Ico.mpr ⟨hl,hc⟩)

private theorem piece_ok {e B d m L : ℕ} (hc : IsCarmichael m) (hB : m ≤ B)
    (hd : d+2 ≤ m.primeFactors.card) (hl : L ∣ m-1)
    (hcap : B < 66^(d+2)) (h : Piece e B d L 2 66) : m.totient ∣ (m-1)^e := by
  have hm := hc.1
  let S := m.primeFactors
  have hs : S.Nonempty := card_pos.mp (by change d+2 ≤ S.card at hd; omega)
  let q := S.min' hs
  have hq : q ∈ S := S.min'_mem hs
  have hp := Nat.prime_of_mem_primeFactors hq
  have hmin (p) (h' : p ∈ S) : q ≤ p := S.min'_le p h'
  have he : ∏ p ∈ S, p = m := Nat.prod_primeFactors_of_squarefree (squareFree hc)
  have hpow : q^(d+2) ≤ B := by
    refine (Nat.pow_le_pow_right hp.pos hd).trans (le_trans ?_ (he.le.trans hB))
    simpa only [prod_const] using prod_le_prod (s := S) (f := fun _ => q) (g := fun p => p)
      (fun _ _ => Nat.zero_le _) hmin
  have hu : q < 66 := lt_of_not_ge (fun hv => hcap.not_ge ((Nat.pow_le_pow_left hv _).trans hpow))
  have htest := h q (mem_Ico.mpr ⟨hp.two_le,hu⟩) hp hpow
  rw [phi_eq_prod_pred m (by omega) (squareFree hc), ← mul_prod_erase S _ hq]
  apply scan_ok hm hB _ _ _ _ _ (S.erase q) htest _ _ _
    (Nat.lcm_dvd hl (carmichael_pred_dvd hc hp (Nat.dvd_of_mem_primeFactors hq)))
  · intro p hmem
    obtain ⟨hneq, hmem'⟩ := mem_erase.mp hmem
    have hp' := Nat.prime_of_mem_primeFactors hmem'
    exact ⟨hp', Nat.succ_le_of_lt (lt_of_le_of_ne (hmin p hmem') (Ne.symm hneq)),
      carmichael_pred_dvd hc hp' (Nat.dvd_of_mem_primeFactors hmem')⟩
  · rw [card_erase_of_mem hq]; change d+2 ≤ S.card at hd; omega
  · rwa [mul_prod_erase S (fun p => p) hq]

-- If 4 does not divide m-1, every prime factor must be 3 mod 4.
private theorem pure {m : ℕ} (hc : IsCarmichael m) (hd : 2 ≤ m.primeFactors.card)
    (hl : ¬ 4 ∣ m-1) : (∀ p ∈ m.primeFactors, p ≡ 3 [MOD 4]) ∧ Odd m.primeFactors.card := by
  have hm := hc.1
  have h2 : ∃ p ∈ m.primeFactors, p ≠ 2 := by
    by_contra! hg
    have hsub : m.primeFactors ⊆ {2} := fun p hp => mem_singleton.mpr (hg p hp)
    have hs := card_le_card hsub
    rw [card_singleton] at hs
    omega
  obtain ⟨p,hp,hne⟩ := h2
  have hodd := (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd.resolve_left hne
  have ht : 2 ∣ m-1 := dvd_trans (show 2 ∣ p-1 by omega)
    (carmichael_pred_dvd hc (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  have hres (q) (hq : q ∈ m.primeFactors) : q ≡ 3 [MOD 4] := by
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      have := Nat.dvd_of_mem_primeFactors hq
      rintro rfl
      omega
    have ho := hq'.eq_two_or_odd.resolve_left hq2
    have hh : ¬ 4 ∣ q-1 := fun hd => hl (hd.trans
      (carmichael_pred_dvd hc hq' (Nat.dvd_of_mem_primeFactors hq)))
    change q%4 = 3
    omega
  refine ⟨hres, Nat.not_even_iff_odd.mp ?_⟩
  rintro ⟨k,hk⟩
  have hx := Nat.ModEq.prod (g := fun _ => 3) hres
  rw [Nat.prod_primeFactors_of_squarefree (squareFree hc), prod_const, hk, ← two_mul, pow_mul] at hx
  have he := hx.trans ((show 3^2 ≡ 1 [MOD 4] by decide).pow k)
  rw [one_pow, Nat.ModEq] at he
  omega

private theorem parity_case {n B m : ℕ} (hb : IsCarmichael B ∧ ¬ B.totient ∣ (B-1)^n)
    (heven : Even n) (hcap : B < 66^(n+2))
    (hfour : Piece (n+1) B n 4 2 66) (hone : Piece (n+1) B (n+1) 1 2 66)
    (hle : IsLeast {z | IsCarmichael z ∧ ¬ z.totient ∣ (z-1)^n} m) :
    m.totient ∣ (m-1)^(n+1) := by
  have hc := hle.1.1
  by_contra h
  obtain ⟨r, _, _, hr, _⟩ := marked hc h
  have hd := Nat.succ_le_of_lt (lt_of_lt_of_le hr (card_filter_le _ _))
  by_cases hl : 4 ∣ m-1
  · exact h (piece_ok hc (hle.2 hb) hd hl hcap hfour)
  have hodd := (pure hc (by omega) hl).2
  rw [Nat.odd_iff] at hodd
  rw [Nat.even_iff] at heven
  have hgt : n+1+2 ≤ m.primeFactors.card := by omega
  exact h (piece_ok hc (hle.2 hb) hgt (one_dvd _)
    (hcap.trans_le (Nat.pow_le_pow_right (by decide) (by omega))) hone)

private theorem piece_single {e B d L q : ℕ}
    (h : scan e B d q (L.lcm (q-1)) (q-1) (q+1)) : Piece e B d L q (q+1) := by
  intro p hp _ _
  obtain ⟨ha,hb⟩ := mem_Ico.mp hp
  rwa [show p = q by omega]

private theorem certify {B a : ℕ} {cost : ℕ → ℕ} {f : ℕ → Bool} (k : ℕ)
    (hk : width a B cost = k) (hb : B < cost (a+2^k)) (h : visit B cost f k a) :
    sweep (width a B cost) a B cost f := by
  simp only [hk, sweep, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hb,h⟩

private theorem fork {B a j : ℕ} {cost : ℕ → ℕ} {f : ℕ → Bool}
    (hl : visit B cost f j a) (hr : visit B cost f j (a+2^j)) : visit B cost f (j+1) a := by
  simp only [visit, Bool.or_eq_true, Bool.and_eq_true]
  exact Or.inr ⟨hl,hr⟩

private theorem upper1 : IsCarmichael 561 ∧ ¬ Nat.totient 561 ∣ (561-1)^1 :=
  competing {3, 11, 17} 3 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem upper2 : IsCarmichael 2821 ∧ ¬ Nat.totient 2821 ∣ (2821-1)^2 :=
  competing {7, 13, 31} 7 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem upper3 : IsCarmichael 838201 ∧ ¬ Nat.totient 838201 ∣ (838201-1)^3 :=
  competing {7, 13, 61, 151} 7 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem upper4 : IsCarmichael 41471521 ∧ ¬ Nat.totient 41471521 ∣ (41471521-1)^4 :=
  competing {7, 13, 31, 61, 241} 7 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem upper5 : IsCarmichael 45496270561 ∧ ¬ Nat.totient 45496270561 ∣ (45496270561-1)^5 :=
  competing {7, 31, 61, 79, 139, 313} 7 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem upper6 : IsCarmichael 776388344641 ∧ ¬ Nat.totient 776388344641 ∣ (776388344641-1)^6 :=
  competing {7, 13, 31, 61, 97, 193, 241} 7 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem upper7 : IsCarmichael 344361421401361 ∧ ¬ Nat.totient 344361421401361 ∣ (344361421401361-1)^7 :=
  competing {7, 13, 31, 61, 67, 103, 409, 709} 7 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 4000 in
private theorem bounded {n m : ℕ} (hn : 1 ≤ n) (hk : n ≤ 7)
    (hle : IsLeast {z | IsCarmichael z ∧ ¬ z.totient ∣ (z-1)^n} m) :
    m.totient ∣ (m-1)^(n+1) := by
  interval_cases n
  · exact finite_case upper1 (by decide +kernel) hle
  · exact finite_case upper2 (by decide +kernel) hle
  · exact finite_case upper3 (by decide +kernel) hle
  · exact finite_case upper4 (by decide +kernel) hle
  · exact finite_case upper5 (by decide +kernel) hle
  · exact finite_case upper6 (by decide +kernel) hle
  · exact finite_case upper7 (by decide +kernel) hle
private theorem upper8 : IsCarmichael 375097930710820681 ∧ ¬ Nat.totient 375097930710820681 ∣ (375097930710820681-1)^8 :=
  competing {7, 13, 31, 61, 67, 103, 331, 691, 1381} 7 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem upper9 : IsCarmichael 330019822807208371201 ∧ ¬ Nat.totient 330019822807208371201 ∣ (330019822807208371201-1)^9 := by
  refine competing {14713, 7, 13, 31, 61, 67, 151, 193, 241, 277} 7 (by decide) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  rw [forall_mem_insert]
  refine ⟨⟨Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩, by decide⟩, by decide +kernel⟩
  have h : ∀ d ∈ Icc 2 (Nat.sqrt 14713), ¬ d ∣ 14713 := by decide +kernel
  exact fun d h₁ h₂ => h d (mem_Icc.mpr ⟨h₁,h₂⟩)

private theorem upper10 : IsCarmichael 4971170854788923506051 ∧ ¬ Nat.totient 4971170854788923506051 ∣ (4971170854788923506051-1)^10 :=
  competing {11, 19, 31, 43, 71, 127, 151, 163, 307, 379, 691} 11 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 4000 in
private theorem run_8_4 : Piece 9 375097930710820681 8 4 2 66 := by
  have segment2 : Piece 9 375097930710820681 8 4 2 5 := by decide +kernel
  have segment5 : Piece 9 375097930710820681 8 4 5 6 := by
    apply piece_single
    rw [scan]
    refine certify 14 (by decide +kernel) (by decide +kernel) ?_
    exact (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (by decide +kernel)
        (by decide +kernel))
        (by decide +kernel))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
  have segment6 : Piece 9 375097930710820681 8 4 6 7 := by decide +kernel
  have segment7 : Piece 9 375097930710820681 8 4 7 8 := by
    apply piece_single
    rw [scan]
    refine certify 14 (by decide +kernel) (by decide +kernel) ?_
    exact (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (by decide +kernel)
        (by decide +kernel))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
  have segment8 : Piece 9 375097930710820681 8 4 8 11 := by decide +kernel
  have segment11 : Piece 9 375097930710820681 8 4 11 12 := by
    apply piece_single
    rw [scan]
    refine certify 14 (by decide +kernel) (by decide +kernel) ?_
    exact (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (by decide +kernel)
        (by decide +kernel))
        (by decide +kernel))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
  have segment12 : Piece 9 375097930710820681 8 4 12 13 := by decide +kernel
  have segment13 : Piece 9 375097930710820681 8 4 13 14 := by
    apply piece_single
    rw [scan]
    refine certify 14 (by decide +kernel) (by decide +kernel) ?_
    exact (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (by decide +kernel)
        (by decide +kernel))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
  have segment14 : Piece 9 375097930710820681 8 4 14 19 := by decide +kernel
  have segment19 : Piece 9 375097930710820681 8 4 19 25 := by decide +kernel
  have segment25 : Piece 9 375097930710820681 8 4 25 66 := by decide +kernel
  exact (piece_join (piece_join (piece_join segment2 segment5) (piece_join segment6 (piece_join segment7 segment8))) (piece_join (piece_join segment11 (piece_join segment12 segment13)) (piece_join segment14 (piece_join segment19 segment25))))
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 4000 in
private theorem run_8_1 : Piece 9 375097930710820681 9 1 2 66 := by
  have segment2 : Piece 9 375097930710820681 9 1 2 5 := by decide +kernel
  have segment5 : Piece 9 375097930710820681 9 1 5 6 := by
    apply piece_single
    rw [scan]
    refine certify 14 (by decide +kernel) (by decide +kernel) ?_
    exact (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (by decide +kernel)
        (by decide +kernel))
        (by decide +kernel))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
  have segment6 : Piece 9 375097930710820681 9 1 6 7 := by decide +kernel
  have segment7 : Piece 9 375097930710820681 9 1 7 8 := by
    apply piece_single
    rw [scan]
    refine certify 14 (by decide +kernel) (by decide +kernel) ?_
    exact (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (by decide +kernel)
        (by decide +kernel))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
  have segment8 : Piece 9 375097930710820681 9 1 8 11 := by decide +kernel
  have segment11 : Piece 9 375097930710820681 9 1 11 12 := by
    apply piece_single
    rw [scan]
    refine certify 14 (by decide +kernel) (by decide +kernel) ?_
    exact (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (by decide +kernel)
        (by decide +kernel))
        (by decide +kernel))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
  have segment12 : Piece 9 375097930710820681 9 1 12 13 := by decide +kernel
  have segment13 : Piece 9 375097930710820681 9 1 13 14 := by
    apply piece_single
    rw [scan]
    refine certify 5 (by decide +kernel) (by decide +kernel) ?_
    exact (fork (fork (fork (by decide +kernel)
        (by decide +kernel))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (by decide +kernel))
  have segment14 : Piece 9 375097930710820681 9 1 14 19 := by decide +kernel
  have segment19 : Piece 9 375097930710820681 9 1 19 25 := by decide +kernel
  have segment25 : Piece 9 375097930710820681 9 1 25 66 := by decide +kernel
  exact (piece_join (piece_join (piece_join segment2 segment5) (piece_join segment6 (piece_join segment7 segment8))) (piece_join (piece_join segment11 (piece_join segment12 segment13)) (piece_join segment14 (piece_join segment19 segment25))))
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 4000 in
private theorem run_10_4 : Piece 11 4971170854788923506051 10 4 2 66 := by
  have segment2 : Piece 11 4971170854788923506051 10 4 2 5 := by decide +kernel
  have segment5 : Piece 11 4971170854788923506051 10 4 5 6 := by
    apply piece_single
    rw [scan]
    refine certify 14 (by decide +kernel) (by decide +kernel) ?_
    exact (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (by decide +kernel)
        (by decide +kernel))
        (by decide +kernel))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
  have segment6 : Piece 11 4971170854788923506051 10 4 6 7 := by decide +kernel
  have segment7 : Piece 11 4971170854788923506051 10 4 7 8 := by
    apply piece_single
    rw [scan]
    refine certify 14 (by decide +kernel) (by decide +kernel) ?_
    exact (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (by decide +kernel)
        (by decide +kernel))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
  have segment8 : Piece 11 4971170854788923506051 10 4 8 11 := by decide +kernel
  have segment11 : Piece 11 4971170854788923506051 10 4 11 12 := by
    apply piece_single
    rw [scan]
    refine certify 14 (by decide +kernel) (by decide +kernel) ?_
    exact (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (by decide +kernel)
        (by decide +kernel))
        (by decide +kernel))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
  have segment12 : Piece 11 4971170854788923506051 10 4 12 13 := by decide +kernel
  have segment13 : Piece 11 4971170854788923506051 10 4 13 14 := by
    apply piece_single
    rw [scan]
    refine certify 14 (by decide +kernel) (by decide +kernel) ?_
    exact (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (by decide +kernel)
        (by decide +kernel))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
  have segment14 : Piece 11 4971170854788923506051 10 4 14 19 := by decide +kernel
  have segment19 : Piece 11 4971170854788923506051 10 4 19 25 := by decide +kernel
  have segment25 : Piece 11 4971170854788923506051 10 4 25 66 := by decide +kernel
  exact (piece_join (piece_join (piece_join segment2 segment5) (piece_join segment6 (piece_join segment7 segment8))) (piece_join (piece_join segment11 (piece_join segment12 segment13)) (piece_join segment14 (piece_join segment19 segment25))))
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 4000 in
private theorem run_10_1 : Piece 11 4971170854788923506051 11 1 2 66 := by
  have segment2 : Piece 11 4971170854788923506051 11 1 2 5 := by decide +kernel
  have segment5 : Piece 11 4971170854788923506051 11 1 5 6 := by
    apply piece_single
    rw [scan]
    refine certify 14 (by decide +kernel) (by decide +kernel) ?_
    exact (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (by decide +kernel)
        (by decide +kernel))
        (by decide +kernel))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
  have segment6 : Piece 11 4971170854788923506051 11 1 6 7 := by decide +kernel
  have segment7 : Piece 11 4971170854788923506051 11 1 7 8 := by
    apply piece_single
    rw [scan]
    refine certify 14 (by decide +kernel) (by decide +kernel) ?_
    exact (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (by decide +kernel)
        (by decide +kernel))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
  have segment8 : Piece 11 4971170854788923506051 11 1 8 11 := by decide +kernel
  have segment11 : Piece 11 4971170854788923506051 11 1 11 12 := by
    apply piece_single
    rw [scan]
    refine certify 14 (by decide +kernel) (by decide +kernel) ?_
    exact (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (by decide +kernel)
        (by decide +kernel))
        (by decide +kernel))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
  have segment12 : Piece 11 4971170854788923506051 11 1 12 13 := by decide +kernel
  have segment13 : Piece 11 4971170854788923506051 11 1 13 14 := by
    apply piece_single
    rw [scan]
    refine certify 14 (by decide +kernel) (by decide +kernel) ?_
    exact (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (by decide +kernel)
        (by decide +kernel))
        (fork (by decide +kernel)
        (by decide +kernel)))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
        (by decide +kernel))
  have segment14 : Piece 11 4971170854788923506051 11 1 14 19 := by decide +kernel
  have segment19 : Piece 11 4971170854788923506051 11 1 19 25 := by decide +kernel
  have segment25 : Piece 11 4971170854788923506051 11 1 25 66 := by decide +kernel
  exact (piece_join (piece_join (piece_join segment2 segment5) (piece_join segment6 (piece_join segment7 segment8))) (piece_join (piece_join segment11 (piece_join segment12 segment13)) (piece_join segment14 (piece_join segment19 segment25))))

private theorem excess {n m r : ℕ} (hc : IsCarmichael m)
    (hx : n * (m-1).factorization r < ∑ p ∈ m.primeFactors, (p-1).factorization r) :
    ¬ m.totient ∣ (m-1)^n := by
  have hm := hc.1
  intro h
  have hf := (Nat.factorization_le_iff_dvd (Nat.totient_pos.mpr (by omega : 0 < m)).ne'
    (pow_ne_zero _ (by omega : m - 1 ≠ 0))).mpr h r
  have hz (p : ℕ) (hp : p ∈ m.primeFactors) : p-1 ≠ 0 := by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  rw [phi_eq_prod_pred m (by omega) (squareFree hc), Nat.factorization_prod_apply hz,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hf
  exact hx.not_ge hf

private theorem one_layer {n m r : ℕ} (hc : IsCarmichael m) (hr : r.Prime)
    (h2 : ¬ r^2 ∣ m-1) (h : n < (m.primeFactors.filter (fun p => r ∣ p-1)).card) :
    ¬ m.totient ∣ (m-1)^n := by
  have hm := hc.1
  have hv := mt (hr.pow_dvd_iff_le_factorization (by omega : m-1 ≠ 0)).mpr h2
  apply excess (r := r) hc
  refine lt_of_le_of_lt (Nat.mul_le_mul_left n (show (m-1).factorization r ≤ 1 by omega)) ?_
  rw [mul_one]
  refine h.trans_le ?_
  rw [card_eq_sum_ones, sum_filter]
  apply sum_le_sum
  intro p hp
  split_ifs with hd
  · have := (Nat.prime_of_mem_primeFactors hp).two_le
    exact hr.factorization_pos_of_dvd (by omega) hd
  · exact Nat.zero_le _

-- Twice the valuation contributed by one p is at most a on the first
-- layer alone, or 2a when p occurs on both layers (a = v_r(m-1) ≥ 2).
private theorem two_layers {n m r : ℕ} (hc : IsCarmichael m) (hr : r.Prime)
    (h2 : r^2 ∣ m-1)
    (hx : n * (m-1).factorization r < ∑ p ∈ m.primeFactors, (p-1).factorization r) :
    2*n < (m.primeFactors.filter (fun p => r ∣ p-1)).card +
      (m.primeFactors.filter (fun p => r^2 ∣ p-1)).card := by
  have hm := hc.1
  have ha := (hr.pow_dvd_iff_le_factorization (by omega : m-1 ≠ 0)).mp h2
  by_contra! h
  have hh := Nat.mul_le_mul_right ((m-1).factorization r) h
  apply (Nat.mul_lt_mul_of_pos_left hx (show 0 < 2 by decide)).not_ge
  rw [← mul_assoc]
  refine le_trans ?_ hh
  rw [card_eq_sum_ones, card_eq_sum_ones, sum_filter, sum_filter, ← sum_add_distrib,
    sum_mul, mul_sum]
  apply sum_le_sum
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have := hp'.two_le
  have hf := (Nat.factorization_le_iff_dvd (by omega : p-1 ≠ 0) (by omega : m-1 ≠ 0)).mpr
    (carmichael_pred_dvd hc hp' (Nat.dvd_of_mem_primeFactors hp)) r
  split_ifs with h1 h2' h2'
  · norm_num; omega
  · have hv := mt (hr.pow_dvd_iff_le_factorization (by omega : p-1 ≠ 0)).mpr h2'
    norm_num; omega
  · simp [Nat.factorization_eq_zero_of_not_dvd h1]
  · simp [Nat.factorization_eq_zero_of_not_dvd h1]

-- In the 3 mod 4 case, the precise threshold is the number of prime factors.
private theorem odd_product {m j : ℕ} (hc : IsCarmichael m) (h4 : ¬ 4 ∣ m-1)
    (hk : 2 ≤ m.primeFactors.card) (hj : j < m.primeFactors.card) :
    ¬ m.totient ∣ (m-1)^j := by
  apply one_layer hc Nat.prime_two h4
  have hall (p) (hp : p ∈ m.primeFactors) : 2 ∣ p-1 := by
    have he := (pure hc hk h4).1 p hp
    rw [Nat.ModEq] at he
    omega
  rwa [filter_true_of_mem hall]

-- An obstruction to H1 really is an obstruction to the problem. Take the
-- least product at exponent k-2. A second 3 mod 4 product has odd length
-- at least k-1, hence at least k, and skips the next exponent too.
theorem counterexample_of_not_H1 (h : ¬ H1) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ m : ℕ,
      IsLeast {z | IsCarmichael z ∧ ¬ z.totient ∣ (z-1)^n} m ∧ ¬ m.totient ∣ (m-1)^(n+1) := by
  classical
  unfold H1 at h
  simp only [not_forall] at h
  obtain ⟨x,hx,h4,hk,hno⟩ := h
  let n := x.primeFactors.card - 2
  have hn : 9 ≤ n := by unfold n; omega
  have hw : ∃ m : ℕ, IsCarmichael m ∧ ¬ m.totient ∣ (m-1)^n :=
    ⟨x,hx,odd_product hx h4 (by omega) (by unfold n; omega)⟩
  let m := Nat.find hw
  obtain ⟨hm, hf⟩ : IsCarmichael m ∧ ¬ m.totient ∣ (m-1)^n := Nat.find_spec hw
  refine ⟨n, by omega, m, ⟨⟨hm,hf⟩, fun _ h' => Nat.find_min' hw h'⟩, ?_⟩
  have hle : m ≤ x := Nat.find_min' hw ⟨hx, odd_product hx h4 (by omega) (by unfold n; omega)⟩
  obtain ⟨r, hr, _, hcount, hscore⟩ := marked hm hf
  by_cases hd : 4 ∣ m-1
  · have hlt := lt_of_le_of_ne hle (fun he => h4 (he ▸ hd))
    exact False.elim (hno ⟨m,hlt,hm,hd,r,hr,hscore⟩)
  have hcard := hcount.trans_le (card_filter_le _ _)
  have hxo := (pure hx (by omega) h4).2
  have hmo := (pure hm (by omega) hd).2
  rw [Nat.odd_iff] at hxo hmo
  exact odd_product hm hd (by omega) (by unfold n at *; omega)

private theorem after_prefix (h1 : H1) (h2 : H2) (h3 : H3) {n m : ℕ}
    (hn : 9 ≤ n) (hne : n ≠ 10)
    (hle : IsLeast {z | IsCarmichael z ∧ ¬ z.totient ∣ (z-1)^n} m) :
    m.totient ∣ (m-1)^(n+1) := by
  have h9 : n = 9 → m ≤ 330019822807208371201 := by
    rintro rfl
    exact hle.2 upper9
  have hc := hle.1.1
  by_contra h
  obtain ⟨r,hr,_,hcount,hx⟩ := marked hc h
  have hsize := hcount.trans_le (card_filter_le _ _)
  by_cases h4 : 4 ∣ m-1
  · have competitor : ∃ y < m, IsCarmichael y ∧ ∃ s : ℕ, s.Prime ∧ ¬ s^2 ∣ y-1 ∧
        n < (y.primeFactors.filter (fun p => s ∣ p-1)).card := by
      by_cases hr2 : r^2 ∣ m-1
      · exact h3 n m r hn hne h9 hc h4 hr hr2 (two_layers hc hr hr2 hx)
      · exact h2 n m r hn hne h9 hc h4 hr (by rintro rfl; exact hr2 h4) hr2 hcount
    obtain ⟨y,hy,hcy,s,hs,hs2,hsn⟩ := competitor
    exact hy.not_ge (hle.2 ⟨hcy,one_layer hcy hs hs2 hsn⟩)
  obtain ⟨y,hy,hcy,_,s,_,hscore⟩ := h1 m hc h4 (by omega)
  have hne' := excess hcy hscore
  exact hy.not_ge (hle.2 ⟨hcy,fun hdiv => hne' (hdiv.trans (Nat.pow_dvd_pow _ (by omega)))⟩)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a207080.main := by
  intro h1 h2 h3 n hn k hle
  by_cases hs : n ≤ 7
  · exact bounded hn hs hle
  by_cases he : n = 8
  · subst n
    exact parity_case upper8 (by decide) (by decide) run_8_4 run_8_1 hle
  by_cases ht : n = 10
  · subst n
    exact parity_case upper10 (by decide) (by decide) run_10_4 run_10_1 hle
  exact after_prefix h1 h2 h3 (by omega) ht hle

end OMA.R_oeis_a207080_R1
