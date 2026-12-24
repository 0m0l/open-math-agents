import OMAReductions.R_mo_376777_R1

-- Credit: @WahajAB

/-!
# Two inverse tests for the largest prime in a collision

Source: Question 2 of https://mathoverflow.net/questions/376777 (Zhi-Wei Sun).

Cancel equal prime powers first. If p is now the largest prime in a
collision, write the two indices as (p^a)u and (p^b)v with a > b.
Put A = σ(v²)φ(u²), B = σ(u²)φ(v²). The residual ratio A/B exceeds
one. All prime factors of u v are smaller than p, so p divides neither
totient. In particular p must come from a geometric sum for some q | u.

If b = 0 even the prime p is determined by A/B by integer division.
If b > 0 it suffices to scan the primes of σ(u²) with excess valuation
at least two. In both cases the exponents are recovered, not guessed:
the valuation difference gives 2a-1 or 2(a-b), and in the second case
the final base-p logarithm recovers 2b+1.

These are two unresolved arithmetic obstructions on the smaller
cofactors. Neither test quantifies over possible lifts a,b.
-/

namespace OMA.R_mo_376777_R1_H2_R2

open ArithmeticFunction

/-- One-sided top prime: the candidate is located by a single division. -/
def H1 : Prop :=
  ∀ u v : ℕ, 0 < u → 0 < v →
    let A := sigma 1 (v ^ 2) * (u ^ 2).totient
    let B := sigma 1 (u ^ 2) * (v ^ 2).totient
    let p := 2 * B / (A - B) + 2
    let d := B.factorization p - A.factorization p
    B < A → p.Prime →
    (∀ q ∈ (u * v).primeFactors, q < p ∧ u.factorization q ≠ v.factorization q) →
    (∃ q ∈ u.primeFactors, p ∣ q ^ (2 * u.factorization q + 1) - 1) →
    Odd d → p ^ d * (p ^ 2 * B - (p - 1) ^ 2 * A) ≠ B

/-- Shared top prime: only a finite prime scan and one integer-logarithm
test per candidate remain. -/
def H2 : Prop :=
  ∀ u v : ℕ, 0 < u → 0 < v →
    let A := sigma 1 (v ^ 2) * (u ^ 2).totient
    let B := sigma 1 (u ^ 2) * (v ^ 2).totient
    B < A →
    ∀ p ∈ (sigma 1 (u ^ 2)).primeFactors,
    (∀ q ∈ (u * v).primeFactors, q < p ∧ u.factorization q ≠ v.factorization q) →
    (∃ q ∈ u.primeFactors, p ∣ q ^ (2 * u.factorization q + 1) - 1) →
    let d := B.factorization p - A.factorization p
    2 ≤ d → Even d →
    let k := Nat.log p ((A - B / p ^ d) / (A - B))
    3 ≤ k → Odd k → p ^ k * (A - B) ≠ A - B / p ^ d

/-- The gap inequalities place the missing prime in a half-open
interval of length one; all divisions here are natural divisions. -/
lemma locate {p T A B : ℕ} (hp : 1 < p) (hT : 1 < T) (hb : 0 < B)
    (e : T * (p ^ 2 * B) = T * ((p - 1) ^ 2 * A) + B) :
    B < A ∧ 2 * B / (A - B) + 2 = p ∧ T * (p ^ 2 * B - (p - 1) ^ 2 * A) = B := by
  let X := p ^ 2 * B - (p - 1) ^ 2 * A
  have eq : T * X = B := by
    dsimp [X]
    rw [Nat.mul_sub, e, Nat.add_sub_cancel_left]
  have xpos : 0 < X := (Nat.pos_of_mul_pos_left (eq.symm ▸ hb))
  have xsmall : X < B := by
    have h := Nat.mul_lt_mul_of_pos_right hT xpos
    simpa [eq] using h
  have hlt := Nat.lt_of_sub_pos xpos
  have he : (p - 1) ^ 2 * A + X = p ^ 2 * B := Nat.add_sub_of_le hlt.le
  obtain ⟨r, pr⟩ : ∃ r, p = r + 2 := ⟨p - 2, by omega⟩
  rw [pr, show r + 2 - 1 = r + 1 by omega] at he
  have ba : B < A := by
    by_contra! h
    have h₀ := Nat.mul_le_mul_left ((r + 1) ^ 2) h
    linarith only [he, h₀, xsmall, hb, Nat.zero_le (r * B)]
  refine ⟨ba, ?_, eq⟩
  have hd : (r + 1) ^ 2 * (A - B) + X = (2 * r + 3) * B := by
    zify [ba.le] at he ⊢
    linarith only [he]
  have lo : r * (A - B) ≤ 2 * B := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (r + 1) ^ 2 by positivity)
    linarith only [congrArg (r * ·) hd, Nat.zero_le (r * X), Nat.zero_le (r * B), hb]
  have hi : 2 * B < (r + 1) * (A - B) := by
    apply (Nat.mul_lt_mul_left (Nat.succ_pos r)).mp
    linarith only [hd, xsmall]
  exact (congrArg (· + 2) (Nat.div_eq_of_lt_le lo hi)).trans pr.symm

private lemma recover {T Q A B : ℕ} (ht : 1 < T) (hq : 1 < Q) (hb : 0 < B)
    (e : (T * Q - 1) * B = (Q - 1) * (T * A)) (dv : T ∣ B) :
    B < A ∧ Q * (A - B) = A - B / T := by
  let C := B / T
  have eq : T * C = B := Nat.mul_div_cancel' dv
  have cpos : 0 < C := Nat.pos_of_mul_pos_left (eq.symm ▸ hb)
  have clt : C < B := by
    have h := Nat.mul_lt_mul_of_pos_right ht cpos
    simpa [eq] using h
  have aux : (T * Q - 1) * C = (Q - 1) * A := by
    apply Nat.mul_left_cancel (show 0 < T by omega)
    calc
      _ = (T * Q - 1) * (T * C) := by ring
      _ = (Q - 1) * (T * A) := by rw [eq, e]
      _ = _ := by ring
  have rel : (Q - 1) * B + B = (Q - 1) * A + C := by
    calc
      _ = Q * B := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq.le]
      _ = (T * Q) * C := by rw [← eq]; ring
      _ = _ := by rw [← aux, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by nlinarith)]
  have hba : B < A := by
    by_contra! h
    have h₀ := Nat.mul_le_mul_left (Q - 1) h
    omega
  refine ⟨hba, ?_⟩
  change Q * (A - B) = A - C
  zify [hq.le, hba.le, clt.le.trans hba.le] at rel ⊢
  linarith only [rel]

private lemma geomPrime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    sigma 1 (p ^ n) * (p - 1) = p ^ (n + 1) - 1 := by
  rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_lt.le]

private lemma noPrime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬p ∣ sigma 1 (p ^ n) := by
  intro h
  have h' := dvd_mul_of_dvd_left h (p - 1)
  rw [geomPrime hp] at h'
  have hp' : 0 < p ^ (n + 1) := pow_pos hp.pos _
  have hd : p ∣ p ^ (n + 1) - 1 + 1 := by
    rw [Nat.sub_add_cancel hp']
    exact dvd_pow_self p (Nat.succ_ne_zero n)
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right h').mpr hd)

private lemma noLargeTotient {p v : ℕ} (hp : p.Prime) (hv : 0 < v)
    (sm : ∀ q ∈ v.primeFactors, q < p) : ¬p ∣ (v ^ 2).totient := by
  intro h
  have ht := dvd_mul_of_dvd_left h (∏ q ∈ (v ^ 2).primeFactors, q)
  rw [Nat.totient_mul_prod_primeFactors, Nat.primeFactors_pow v (by decide : 2 ≠ 0)] at ht
  rcases hp.dvd_mul.mp ht with hpow | hprod
  · have pm := Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_of_dvd_pow hpow, hv.ne'⟩
    exact (lt_irrefl p) (sm p pm)
  obtain ⟨q, hq, hd⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp hprod
  have ge := (Nat.prime_of_mem_primeFactors hq).two_le
  have lt := sm q hq
  have := Nat.le_of_dvd (show 0 < q - 1 by omega) hd
  omega

private lemma origin {p u v : ℕ} (hp : p.Prime) (hu : 0 < u) (hv : 0 < v)
    (sm : ∀ q ∈ (u * v).primeFactors, q < p ∧ u.factorization q ≠ v.factorization q)
    (div : p ∣ sigma 1 (u ^ 2) * (v ^ 2).totient) :
    p ∈ (sigma 1 (u ^ 2)).primeFactors ∧
      ∃ q ∈ u.primeFactors, p ∣ q ^ (2 * u.factorization q + 1) - 1 := by
  have small (q : ℕ) (hq : q ∈ v.primeFactors) : q < p :=
    (sm q (Nat.primeFactors_mono (dvd_mul_left v u) (Nat.mul_pos hu hv).ne' hq)).1
  have hs := (hp.dvd_mul.mp div).resolve_right (noLargeTotient hp hv small)
  refine ⟨Nat.mem_primeFactors.mpr ⟨hp, hs, (sigma_pos _ _ (pow_ne_zero 2 hu.ne')).ne'⟩, ?_⟩
  rw [sigma_one_apply, Nat.sum_divisors (pow_ne_zero _ hu.ne'), Nat.primeFactors_pow u
    (by decide : 2 ≠ 0)] at hs
  obtain ⟨q, hq, hd⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp hs
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hd
  have h := dvd_mul_of_dvd_left hd (q - 1)
  rw [geom_sum_mul_of_one_le (Nat.prime_of_mem_primeFactors hq).one_lt.le] at h
  exact ⟨q, hq, h⟩

private lemma valuation {p J L A B d : ℕ} (hp : p.Prime)
    (hJ : ¬p ∣ J) (hL : ¬p ∣ L) (ha : 0 < A) (hb : 0 < B)
    (e : J * B = L * (p ^ d * A)) :
    B.factorization p - A.factorization p = d ∧ p ^ d ∣ B := by
  have hj : J ≠ 0 := fun h => hJ (h ▸ dvd_zero p)
  have hl : L ≠ 0 := fun h => hL (h ▸ dvd_zero p)
  have vv := congrArg (fun n : ℕ => n.factorization p) e
  simp only [Nat.factorization_mul hj hb.ne',
    Nat.factorization_mul hl (mul_ne_zero (pow_ne_zero d hp.ne_zero) ha.ne'),
    Nat.factorization_mul (pow_ne_zero d hp.ne_zero) ha.ne', hp.factorization_pow,
    Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hJ,
    Nat.factorization_eq_zero_of_not_dvd hL] at vv
  exact ⟨by omega, (hp.pow_dvd_iff_le_factorization hb.ne').mpr (by omega)⟩

private lemma noLift (oddCase : H1) (evenCase : H2)
    {p u v a b : ℕ} (hp : p.Prime) (hu : 0 < u) (hv : 0 < v)
    (small : ∀ q ∈ (u * v).primeFactors, q < p ∧ u.factorization q ≠ v.factorization q)
    (ab : b < a)
    (h : sigma 1 (p ^ (2 * a)) * (p ^ (2 * b)).totient *
          (sigma 1 (u ^ 2) * (v ^ 2).totient) =
        sigma 1 (p ^ (2 * b)) * (p ^ (2 * a)).totient *
          (sigma 1 (v ^ 2) * (u ^ 2).totient)) : False := by
  let A := sigma 1 (v ^ 2) * (u ^ 2).totient
  let B := sigma 1 (u ^ 2) * (v ^ 2).totient
  have ha : 0 < A := Nat.mul_pos (sigma_pos _ _ (pow_ne_zero 2 hv.ne'))
    (Nat.totient_pos.mpr (pow_pos hu 2))
  have hb : 0 < B := Nat.mul_pos (sigma_pos _ _ (pow_ne_zero 2 hu.ne'))
    (Nat.totient_pos.mpr (pow_pos hv 2))
  have ha' : 0 < 2 * a := by omega
  rw [Nat.totient_prime_pow hp ha'] at h
  by_cases bz : b = 0
  · let d := 2 * a - 1
    have hd : 0 < d := by unfold d; omega
    have odd : Odd d := ⟨a - 1, by unfold d; omega⟩
    have ht := one_lt_pow₀ hp.one_lt hd.ne'
    have rel : sigma 1 (p ^ (2 * a)) * B = (p - 1) * (p ^ d * A) := by
      rw [bz, mul_zero, pow_zero, Nat.totient_one, show sigma 1 1 = 1 by
        simp, mul_one, one_mul] at h
      change sigma 1 (p ^ (2 * a)) * B = p ^ d * (p - 1) * A at h
      rw [h]; ring
    have hn : ¬p ∣ p - 1 := by
      have hp' := hp.two_le
      exact fun hpd => (by have := Nat.le_of_dvd (show 0 < p - 1 by omega) hpd; omega)
    obtain ⟨hdv, hdvd⟩ := valuation hp (noPrime hp _) hn ha hb rel
    obtain ⟨_, witness⟩ := origin hp hu hv small
      (dvd_trans (dvd_pow_self p hd.ne') hdvd)
    have aux : p ^ d * (p ^ 2 * B) = p ^ d * ((p - 1) ^ 2 * A) + B := by
      calc
        _ = (p ^ (2 * a + 1)) * B := by
          rw [← mul_assoc, ← pow_add, show d + 2 = 2 * a + 1 by unfold d; omega]
        _ = (sigma 1 (p ^ (2 * a)) * (p - 1) + 1) * B := by
          rw [geomPrime hp, Nat.sub_add_cancel (pow_pos hp.pos _)]
        _ = (sigma 1 (p ^ (2 * a)) * B) * (p - 1) + B := by ring
        _ = _ := by rw [rel]; ring
    obtain ⟨hba, pp, ex⟩ := locate hp.one_lt ht hb aux
    have step := oddCase u v hu hv hba
    rw [pp, hdv] at step
    exact step hp small witness odd ex
  · let d := 2 * (a - b)
    let k := 2 * b + 1
    have hd : 2 ≤ d := by unfold d; omega
    have hk : 3 ≤ k := by unfold k; omega
    have ht := one_lt_pow₀ hp.one_lt (show d ≠ 0 by omega)
    have hq := one_lt_pow₀ hp.one_lt (show k ≠ 0 by omega)
    rw [Nat.totient_prime_pow hp (show 0 < 2 * b by omega),
      show 2 * a - 1 = d + (2 * b - 1) by unfold d; omega, pow_add] at h
    have rel : sigma 1 (p ^ (2 * a)) * B = sigma 1 (p ^ (2 * b)) * (p ^ d * A) := by
      have pos := Nat.mul_pos (pow_pos hp.pos (2 * b - 1)) (show 0 < p - 1 from
        Nat.sub_pos_of_lt hp.one_lt)
      apply Nat.mul_left_cancel pos
      dsimp [A, B]
      convert h using 1 <;> ring
    obtain ⟨hdv, hdvd⟩ := valuation hp (noPrime hp _) (noPrime hp _) ha hb rel
    obtain ⟨pm, witness⟩ := origin hp hu hv small
      (dvd_trans (dvd_pow_self p (show d ≠ 0 by omega)) hdvd)
    have aux : (p ^ d * p ^ k - 1) * B = (p ^ k - 1) * (p ^ d * A) := by
      rw [← pow_add, show d + k = 2 * a + 1 by unfold d k; omega, ← geomPrime hp,
        show k = 2 * b + 1 from rfl, ← geomPrime hp]
      calc
        _ = (p - 1) * (sigma 1 (p ^ (2 * a)) * B) := by ring
        _ = _ := by rw [rel]; ring
    obtain ⟨hba, ex⟩ := recover ht hq hb aux hdvd
    have step := evenCase u v hu hv hba p pm small witness
    dsimp only at step
    have lk : Nat.log p ((A - B / p ^ d) / (A - B)) = k := by
      rw [Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt hba) ex.symm, Nat.log_pow hp.one_lt]
    rw [hdv, lk] at step
    exact step hd (even_two_mul _) hk (odd_two_mul_add_one _) ex

/-- Strip an arbitrary prime from an equality after clearing denominators. -/
private lemma peel {m n p : ℕ} (hm : 0 < m) (hn : 0 < n) (hp : p.Prime)
    (eq : sigma 1 (m ^ 2) * (n ^ 2).totient = sigma 1 (n ^ 2) * (m ^ 2).totient) :
    let a := m.factorization p
    let b := n.factorization p
    let u := ordCompl[p] m
    let v := ordCompl[p] n
    sigma 1 (p ^ (2 * a)) * (p ^ (2 * b)).totient * (sigma 1 (u ^ 2) * (v ^ 2).totient) =
      sigma 1 (p ^ (2 * b)) * (p ^ (2 * a)).totient * (sigma 1 (v ^ 2) * (u ^ 2).totient) := by
  have sq (x : ℕ) : x ^ 2 = p ^ (2 * x.factorization p) * (ordCompl[p] x) ^ 2 := by
    rw [mul_comm 2, pow_mul, ← mul_pow, Nat.ordProj_mul_ordCompl_eq_self]
  have cp (x : ℕ) (hx : 0 < x) :
      (p ^ (2 * x.factorization p)).Coprime ((ordCompl[p] x) ^ 2) :=
    (Nat.coprime_ordCompl hp hx.ne').pow _ _
  rw [sq m, sq n, Nat.totient_mul (cp m hm), Nat.totient_mul (cp n hn),
    isMultiplicative_sigma.map_mul_of_coprime (cp m hm),
    isMultiplicative_sigma.map_mul_of_coprime (cp n hn)] at eq
  dsimp only
  convert eq using 1 <;> ring

private lemma topImpossible (oddCase : H1) (evenCase : H2) {m n p : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : p.Prime)
    (ne : ∀ q ∈ (m * n).primeFactors, m.factorization q ≠ n.factorization q)
    (greatest : ∀ q ∈ (m * n).primeFactors, q ≤ p)
    (eq : sigma 1 (m ^ 2) * (n ^ 2).totient = sigma 1 (n ^ 2) * (m ^ 2).totient)
    (ab : n.factorization p < m.factorization p) : False := by
  refine noLift oddCase evenCase hp (Nat.ordCompl_pos p hm.ne') (Nat.ordCompl_pos p hn.ne')
    ?_ ab (peel hm hn hp eq)
  intro q hq
  have qmem := Nat.primeFactors_mono (Nat.mul_dvd_mul (Nat.ordCompl_dvd m p)
    (Nat.ordCompl_dvd n p)) (Nat.mul_pos hm hn).ne' hq
  have qne : q ≠ p := by
    rintro rfl
    exact (hp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq)).elim
      (Nat.not_dvd_ordCompl hp hm.ne') (Nat.not_dvd_ordCompl hp hn.ne')
  rw [Nat.factorization_ordCompl, Nat.factorization_ordCompl, Finsupp.erase_ne qne,
    Finsupp.erase_ne qne]
  exact ⟨lt_of_le_of_ne (greatest q qmem) qne, ne q qmem⟩

private lemma injective (oddCase : H1) (evenCase : H2) (s : ℕ) :
    ∀ m n : ℕ, m + n = s → 0 < m → 0 < n →
    sigma 1 (m ^ 2) * (n ^ 2).totient = sigma 1 (n ^ 2) * (m ^ 2).totient → m = n := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro m n sum hm hn eq
    by_cases same : m = n
    · exact same
    have nonempty : (m * n).primeFactors.Nonempty := by
      apply Nat.nonempty_primeFactors.mpr
      by_contra! h
      have h₁ := Nat.le_mul_of_pos_right m hn
      have h₂ := Nat.le_mul_of_pos_left n hm
      omega
    by_cases ne : ∀ q ∈ (m * n).primeFactors, m.factorization q ≠ n.factorization q
    · obtain ⟨p, pm, high⟩ := Finset.exists_max_image _ (fun q => q) nonempty
      have hp := Nat.prime_of_mem_primeFactors pm
      rcases lt_or_gt_of_ne (ne p pm) with lt | gt
      · have ne' : ∀ q ∈ (n * m).primeFactors, n.factorization q ≠ m.factorization q :=
          fun q hq => (ne q (by rwa [mul_comm] at hq)).symm
        exact (topImpossible oddCase evenCase hn hm hp ne' (by rwa [mul_comm]) eq.symm lt).elim
      · exact (topImpossible oddCase evenCase hm hn hp ne high eq gt).elim
    · push Not at ne
      obtain ⟨p, pm, samePower⟩ := ne
      have hp := Nat.prime_of_mem_primeFactors pm
      have hpos : 0 < m.factorization p := by
        rcases hp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors pm) with h | h
        · exact hp.factorization_pos_of_dvd hm.ne' h
        · rw [samePower]
          exact hp.factorization_pos_of_dvd hn.ne' h
      have small : ordCompl[p] m + ordCompl[p] n < s := by
        have h₁ := Nat.div_lt_self hm (one_lt_pow₀ hp.one_lt hpos.ne')
        have h₂ := Nat.ordCompl_le n p
        omega
      have residual := peel hm hn hp eq
      dsimp only at residual
      have pos : 0 < sigma 1 (p ^ (2 * m.factorization p)) *
          (p ^ (2 * n.factorization p)).totient :=
        Nat.mul_pos (sigma_pos _ _ (pow_ne_zero _ hp.ne_zero))
          (Nat.totient_pos.mpr (pow_pos hp.pos _))
      have parts : ordCompl[p] m = ordCompl[p] n := by
        apply ih _ small _ _ rfl (Nat.ordCompl_pos p hm.ne') (Nat.ordCompl_pos p hn.ne')
        apply Nat.mul_left_cancel pos
        rw [residual]
        congr 2
        · rw [samePower]
        · rw [samePower]
      calc
        m = p ^ m.factorization p * (ordCompl[p] m) := (Nat.ordProj_mul_ordCompl_eq_self m p).symm
        _ = p ^ n.factorization p * (ordCompl[p] n) := by rw [parts, samePower]
        _ = n := Nat.ordProj_mul_ordCompl_eq_self n p

theorem main : H1 → H2 → OMA.R_mo_376777_R1.H2 := by
  intro oddCase evenCase m n hm hn h
  have hm' : (↑(m ^ 2).totient : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (pow_pos hm 2)).ne'
  have hn' : (↑(n ^ 2).totient : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (pow_pos hn 2)).ne'
  rw [div_eq_div_iff hm' hn'] at h
  apply injective oddCase evenCase _ m n rfl hm hn
  exact_mod_cast h

end OMA.R_mo_376777_R1_H2_R2
