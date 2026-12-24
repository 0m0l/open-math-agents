import OMAReductions.R_mo_516513_R2_H1_R3_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_516513_R2_H1_R3_H1_R1_H2

open Finset

private def noOddFactor (n d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else if n % d == 0 then false
    else noOddFactor n (d + 2) fuel

private def isOddPrimeBool (n : ℕ) : Bool :=
  decide (3 ≤ n) && (n % 2 == 1) && noOddFactor n 3 1000

private lemma noOddFactor_sound {n d fuel : ℕ} (hd : d % 2 = 1)
    (h : noOddFactor n d fuel = true) :
    ∀ k, d ≤ k → k * k ≤ n → k % 2 = 1 → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [noOddFactor] at h
  | succ fuel ih =>
    intro k hdk hkn hko hdiv
    unfold noOddFactor at h
    split_ifs at h with hlt hmod
    · have hdd : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · by_cases heq : k = d
      · subst heq
        have hm0 : n % k = 0 := Nat.mod_eq_zero_of_dvd hdiv
        simp [hm0] at hmod
      · have hd2 : d + 2 ≤ k := by omega
        exact ih (by omega) h k hd2 hkn hko hdiv

private lemma isOddPrimeBool_sound {n : ℕ} (h : isOddPrimeBool n = true) :
    n.Prime ∧ n % 2 = 1 := by
  unfold isOddPrimeBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hn3, hodd⟩, hnof⟩ := h
  refine ⟨?_, hodd⟩
  by_contra hnp
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmo : n.minFac % 2 = 1 := by
    rcases hmp.eq_two_or_odd with h2 | ho
    · exfalso; rw [h2] at hmd; omega
    · exact ho
  have hm3 : 3 ≤ n.minFac := by have := hmp.two_le; omega
  exact noOddFactor_sound rfl hnof n.minFac hm3 (by simpa [sq] using hsq) hmo hmd

private def geoSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geoSum p e * p + 1

private lemma geoSum_eq_sum (p e : ℕ) :
    geoSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [geoSum]
  | succ e ih =>
    rw [geoSum, ih, Finset.sum_range_succ' _ (e + 1), Finset.sum_mul]
    simp [pow_succ]

private lemma geoSum_pos (p e : ℕ) : 0 < geoSum p e := by
  cases e <;> simp [geoSum]

private lemma geoSum_upper {p e : ℕ} (hp : 1 ≤ p) :
    (p - 1) * geoSum p e < p * p ^ e := by
  have h := geom_sum_mul_add (p - 1) (e + 1)
  rw [Nat.sub_add_cancel hp, ← geoSum_eq_sum, mul_comm (geoSum p e), pow_succ'] at h
  omega

private lemma sum_pow_mul_dvd (p d t : ℕ) :
    (∑ j ∈ Finset.range d, p ^ j) ∣ ∑ i ∈ Finset.range (d * t), p ^ i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, Finset.sum_range_add]
    have htail : ∑ j ∈ Finset.range d, p ^ (d * t + j) =
        p ^ (d * t) * ∑ j ∈ Finset.range d, p ^ j := by
      simp [pow_add, Finset.mul_sum]
    rw [htail]
    exact dvd_add ih (dvd_mul_left _ _)

private lemma geoSum_dvd_of_dvd {p d e : ℕ} (hd : 1 ≤ d) (hdvd : d ∣ e + 1) :
    geoSum p (d - 1) ∣ geoSum p e := by
  obtain ⟨t, ht⟩ := hdvd
  rw [geoSum_eq_sum, Nat.sub_add_cancel hd, geoSum_eq_sum, ht]
  exact sum_pow_mul_dvd p d t

private lemma geoSum_odd_dvd (p t : ℕ) : (p + 1) ∣ geoSum p (2 * t + 1) := by
  have h2 : 2 ∣ (2 * t + 1) + 1 := ⟨t + 1, by ring⟩
  have hd := geoSum_dvd_of_dvd (p := p) (d := 2) (by omega) h2
  simpa [geoSum, add_comm] using hd

private lemma abundancy_mono (d m : ℕ) (hdm : d ∣ m) (hm : 0 < m) :
    m * ∑ x ∈ d.divisors, x ≤ d * ∑ x ∈ m.divisors, x := by
  calc m * ∑ x ∈ d.divisors, x = m * ∑ x ∈ d.divisors, d / x := by
        rw [Nat.sum_div_divisors d (fun y => y)]
    _ = ∑ x ∈ d.divisors, m * (d / x) := Finset.mul_sum _ _ _
    _ = ∑ x ∈ d.divisors, d * (m / x) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxd : x ∣ d := Nat.dvd_of_mem_divisors hx
        have hxm : x ∣ m := hxd.trans hdm
        rw [← Nat.mul_div_assoc _ hxd, ← Nat.mul_div_assoc _ hxm, Nat.mul_comm]
    _ ≤ ∑ x ∈ m.divisors, d * (m / x) :=
        Finset.sum_le_sum_of_subset (Nat.divisors_subset_of_dvd hm.ne' hdm)
    _ = d * ∑ x ∈ m.divisors, m / x := (Finset.mul_sum _ _ _).symm
    _ = d * ∑ x ∈ m.divisors, x := by rw [Nat.sum_div_divisors m (fun y => y)]

private lemma perfect_sigma_product (m : ℕ) (hm : Nat.Perfect m) :
    (∏ p ∈ m.primeFactors, geoSum p (m.factorization p)) = 2 * m := by
  have h1 : (∏ p ∈ m.primeFactors, geoSum p (m.factorization p)) =
      ∏ p ∈ m.primeFactors, ∑ i ∈ Finset.range (m.factorization p + 1), p ^ i := by
    refine Finset.prod_congr rfl fun p _ => geoSum_eq_sum p _
  rw [h1]
  calc
    _ = ArithmeticFunction.sigma 1 m := by
      symm
      simpa only [mul_one] using
        (ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
          (k := 1) (ne_of_gt hm.2))
    _ = ∑ d ∈ m.divisors, d := ArithmeticFunction.sigma_one_apply m
    _ = 2 * m := (Nat.perfect_iff_sum_divisors_eq_two_mul hm.2).mp hm

private lemma geoSum_mod_two_of_odd {p : ℕ} (hp : p % 2 = 1) (e : ℕ) :
    geoSum p e % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp [geoSum]
  | succ e ih => rw [geoSum, Nat.add_mod, Nat.mul_mod, ih, hp]; omega

private lemma geoSum_mod_four_of_one {p : ℕ} (hp : p % 4 = 1) (e : ℕ) :
    geoSum p e % 4 = (e + 1) % 4 := by
  induction e with
  | zero => simp [geoSum]
  | succ e ih => rw [geoSum, Nat.add_mod, Nat.mul_mod, ih, hp]; omega

private lemma prod_odd_of_forall_odd {s : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ s, f x % 2 = 1) : (∏ x ∈ s, f x) % 2 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod,
      hf a (Finset.mem_insert_self a s),
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

private structure Ctx (m q_sp : ℕ) : Prop where
  m_pos : 0 < m
  m_odd : Odd m
  m_perf : Nat.Perfect m
  m_card : m.primeFactors.card = 5
  q_mem : q_sp ∈ m.primeFactors
  q_mod4 : q_sp % 4 = 1
  q_plus1_dvd : (q_sp + 1) ∣ 2 * m
  sp_exp_mod4 : m.factorization q_sp % 4 = 1
  other_even : ∀ p ∈ m.primeFactors, p ≠ q_sp → m.factorization p % 2 = 0

private lemma exists_ctx (m : ℕ) (hodd : Odd m) (hperf : Nat.Perfect m)
    (hcard : m.primeFactors.card = 5) : ∃ q_sp, Ctx m q_sp := by
  classical
  have hnot4 : ¬ 4 ∣ 2 * m := by
    rintro ⟨k, hk⟩; obtain ⟨r, hr⟩ := hodd; omega
  have hprod := perfect_sigma_product m hperf
  let g : ℕ → ℕ := fun p => geoSum p (m.factorization p)
  have hprod_g : (∏ p ∈ m.primeFactors, g p) = 2 * m := hprod
  have hp_odd : ∀ p ∈ m.primeFactors, p % 2 = 1 := by
    intro p hp
    have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    rcases hprime.eq_two_or_odd with h2 | ho
    · subst h2; obtain ⟨r, hr⟩ := hodd; obtain ⟨k, hk⟩ := hpd; omega
    · exact ho
  let O : Finset ℕ := m.primeFactors.filter (fun p => m.factorization p % 2 = 1)
  have hO_ne : O.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ p ∈ m.primeFactors, g p % 2 = 1 := by
      intro p hp
      have hno : m.factorization p % 2 ≠ 1 := by
        intro ho
        have hmem : p ∈ O := Finset.mem_filter.mpr ⟨hp, ho⟩
        rw [hemp] at hmem; exact Finset.notMem_empty p hmem
      have hm2 := geoSum_mod_two_of_odd (hp_odd p hp) (m.factorization p)
      dsimp [g]; omega
    have hoddprod := prod_odd_of_forall_odd hall
    rw [hprod_g] at hoddprod; omega
  have hO_le1 : O.card ≤ 1 := by
    by_contra hgt1
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < O.card)
    have hp₁m : p₁ ∈ m.primeFactors := (Finset.mem_filter.mp hp₁).1
    have hp₂m : p₂ ∈ m.primeFactors := (Finset.mem_filter.mp hp₂).1
    have ho₁ : m.factorization p₁ % 2 = 1 := (Finset.mem_filter.mp hp₁).2
    have ho₂ : m.factorization p₂ % 2 = 1 := (Finset.mem_filter.mp hp₂).2
    have h2g₁ : 2 ∣ g p₁ := by
      have hm := geoSum_mod_two_of_odd (hp_odd p₁ hp₁m) (m.factorization p₁); dsimp [g]; omega
    have h2g₂ : 2 ∣ g p₂ := by
      have hm := geoSum_mod_two_of_odd (hp_odd p₂ hp₂m) (m.factorization p₂); dsimp [g]; omega
    have hmul_dvd : g p₁ * g p₂ ∣ 2 * m := by
      rw [← hprod_g, ← Finset.mul_prod_erase _ g hp₁m]
      have hp₂_er : p₂ ∈ m.primeFactors.erase p₁ := Finset.mem_erase.mpr ⟨hne.symm, hp₂m⟩
      rw [← Finset.mul_prod_erase _ g hp₂_er, ← mul_assoc]
      exact dvd_mul_right _ _
    exact hnot4 (dvd_trans (mul_dvd_mul h2g₁ h2g₂) hmul_dvd)
  obtain ⟨q, hOq⟩ := Finset.card_eq_one.mp (by have := Finset.card_pos.mpr hO_ne; omega : O.card = 1)
  have hq_O : q ∈ O := by rw [hOq]; exact Finset.mem_singleton_self q
  have hq_mem : q ∈ m.primeFactors := (Finset.mem_filter.mp hq_O).1
  have hq_odd_exp : m.factorization q % 2 = 1 := (Finset.mem_filter.mp hq_O).2
  have hgq_dvd : g q ∣ 2 * m := by rw [← hprod_g]; exact Finset.dvd_prod_of_mem g hq_mem
  have hgq_not4 : ¬ 4 ∣ g q := fun h4 => hnot4 (dvd_trans h4 hgq_dvd)
  have hqp1_dvd : (q + 1) ∣ g q := by
    dsimp [g]
    have heq : m.factorization q = 2 * (m.factorization q / 2) + 1 := by omega
    rw [heq]; exact geoSum_odd_dvd q _
  have hq_mod4 : q % 4 = 1 := by
    have hq2 := hp_odd q hq_mem
    by_contra hne1
    exact hgq_not4 (dvd_trans (by omega : 4 ∣ q + 1) hqp1_dvd)
  have hα_mod4 : m.factorization q % 4 = 1 := by
    have hm4 := geoSum_mod_four_of_one hq_mod4 (m.factorization q)
    have h2gq : 2 ∣ g q := by
      have hm2 := geoSum_mod_two_of_odd (hp_odd q hq_mem) (m.factorization q); dsimp [g]; omega
    dsimp [g] at hgq_not4 h2gq; omega
  refine ⟨q, hperf.2, hodd, hperf, hcard, hq_mem, hq_mod4, dvd_trans hqp1_dvd hgq_dvd, hα_mod4, ?_⟩
  intro p hp hpne
  by_contra hne0
  have hmem : p ∈ O := Finset.mem_filter.mpr ⟨hp, by omega⟩
  rw [hOq, Finset.mem_singleton] at hmem
  exact hpne hmem

private lemma ctx_prime_odd {m q_sp p : ℕ} (ctx : Ctx m q_sp) (hp : p ∈ m.primeFactors) :
    p % 2 = 1 := by
  have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  rcases hpr.eq_two_or_odd with h2 | ho
  · subst h2; obtain ⟨r, hr⟩ := ctx.m_odd; obtain ⟨k, hk⟩ := hpd; omega
  · exact ho

private lemma odd_dvd_of_dvd_two_mul {m p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : p ∣ 2 * m) : p ∣ m := by
  have hcop : Nat.Coprime p 2 := by
    refine (Nat.Prime.coprime_iff_not_dvd hp).mpr ?_
    intro h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
    have hp2 : 2 ≤ p := hp.two_le
    omega
  exact hcop.dvd_of_dvd_mul_left hd

private structure PEntry where
  p : ℕ
  e : ℕ
  exact : Bool
  deriving DecidableEq

private structure State where
  known : List PEntry
  L : ℕ
  rOpt : Option ℕ
  forbidden : List ℕ
  spOpt : Option ℕ
  deriving DecidableEq

private def prodPow : List PEntry → ℕ
  | [] => 1
  | x :: xs => x.p ^ x.e * prodPow xs

private def prodSigma : List PEntry → ℕ
  | [] => 1
  | x :: xs => geoSum x.p x.e * prodSigma xs

private def exactSigmaProd : List PEntry → ℕ
  | [] => 1
  | x :: xs => (if x.exact then geoSum x.p x.e else 1) * exactSigmaProd xs

private def knownNum : List PEntry → ℕ
  | [] => 1
  | x :: xs => (if x.exact then geoSum x.p x.e else x.p) * knownNum xs

private def knownDen : List PEntry → ℕ
  | [] => 1
  | x :: xs => (if x.exact then x.p ^ x.e else x.p - 1) * knownDen xs

private def oddRangeNum (L : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => oddRangeNum L r * (L + 2 * r)

private def oddRangeDen (L : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => oddRangeDen L r * (L + 2 * r - 1)

private def hiNum (st : State) : ℕ :=
  knownNum st.known * oddRangeNum st.L (5 - st.known.length)

private def hiDen (st : State) : ℕ :=
  knownDen st.known * oddRangeDen st.L (5 - st.known.length)

private def hasPrime (xs : List PEntry) (q : ℕ) : Bool :=
  xs.any (fun x => x.p == q)

private def findEntry : List PEntry → ℕ → Option PEntry
  | [], _ => none
  | x :: xs, p => if x.p == p then some x else findEntry xs p

private def updateEntry : List PEntry → ℕ → ℕ → Bool → List PEntry
  | [], _, _, _ => []
  | x :: xs, p, ne, nex =>
    (if x.p == p then { p := x.p, e := ne, exact := nex } else x) :: updateEntry xs p ne nex

private def knownNotDvd (st : State) (q : ℕ) : Bool :=
  (!hasPrime st.known q) && (st.forbidden.contains q || decide (q < st.L) || decide (st.known.length == 5))

private structure Valid {m q_sp : ℕ} (_ctx : Ctx m q_sp) (st : State) : Prop where
  nodup : (st.known.map PEntry.p).Nodup
  entries_ok : ∀ x ∈ st.known,
    x.p.Prime ∧ x.p % 2 = 1 ∧ 1 ≤ x.e ∧ x.p ^ x.e ∣ m ∧ (x.exact = true → ¬ x.p ^ (x.e + 1) ∣ m)
  lower_L : st.L % 2 = 1 ∧ 3 ≤ st.L ∧ ∀ q ∈ m.primeFactors, q ∈ st.known.map PEntry.p ∨ st.L ≤ q
  upper_R : match st.rOpt with
    | none => True
    | some R => ∃ q ∈ m.primeFactors, q ∉ st.known.map PEntry.p ∧ q ≤ R
  forb_ok : ∀ r ∈ st.forbidden, ¬ r ∣ m
  sp_ok : match st.spOpt with
    | none => True
    | some sp => sp = q_sp

private inductive Cert where
  | hole : Cert
  | cardGt : Cert
  | noMod4 : Cert
  | emptyRange : Cert
  | lo : Cert
  | loR : Cert
  | hi : Cert
  | exactNe : Cert
  | valOverflow : ℕ → Cert
  | badEuler : ℕ → Cert
  | badDiv : ℕ → ℕ → ℕ → Cert
  | contraFactor : ℕ → ℕ → Bool → Cert
  | badSingleton : ℕ → Cert
  | setSpecial : ℕ → Cert → Cert
  | propFactor : ℕ → ℕ → Bool → Cert → Cert
  | pinSingleton : Cert → Cert
  | skipL : ℕ → Cert → Cert
  | splitExp : ℕ → Cert → Cert → Cert
  | bisect : ℕ → Cert → Cert → Cert
  | splitPrime : ℕ → Cert → Cert → Cert

private def checkChunk (st : State) (c : Cert) (goals : List State) : Option (List State) :=
  match c with
  | .hole =>
    match goals with
    | [] => none
    | g :: gs => if st == g then some gs else none
  | .cardGt => if 5 < st.known.length then some goals else none
  | .noMod4 =>
    if st.known.length == 5 && st.known.all (fun x => x.p % 4 != 1) then some goals else none
  | .emptyRange =>
    match st.rOpt with
    | some R => if R < st.L then some goals else none
    | none => none
  | .lo => if 2 * prodPow st.known < prodSigma st.known then some goals else none
  | .loR =>
    match st.rOpt with
    | some R =>
      if st.known.length < 5 && 2 * prodPow st.known * R < prodSigma st.known * (R + 1) then
        some goals
      else none
    | none => none
  | .hi =>
    if st.known.length ≤ 5 && !(st.known.length == 5 && st.known.all PEntry.exact) &&
        3 ≤ st.L && st.L % 2 == 1 && hiNum st ≤ 2 * hiDen st then
      some goals
    else none
  | .exactNe =>
    if st.known.length == 5 && st.known.all PEntry.exact &&
        prodSigma st.known != 2 * prodPow st.known then
      some goals
    else none
  | .valOverflow p =>
    match findEntry st.known p with
    | some x =>
      if x.exact && exactSigmaProd st.known % (x.p ^ (x.e + 1)) == 0 then some goals else none
    | none => none
  | .badEuler p =>
    match findEntry st.known p with
    | some x =>
      if x.exact && x.e % 2 == 1 &&
          (x.p % 4 != 1 || x.e % 4 != 1 ||
            match st.spOpt with | some sp => sp != x.p | none => false) then
        some goals
      else none
    | none => none
  | .badDiv p d q =>
    match findEntry st.known p with
    | some x =>
      if x.exact && 1 ≤ d && (x.e + 1) % d == 0 && isOddPrimeBool q &&
          geoSum x.p (d - 1) % q == 0 && knownNotDvd st q then
        some goals
      else none
    | none => none
  | .contraFactor srcP q fromSp =>
    if isOddPrimeBool q && knownNotDvd st q &&
        (if fromSp then
          match st.spOpt with | some sp => sp == srcP && (srcP + 1) % q == 0 | none => false
        else
          match findEntry st.known srcP with
          | some x => x.exact && geoSum x.p x.e % q == 0
          | none => false) then
      some goals
    else none
  | .badSingleton d =>
    match st.rOpt with
    | some R =>
      if (R == st.L || R == st.L + 1) && st.L % 2 == 1 &&
          (hasPrime st.known st.L || st.forbidden.contains st.L ||
            (1 < d && d < st.L && st.L % d == 0)) then
        some goals
      else none
    | none => none
  | .setSpecial p child =>
    match findEntry st.known p with
    | some x =>
      if x.exact && x.e % 2 == 1 &&
          (match st.spOpt with | some sp => sp == p | none => true) then
        checkChunk { st with spOpt := some p } child goals
      else none
    | none => none
  | .propFactor srcP q fromSp child =>
    if isOddPrimeBool q && !hasPrime st.known q &&
        (if fromSp then
          match st.spOpt with | some sp => sp == srcP && (srcP + 1) % q == 0 | none => false
        else
          match findEntry st.known srcP with
          | some x => x.exact && geoSum x.p x.e % q == 0
          | none => false) then
      let nextL := if q == st.L && st.L % 2 == 1 then st.L + 2 else st.L
      checkChunk
        { st with known := st.known ++ [{ p := q, e := 1, exact := false }], L := nextL, rOpt := none }
        child goals
    else none
  | .pinSingleton child =>
    match st.rOpt with
    | some R =>
      if (R == st.L || R == st.L + 1) && st.L % 2 == 1 &&
          isOddPrimeBool st.L && !hasPrime st.known st.L then
        checkChunk
          { st with
            known := st.known ++ [{ p := st.L, e := 1, exact := false }],
            L := st.L + 2,
            rOpt := none }
          child goals
      else none
    | none => none
  | .skipL d child =>
    if st.L % 2 == 1 &&
        (hasPrime st.known st.L || st.forbidden.contains st.L ||
          (1 < d && d < st.L && st.L % d == 0)) then
      checkChunk { st with L := st.L + 2 } child goals
    else none
  | .splitExp p cEx cHi =>
    match findEntry st.known p with
    | some x =>
      if !x.exact then
        match checkChunk { st with known := updateEntry st.known p x.e true } cEx goals with
        | some g1 => checkChunk { st with known := updateEntry st.known p (x.e + 1) false } cHi g1
        | none => none
      else none
    | none => none
  | .bisect mid cLe cGt =>
    if mid % 2 == 0 then
      let nextR := match st.rOpt with | none => some mid | some R => some (min R mid)
      match checkChunk { st with rOpt := nextR } cLe goals with
      | some g1 => checkChunk { st with L := max st.L (mid + 1) } cGt g1
      | none => none
    else none
  | .splitPrime q cDvd cNdvd =>
    if isOddPrimeBool q && !hasPrime st.known q then
      let nextL := if q == st.L && st.L % 2 == 1 then st.L + 2 else st.L
      match checkChunk
        { st with known := st.known ++ [{ p := q, e := 1, exact := false }], L := nextL, rOpt := none }
        cDvd goals with
      | some g1 =>
        let newFb := if st.forbidden.contains q then st.forbidden else st.forbidden ++ [q]
        checkChunk { st with L := nextL, forbidden := newFb } cNdvd g1
      | none => none
    else none

private lemma hasPrime_iff (xs : List PEntry) (q : ℕ) :
    hasPrime xs q = true ↔ q ∈ xs.map PEntry.p := by
  simp [hasPrime]

private lemma findEntry_mem {xs : List PEntry} {p : ℕ} {x : PEntry}
    (h : findEntry xs p = some x) : x ∈ xs ∧ x.p = p := by
  induction xs with
  | nil => simp [findEntry] at h
  | cons y ys ih =>
    unfold findEntry at h
    split_ifs at h with heq
    · simp only [Option.some.injEq] at h
      subst h
      simp only [beq_iff_eq] at heq
      exact ⟨List.mem_cons_self, heq⟩
    · obtain ⟨hm, hp⟩ := ih h
      exact ⟨List.mem_cons_of_mem y hm, hp⟩

private lemma updateEntry_map_p (xs : List PEntry) (p ne : ℕ) (nex : Bool) :
    (updateEntry xs p ne nex).map PEntry.p = xs.map PEntry.p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold updateEntry
    split_ifs <;> simp [ih]

private lemma mem_updateEntry {xs : List PEntry} {p ne : ℕ} {nex : Bool} {y : PEntry}
    (hy : y ∈ updateEntry xs p ne nex) :
    (y.p = p ∧ y.e = ne ∧ y.exact = nex ∧ ∃ x ∈ xs, x.p = p) ∨ (y.p ≠ p ∧ y ∈ xs) := by
  induction xs with
  | nil => simp [updateEntry] at hy
  | cons x xs ih =>
    unfold updateEntry at hy
    rcases List.mem_cons.mp hy with rfl | htail
    · by_cases hxp : x.p = p
      · simp [hxp]
      · simp [hxp]
    · rcases ih htail with ⟨hp1, hp2, hp3, x0, hx0, hx0p⟩ | ⟨hne, hmem⟩
      · exact Or.inl ⟨hp1, hp2, hp3, x0, List.mem_cons_of_mem x hx0, hx0p⟩
      · exact Or.inr ⟨hne, List.mem_cons_of_mem x hmem⟩

private lemma known_subset_primeFactors {m q_sp : ℕ} {ctx : Ctx m q_sp} {st : State}
    (hv : Valid ctx st) : (st.known.map PEntry.p).toFinset ⊆ m.primeFactors := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  obtain ⟨hpr, _, he1, hdvd, _⟩ := hv.entries_ok x hx
  have hpd : x.p ∣ m := dvd_trans (dvd_pow_self x.p (by omega)) hdvd
  exact Nat.mem_primeFactors.mpr ⟨hpr, hpd, ctx.m_pos.ne'⟩

private lemma known_length_le_five {m q_sp : ℕ} {ctx : Ctx m q_sp} {st : State}
    (hv : Valid ctx st) : st.known.length ≤ 5 := by
  have hsub := known_subset_primeFactors hv
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hv.nodup, List.length_map, ctx.m_card] at hcard
  exact hcard

private lemma known_toFinset_eq_of_len_five {m q_sp : ℕ} {ctx : Ctx m q_sp} {st : State}
    (hv : Valid ctx st) (hlen : st.known.length = 5) :
    (st.known.map PEntry.p).toFinset = m.primeFactors := by
  apply Finset.eq_of_subset_of_card_le (known_subset_primeFactors hv)
  rw [List.toFinset_card_of_nodup hv.nodup, List.length_map, hlen, ctx.m_card]

private lemma knownNotDvd_sound {m q_sp : ℕ} {ctx : Ctx m q_sp} {st : State}
    (hv : Valid ctx st) {q : ℕ} (hq : q.Prime) (hk : knownNotDvd st q = true) :
    ¬ q ∣ m := by
  unfold knownNotDvd at hk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, List.contains_iff_mem,
    decide_eq_true_eq, beq_iff_eq] at hk
  obtain ⟨hnotmem_b, hcases⟩ := hk
  have hnotmem : q ∉ st.known.map PEntry.p := fun hm => by
    rw [(hasPrime_iff st.known q).mpr hm] at hnotmem_b; simp at hnotmem_b
  intro hqd
  have hqpf : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqd, ctx.m_pos.ne'⟩
  rcases hcases with (hfb | hlt) | hlen
  · exact hv.forb_ok q hfb hqd
  · rcases hv.lower_L.2.2 q hqpf with hm | hle
    · exact hnotmem hm
    · omega
  · have heq := known_toFinset_eq_of_len_five hv hlen
    rw [← heq, List.mem_toFinset] at hqpf
    exact hnotmem hqpf

private lemma exact_entry_factorization {m : ℕ} (hm0 : m ≠ 0) {x : PEntry}
    (hpr : x.p.Prime) (hdvd : x.p ^ x.e ∣ m) (hndvd : ¬ x.p ^ (x.e + 1) ∣ m) :
    m.factorization x.p = x.e := by
  have hle : x.e ≤ m.factorization x.p := (hpr.pow_dvd_iff_le_factorization hm0).mp hdvd
  have hgt : ¬ x.e + 1 ≤ m.factorization x.p :=
    fun h => hndvd ((hpr.pow_dvd_iff_le_factorization hm0).mpr h)
  omega

private lemma prodPow_props {m : ℕ} {xs : List PEntry}
    (hnodup : (xs.map PEntry.p).Nodup)
    (hok : ∀ x ∈ xs, x.p.Prime ∧ x.p ^ x.e ∣ m) :
    (∀ p : ℕ, p.Prime → p ∣ prodPow xs → p ∈ xs.map PEntry.p) ∧
      prodPow xs ∣ m ∧
      ∑ d ∈ (prodPow xs).divisors, d = prodSigma xs := by
  induction xs with
  | nil =>
    refine ⟨?_, one_dvd m, by simp [prodPow, prodSigma]⟩
    intro p hp hd
    exfalso; exact hp.not_dvd_one hd
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hx_notmem, hnodup_xs⟩ := hnodup
    obtain ⟨hx_pr, hx_dvd⟩ := hok x List.mem_cons_self
    obtain ⟨ih_pr, ih_dvd, ih_sig⟩ := ih hnodup_xs (fun y hy => hok y (List.mem_cons_of_mem x hy))
    have hnotdvd : ¬ x.p ∣ prodPow xs := fun hd => hx_notmem (ih_pr x.p hx_pr hd)
    have hcop : Nat.Coprime (x.p ^ x.e) (prodPow xs) :=
      ((Nat.Prime.coprime_iff_not_dvd hx_pr).mpr hnotdvd).pow_left x.e
    refine ⟨?_, hcop.mul_dvd_of_dvd_of_dvd hx_dvd ih_dvd, ?_⟩
    · intro p hp hd
      rw [prodPow] at hd
      rcases hp.dvd_mul.mp hd with h1 | h2
      · have hpx : p ∣ x.p := hp.dvd_of_dvd_pow h1
        have heq : p = x.p := (Nat.prime_dvd_prime_iff_eq hp hx_pr).mp hpx
        simp [heq]
      · exact List.mem_cons_of_mem x.p (ih_pr p hp h2)
    · rw [prodPow, prodSigma, hcop.sum_divisors_mul, ih_sig,
        Nat.sum_divisors_prime_pow hx_pr, ← geoSum_eq_sum]

private lemma exactSigmaProd_dvd_finset {m : ℕ} (hm0 : m ≠ 0) {xs : List PEntry}
    (hnodup : (xs.map PEntry.p).Nodup)
    (hok : ∀ x ∈ xs, x.p.Prime ∧ x.p ^ x.e ∣ m ∧ (x.exact = true → ¬ x.p ^ (x.e + 1) ∣ m))
    {s : Finset ℕ} (hsub : ∀ x ∈ xs, x.exact = true → x.p ∈ s) :
    exactSigmaProd xs ∣ ∏ p ∈ s, geoSum p (m.factorization p) := by
  classical
  induction xs generalizing s with
  | nil => simp [exactSigmaProd]
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hx_notmem, hnodup_xs⟩ := hnodup
    have hok_xs : ∀ y ∈ xs, y.p.Prime ∧ y.p ^ y.e ∣ m ∧ (y.exact = true → ¬ y.p ^ (y.e + 1) ∣ m) :=
      fun y hy => hok y (List.mem_cons_of_mem x hy)
    unfold exactSigmaProd
    by_cases hex : x.exact = true
    · rw [if_pos hex]
      obtain ⟨hx_pr, hx_dvd, hx_nd⟩ := hok x List.mem_cons_self
      have hfac := exact_entry_factorization hm0 hx_pr hx_dvd (hx_nd hex)
      have hxp_s : x.p ∈ s := hsub x List.mem_cons_self hex
      rw [← Finset.mul_prod_erase s _ hxp_s, hfac]
      refine mul_dvd_mul_left _ (ih hnodup_xs hok_xs ?_)
      intro y hy hyex
      have hne : y.p ≠ x.p := fun heq => hx_notmem (heq ▸ List.mem_map_of_mem hy)
      exact Finset.mem_erase.mpr ⟨hne, hsub y (List.mem_cons_of_mem x hy) hyex⟩
    · rw [if_neg hex, one_mul]
      exact ih hnodup_xs hok_xs (fun y hy hyex => hsub y (List.mem_cons_of_mem x hy) hyex)

private lemma exact_entry_sigma_dvd_two_mul {m q_sp : ℕ} {ctx : Ctx m q_sp} {st : State}
    (hv : Valid ctx st) {x : PEntry} (hx : x ∈ st.known) (hex : x.exact = true) :
    geoSum x.p x.e ∣ 2 * m := by
  obtain ⟨hpr, _, he1, hdvd, hnd⟩ := hv.entries_ok x hx
  have hfac := exact_entry_factorization ctx.m_pos.ne' hpr hdvd (hnd hex)
  have hpd : x.p ∣ m := dvd_trans (dvd_pow_self x.p (by omega)) hdvd
  have hpf : x.p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hpd, ctx.m_pos.ne'⟩
  rw [← perfect_sigma_product m ctx.m_perf, ← hfac]
  exact Finset.dvd_prod_of_mem (fun p => geoSum p (m.factorization p)) hpf

private lemma odd_prod_bound (c : ℕ) (s : Finset ℕ) :
    (∀ p ∈ s, c + 1 ≤ p ∧ p % 2 = (c + 1) % 2) →
    oddRangeDen (c + 1) s.card * (∏ p ∈ s, p) ≤
      oddRangeNum (c + 1) s.card * (∏ p ∈ s, (p - 1)) := by
  induction s using Finset.induction_on_max with
  | empty => simp [oddRangeDen, oddRangeNum]
  | insert a s ha ih =>
    intro hs
    have hans : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hs' := fun p hp => hs p (mem_insert_of_mem hp)
    have ha3 := hs a (mem_insert_self a s)
    have hcard : s.card ≤ (a - (c + 1)) / 2 := by
      simpa using card_le_card_of_injOn (fun x => (x - (c + 1)) / 2)
        (t := range ((a - (c + 1)) / 2))
        (fun x hx => by have := hs' x hx; have := ha x hx; simp; omega)
        (fun x hx y hy h => by have := hs' x hx; have := hs' y hy; simp at h; omega)
    have hstep : (c + 1 + 2 * s.card - 1) * a ≤ (c + 1 + 2 * s.card) * (a - 1) := by
      obtain ⟨d, rfl⟩ : ∃ d, a = d + 1 := ⟨a - 1, by omega⟩
      have h1 : c + 1 + 2 * s.card - 1 = c + 2 * s.card := by omega
      rw [h1, Nat.add_sub_cancel]
      have h2 : c + 2 * s.card ≤ d := by omega
      nlinarith
    rw [card_insert_of_notMem hans, oddRangeDen, oddRangeNum,
      prod_insert hans, prod_insert hans]
    have hih := ih hs'
    nlinarith [Nat.mul_le_mul hih hstep]

private lemma prodPow_eq_finset_prod {m : ℕ} {xs : List PEntry}
    (hnodup : (xs.map PEntry.p).Nodup)
    (hfac : ∀ x ∈ xs, m.factorization x.p = x.e) :
    prodPow xs = ∏ p ∈ (xs.map PEntry.p).toFinset, p ^ m.factorization p := by
  classical
  induction xs with
  | nil => simp [prodPow]
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hnotmem, hnodup_xs⟩ := hnodup
    have hnot_fin : x.p ∉ (xs.map PEntry.p).toFinset := by simpa using hnotmem
    rw [prodPow, List.map_cons, List.toFinset_cons, Finset.prod_insert hnot_fin,
      hfac x List.mem_cons_self, ih hnodup_xs (fun y hy => hfac y (List.mem_cons_of_mem x hy))]

private lemma prodSigma_eq_finset_prod {m : ℕ} {xs : List PEntry}
    (hnodup : (xs.map PEntry.p).Nodup)
    (hfac : ∀ x ∈ xs, m.factorization x.p = x.e) :
    prodSigma xs = ∏ p ∈ (xs.map PEntry.p).toFinset, geoSum p (m.factorization p) := by
  classical
  induction xs with
  | nil => simp [prodSigma]
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hnotmem, hnodup_xs⟩ := hnodup
    have hnot_fin : x.p ∉ (xs.map PEntry.p).toFinset := by simpa using hnotmem
    rw [prodSigma, List.map_cons, List.toFinset_cons, Finset.prod_insert hnot_fin,
      hfac x List.mem_cons_self, ih hnodup_xs (fun y hy => hfac y (List.mem_cons_of_mem x hy))]

private lemma known_prod_bounds {m : ℕ} (hm0 : m ≠ 0) {xs : List PEntry}
    (hnodup : (xs.map PEntry.p).Nodup)
    (hok : ∀ x ∈ xs, x.p.Prime ∧ x.p % 2 = 1 ∧ 1 ≤ x.e ∧ x.p ^ x.e ∣ m ∧
      (x.exact = true → ¬ x.p ^ (x.e + 1) ∣ m)) :
    0 < knownDen xs ∧
    0 < (∏ p ∈ (xs.map PEntry.p).toFinset, geoSum p (m.factorization p)) ∧
    knownDen xs * (∏ p ∈ (xs.map PEntry.p).toFinset, geoSum p (m.factorization p)) ≤
      knownNum xs * (∏ p ∈ (xs.map PEntry.p).toFinset, p ^ m.factorization p) ∧
    ((∃ x ∈ xs, x.exact = false) →
      knownDen xs * (∏ p ∈ (xs.map PEntry.p).toFinset, geoSum p (m.factorization p)) <
        knownNum xs * (∏ p ∈ (xs.map PEntry.p).toFinset, p ^ m.factorization p)) := by
  classical
  induction xs with
  | nil => simp [knownDen, knownNum]
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hnotmem, hnodup_xs⟩ := hnodup
    have hnot_fin : x.p ∉ (xs.map PEntry.p).toFinset := by simpa using hnotmem
    obtain ⟨hpr, hodd, he1, hdvd, hnd⟩ := hok x List.mem_cons_self
    have hp3 : 3 ≤ x.p := by have := hpr.two_le; omega
    obtain ⟨hden_pos, hg_pos, hle_xs, hlt_xs⟩ :=
      ih hnodup_xs (fun y hy => hok y (List.mem_cons_of_mem x hy))
    have hgx_pos : 0 < geoSum x.p (m.factorization x.p) := geoSum_pos _ _
    have hpx_pos : 0 < x.p ^ m.factorization x.p := pow_pos hpr.pos _
    rw [List.map_cons, List.toFinset_cons, Finset.prod_insert hnot_fin, Finset.prod_insert hnot_fin,
      knownDen, knownNum]
    by_cases hex : x.exact = true
    · rw [if_pos hex, if_pos hex]
      have hfac := exact_entry_factorization hm0 hpr hdvd (hnd hex)
      have hxpe_pos : 0 < x.p ^ x.e := pow_pos hpr.pos _
      refine ⟨Nat.mul_pos hxpe_pos hden_pos, Nat.mul_pos hgx_pos hg_pos, ?_, ?_⟩
      · rw [hfac]
        have hmul := Nat.mul_le_mul_left (x.p ^ x.e * geoSum x.p x.e) hle_xs
        nlinarith
      · intro hex_f
        rcases hex_f with ⟨y, hy, hyf⟩
        rcases List.mem_cons.mp hy with rfl | hyt
        · rw [hex] at hyf; simp at hyf
        · have hstrict := hlt_xs ⟨y, hyt, hyf⟩
          rw [hfac]
          have hpos_f : 0 < x.p ^ x.e * geoSum x.p x.e := Nat.mul_pos hxpe_pos (geoSum_pos _ _)
          have hmul := Nat.mul_lt_mul_of_pos_left hstrict hpos_f
          nlinarith
    · rw [if_neg hex, if_neg hex]
      have hex_f : x.exact = false := Bool.eq_false_iff.mpr hex
      have hpm1_pos : 0 < x.p - 1 := by omega
      have hup : (x.p - 1) * geoSum x.p (m.factorization x.p) < x.p * x.p ^ m.factorization x.p :=
        geoSum_upper (by omega)
      have hstrict_all :
          (x.p - 1) * knownDen xs *
            (geoSum x.p (m.factorization x.p) *
              ∏ p ∈ (xs.map PEntry.p).toFinset, geoSum p (m.factorization p)) <
          x.p * knownNum xs *
            (x.p ^ m.factorization x.p *
              ∏ p ∈ (xs.map PEntry.p).toFinset, p ^ m.factorization p) := by
        have h1 : ((x.p - 1) * geoSum x.p (m.factorization x.p)) *
            (knownDen xs * ∏ p ∈ (xs.map PEntry.p).toFinset, geoSum p (m.factorization p)) <
            (x.p * x.p ^ m.factorization x.p) *
            (knownNum xs * ∏ p ∈ (xs.map PEntry.p).toFinset, p ^ m.factorization p) :=
          Nat.mul_lt_mul_of_lt_of_le' hup hle_xs (Nat.mul_pos hden_pos hg_pos)
        nlinarith
      exact ⟨Nat.mul_pos hpm1_pos hden_pos, Nat.mul_pos hgx_pos hg_pos,
        le_of_lt hstrict_all, fun _ => hstrict_all⟩

private lemma unknown_prod_bounds {m : ℕ} (s : Finset ℕ)
    (hs : ∀ q ∈ s, 3 ≤ q) :
    0 < (∏ q ∈ s, (q - 1)) ∧
    0 < (∏ q ∈ s, geoSum q (m.factorization q)) ∧
    (∏ q ∈ s, (q - 1)) * (∏ q ∈ s, geoSum q (m.factorization q)) ≤
      (∏ q ∈ s, q) * (∏ q ∈ s, q ^ m.factorization q) ∧
    (s.Nonempty →
      (∏ q ∈ s, (q - 1)) * (∏ q ∈ s, geoSum q (m.factorization q)) <
        (∏ q ∈ s, q) * (∏ q ∈ s, q ^ m.factorization q)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s hnot ih =>
    have hq3 : 3 ≤ q := hs q (Finset.mem_insert_self q s)
    obtain ⟨hp1, hp2, hle_s, _⟩ := ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot,
      Finset.prod_insert hnot, Finset.prod_insert hnot]
    have hup : (q - 1) * geoSum q (m.factorization q) < q * q ^ m.factorization q :=
      geoSum_upper (by omega)
    have hstrict :
        (q - 1) * (∏ r ∈ s, (r - 1)) * (geoSum q (m.factorization q) * ∏ r ∈ s, geoSum r (m.factorization r)) <
        q * (∏ r ∈ s, r) * (q ^ m.factorization q * ∏ r ∈ s, r ^ m.factorization r) := by
      have h1 : ((q - 1) * geoSum q (m.factorization q)) *
          ((∏ r ∈ s, (r - 1)) * ∏ r ∈ s, geoSum r (m.factorization r)) <
          (q * q ^ m.factorization q) *
          ((∏ r ∈ s, r) * ∏ r ∈ s, r ^ m.factorization r) :=
        Nat.mul_lt_mul_of_lt_of_le' hup hle_s (Nat.mul_pos hp1 hp2)
      nlinarith
    exact ⟨Nat.mul_pos (by omega) hp1, Nat.mul_pos (geoSum_pos _ _) hp2,
      le_of_lt hstrict, fun _ => hstrict⟩

private lemma oddRangeDen_pos (L r : ℕ) (hL : 3 ≤ L) : 0 < oddRangeDen L r := by
  induction r with
  | zero => simp [oddRangeDen]
  | succ r ih =>
    rw [oddRangeDen]
    exact Nat.mul_pos ih (by omega)

private lemma prod_primeFactors_pow_eq {m : ℕ} (hm0 : m ≠ 0) :
    (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
  rw [← Nat.prod_factorization_eq_prod_primeFactors]
  exact Nat.prod_factorization_pow_eq_self hm0

private lemma leaf_hi {m q_sp : ℕ} {ctx : Ctx m q_sp} {st : State} (hv : Valid ctx st)
    (hlen : st.known.length ≤ 5)
    (hnotfull : ¬ (st.known.length = 5 ∧ ∀ x ∈ st.known, x.exact = true))
    (hhi : hiNum st ≤ 2 * hiDen st) : False := by
  classical
  let K := (st.known.map PEntry.p).toFinset
  let U := m.primeFactors \ K
  have hsub : K ⊆ m.primeFactors := known_subset_primeFactors hv
  have hdisj : Disjoint K U := disjoint_sdiff_self_right
  have hunion : K ∪ U = m.primeFactors := Finset.union_sdiff_of_subset hsub
  have hKcard : K.card = st.known.length := by
    rw [List.toFinset_card_of_nodup hv.nodup, List.length_map]
  have hUcard : U.card = 5 - st.known.length := by
    rw [Finset.card_sdiff_of_subset hsub, hKcard, ctx.m_card]
  have hU3 : ∀ q ∈ U, 3 ≤ q := by
    intro q hq
    have hqpf : q ∈ m.primeFactors := (Finset.mem_sdiff.mp hq).1
    have hqo := ctx_prime_odd ctx hqpf
    have := (Nat.prime_of_mem_primeFactors hqpf).two_le
    omega
  obtain ⟨hk_pos1, hk_pos2, hk_le, hk_lt⟩ := known_prod_bounds ctx.m_pos.ne' hv.nodup hv.entries_ok
  obtain ⟨hu_pos1, hu_pos2, hu_le, hu_lt⟩ := unknown_prod_bounds (m := m) U hU3
  have hG_eq : (∏ p ∈ K, geoSum p (m.factorization p)) * (∏ q ∈ U, geoSum q (m.factorization q)) = 2 * m := by
    rw [← Finset.prod_union hdisj, hunion, perfect_sigma_product m ctx.m_perf]
  have hP_eq : (∏ p ∈ K, p ^ m.factorization p) * (∏ q ∈ U, q ^ m.factorization q) = m := by
    rw [← Finset.prod_union hdisj, hunion, prod_primeFactors_pow_eq ctx.m_pos.ne']
  have hstrict :
      knownDen st.known * (∏ q ∈ U, (q - 1)) * (2 * m) <
        knownNum st.known * (∏ q ∈ U, q) * m := by
    by_cases hlt5 : st.known.length < 5
    · have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
      have h1 := hu_lt hUne
      have hcomb :
          (knownDen st.known * ∏ p ∈ K, geoSum p (m.factorization p)) *
            ((∏ q ∈ U, (q - 1)) * ∏ q ∈ U, geoSum q (m.factorization q)) <
          (knownNum st.known * ∏ p ∈ K, p ^ m.factorization p) *
            ((∏ q ∈ U, q) * ∏ q ∈ U, q ^ m.factorization q) :=
        Nat.mul_lt_mul_of_le_of_lt' hk_le h1 (Nat.mul_pos hk_pos1 hk_pos2)
      have hL_id : knownDen st.known * (∏ q ∈ U, (q - 1)) * (2 * m) =
          (knownDen st.known * ∏ p ∈ K, geoSum p (m.factorization p)) *
            ((∏ q ∈ U, (q - 1)) * ∏ q ∈ U, geoSum q (m.factorization q)) := by
        rw [← hG_eq]; ring
      have hR_id : (knownNum st.known * ∏ p ∈ K, p ^ m.factorization p) *
            ((∏ q ∈ U, q) * ∏ q ∈ U, q ^ m.factorization q) =
          knownNum st.known * (∏ q ∈ U, q) * m := by
        have hmul := congrArg (fun z => knownNum st.known * (∏ q ∈ U, q) * z) hP_eq
        linarith [show (knownNum st.known * ∏ p ∈ K, p ^ m.factorization p) *
            ((∏ q ∈ U, q) * ∏ q ∈ U, q ^ m.factorization q) =
          knownNum st.known * (∏ q ∈ U, q) *
            ((∏ p ∈ K, p ^ m.factorization p) * ∏ q ∈ U, q ^ m.factorization q) by ring]
      omega
    · have hlen5 : st.known.length = 5 := by omega
      have hex_f : ∃ x ∈ st.known, x.exact = false := by
        by_contra hall
        apply hnotfull
        refine ⟨hlen5, fun x hx => ?_⟩
        by_cases hb : x.exact = true
        · exact hb
        · exfalso; exact hall ⟨x, hx, Bool.eq_false_iff.mpr hb⟩
      have h1 := hk_lt hex_f
      have hcomb :
          (knownDen st.known * ∏ p ∈ K, geoSum p (m.factorization p)) *
            ((∏ q ∈ U, (q - 1)) * ∏ q ∈ U, geoSum q (m.factorization q)) <
          (knownNum st.known * ∏ p ∈ K, p ^ m.factorization p) *
            ((∏ q ∈ U, q) * ∏ q ∈ U, q ^ m.factorization q) :=
        Nat.mul_lt_mul_of_lt_of_le' h1 hu_le (Nat.mul_pos hu_pos1 hu_pos2)
      have hL_id : knownDen st.known * (∏ q ∈ U, (q - 1)) * (2 * m) =
          (knownDen st.known * ∏ p ∈ K, geoSum p (m.factorization p)) *
            ((∏ q ∈ U, (q - 1)) * ∏ q ∈ U, geoSum q (m.factorization q)) := by
        rw [← hG_eq]; ring
      have hR_id : (knownNum st.known * ∏ p ∈ K, p ^ m.factorization p) *
            ((∏ q ∈ U, q) * ∏ q ∈ U, q ^ m.factorization q) =
          knownNum st.known * (∏ q ∈ U, q) * m := by
        have hmul := congrArg (fun z => knownNum st.known * (∏ q ∈ U, q) * z) hP_eq
        linarith [show (knownNum st.known * ∏ p ∈ K, p ^ m.factorization p) *
            ((∏ q ∈ U, q) * ∏ q ∈ U, q ^ m.factorization q) =
          knownNum st.known * (∏ q ∈ U, q) *
            ((∏ p ∈ K, p ^ m.factorization p) * ∏ q ∈ U, q ^ m.factorization q) by ring]
      omega
  have hodd_U : ∀ q ∈ U, (st.L - 1) + 1 ≤ q ∧ q % 2 = ((st.L - 1) + 1) % 2 := by
    intro q hq
    obtain ⟨hqpf, hqnotK⟩ := Finset.mem_sdiff.mp hq
    have hnotL : q ∉ st.known.map PEntry.p := by simpa [K] using hqnotK
    have hL_le : st.L ≤ q := (hv.lower_L.2.2 q hqpf).resolve_left hnotL
    have hqo := ctx_prime_odd ctx hqpf
    have hL1 : (st.L - 1) + 1 = st.L := by have := hv.lower_L.2.1; omega
    rw [hL1, hv.lower_L.1]
    exact ⟨hL_le, hqo⟩
  have hodd_bd := odd_prod_bound (st.L - 1) U hodd_U
  have hL1 : (st.L - 1) + 1 = st.L := by have := hv.lower_L.2.1; omega
  rw [hL1, hUcard] at hodd_bd
  have hden_r_pos : 0 < oddRangeDen st.L (5 - st.known.length) :=
    oddRangeDen_pos st.L _ hv.lower_L.2.1
  unfold hiNum hiDen at hhi
  have hcalc := calc
    oddRangeDen st.L (5 - st.known.length) * (knownDen st.known * (∏ q ∈ U, (q - 1)) * (2 * m))
        < oddRangeDen st.L (5 - st.known.length) * (knownNum st.known * (∏ q ∈ U, q) * m) :=
          Nat.mul_lt_mul_of_pos_left hstrict hden_r_pos
    _ = (knownNum st.known * m) * (oddRangeDen st.L (5 - st.known.length) * ∏ q ∈ U, q) := by ring
    _ ≤ (knownNum st.known * m) * (oddRangeNum st.L (5 - st.known.length) * ∏ q ∈ U, (q - 1)) :=
          Nat.mul_le_mul_left _ hodd_bd
    _ = (knownNum st.known * oddRangeNum st.L (5 - st.known.length)) * ((∏ q ∈ U, (q - 1)) * m) := by ring
    _ ≤ (2 * (knownDen st.known * oddRangeDen st.L (5 - st.known.length))) * ((∏ q ∈ U, (q - 1)) * m) :=
          Nat.mul_le_mul_right _ hhi
    _ = oddRangeDen st.L (5 - st.known.length) * (knownDen st.known * (∏ q ∈ U, (q - 1)) * (2 * m)) := by ring
  exact lt_irrefl _ hcalc

private lemma leaf_lo {m q_sp : ℕ} {ctx : Ctx m q_sp} {st : State} (hv : Valid ctx st)
    (hlo : 2 * prodPow st.known < prodSigma st.known) : False := by
  obtain ⟨_, hdvd, hsig⟩ := prodPow_props hv.nodup (fun x hx => ⟨(hv.entries_ok x hx).1, (hv.entries_ok x hx).2.2.2.1⟩)
  have h2m := (Nat.perfect_iff_sum_divisors_eq_two_mul ctx.m_pos).mp ctx.m_perf
  have hab := abundancy_mono (prodPow st.known) m hdvd ctx.m_pos
  rw [hsig, h2m] at hab
  have hm := ctx.m_pos
  nlinarith

private lemma leaf_loR {m q_sp : ℕ} {ctx : Ctx m q_sp} {st : State} (hv : Valid ctx st)
    {R : ℕ} (hR : st.rOpt = some R)
    (hloR : 2 * prodPow st.known * R < prodSigma st.known * (R + 1)) : False := by
  have hup := hv.upper_R
  rw [hR] at hup
  obtain ⟨q, hqpf, hqnot, hqle⟩ := hup
  have hqpr : q.Prime := Nat.prime_of_mem_primeFactors hqpf
  have hqdvd : q ∣ m := Nat.dvd_of_mem_primeFactors hqpf
  obtain ⟨hpr_D, hD_dvd, hD_sig⟩ :=
    prodPow_props hv.nodup (fun x hx => ⟨(hv.entries_ok x hx).1, (hv.entries_ok x hx).2.2.2.1⟩)
  have hnot_qD : ¬ q ∣ prodPow st.known := fun hd => hqnot (hpr_D q hqpr hd)
  have hcop : Nat.Coprime (prodPow st.known) q :=
    ((Nat.Prime.coprime_iff_not_dvd hqpr).mpr hnot_qD).symm
  have hDq_dvd : prodPow st.known * q ∣ m := hcop.mul_dvd_of_dvd_of_dvd hD_dvd hqdvd
  have hSq : ∑ d ∈ q.divisors, d = q + 1 := by
    rw [Nat.Prime.divisors hqpr, Finset.sum_pair hqpr.one_lt.ne]
    ring
  have hDq_sig : ∑ d ∈ (prodPow st.known * q).divisors, d = prodSigma st.known * (q + 1) := by
    rw [hcop.sum_divisors_mul, hD_sig, hSq]
  have hab := abundancy_mono (prodPow st.known * q) m hDq_dvd ctx.m_pos
  have h2m := (Nat.perfect_iff_sum_divisors_eq_two_mul ctx.m_pos).mp ctx.m_perf
  rw [hDq_sig, h2m] at hab
  have hq_pos := hqpr.pos
  have hm_pos := ctx.m_pos
  have h1 : prodSigma st.known * (q + 1) ≤ 2 * (prodPow st.known * q) := by nlinarith
  nlinarith

private lemma leaf_exactNe {m q_sp : ℕ} {ctx : Ctx m q_sp} {st : State} (hv : Valid ctx st)
    (hlen : st.known.length = 5) (hall : ∀ x ∈ st.known, x.exact = true)
    (hne : prodSigma st.known ≠ 2 * prodPow st.known) : False := by
  have hfac : ∀ x ∈ st.known, m.factorization x.p = x.e := fun x hx =>
    exact_entry_factorization ctx.m_pos.ne' (hv.entries_ok x hx).1
      (hv.entries_ok x hx).2.2.2.1 ((hv.entries_ok x hx).2.2.2.2 (hall x hx))
  have hfin := known_toFinset_eq_of_len_five hv hlen
  have hP := prodPow_eq_finset_prod (m := m) hv.nodup hfac
  have hS := prodSigma_eq_finset_prod (m := m) hv.nodup hfac
  rw [hfin, prod_primeFactors_pow_eq ctx.m_pos.ne'] at hP
  rw [hfin, perfect_sigma_product m ctx.m_perf] at hS
  omega

private lemma leaf_valOverflow {m q_sp : ℕ} {ctx : Ctx m q_sp} {st : State} (hv : Valid ctx st)
    {x : PEntry} (hx : x ∈ st.known) (hex : x.exact = true)
    (hdiv0 : exactSigmaProd st.known % (x.p ^ (x.e + 1)) = 0) : False := by
  have hd1 : x.p ^ (x.e + 1) ∣ exactSigmaProd st.known := Nat.dvd_of_mod_eq_zero hdiv0
  have hd2 : exactSigmaProd st.known ∣ 2 * m := by
    rw [← perfect_sigma_product m ctx.m_perf]
    refine exactSigmaProd_dvd_finset ctx.m_pos.ne' hv.nodup
      (fun y hy => ⟨(hv.entries_ok y hy).1, (hv.entries_ok y hy).2.2.2.1, (hv.entries_ok y hy).2.2.2.2⟩) ?_
    intro y hy _
    exact known_subset_primeFactors hv (List.mem_toFinset.mpr (List.mem_map_of_mem hy))
  obtain ⟨hpr, hodd, _, _, hnd⟩ := hv.entries_ok x hx
  have hcop2 : Nat.Coprime (x.p ^ (x.e + 1)) 2 := by
    refine ((Nat.Prime.coprime_iff_not_dvd hpr).mpr ?_).pow_left _
    intro h2
    have hle : x.p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
    have hp2 := hpr.two_le
    omega
  exact hnd hex (hcop2.dvd_of_dvd_mul_left (dvd_trans hd1 hd2))

private lemma exact_odd_eq_qsp {m q_sp : ℕ} {ctx : Ctx m q_sp} {st : State} (hv : Valid ctx st)
    {x : PEntry} (hx : x ∈ st.known) (hex : x.exact = true) (hodd : x.e % 2 = 1) :
    x.p = q_sp ∧ x.e = m.factorization q_sp := by
  obtain ⟨hpr, _, he1, hdvd, hnd⟩ := hv.entries_ok x hx
  have hfac := exact_entry_factorization ctx.m_pos.ne' hpr hdvd (hnd hex)
  have hpf : x.p ∈ m.primeFactors :=
    known_subset_primeFactors hv (List.mem_toFinset.mpr (List.mem_map_of_mem hx))
  by_contra hbad
  have hpne : x.p ≠ q_sp := fun heq => hbad ⟨heq, by rw [← heq, hfac]⟩
  have hev := ctx.other_even x.p hpf hpne
  omega

private lemma singleton_eq_L {m q_sp : ℕ} {ctx : Ctx m q_sp} {st : State} (hv : Valid ctx st)
    {R : ℕ} (hR : st.rOpt = some R) (hRL : R = st.L ∨ R = st.L + 1) :
    st.L ∈ m.primeFactors ∧ st.L ∉ st.known.map PEntry.p := by
  have hup := hv.upper_R
  rw [hR] at hup
  obtain ⟨q, hqpf, hqnot, hqle⟩ := hup
  have hLle : st.L ≤ q := (hv.lower_L.2.2 q hqpf).resolve_left hqnot
  have hqo := ctx_prime_odd ctx hqpf
  have hLo := hv.lower_L.1
  have hqeq : q = st.L := by omega
  subst hqeq
  exact ⟨hqpf, hqnot⟩

private lemma insert_known_valid {m q_sp : ℕ} {ctx : Ctx m q_sp} {st : State} (hv : Valid ctx st)
    {q : ℕ} (hqpr : q.Prime) (hqodd : q % 2 = 1) (hqnot : q ∉ st.known.map PEntry.p)
    (hqdvd : q ∣ m) :
    let nextL := if q = st.L then st.L + 2 else st.L
    Valid ctx { st with
      known := st.known ++ [{ p := q, e := 1, exact := false }],
      L := nextL,
      rOpt := none } := by
  have hLo := hv.lower_L.1
  have hL3 := hv.lower_L.2.1
  refine
    { nodup := by
        rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hv.nodup, List.nodup_singleton q, ?_⟩
        intro a ha b hb heq
        simp only [List.mem_singleton] at hb
        subst hb; subst heq
        exact hqnot ha
      entries_ok := by
        intro y hy
        rw [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact hv.entries_ok y hy
        · exact ⟨hqpr, hqodd, le_rfl, by simpa using hqdvd, fun h => by simp at h⟩
      lower_L := by
        dsimp
        split_ifs with heq
        · refine ⟨by omega, by omega, fun r hr => ?_⟩
          rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
          rcases hv.lower_L.2.2 r hr with hm | hle
          · exact Or.inl (Or.inl hm)
          · by_cases hrq : r = q
            · exact Or.inl (Or.inr hrq)
            · have hro := ctx_prime_odd ctx hr
              exact Or.inr (by omega)
        · refine ⟨hLo, hL3, fun r hr => ?_⟩
          rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
          rcases hv.lower_L.2.2 r hr with hm | hle
          · exact Or.inl (Or.inl hm)
          · exact Or.inr hle
      upper_R := trivial
      forb_ok := hv.forb_ok
      sp_ok := hv.sp_ok }

private def AllInvalid {m q_sp : ℕ} (ctx : Ctx m q_sp) (gs : List State) : Prop :=
  ∀ g ∈ gs, ¬ Valid ctx g

private lemma checkChunk_sound {m q_sp : ℕ} (ctx : Ctx m q_sp) {st : State} {c : Cert}
    {goals rem : List State} (hok : checkChunk st c goals = some rem)
    (hgoals : AllInvalid ctx goals) :
    ¬ Valid ctx st ∧ AllInvalid ctx rem := by
  induction c generalizing st goals rem with
  | hole =>
    unfold checkChunk at hok
    cases goals with
    | nil => simp at hok
    | cons g gs =>
      simp only at hok
      split_ifs at hok with heq
      simp only [Option.some.injEq] at hok
      subst hok
      simp only [beq_iff_eq] at heq
      subst heq
      exact ⟨hgoals st List.mem_cons_self, fun y hy => hgoals y (List.mem_cons_of_mem st hy)⟩
  | cardGt =>
    unfold checkChunk at hok
    split_ifs at hok with hc
    simp only [Option.some.injEq] at hok; subst hok
    exact ⟨fun hv => by have := known_length_le_five hv; omega, hgoals⟩
  | noMod4 =>
    unfold checkChunk at hok
    split_ifs at hok with hc
    simp only [Option.some.injEq] at hok; subst hok
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at hc
    refine ⟨fun hv => ?_, hgoals⟩
    have hfin := known_toFinset_eq_of_len_five hv hc.1
    have hq_in : q_sp ∈ st.known.map PEntry.p := by
      have := ctx.q_mem; rw [← hfin, List.mem_toFinset] at this; exact this
    obtain ⟨x, hx, hxp⟩ := List.mem_map.mp hq_in
    exact hc.2 x hx (by rw [hxp]; exact ctx.q_mod4)
  | emptyRange =>
    unfold checkChunk at hok
    cases hR : st.rOpt with
    | none => simp [hR] at hok
    | some R =>
      simp only [hR] at hok
      split_ifs at hok with hlt
      simp only [Option.some.injEq] at hok; subst hok
      refine ⟨fun hv => ?_, hgoals⟩
      have hup := hv.upper_R; rw [hR] at hup
      obtain ⟨q, hqpf, hqnot, hqle⟩ := hup
      have hLle := (hv.lower_L.2.2 q hqpf).resolve_left hqnot
      omega
  | lo =>
    unfold checkChunk at hok
    split_ifs at hok with hc
    simp only [Option.some.injEq] at hok; subst hok
    exact ⟨fun hv => leaf_lo hv hc, hgoals⟩
  | loR =>
    unfold checkChunk at hok
    cases hR : st.rOpt with
    | none => simp [hR] at hok
    | some R =>
      simp only [hR] at hok
      split_ifs at hok with hc
      simp only [Option.some.injEq] at hok; subst hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨fun hv => leaf_loR hv hR hc.2, hgoals⟩
  | hi =>
    unfold checkChunk at hok
    split_ifs at hok with hc
    simp only [Option.some.injEq] at hok; subst hok
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hc
    refine ⟨fun hv => leaf_hi hv hc.1.1.1.1 ?_ hc.2, hgoals⟩
    rintro ⟨h5, hall⟩
    have htrue : (st.known.length == 5 && st.known.all PEntry.exact) = true := by
      rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      exact ⟨h5, hall⟩
    rw [htrue] at hc
    exact Bool.false_ne_true hc.1.1.1.2.symm
  | exactNe =>
    unfold checkChunk at hok
    split_ifs at hok with hc
    simp only [Option.some.injEq] at hok; subst hok
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at hc
    exact ⟨fun hv => leaf_exactNe hv hc.1.1 hc.1.2 hc.2, hgoals⟩
  | valOverflow p =>
    unfold checkChunk at hok
    cases hf : findEntry st.known p with
    | none => simp [hf] at hok
    | some x =>
      simp only [hf] at hok
      split_ifs at hok with hc
      simp only [Option.some.injEq] at hok; subst hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨fun hv => leaf_valOverflow hv (findEntry_mem hf).1 hc.1 hc.2, hgoals⟩
  | badEuler p =>
    unfold checkChunk at hok
    cases hf : findEntry st.known p with
    | none => simp [hf] at hok
    | some x =>
      simp only [hf] at hok
      split_ifs at hok with hc
      simp only [Option.some.injEq] at hok; subst hok
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hc
      refine ⟨fun hv => ?_, hgoals⟩
      obtain ⟨hx_eq, hxe_eq⟩ := exact_odd_eq_qsp hv (findEntry_mem hf).1 hc.1.1 hc.1.2
      rcases hc.2 with (h1 | h2) | h3
      · exact h1 (hx_eq ▸ ctx.q_mod4)
      · exact h2 (hxe_eq ▸ ctx.sp_exp_mod4)
      · cases hsp : st.spOpt with
        | none => simp [hsp] at h3
        | some sp =>
          simp only [hsp, bne_iff_ne] at h3
          have hsp_eq := hv.sp_ok; rw [hsp] at hsp_eq
          exact h3 (by rw [hsp_eq, hx_eq])
  | badDiv p d q =>
    unfold checkChunk at hok
    cases hf : findEntry st.known p with
    | none => simp [hf] at hok
    | some x =>
      simp only [hf] at hok
      split_ifs at hok with hc
      simp only [Option.some.injEq] at hok; subst hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨⟨hex, hd1⟩, hmod_d⟩, hqp_b⟩, hmod_q⟩, hnotd⟩ := hc
      obtain ⟨hqpr, hqo⟩ := isOddPrimeBool_sound hqp_b
      refine ⟨fun hv => ?_, hgoals⟩
      have hsig_dvd := exact_entry_sigma_dvd_two_mul hv (findEntry_mem hf).1 hex
      have hgd := geoSum_dvd_of_dvd (p := x.p) hd1 (Nat.dvd_of_mod_eq_zero hmod_d)
      have hq_dvd2m : q ∣ 2 * m := dvd_trans (Nat.dvd_of_mod_eq_zero hmod_q) (dvd_trans hgd hsig_dvd)
      exact knownNotDvd_sound hv hqpr hnotd (odd_dvd_of_dvd_two_mul hqpr hqo hq_dvd2m)
  | contraFactor srcP q fromSp =>
    unfold checkChunk at hok
    by_cases hc : (isOddPrimeBool q && knownNotDvd st q &&
        (if fromSp then
          match st.spOpt with | some sp => sp == srcP && (srcP + 1) % q == 0 | none => false
        else
          match findEntry st.known srcP with
          | some x => x.exact && geoSum x.p x.e % q == 0
          | none => false)) = true
    · simp only [hc, ite_true, Option.some.injEq] at hok
      subst hok
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hqp_b, hnotd⟩, hsrc⟩ := hc
      obtain ⟨hqpr, hqo⟩ := isOddPrimeBool_sound hqp_b
      refine ⟨fun hv => ?_, hgoals⟩
      have hq_dvd2m : q ∣ 2 * m := by
        cases fromSp with
        | true =>
          dsimp at hsrc
          cases hsp : st.spOpt with
          | none => simp [hsp] at hsrc
          | some sp =>
            simp only [hsp, Bool.and_eq_true, beq_iff_eq] at hsrc
            have hsp_eq := hv.sp_ok; rw [hsp] at hsp_eq
            have hsrc_eq : srcP = q_sp := by rw [← hsrc.1, hsp_eq]
            exact dvd_trans (Nat.dvd_of_mod_eq_zero hsrc.2) (hsrc_eq ▸ ctx.q_plus1_dvd)
        | false =>
          dsimp at hsrc
          cases hf : findEntry st.known srcP with
          | none => simp [hf] at hsrc
          | some x =>
            simp only [hf, Bool.and_eq_true, beq_iff_eq] at hsrc
            exact dvd_trans (Nat.dvd_of_mod_eq_zero hsrc.2)
              (exact_entry_sigma_dvd_two_mul hv (findEntry_mem hf).1 hsrc.1)
      exact knownNotDvd_sound hv hqpr hnotd (odd_dvd_of_dvd_two_mul hqpr hqo hq_dvd2m)
    · simp [hc] at hok
  | badSingleton d =>
    unfold checkChunk at hok
    cases hR : st.rOpt with
    | none => simp [hR] at hok
    | some R =>
      simp only [hR] at hok
      split_ifs at hok with hc
      simp only [Option.some.injEq] at hok; subst hok
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at hc
      obtain ⟨⟨hRL, _⟩, hbad⟩ := hc
      refine ⟨fun hv => ?_, hgoals⟩
      obtain ⟨hLpf, hLnot⟩ := singleton_eq_L hv hR hRL
      rcases hbad with (hhas | hfb) | ⟨⟨hd1, hdlt⟩, hdmod⟩
      · exact hLnot ((hasPrime_iff st.known st.L).mp hhas)
      · exact hv.forb_ok st.L hfb (Nat.dvd_of_mem_primeFactors hLpf)
      · have hLpr := Nat.prime_of_mem_primeFactors hLpf
        rcases hLpr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdmod) with hd_eq | hd_eq <;> omega
  | setSpecial p child ih =>
    unfold checkChunk at hok
    cases hf : findEntry st.known p with
    | none => simp [hf] at hok
    | some x =>
      simp only [hf] at hok
      split_ifs at hok with hc
      obtain ⟨hnot_next, hrem⟩ := ih hok hgoals
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      refine ⟨fun hv => hnot_next ?_, hrem⟩
      obtain ⟨hxp, _⟩ := findEntry_mem hf
      obtain ⟨hx_qsp, _⟩ := exact_odd_eq_qsp hv hxp hc.1.1 hc.1.2
      exact
        { nodup := hv.nodup
          entries_ok := hv.entries_ok
          lower_L := hv.lower_L
          upper_R := hv.upper_R
          forb_ok := hv.forb_ok
          sp_ok := by dsimp; rw [← (findEntry_mem hf).2]; exact hx_qsp }
  | propFactor srcP q fromSp child ih =>
    unfold checkChunk at hok
    by_cases hc : (isOddPrimeBool q && !hasPrime st.known q &&
        (if fromSp then
          match st.spOpt with | some sp => sp == srcP && (srcP + 1) % q == 0 | none => false
        else
          match findEntry st.known srcP with
          | some x => x.exact && geoSum x.p x.e % q == 0
          | none => false)) = true
    · simp only [hc, ite_true] at hok
      obtain ⟨hnot_next, hrem⟩ := ih hok hgoals
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨⟨hqp_b, hnothas⟩, hsrc⟩ := hc
      obtain ⟨hqpr, hqo⟩ := isOddPrimeBool_sound hqp_b
      refine ⟨fun hv => hnot_next ?_, hrem⟩
      have hqnot : q ∉ st.known.map PEntry.p := fun hm => by
        rw [(hasPrime_iff st.known q).mpr hm] at hnothas; simp at hnothas
      have hq_dvd2m : q ∣ 2 * m := by
        cases fromSp with
        | true =>
          dsimp at hsrc
          cases hsp : st.spOpt with
          | none => simp [hsp] at hsrc
          | some sp =>
            simp only [hsp, Bool.and_eq_true, beq_iff_eq] at hsrc
            have hsp_eq := hv.sp_ok; rw [hsp] at hsp_eq
            have hsrc_eq : srcP = q_sp := by rw [← hsrc.1, hsp_eq]
            exact dvd_trans (Nat.dvd_of_mod_eq_zero hsrc.2) (hsrc_eq ▸ ctx.q_plus1_dvd)
        | false =>
          dsimp at hsrc
          cases hf : findEntry st.known srcP with
          | none => simp [hf] at hsrc
          | some x =>
            simp only [hf, Bool.and_eq_true, beq_iff_eq] at hsrc
            exact dvd_trans (Nat.dvd_of_mod_eq_zero hsrc.2)
              (exact_entry_sigma_dvd_two_mul hv (findEntry_mem hf).1 hsrc.1)
      have hqdvd : q ∣ m := odd_dvd_of_dvd_two_mul hqpr hqo hq_dvd2m
      have hval := insert_known_valid hv hqpr hqo hqnot hqdvd
      simpa [hv.lower_L.1] using hval
    · simp [hc] at hok
  | pinSingleton child ih =>
    unfold checkChunk at hok
    cases hR : st.rOpt with
    | none => simp [hR] at hok
    | some R =>
      simp only [hR] at hok
      split_ifs at hok with hc
      obtain ⟨hnot_next, hrem⟩ := ih hok hgoals
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      obtain ⟨⟨⟨hRL, _⟩, hLp_b⟩, hnothas⟩ := hc
      obtain ⟨hLpr, hLo⟩ := isOddPrimeBool_sound hLp_b
      refine ⟨fun hv => hnot_next ?_, hrem⟩
      obtain ⟨hLpf, hLnot⟩ := singleton_eq_L hv hR hRL
      have hval := insert_known_valid hv hLpr hLo hLnot (Nat.dvd_of_mem_primeFactors hLpf)
      simpa using hval
  | skipL d child ih =>
    unfold checkChunk at hok
    split_ifs at hok with hc
    obtain ⟨hnot_next, hrem⟩ := ih hok hgoals
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at hc
    obtain ⟨_, hreason⟩ := hc
    refine ⟨fun hv => hnot_next ?_, hrem⟩
    refine
      { nodup := hv.nodup
        entries_ok := hv.entries_ok
        lower_L := by
          dsimp
          refine ⟨by have := hv.lower_L.1; omega, by have := hv.lower_L.2.1; omega, fun r hr => ?_⟩
          rcases hv.lower_L.2.2 r hr with hm | hle
          · exact Or.inl hm
          · by_cases heq : r = st.L
            · rcases hreason with (hhas | hfb) | ⟨⟨hd1, hdlt⟩, hdmod⟩
              · rw [heq]; exact Or.inl ((hasPrime_iff st.known st.L).mp hhas)
              · exfalso; rw [heq] at hr; exact hv.forb_ok st.L hfb (Nat.dvd_of_mem_primeFactors hr)
              · exfalso
                rw [heq] at hr
                have hrp := Nat.prime_of_mem_primeFactors hr
                rcases hrp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdmod) with hd_eq | hd_eq <;> omega
            · have hro := ctx_prime_odd ctx hr
              have hLo := hv.lower_L.1
              exact Or.inr (by omega)
        upper_R := hv.upper_R
        forb_ok := hv.forb_ok
        sp_ok := hv.sp_ok }
  | splitExp p cEx cHi ihEx ihHi =>
    unfold checkChunk at hok
    cases hf : findEntry st.known p with
    | none => simp [hf] at hok
    | some x =>
      simp only [hf] at hok
      split_ifs at hok with hnotex
      cases h1 : checkChunk { st with known := updateEntry st.known p x.e true } cEx goals with
      | none => simp [h1] at hok
      | some g1 =>
        simp only [h1] at hok
        obtain ⟨hnot1, hg1⟩ := ihEx h1 hgoals
        obtain ⟨hnot2, hrem⟩ := ihHi hok hg1
        refine ⟨fun hv => ?_, hrem⟩
        obtain ⟨hxin, hxp_eq⟩ := findEntry_mem hf
        obtain ⟨hxpr, hxodd, hxe1, hxdvd, _⟩ := hv.entries_ok x hxin
        by_cases hdnext : x.p ^ (x.e + 1) ∣ m
        · apply hnot2
          refine
            { nodup := by rw [updateEntry_map_p]; exact hv.nodup
              entries_ok := by
                intro y hy
                rcases mem_updateEntry hy with ⟨hyp, hye, hyex, _⟩ | ⟨_, hymem⟩
                · rw [hyp, hye, hyex, ← hxp_eq]
                  exact ⟨hxpr, hxodd, by omega, hdnext, fun h => by simp at h⟩
                · exact hv.entries_ok y hymem
              lower_L := by rw [updateEntry_map_p]; exact hv.lower_L
              upper_R := by dsimp; rw [updateEntry_map_p]; exact hv.upper_R
              forb_ok := hv.forb_ok
              sp_ok := hv.sp_ok }
        · apply hnot1
          refine
            { nodup := by rw [updateEntry_map_p]; exact hv.nodup
              entries_ok := by
                intro y hy
                rcases mem_updateEntry hy with ⟨hyp, hye, hyex, _⟩ | ⟨_, hymem⟩
                · rw [hyp, hye, hyex, ← hxp_eq]
                  exact ⟨hxpr, hxodd, hxe1, hxdvd, fun _ => hdnext⟩
                · exact hv.entries_ok y hymem
              lower_L := by rw [updateEntry_map_p]; exact hv.lower_L
              upper_R := by dsimp; rw [updateEntry_map_p]; exact hv.upper_R
              forb_ok := hv.forb_ok
              sp_ok := hv.sp_ok }
  | bisect mid cLe cGt ihLe ihGt =>
    unfold checkChunk at hok
    split_ifs at hok with hmid
    simp only [beq_iff_eq] at hmid
    let nextR := match st.rOpt with | none => some mid | some R => some (min R mid)
    cases h1 : checkChunk { st with rOpt := nextR } cLe goals with
    | none => simp [nextR, h1] at hok
    | some g1 =>
      simp only [nextR, h1] at hok
      obtain ⟨hnot1, hg1⟩ := ihLe h1 hgoals
      obtain ⟨hnot2, hrem⟩ := ihGt hok hg1
      refine ⟨fun hv => ?_, hrem⟩
      by_cases hex_q : ∃ q ∈ m.primeFactors, q ∉ st.known.map PEntry.p ∧ q ≤ mid
      · apply hnot1
        refine
          { nodup := hv.nodup
            entries_ok := hv.entries_ok
            lower_L := hv.lower_L
            upper_R := by
              dsimp [nextR]
              cases hR : st.rOpt with
              | none => exact hex_q
              | some R =>
                have hup := hv.upper_R; rw [hR] at hup
                obtain ⟨q1, hq1pf, hq1not, hq1le⟩ := hup
                obtain ⟨q2, hq2pf, hq2not, hq2le⟩ := hex_q
                by_cases hcmp : R ≤ mid
                · exact ⟨q1, hq1pf, hq1not, le_min hq1le (le_trans hq1le hcmp)⟩
                · exact ⟨q2, hq2pf, hq2not, le_min (by omega) hq2le⟩
            forb_ok := hv.forb_ok
            sp_ok := hv.sp_ok }
      · apply hnot2
        refine
          { nodup := hv.nodup
            entries_ok := hv.entries_ok
            lower_L := by
              dsimp
              refine ⟨?_, ?_, fun r hr => ?_⟩
              · by_cases hcmp : st.L ≤ mid + 1
                · rw [max_eq_right hcmp]; omega
                · rw [max_eq_left (by omega)]; exact hv.lower_L.1
              · have := hv.lower_L.2.1; omega
              · rcases hv.lower_L.2.2 r hr with hm | hle
                · exact Or.inl hm
                · by_cases hrm : r ≤ mid
                  · by_cases hin : r ∈ st.known.map PEntry.p
                    · exact Or.inl hin
                    · exfalso; exact hex_q ⟨r, hr, hin, hrm⟩
                  · exact Or.inr (max_le hle (by omega))
            upper_R := hv.upper_R
            forb_ok := hv.forb_ok
            sp_ok := hv.sp_ok }
  | splitPrime q cDvd cNdvd ihDvd ihNdvd =>
    unfold checkChunk at hok
    by_cases hc : (isOddPrimeBool q && !hasPrime st.known q) = true
    · simp only [hc, ite_true] at hok
      have hc' := hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc'
      obtain ⟨hqp_b, hnothas⟩ := hc'
      obtain ⟨hqpr, hqo⟩ := isOddPrimeBool_sound hqp_b
      let nextL := if q == st.L && st.L % 2 == 1 then st.L + 2 else st.L
      change (match checkChunk
          { st with known := st.known ++ [{ p := q, e := 1, exact := false }], L := nextL, rOpt := none }
          cDvd goals with
        | some g1 =>
          let newFb := if st.forbidden.contains q then st.forbidden else st.forbidden ++ [q]
          checkChunk { st with L := nextL, forbidden := newFb } cNdvd g1
        | none => none) = some rem at hok
      cases h1 : checkChunk
          { st with known := st.known ++ [{ p := q, e := 1, exact := false }], L := nextL, rOpt := none }
          cDvd goals with
      | none => simp [h1] at hok
      | some g1 =>
        simp only [h1] at hok
        obtain ⟨hnot1, hg1⟩ := ihDvd h1 hgoals
        obtain ⟨hnot2, hrem⟩ := ihNdvd hok hg1
        refine ⟨fun hv => ?_, hrem⟩
        have hqnot : q ∉ st.known.map PEntry.p := fun hm => by
          rw [(hasPrime_iff st.known q).mpr hm] at hnothas; simp at hnothas
        have hL_eq : nextL = (if q = st.L then st.L + 2 else st.L) := by
          dsimp [nextL]; simp [hv.lower_L.1]
        by_cases hqd : q ∣ m
        · apply hnot1
          have hval := insert_known_valid hv hqpr hqo hqnot hqd
          simpa [hL_eq] using hval
        · apply hnot2
          refine
            { nodup := hv.nodup
              entries_ok := hv.entries_ok
              lower_L := by
                dsimp
                rw [hL_eq]
                split_ifs with heq
                · refine ⟨by have := hv.lower_L.1; omega, by have := hv.lower_L.2.1; omega, fun r hr => ?_⟩
                  rcases hv.lower_L.2.2 r hr with hm | hle
                  · exact Or.inl hm
                  · by_cases hrq : r = q
                    · exfalso; exact hqd (hrq ▸ Nat.dvd_of_mem_primeFactors hr)
                    · have hro := ctx_prime_odd ctx hr
                      have hLo := hv.lower_L.1
                      exact Or.inr (by omega)
                · exact hv.lower_L
              upper_R := hv.upper_R
              forb_ok := by
                dsimp
                split_ifs with hcont
                · exact hv.forb_ok
                · intro r hr
                  rw [List.mem_append, List.mem_singleton] at hr
                  rcases hr with hr | rfl
                  · exact hv.forb_ok r hr
                  · exact hqd
              sp_ok := hv.sp_ok }
    · simp [hc] at hok

private lemma allInvalid_nil {m q_sp : ℕ} (ctx : Ctx m q_sp) : AllInvalid ctx [] := by
  intro g hg; simp at hg

private lemma allInvalid_cons {m q_sp : ℕ} {ctx : Ctx m q_sp} {g : State} {gs : List State}
    (hg : ¬ Valid ctx g) (hgs : AllInvalid ctx gs) : AllInvalid ctx (g :: gs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | htail
  · exact hg
  · exact hgs y htail

private lemma close_chunk {m q_sp : ℕ} (ctx : Ctx m q_sp) {st : State} {c : Cert}
    {goals : List State} (hok : checkChunk st c goals = some [])
    (hgoals : AllInvalid ctx goals) : ¬ Valid ctx st :=
  (checkChunk_sound ctx hok hgoals).1

private abbrev a0 {m q_sp : ℕ} (ctx : Ctx m q_sp) := allInvalid_nil ctx
private abbrev a1 {m q_sp : ℕ} {ctx : Ctx m q_sp} {g : State} {gs : List State} :=
  @allInvalid_cons m q_sp ctx g gs
private abbrev cc {m q_sp : ℕ} (ctx : Ctx m q_sp) {st : State} {c : Cert} {goals : List State} :=
  @close_chunk m q_sp ctx st c goals
private abbrev ck := checkChunk
private abbrev G (s : State) (c : Cert) (g : List State) : Prop := checkChunk s c g = some []
private abbrev V {m q : ℕ} (h : Ctx m q) (s : State) : Prop := ¬ Valid h s
private abbrev T := true
private abbrev F := false
private abbrev S := @Option.some ℕ
private abbrev N : Option ℕ := none

private abbrev Cert.z := Cert.hole
private abbrev Cert.c := Cert.cardGt
private abbrev Cert.m := Cert.noMod4
private abbrev Cert.w := Cert.emptyRange
private abbrev Cert.l := Cert.lo
private abbrev Cert.a := Cert.loR
private abbrev Cert.t := Cert.hi
private abbrev Cert.y := Cert.exactNe
private abbrev Cert.v := Cert.valOverflow
private abbrev Cert.u := Cert.badEuler
private abbrev Cert.d := Cert.badDiv
private abbrev Cert.f := Cert.contraFactor
private abbrev Cert.g := Cert.badSingleton
private abbrev Cert.s := Cert.setSpecial
private abbrev Cert.r := Cert.propFactor
private abbrev Cert.n := Cert.pinSingleton
private abbrev Cert.k := Cert.skipL
private abbrev Cert.x := Cert.splitExp
private abbrev Cert.b := Cert.bisect
private abbrev Cert.q := Cert.splitPrime

private def s0 : State := ⟨[⟨3,2,T⟩,⟨5,1,T⟩,⟨13,2,F⟩],19,(S 24),[2,7,17],(S 5)⟩
private def c0 : Cert := (.q 19 (.x 19 (.u 19) (.k 3 (.b 112 (.b 50 .a (.k 3 (.b 78 .a (.x 13 (.d 13 3 61) (.x 13 (.u 13) (.b 94 .a (.k 5 (.b 104 .a (.k 3 (.q 107 .l (.q 109 (.x 13 (.d 13 5 30941) (.x 13 (.u 13) (.x 19 (.d 19 3 127) .l))) (.g 3)))))))))))) .t))) (.k 3 (.n (.x 23 (.u 23) (.x 23 (.d 23 3 7) (.x 23 (.u 23) (.k 5 (.k 3 (.b 54 (.b 40 .a (.b 48 .a (.k 7 (.k 3 (.n (.x 13 (.d 13 3 61) .l)))))) .t)))))))))
private theorem o0 : G s0 c0 [] := by decide +kernel
private theorem i0 {m q} (h : Ctx m q) : V h s0 := cc h o0 (a0 h)
private def s1 : State := ⟨[⟨3,4,T⟩,⟨5,1,T⟩,⟨11,4,F⟩,⟨73,4,F⟩],2367,(S 2628),[2,7,17,71],(S 5)⟩
private def c1 : Cert := (.k 3 (.k 23 (.b 2496 .a (.k 11 (.k 3 (.k 41 (.b 2564 .a (.k 3 (.k 17 (.k 7 (.k 3 (.k 31 (.k 5 (.k 3 (.b 2604 (.b 2592 (.b 2586 (.b 2582 .a (.k 3 (.g 5))) (.k 13 (.k 3 (.n (.x 11 (.d 11 5 3221) .l))))) (.b 2598 (.q 2593 (.x 11 (.d 11 5 3221) .l) (.k 3 (.g 7))) (.k 23 (.k 3 (.g 19))))) (.k 5 (.k 3 (.b 2618 (.b 2614 (.q 2609 (.x 11 (.d 11 5 3221) .l) (.k 7 (.g 3))) (.k 5 (.n (.x 11 (.d 11 5 3221) .l)))) (.k 3 (.b 2624 (.q 2621 (.x 11 (.d 11 5 3221) .l) (.g 43)) (.k 3 (.g 37))))))))))))))))))))))
private theorem o1 : G s1 c1 [] := by decide +kernel
private theorem i1 {m q} (h : Ctx m q) : V h s1 := cc h o1 (a0 h)
private def s2 : State := ⟨[⟨3,4,T⟩,⟨5,1,T⟩,⟨11,4,F⟩,⟨83,2,F⟩],85,N,[2,7,17,79],(S 5)⟩
private def c2 : Cert := (.x 83 (.d 83 3 19) (.x 83 (.u 83) (.k 5 (.k 3 (.b 488 (.b 208 .a (.k 11 (.b 320 .a (.k 3 (.k 17 (.k 5 (.k 3 (.k 7 (.b 402 .a (.k 13 (.k 3 (.k 11 (.b 446 .a (.k 3 (.b 468 .a (.k 7 (.k 3 (.k 11 (.k 5 (.k 3 (.b 484 .a (.k 5 (.n (.x 11 (.d 11 5 3221) (.x 11 (.u 11) (.x 11 (.d 11 7 43) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 487 (.u 487) .l)))))))))))))))))))))))))))))))))))) .t)))))
private theorem o2 : G s2 c2 [] := by decide +kernel
private theorem i2 {m q} (h : Ctx m q) : V h s2 := cc h o2 (a0 h)
private def s3 : State := ⟨[⟨3,4,F⟩,⟨5,1,T⟩,⟨11,4,F⟩],79,(S 84),[2,7,17],(S 5)⟩
private def c3 : Cert := (.x 3 (.q 79 (.x 79 (.u 79) (.x 79 (.d 79 3 7) (.x 79 (.u 79) (.k 3 (.b 698 (.b 240 .a (.b 410 .a (.k 3 (.k 7 (.k 5 (.k 3 (.b 540 .a (.b 614 .a (.k 3 (.b 656 .a (.k 3 (.b 678 .a (.k 7 (.k 3 (.b 690 .a (.b 694 (.q 691 .l (.g 3)) (.k 5 (.g 17)))))))))))))))))) .t))))) (.k 3 (.n (.x 83 (.u 83) .z)))) .a)
private theorem o3 : G s3 c3 [s2] := by decide +kernel
private theorem i3 {m q} (h : Ctx m q) : V h s3 := cc h o3 (a1 (i2 h) (a0 h))
private def s4 : State := ⟨[⟨3,12,F⟩,⟨5,1,T⟩,⟨11,10,F⟩,⟨101,2,F⟩],9883,(S 9916),[2,7,17,97],(S 5)⟩
private def c4 : Cert := (.b 9900 (.b 9892 (.b 9888 (.q 9883 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l))))) (.k 11 (.g 3))) (.k 13 (.k 5 (.k 3 (.g 19))))) (.b 9908 (.b 9904 (.q 9901 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .l)))) (.g 3)) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 101 (.d 101 3 10303) .l)))))))))))))) (.k 3 (.k 11 (.k 23 (.g 3))))))
private theorem o4 : G s4 c4 [] := by decide +kernel
private theorem i4 {m q} (h : Ctx m q) : V h s4 := cc h o4 (a0 h)
private def s5 : State := ⟨[⟨3,12,F⟩,⟨5,1,T⟩,⟨11,10,F⟩,⟨101,2,F⟩],9929,(S 9932),[2,7,17,97],(S 5)⟩
private def c5 : Cert := (.q 9929 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 101 (.d 101 3 10303) .l))))))))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 101 (.d 101 3 10303) .l)))))))))))))
private theorem o5 : G s5 c5 [] := by decide +kernel
private theorem i5 {m q} (h : Ctx m q) : V h s5 := cc h o5 (a0 h)
private def s6 : State := ⟨[⟨3,12,F⟩,⟨5,1,T⟩,⟨11,10,F⟩,⟨101,2,F⟩],9923,(S 9942),[2,7,17,97],(S 5)⟩
private def c6 : Cert := (.b 9932 (.b 9928 (.q 9923 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 101 (.d 101 3 10303) .l))))))))))) (.k 5 (.g 3))) .z) (.k 3 (.k 5 (.k 19 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 101 (.d 101 3 10303) .l)))))))))))))))))
private theorem o6 : G s6 c6 [s5] := by decide +kernel
private theorem i6 {m q} (h : Ctx m q) : V h s6 := cc h o6 (a1 (i5 h) (a0 h))
private def s7 : State := ⟨[⟨3,12,F⟩,⟨5,1,T⟩,⟨11,10,F⟩,⟨101,2,F⟩],9967,(S 9984),[2,7,17,97],(S 5)⟩
private def c7 : Cert := (.b 9976 (.b 9972 (.q 9967 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 101 (.d 101 3 10303) .l))))))))))) (.k 3 (.g 13))) (.q 9973 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 101 (.d 101 3 10303) .l))))))))))) (.g 3))) (.k 11 (.k 17 (.k 3 (.g 67)))))
private theorem o7 : G s7 c7 [] := by decide +kernel
private theorem i7 {m q} (h : Ctx m q) : V h s7 := cc h o7 (a0 h)
private def s8 : State := ⟨[⟨3,12,F⟩,⟨5,1,T⟩,⟨11,10,F⟩,⟨101,2,F⟩],9917,(S 10000),[2,7,17,97],(S 5)⟩
private def c8 : Cert := (.k 47 (.k 7 (.k 3 (.b 9962 (.b 9942 .z (.k 61 (.k 3 (.k 7 (.b 9956 (.b 9952 (.q 9949 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 101 (.d 101 3 10303) .l))))))))))) (.g 3)) (.k 37 (.g 5))) (.k 3 (.k 23 (.g 7)))))))) (.k 3 (.k 5 (.b 9984 .z (.k 5 (.k 3 (.k 7 (.k 97 (.k 3 (.k 5 (.k 13 (.g 3)))))))))))))))
private theorem o8 : G s8 c8 [s6,s7] := by decide +kernel
private theorem i8 {m q} (h : Ctx m q) : V h s8 := cc h o8 (a1 (i6 h) (a1 (i7 h) (a0 h)))
private def s9 : State := ⟨[⟨3,12,F⟩,⟨5,1,T⟩,⟨11,10,F⟩,⟨101,2,F⟩],5669,(S 10000),[2,7,17,97],(S 5)⟩
private def c9 : Cert := (.b 7530 .a (.k 17 (.k 3 (.k 5 (.b 8682 .a (.k 19 (.k 3 (.k 7 (.b 9322 .a (.b 9656 .a (.k 3 (.k 13 (.b 9830 .a (.k 3 (.b 9916 (.b 9874 (.b 9854 (.b 9844 (.b 9838 .a (.q 9839 .l (.k 13 (.g 3)))) (.k 5 (.k 43 (.k 3 (.q 9851 (.x 3 (.d 3 13 797161) .l) (.g 59)))))) (.k 3 (.b 9866 (.b 9862 (.q 9857 (.x 3 (.d 3 13 797161) .l) (.q 9859 (.x 3 (.d 3 13 797161) .l) (.g 3))) (.k 7 (.g 5))) (.k 3 (.k 71 (.q 9871 (.x 3 (.d 3 13 797161) .l) (.g 3))))))) (.k 5 (.k 7 (.k 3 (.k 41 .z))))) .z)))))))))))))))
private theorem o9 : G s9 c9 [s4,s8] := by decide +kernel
private theorem i9 {m q} (h : Ctx m q) : V h s9 := cc h o9 (a1 (i4 h) (a1 (i8 h) (a0 h)))
private def s10 : State := ⟨[⟨3,5,F⟩,⟨5,1,T⟩,⟨11,4,F⟩],97,(S 102),[2,7,17],(S 5)⟩
private def c10 : Cert := (.x 3 (.u 3) (.q 97 (.x 97 (.u 97) (.k 3 (.x 3 (.r 3 1093 F .l) .l))) (.k 3 (.n (.x 101 (.u 101) (.b 10000 (.b 1014 .a (.k 5 (.k 3 (.x 3 (.r 3 1093 F .l) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 3192 .a (.k 31 (.k 3 (.k 23 (.k 7 (.k 3 (.b 5660 .a (.x 11 (.d 11 5 3221) (.x 11 (.u 11) (.x 11 (.d 11 7 43) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.k 3 (.k 7 (.k 5 (.k 3 .z)))))))))))))))))))))))))) .t))))))
private theorem o10 : G s10 c10 [s9] := by decide +kernel
private theorem i10 {m q} (h : Ctx m q) : V h s10 := cc h o10 (a1 (i9 h) (a0 h))
private def s11 : State := ⟨[⟨3,4,F⟩,⟨5,1,T⟩,⟨11,4,F⟩],91,(S 102),[2,7,17],(S 5)⟩
private def c11 : Cert := (.k 7 (.k 3 (.k 5 (.x 3 (.q 97 (.x 97 (.u 97) (.k 3 (.b 262 (.b 162 .a (.b 206 .a (.k 3 (.k 11 (.b 236 .a (.k 3 (.b 250 .a (.b 256 .a (.q 257 .l (.k 7 (.g 3))))))))))) .t))) (.k 3 (.n (.x 101 (.u 101) (.b 238 (.b 156 .a (.b 194 .a (.k 3 (.b 216 .a (.k 7 (.k 3 (.k 13 (.b 230 .a (.k 3 (.q 233 .l (.k 5 (.g 3)))))))))))) .t))))) .z))))
private theorem o11 : G s11 c11 [s10] := by decide +kernel
private theorem i11 {m q} (h : Ctx m q) : V h s11 := cc h o11 (a1 (i10 h) (a0 h))
private def s12 : State := ⟨[⟨3,4,F⟩,⟨5,1,T⟩,⟨11,4,F⟩],75,(S 102),[2,7,17],(S 5)⟩
private def c12 : Cert := (.k 3 (.k 7 (.b 90 (.b 84 .z (.k 5 (.k 3 (.n (.x 89 (.u 89) (.k 7 (.k 3 (.k 5 (.x 3 (.b 348 (.b 184 .a (.k 5 (.k 11 (.k 3 (.b 258 .a (.k 7 (.k 3 (.b 302 .a (.k 3 (.k 5 (.b 326 .a (.k 3 (.k 7 (.b 340 .a (.k 11 (.k 7 (.k 3 (.n (.x 11 (.d 11 5 3221) .l))))))))))))))))))) .t) (.x 3 (.u 3) .l)))))))))) .z)))
private theorem o12 : G s12 c12 [s3,s11] := by decide +kernel
private theorem i12 {m q} (h : Ctx m q) : V h s12 := cc h o12 (a1 (i3 h) (a1 (i11 h) (a0 h)))
private def s13 : State := ⟨[⟨3,4,T⟩,⟨5,1,T⟩,⟨11,4,F⟩],103,(S 108),[2,7,17],(S 5)⟩
private def c13 : Cert := (.q 103 (.x 103 (.u 103) (.k 3 (.b 226 (.b 156 .a (.b 188 .a (.k 3 (.b 208 .a (.k 11 (.b 218 .a (.k 3 (.k 13 (.q 223 .l (.g 3)))))))))) .t))) (.k 3 (.n (.x 107 (.u 107) (.x 107 (.d 107 3 7) (.x 107 (.u 107) (.b 210 (.b 152 .a (.k 3 (.k 5 (.b 182 .a (.k 3 (.k 5 (.k 11 (.k 3 (.b 200 .a (.k 3 (.k 7 (.k 5 (.k 3 (.g 11)))))))))))))) .t)))))))
private theorem o13 : G s13 c13 [] := by decide +kernel
private theorem i13 {m q} (h : Ctx m q) : V h s13 := cc h o13 (a0 h)
private def s14 : State := ⟨[⟨3,4,T⟩,⟨5,1,T⟩,⟨11,4,F⟩],103,(S 112),[2,7,17],(S 5)⟩
private def c14 : Cert := (.b 108 .z (.q 109 (.x 109 (.u 109) (.x 109 (.d 109 3 7) (.x 109 (.u 109) (.x 109 (.d 109 5 31) (.x 109 (.u 109) (.k 3 (.b 202 (.b 152 .a (.x 109 (.d 109 7 113) (.x 109 (.u 109) (.x 109 (.d 109 3 7) (.x 109 (.u 109) (.k 3 (.k 5 (.b 178 .a (.b 190 .a (.b 196 .a (.q 197 .l (.q 199 .l (.g 3))))))))))))) .t))))))) (.g 3)))
private theorem o14 : G s14 c14 [s13] := by decide +kernel
private theorem i14 {m q} (h : Ctx m q) : V h s14 := cc h o14 (a1 (i13 h) (a0 h))
private def s15 : State := ⟨[⟨3,4,T⟩,⟨5,1,T⟩,⟨11,4,F⟩],135,(S 142),[2,7,17],(S 5)⟩
private def c15 : Cert := (.k 3 (.q 137 (.x 137 (.u 137) (.x 137 (.d 137 3 7) (.x 137 (.u 137) (.x 137 (.d 137 5 101) (.x 137 (.u 137) (.b 146 (.b 142 .a (.k 11 (.g 5))) .t)))))) (.q 139 (.x 139 (.u 139) (.x 139 (.d 139 3 13) (.x 139 (.u 139) (.x 139 (.d 139 5 41) (.x 139 (.u 139) (.x 139 (.d 139 7 29) (.x 139 (.u 139) (.x 139 (.d 139 3 13) (.x 139 (.u 139) (.k 3 (.k 11 .t))))))))))) .t)))
private theorem o15 : G s15 c15 [] := by decide +kernel
private theorem i15 {m q} (h : Ctx m q) : V h s15 := cc h o15 (a0 h)
private def s16 : State := ⟨[⟨3,4,T⟩,⟨5,1,T⟩,⟨11,4,F⟩],121,(S 142),[2,7,17],(S 5)⟩
private def c16 : Cert := (.k 11 (.k 3 (.k 5 (.b 134 (.b 130 (.q 127 (.x 127 (.u 127) (.k 3 (.b 160 (.b 144 .a (.k 5 (.k 3 (.b 154 .a (.k 5 (.q 157 .l (.g 3))))))) .t))) (.g 3)) (.q 131 (.x 131 (.u 131) (.k 7 (.k 3 (.b 154 (.b 146 .a (.k 3 (.q 149 .l (.q 151 .l (.g 3))))) .t)))) (.g 7))) .z))))
private theorem o16 : G s16 c16 [s15] := by decide +kernel
private theorem i16 {m q} (h : Ctx m q) : V h s16 := cc h o16 (a1 (i15 h) (a0 h))
private def s17 : State := ⟨[⟨3,12,F⟩,⟨5,1,T⟩,⟨11,10,F⟩,⟨103,2,F⟩],3315,(S 3400),[2,7,17],(S 5)⟩
private def c17 : Cert := (.k 3 (.k 31 (.b 3360 .a (.b 3380 .a (.k 3 (.k 17 (.k 5 (.k 3 (.b 3394 (.q 3389 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 103 (.d 103 3 3571) .l))))))))))) (.q 3391 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 103 (.d 103 3 3571) .l))))))))))) (.g 3))) (.k 5 (.k 43 (.g 3))))))))))))
private theorem o17 : G s17 c17 [] := by decide +kernel
private theorem i17 {m q} (h : Ctx m q) : V h s17 := cc h o17 (a0 h)
private def s18 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩,⟨107,7,F⟩],407,(S 1514),[2,7,17,103],(S 5)⟩
private def c18 : Cert := (.x 107 (.u 107) (.x 107 (.d 107 3 7) (.x 107 (.u 107) (.k 11 (.b 786 .a (.x 3 (.r 3 1093 F .t) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 1092 .a (.b 1286 .a (.k 3 (.b 1396 .a (.k 11 (.b 1456 .a (.k 31 (.b 1486 .a (.b 1500 (.b 1494 .a (.k 5 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)))))) (.k 19 (.k 3 (.k 5 (.k 11 (.k 3 (.q 1511 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 11 (.d 11 5 3221) .l))))) (.g 17)))))))))))))))))))))))))))
private theorem o18 : G s18 c18 [] := by decide +kernel
private theorem i18 {m q} (h : Ctx m q) : V h s18 := cc h o18 (a0 h)
private def s19 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩,⟨103,1,F⟩],105,N,[2,7,17],(S 5)⟩
private def c19 : Cert := (.x 103 (.u 103) (.k 3 (.b 3400 (.b 604 .a (.k 5 (.b 1436 (.b 934 .a (.k 5 (.x 3 (.r 3 1093 F .l) .a))) (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.k 3 (.b 2212 .a (.b 2744 .a (.k 3 (.k 41 (.b 3058 .a (.k 7 (.b 3226 .a (.x 11 (.d 11 5 3221) (.x 11 (.u 11) (.x 11 (.d 11 7 43) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.k 7 (.b 3314 .a .z))))))))))))))))))))))))) .t)))
private theorem o19 : G s19 c19 [s17] := by decide +kernel
private theorem i19 {m q} (h : Ctx m q) : V h s19 := cc h o19 (a1 (i17 h) (a0 h))
private def s20 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩,⟨109,10,F⟩],899,(S 1200),[2,7,17],(S 5)⟩
private def c20 : Cert := (.k 29 (.k 17 (.k 3 (.k 5 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 1044 .a (.k 5 (.k 3 (.b 1122 .a (.b 1160 .a (.k 3 (.b 1182 .a (.k 7 (.k 3 (.b 1194 (.b 1190 (.q 1187 .l (.g 29)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 11 (.d 11 5 3221) .l)))))))) (.k 5 (.k 3 (.g 11)))))))))))))))))))))))
private theorem o20 : G s20 c20 [] := by decide +kernel
private theorem i20 {m q} (h : Ctx m q) : V h s20 := cc h o20 (a0 h)
private def s21 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩],109,(S 112),[2,7,17],(S 5)⟩
private def c21 : Cert := (.q 109 (.x 109 (.u 109) (.x 109 (.d 109 3 7) (.x 109 (.u 109) (.x 109 (.d 109 5 31) (.x 109 (.u 109) (.k 3 (.b 1200 (.b 368 .a (.x 109 (.d 109 7 113) (.x 109 (.u 109) (.x 109 (.d 109 3 7) (.x 109 (.u 109) (.k 3 (.k 7 (.b 670 .a (.k 11 (.b 898 (.b 778 (.b 724 .a (.k 5 (.b 752 .a (.k 3 (.k 5 (.x 3 (.r 3 1093 F .t) .a)))))) (.k 19 (.k 11 (.k 3 (.k 5 (.x 3 .t .a)))))) .z)))))))))) .t))))))) (.g 3))
private theorem o21 : G s21 c21 [s20] := by decide +kernel
private theorem i21 {m q} (h : Ctx m q) : V h s21 := cc h o21 (a1 (i20 h) (a0 h))
private def s22 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩,⟨113,10,F⟩],769,(S 862),[2,7,17],(S 5)⟩
private def c22 : Cert := (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 814 .a (.k 5 (.k 19 (.k 3 (.b 842 .a (.k 3 (.k 5 (.k 7 (.k 3 (.k 23 (.b 858 (.q 853 .l (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 11 (.d 11 5 3221) .l)))))))) (.q 859 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 11 (.d 11 5 3221) .l))))) (.g 3)))))))))))))))))))
private theorem o22 : G s22 c22 [] := by decide +kernel
private theorem i22 {m q} (h : Ctx m q) : V h s22 := cc h o22 (a0 h)
private def s23 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩,⟨113,10,F⟩],541,(S 682),[2,7,17],(S 5)⟩
private def c23 : Cert := (.b 608 .a (.k 3 (.k 13 (.b 646 (.b 630 (.b 622 (.b 618 (.x 3 (.r 3 1093 F .t) .a) (.x 3 .t .a)) (.k 7 (.k 5 (.k 3 (.g 17))))) (.b 638 (.b 634 (.x 3 .t .a) (.k 5 (.g 7))) (.k 3 (.x 3 .t .a)))) (.b 664 (.b 656 (.b 652 (.x 3 .t .a) (.x 3 .t .a)) (.k 3 (.x 3 .t .a))) (.k 5 (.k 23 (.k 3 (.k 11 (.b 678 (.x 3 .t .a) (.k 7 (.g 3))))))))))))
private theorem o23 : G s23 c23 [] := by decide +kernel
private theorem i23 {m q} (h : Ctx m q) : V h s23 := cc h o23 (a0 h)
private def s24 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩,⟨113,7,F⟩],331,(S 862),[2,7,17],(S 5)⟩
private def c24 : Cert := (.x 113 (.u 113) (.x 113 (.d 113 3 13) (.x 113 (.u 113) (.b 534 .a (.k 5 (.k 3 (.k 7 (.b 682 .z (.b 768 (.b 724 (.b 704 (.b 694 (.b 688 (.x 3 .t .a) (.k 13 (.x 3 .t .a))) (.k 5 (.k 17 (.k 3 (.x 3 .t .a))))) (.k 3 (.k 7 (.b 716 (.b 712 (.x 3 .t .a) (.k 23 (.g 5))) (.k 3 (.x 3 .t .a)))))) (.k 5 (.b 748 (.b 738 (.b 732 (.x 3 .t .a) (.x 3 .t .a)) (.x 3 .t .a)) (.k 7 (.x 3 .t (.x 3 (.u 3) .a)))))) .z)))))))))
private theorem o24 : G s24 c24 [s23,s22] := by decide +kernel
private theorem i24 {m q} (h : Ctx m q) : V h s24 := cc h o24 (a1 (i23 h) (a1 (i22 h) (a0 h)))
private def s25 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩,⟨127,2,F⟩],437,(S 466),[2,7,17],(S 5)⟩
private def c25 : Cert := (.k 19 (.b 452 (.b 446 (.b 442 (.q 439 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3)) (.q 443 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 5))) (.k 3 (.q 449 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 11)))) (.k 3 (.k 5 (.b 462 (.q 457 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .l))))))) (.q 463 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) .l))))) (.g 3)))))))
private theorem o25 : G s25 c25 [] := by decide +kernel
private theorem i25 {m q} (h : Ctx m q) : V h s25 := cc h o25 (a0 h)
private def s26 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩,⟨127,2,F⟩],403,(S 466),[2,7,17],(S 5)⟩
private def c26 : Cert := (.k 13 (.k 3 (.k 11 (.b 436 (.b 422 (.b 416 (.b 412 (.q 409 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.k 7 (.g 5))) (.k 3 (.q 419 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l))))) (.k 3 (.k 5 (.k 7 (.k 3 (.q 431 (.x 3 (.d 3 7 1093) .l) (.q 433 (.x 3 (.d 3 7 1093) .l) (.g 3)))))))) .z))))
private theorem o26 : G s26 c26 [s25] := by decide +kernel
private theorem i26 {m q} (h : Ctx m q) : V h s26 := cc h o26 (a1 (i25 h) (a0 h))
private def s27 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩,⟨131,2,F⟩],419,(S 420),[2,7,17],(S 5)⟩
private def c27 : Cert := (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 11 (.d 11 5 3221) (.x 11 (.u 11) (.x 11 (.d 11 7 43) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 131 (.d 131 3 17293) (.x 131 (.u 131) (.x 131 (.d 131 5 61) (.x 131 (.u 131) (.x 131 (.d 131 7 127) (.x 131 (.u 131) (.x 131 (.d 131 3 17293) (.x 131 (.u 131) (.x 419 (.u 419) .l))))))))))))))))))))))))))))))))
private theorem o27 : G s27 c27 [] := by decide +kernel
private theorem i27 {m q} (h : Ctx m q) : V h s27 := cc h o27 (a0 h)
private def s28 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩,⟨131,2,F⟩],373,(S 420),[2,7,17],(S 5)⟩
private def c28 : Cert := (.b 396 (.b 384 (.b 378 (.q 373 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 13))) (.q 379 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 5 (.k 3 (.b 392 (.q 389 (.x 3 (.d 3 7 1093) .l) (.g 17)) (.k 3 (.g 5)))))) (.b 408 (.b 402 (.q 397 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) (.k 13 (.k 3 (.g 11)))) (.b 414 (.q 409 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.k 3 (.g 7))) (.k 5 (.k 3 .z)))))
private theorem o28 : G s28 c28 [s27] := by decide +kernel
private theorem i28 {m q} (h : Ctx m q) : V h s28 := cc h o28 (a1 (i27 h) (a0 h))
private def s29 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩],127,(S 130),[2,7,17],(S 5)⟩
private def c29 : Cert := (.q 127 (.x 127 (.u 127) (.k 3 (.b 466 (.b 248 .a (.k 3 (.b 342 .a (.k 7 (.k 3 (.b 402 (.b 374 .a (.k 3 (.k 13 (.b 390 (.b 384 (.q 379 .l (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 5 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 17 (.k 3 (.k 5 (.q 397 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))))))))) .z)))))) .t))) (.g 3))
private theorem o29 : G s29 c29 [s26] := by decide +kernel
private theorem i29 {m q} (h : Ctx m q) : V h s29 := cc h o29 (a1 (i26 h) (a0 h))
private def s30 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩,⟨137,6,F⟩],361,(S 368),[2,7,17],(S 5)⟩
private def c30 : Cert := (.k 19 (.k 3 (.k 5 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 11 (.d 11 5 3221) (.x 11 (.u 11) (.x 11 (.d 11 7 43) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 137 (.d 137 7 8933) (.x 137 (.u 137) (.x 137 (.d 137 3 7) (.x 137 (.u 137) (.x 367 (.u 367) .l)))))))))))))))))))))))))))))))
private theorem o30 : G s30 c30 [] := by decide +kernel
private theorem i30 {m q} (h : Ctx m q) : V h s30 := cc h o30 (a0 h)
private def s31 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩,⟨137,6,F⟩],329,(S 368),[2,7,17],(S 5)⟩
private def c31 : Cert := (.k 7 (.b 350 (.b 340 (.b 336 (.q 331 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 5))) (.q 337 (.x 3 (.d 3 7 1093) .l) (.g 3))) (.k 11 (.k 7 (.k 3 (.q 347 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)))))))) (.k 3 (.b 360 (.b 356 (.q 353 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 5)) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) .z))))
private theorem o31 : G s31 c31 [s30] := by decide +kernel
private theorem i31 {m q} (h : Ctx m q) : V h s31 := cc h o31 (a1 (i30 h) (a0 h))
private def s32 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩,⟨139,10,F⟩],351,(S 354),[2,7,17,137],(S 5)⟩
private def c32 : Cert := (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 11 (.d 11 5 3221) (.x 11 (.u 11) (.x 11 (.d 11 7 43) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 353 (.u 353) .l)))))))))))))))))))))))))
private theorem o32 : G s32 c32 [] := by decide +kernel
private theorem i32 {m q} (h : Ctx m q) : V h s32 := cc h o32 (a0 h)
private def s33 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩,⟨139,10,F⟩],323,(S 354),[2,7,17,137],(S 5)⟩
private def c33 : Cert := (.k 17 (.k 5 (.k 3 (.k 7 (.b 342 (.b 336 (.q 331 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 5))) (.q 337 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 3 (.g 11)))) (.k 7 (.k 3 (.b 350 (.q 347 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))))) .z))))))))
private theorem o33 : G s33 c33 [s32] := by decide +kernel
private theorem i33 {m q} (h : Ctx m q) : V h s33 := cc h o33 (a1 (i32 h) (a0 h))
private def s34 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩],139,(S 142),[2,7,17,137],(S 5)⟩
private def c34 : Cert := (.q 139 (.x 139 (.u 139) (.x 139 (.d 139 3 13) (.x 139 (.u 139) (.x 139 (.d 139 5 41) (.x 139 (.u 139) (.x 139 (.d 139 7 29) (.x 139 (.u 139) (.x 139 (.d 139 3 13) (.x 139 (.u 139) (.k 3 (.k 11 (.k 5 (.k 3 (.b 354 (.b 230 .a (.k 3 (.b 288 .a (.k 17 (.k 3 (.b 322 (.b 308 (.b 300 .a (.k 7 (.k 3 (.k 5 (.n (.x 3 (.d 3 7 1093) .l)))))) (.k 3 (.b 316 (.q 311 (.x 3 (.d 3 7 1093) .l) (.q 313 (.x 3 (.d 3 7 1093) .l) (.g 3))) (.q 317 (.x 3 (.d 3 7 1093) .l) (.k 11 (.g 3)))))) .z)))))) .t)))))))))))))) (.g 3))
private theorem o34 : G s34 c34 [s33] := by decide +kernel
private theorem i34 {m q} (h : Ctx m q) : V h s34 := cc h o34 (a1 (i33 h) (a0 h))
private def s35 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩],127,(S 134),[2,7,17],(S 5)⟩
private def c35 : Cert := (.b 130 .z (.q 131 (.x 131 (.u 131) (.k 7 (.k 3 (.b 420 (.b 240 .a (.b 318 .a (.k 11 (.k 3 (.k 17 (.k 5 (.k 3 (.k 7 (.b 372 (.b 350 .a (.k 3 (.b 362 (.b 358 (.q 353 (.x 3 (.d 3 7 1093) .l) (.k 5 (.g 3))) (.q 359 (.x 3 (.d 3 7 1093) .l) (.g 19))) (.k 3 (.k 5 (.q 367 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 7)))))))) .z))))))))) .t)))) (.g 7)))
private theorem o35 : G s35 c35 [s29,s28] := by decide +kernel
private theorem i35 {m q} (h : Ctx m q) : V h s35 := cc h o35 (a1 (i29 h) (a1 (i28 h) (a0 h)))
private def s36 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩],103,(S 120),[2,7,17],(S 5)⟩
private def c36 : Cert := (.b 112 (.b 108 (.q 103 .z (.k 3 (.n (.x 107 (.u 107) (.x 107 (.d 107 3 7) (.x 107 (.u 107) (.b 1514 (.b 406 .a (.x 107 (.d 107 5 211) (.x 107 (.u 107) (.x 107 (.d 107 7 29) .z)))) .t))))))) .z) (.b 116 (.q 113 (.x 113 (.u 113) (.x 113 (.d 113 3 13) (.x 113 (.u 113) (.k 5 (.k 3 (.k 7 (.k 11 (.k 3 (.k 5 (.b 862 (.b 330 .a (.x 113 (.d 113 5 251) (.x 113 (.u 113) (.x 113 (.d 113 7 7) .z)))) .t)))))))))) (.g 5)) (.k 3 (.g 7))))
private theorem o36 : G s36 c36 [s19,s18,s21,s24] := by decide +kernel
private theorem i36 {m q} (h : Ctx m q) : V h s36 := cc h o36 (a1 (i19 h) (a1 (i18 h) (a1 (i21 h) (a1 (i24 h) (a0 h)))))
private def s37 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩,⟨149,3,F⟩],151,N,[2,7,17],(S 5)⟩
private def c37 : Cert := (.x 149 (.u 149) (.b 302 (.b 214 .a (.k 5 (.k 7 (.k 3 (.k 13 (.b 260 .a (.x 149 (.d 149 5 251) (.x 149 (.u 149) (.k 3 (.b 282 (.b 272 (.b 268 (.q 263 .l (.k 5 (.g 3))) (.q 269 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.k 5 (.q 277 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))))) (.b 292 (.b 288 (.q 283 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 7))) (.k 17 (.g 3))) (.b 298 (.q 293 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 5 (.g 3))) (.k 13 (.g 7)))))))))))))) .t))
private theorem o37 : G s37 c37 [] := by decide +kernel
private theorem i37 {m q} (h : Ctx m q) : V h s37 := cc h o37 (a0 h)
private def s38 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩,⟨151,4,F⟩],275,(S 294),[2,7,17,149],(S 5)⟩
private def c38 : Cert := (.k 5 (.b 286 (.b 282 (.q 277 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) (.q 283 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3))) (.k 7 (.k 17 (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 11 (.d 11 5 3221) .l)))))))))))))))))
private theorem o38 : G s38 c38 [] := by decide +kernel
private theorem i38 {m q} (h : Ctx m q) : V h s38 := cc h o38 (a0 h)
private def s39 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩,⟨157,2,F⟩],163,N,[2,7,17],(S 5)⟩
private def c39 : Cert := (.b 274 (.b 212 .a (.k 3 (.k 5 (.k 7 (.k 3 (.k 13 (.b 248 (.b 236 .a (.k 3 (.b 244 (.q 239 .l (.q 241 .l (.g 3))) (.k 5 (.g 13))))) (.k 3 (.b 262 (.b 256 (.q 251 (.x 3 (.d 3 7 1093) .l) (.k 11 (.g 3))) (.q 257 (.x 3 (.d 3 7 1093) .l) (.k 7 (.g 3)))) (.b 268 (.q 263 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 5 (.g 3))) (.q 269 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.q 271 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .l)))) (.g 3))))))))))))) .t)
private theorem o39 : G s39 c39 [] := by decide +kernel
private theorem i39 {m q} (h : Ctx m q) : V h s39 := cc h o39 (a0 h)
private def s40 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩,⟨163,6,F⟩],249,(S 258),[2,7,17],(S 5)⟩
private def c40 : Cert := (.k 3 (.b 254 (.q 251 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 11)) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 11 (.d 11 5 3221) (.x 11 (.u 11) (.x 11 (.d 11 7 43) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 257 (.u 257) .l)))))))))))))))))))))))))))
private theorem o40 : G s40 c40 [] := by decide +kernel
private theorem i40 {m q} (h : Ctx m q) : V h s40 := cc h o40 (a0 h)
private def s41 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩],165,(S 168),[2,7,17,163],(S 5)⟩
private def c41 : Cert := (.k 3 (.n (.x 167 (.u 167) (.k 13 (.k 3 (.b 248 (.b 208 .a (.k 11 (.b 228 (.b 220 .a (.k 13 (.q 223 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))))) (.b 238 (.b 234 (.q 229 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 5 (.g 3))) (.b 244 (.q 239 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.q 241 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3))) (.k 5 (.g 13))))))) .t))))))
private theorem o41 : G s41 c41 [] := by decide +kernel
private theorem i41 {m q} (h : Ctx m q) : V h s41 := cc h o41 (a0 h)
private def s42 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩],149,(S 160),[2,7,17],(S 5)⟩
private def c42 : Cert := (.b 154 (.q 149 (.x 149 (.u 149) (.x 149 (.d 149 3 7) .z)) (.q 151 (.x 151 (.u 151) (.x 151 (.d 151 3 7) (.x 151 (.u 151) (.k 3 (.k 5 (.b 294 (.b 214 .a (.k 5 (.k 7 (.k 3 (.k 13 (.b 256 .a (.b 274 (.b 266 (.b 262 (.q 257 .l (.k 7 (.g 3))) (.q 263 (.x 3 (.d 3 7 1093) .l) (.g 5))) (.k 3 (.q 269 (.x 3 (.d 3 7 1093) .l) (.q 271 (.x 3 (.d 3 7 1093) .l) (.g 3))))) .z))))))) .t)))))) (.g 3))) (.k 5 (.q 157 (.x 157 (.u 157) (.k 3 (.k 7 .z))) (.g 3))))
private theorem o42 : G s42 c42 [s37,s38,s39] := by decide +kernel
private theorem i42 {m q} (h : Ctx m q) : V h s42 := cc h o42 (a1 (i37 h) (a1 (i38 h) (a1 (i39 h) (a0 h))))
private def s43 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩],173,(S 176),[2,7,17],(S 5)⟩
private def c43 : Cert := (.q 173 (.x 173 (.u 173) (.k 5 (.k 3 (.b 236 (.b 206 .a (.k 3 (.k 11 (.b 224 (.b 218 (.b 214 (.q 211 .l (.g 3)) (.k 5 (.g 7))) (.k 3 (.k 13 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 3 (.b 232 (.q 227 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.q 229 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3))) (.q 233 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 5)))))))) .t)))) (.g 5))
private theorem o43 : G s43 c43 [] := by decide +kernel
private theorem i43 {m q} (h : Ctx m q) : V h s43 := cc h o43 (a0 h)
private def s44 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩],173,(S 180),[2,7,17],(S 5)⟩
private def c44 : Cert := (.b 176 .z (.k 3 (.n (.x 179 (.u 179) (.x 179 (.d 179 3 7) (.x 179 (.u 179) (.b 226 (.b 202 .a (.k 7 (.k 5 (.k 3 (.k 11 (.b 218 (.b 214 (.q 211 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.k 5 (.g 7))) (.k 3 (.k 13 (.q 223 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 3)))))))))) .t)))))))
private theorem o44 : G s44 c44 [s43] := by decide +kernel
private theorem i44 {m q} (h : Ctx m q) : V h s44 := cc h o44 (a1 (i43 h) (a0 h))
private def s45 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩],191,(S 194),[2,7,17],(S 5)⟩
private def c45 : Cert := (.q 191 (.x 191 (.u 191) (.x 191 (.d 191 3 7) (.x 191 (.u 191) (.b 208 (.b 200 (.b 196 (.q 193 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.q 197 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.k 7 (.k 5 (.g 3))))) .t)))) (.n (.x 193 (.u 193) (.x 193 (.d 193 3 7) (.x 193 (.u 193) (.k 3 (.b 206 (.b 202 (.q 197 (.x 3 (.d 3 7 1093) .l) (.q 199 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3))) (.k 7 (.g 5))) .t)))))))
private theorem o45 : G s45 c45 [] := by decide +kernel
private theorem i45 {m q} (h : Ctx m q) : V h s45 := cc h o45 (a0 h)
private def s46 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩],173,(S 198),[2,7,17],(S 5)⟩
private def c46 : Cert := (.b 186 (.b 180 .z (.q 181 (.x 181 (.u 181) (.x 181 (.d 181 3 79) (.x 181 (.u 181) (.k 3 (.k 5 (.k 11 (.k 3 (.b 222 (.b 206 (.b 198 .a (.b 202 (.q 199 .l (.g 3)) (.k 7 (.g 5)))) (.k 3 (.k 11 (.b 216 (.q 211 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 5))) (.k 7 (.k 3 (.g 13))))))) .t)))))))) (.k 3 (.g 5)))) (.k 11 (.k 3 (.b 194 .z (.k 3 (.n (.x 197 (.u 197) (.x 197 (.d 197 3 19) (.x 197 (.u 197) (.b 202 (.q 199 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 3)) .t))))))))))
private theorem o46 : G s46 c46 [s44,s45] := by decide +kernel
private theorem i46 {m q} (h : Ctx m q) : V h s46 := cc h o46 (a1 (i44 h) (a1 (i45 h) (a0 h)))
private def s47 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨11,4,F⟩],143,(S 198),[2,7,17],(S 5)⟩
private def c47 : Cert := (.k 11 (.k 5 (.k 3 (.b 172 (.b 160 .z (.k 7 (.b 168 (.q 163 (.x 163 (.u 163) (.x 163 (.d 163 3 7) (.x 163 (.u 163) (.x 163 (.d 163 5 31) (.x 163 (.u 163) (.k 3 (.b 258 (.b 208 .a (.k 11 (.b 234 (.b 222 .a (.b 228 .a (.q 229 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))))) (.k 5 (.k 3 (.b 248 (.b 244 (.q 239 (.x 3 (.d 3 7 1093) .l) (.q 241 (.x 3 (.d 3 7 1093) .l) (.g 3))) (.k 5 (.g 13))) .z)))))) .t))))))) .z) (.k 13 (.g 3))))) .z))))
private theorem o47 : G s47 c47 [s42,s40,s41,s46] := by decide +kernel
private theorem i47 {m q} (h : Ctx m q) : V h s47 := cc h o47 (a1 (i42 h) (a1 (i40 h) (a1 (i41 h) (a1 (i46 h) (a0 h)))))
private def s48 : State := ⟨[⟨3,5,F⟩,⟨5,1,T⟩,⟨11,4,F⟩],103,(S 198),[2,7,17],(S 5)⟩
private def c48 : Cert := (.x 3 (.u 3) (.b 142 (.b 120 .z (.k 11 (.k 3 (.k 5 (.b 134 .z (.k 3 (.q 137 (.x 137 (.u 137) (.x 137 (.d 137 3 7) (.x 137 (.u 137) (.x 137 (.d 137 5 101) (.x 137 (.u 137) (.b 368 (.b 226 .a (.b 290 .a (.k 3 (.b 328 (.b 310 .a (.b 320 (.b 316 (.q 311 .l (.q 313 .l (.g 3))) (.q 317 (.x 3 (.d 3 7 1093) .l) (.g 11))) (.k 3 (.k 17 (.k 5 (.g 3)))))) .z)))) .t)))))) .z))))))) .z))
private theorem o48 : G s48 c48 [s36,s35,s31,s34,s47] := by decide +kernel
private theorem i48 {m q} (h : Ctx m q) : V h s48 := cc h o48 (a1 (i36 h) (a1 (i35 h) (a1 (i31 h) (a1 (i34 h) (a1 (i47 h) (a0 h))))))
private def s49 : State := ⟨[⟨3,4,F⟩,⟨5,1,T⟩,⟨11,4,F⟩],53,(S 102),[2,7,17],(S 5)⟩
private def c49 : Cert := (.b 74 (.b 62 .a (.k 3 (.k 5 (.b 70 .a (.x 3 (.q 71 (.x 71 (.u 71) .l) (.n (.x 73 (.u 73) (.k 3 (.k 7 (.b 2628 (.b 456 .a (.b 1096 .a (.b 1698 .a (.b 2114 .a (.x 73 (.d 73 3 1801) (.x 73 (.u 73) (.k 3 (.k 29 (.k 13 (.k 3 (.k 11 (.k 5 (.k 3 (.b 2366 .a .z)))))))))))))) .t)))))) .a))))) .z)
private theorem o49 : G s49 c49 [s1,s12] := by decide +kernel
private theorem i49 {m q} (h : Ctx m q) : V h s49 := cc h o49 (a1 (i1 h) (a1 (i12 h) (a0 h)))
private def s50 : State := ⟨[⟨3,12,F⟩,⟨5,1,T⟩,⟨13,4,F⟩,⟨41,2,F⟩],1567,(S 1576),[2,7,17,11],(S 5)⟩
private def c50 : Cert := (.b 1572 (.q 1567 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.x 13 (.d 13 5 30941) (.x 13 (.u 13) (.x 41 (.d 41 3 1723) .l))))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.x 13 (.d 13 5 30941) (.x 13 (.u 13) (.x 41 (.d 41 3 1723) .l)))))))))) (.k 11 (.g 3)))
private theorem o50 : G s50 c50 [] := by decide +kernel
private theorem i50 {m q} (h : Ctx m q) : V h s50 := cc h o50 (a0 h)
private def s51 : State := ⟨[⟨3,12,F⟩,⟨5,1,T⟩,⟨13,4,F⟩,⟨41,2,F⟩],1563,(S 1600),[2,7,17,11],(S 5)⟩
private def c51 : Cert := (.k 3 (.k 5 (.b 1584 (.b 1576 .z (.k 19 (.q 1579 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.x 13 (.d 13 5 30941) (.x 13 (.u 13) (.x 41 (.d 41 3 1723) .l))))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.x 13 (.d 13 5 30941) (.x 13 (.u 13) (.x 41 (.d 41 3 1723) .l)))))))))))) (.k 5 (.k 3 (.k 7 (.k 37 (.k 3 (.k 5 (.q 1597 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.x 13 (.d 13 5 30941) (.x 13 (.u 13) (.x 41 (.d 41 3 1723) .l))))))) (.g 3)))))))))))
private theorem o51 : G s51 c51 [s50] := by decide +kernel
private theorem i51 {m q} (h : Ctx m q) : V h s51 := cc h o51 (a1 (i50 h) (a0 h))
private def s52 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨13,4,F⟩,⟨41,2,F⟩],263,(S 1600),[2,7,17,11],(S 5)⟩
private def c52 : Cert := (.b 648 .a (.k 11 (.k 3 (.b 1022 (.b 816 .a (.k 19 (.k 3 (.x 3 (.r 3 1093 F .t) .a)))) (.k 3 (.k 5 (.k 13 (.k 3 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 9 757) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 1284 .a (.k 5 (.k 3 (.b 1436 .a (.k 3 (.b 1518 .a (.k 7 (.k 3 (.b 1562 (.b 1542 .a (.b 1552 .a (.b 1558 (.q 1553 .l (.k 5 (.g 3))) (.q 1559 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.x 13 (.d 13 5 30941) .l))))) (.g 7))))) .z)))))))))))))))))))))))
private theorem o52 : G s52 c52 [s51] := by decide +kernel
private theorem i52 {m q} (h : Ctx m q) : V h s52 := cc h o52 (a1 (i51 h) (a0 h))
private def s53 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨13,4,F⟩,⟨43,2,F⟩],543,(S 560),[2,7,17,11,41],(S 5)⟩
private def c53 : Cert := (.k 3 (.k 5 (.b 554 (.b 550 (.x 3 .t (.x 3 (.u 3) (.q 547 (.x 3 (.d 3 9 757) .l) (.g 3)))) (.k 19 (.g 7))) (.k 3 (.x 3 .t (.x 3 (.u 3) (.q 557 (.x 3 (.d 3 9 757) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.x 13 (.d 13 5 30941) (.x 13 (.u 13) (.x 43 (.d 43 3 631) .l))))))))))) (.g 13))))))))
private theorem o53 : G s53 c53 [] := by decide +kernel
private theorem i53 {m q} (h : Ctx m q) : V h s53 := cc h o53 (a0 h)
private def s54 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨13,4,F⟩,⟨43,2,F⟩],487,(S 522),[2,7,17,11,41],(S 5)⟩
private def c54 : Cert := (.b 504 (.b 496 (.b 492 (.q 487 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 17 (.g 3))) (.k 7 (.q 499 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))))) (.k 5 (.k 3 (.b 516 (.b 512 (.q 509 (.x 3 (.d 3 7 1093) .l) (.g 7)) (.k 3 (.g 5))) (.k 11 (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)))))))))
private theorem o54 : G s54 c54 [] := by decide +kernel
private theorem i54 {m q} (h : Ctx m q) : V h s54 := cc h o54 (a0 h)
private def s55 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨13,4,F⟩,⟨43,2,F⟩],419,(S 484),[2,7,17,11,41],(S 5)⟩
private def c55 : Cert := (.b 450 (.b 434 .a (.k 3 (.k 19 (.b 444 (.q 439 .l (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 5 (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))))))) (.k 11 (.k 3 (.k 5 (.b 470 (.b 464 (.b 460 (.q 457 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.q 461 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.q 467 (.x 3 (.d 3 7 1093) .l) (.g 7)))) (.k 3 (.k 11 (.k 5 (.k 3 (.q 479 (.x 3 (.d 3 7 1093) .l) (.k 13 (.g 3))))))))))))
private theorem o55 : G s55 c55 [] := by decide +kernel
private theorem i55 {m q} (h : Ctx m q) : V h s55 := cc h o55 (a0 h)
private def s56 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨13,2,F⟩,⟨47,7,F⟩],49,N,[2,7,17,11],(S 5)⟩
private def c56 : Cert := (.x 47 (.u 47) (.x 47 (.d 47 3 37) (.x 47 (.u 47) (.k 7 (.k 3 (.b 262 (.b 118 .a (.x 13 (.d 13 3 61) (.x 13 (.u 13) (.k 7 (.k 11 (.k 3 (.k 5 (.b 182 .a (.k 3 (.k 5 (.k 11 (.k 3 (.b 224 .a (.k 3 (.b 244 (.b 236 (.b 232 .a (.q 233 .l (.g 5))) (.k 3 (.q 239 (.x 3 (.d 3 7 1093) .l) (.q 241 (.x 3 (.d 3 7 1093) .l) (.g 3))))) (.k 5 (.k 13 (.k 3 (.b 256 (.q 251 (.x 3 (.d 3 7 1093) .l) (.k 11 (.g 3))) (.q 257 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 7 (.g 3)))))))))))))))))))))) .t))))))
private theorem o56 : G s56 c56 [] := by decide +kernel
private theorem i56 {m q} (h : Ctx m q) : V h s56 := cc h o56 (a0 h)
private def s57 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨13,2,F⟩],41,(S 44),[2,7,17,11],(S 5)⟩
private def c57 : Cert := (.q 41 (.x 41 (.u 41) (.b 1600 (.b 262 .a (.x 13 (.d 13 3 61) (.x 13 (.u 13) .z))) .t)) (.n (.x 43 (.u 43) (.k 3 (.b 560 (.b 162 .a (.x 13 (.d 13 3 61) (.x 13 (.u 13) (.b 302 .a (.k 3 (.k 5 (.b 414 .a (.k 5 (.k 3 (.b 484 .z (.k 5 (.b 522 .z (.b 542 (.b 532 (.b 528 (.q 523 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 3 (.g 17))) (.k 23 (.g 3))) (.k 13 (.k 5 (.k 3 (.k 7 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 9 757) .l))))))))) .z))))))))))))) .t)))))
private theorem o57 : G s57 c57 [s52,s55,s54,s53] := by decide +kernel
private theorem i57 {m q} (h : Ctx m q) : V h s57 := cc h o57 (a1 (i52 h) (a1 (i55 h) (a1 (i54 h) (a1 (i53 h) (a0 h)))))
private def s58 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨13,2,F⟩],49,(S 56),[2,7,17,11],(S 5)⟩
private def c58 : Cert := (.k 7 (.k 3 (.q 53 (.x 53 (.u 53) (.x 53 (.d 53 3 7) (.x 53 (.u 53) (.x 53 (.d 53 5 11) (.x 53 (.u 53) (.x 53 (.d 53 7 29) (.x 53 (.u 53) (.x 53 (.d 53 3 7) (.x 53 (.u 53) (.k 5 (.k 3 (.b 160 (.b 98 .a (.x 13 (.d 13 3 61) (.x 13 (.u 13) (.k 3 (.b 128 .a (.k 3 (.b 144 .a (.k 5 (.k 3 (.b 154 (.q 149 (.x 3 (.d 3 7 1093) .l) (.q 151 (.x 3 (.d 3 7 1093) .l) (.g 3))) (.k 5 (.q 157 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3))))))))))))) .t)))))))))))) (.g 5))))
private theorem o58 : G s58 c58 [] := by decide +kernel
private theorem i58 {m q} (h : Ctx m q) : V h s58 := cc h o58 (a0 h)
private def s59 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨13,2,F⟩,⟨61,4,F⟩],111,(S 114),[2,7,17,11,59,109],(S 5)⟩
private def c59 : Cert := (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 9 757) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.x 61 (.d 61 5 131) (.x 61 (.u 61) (.x 113 (.u 113) (.x 113 (.d 113 3 991) (.x 113 (.u 113) (.x 113 (.d 113 5 11) (.x 113 (.u 113) (.x 113 (.d 113 7 7) (.x 113 (.u 113) (.x 113 (.d 113 3 991) (.x 113 (.u 113) (.k 5 (.k 3 (.k 7 (.k 11 (.k 3 (.k 5 (.x 13 .t .l))))))))))))))))))))))))))))))
private theorem o59 : G s59 c59 [] := by decide +kernel
private theorem i59 {m q} (h : Ctx m q) : V h s59 := cc h o59 (a0 h)
private def s60 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨13,2,F⟩,⟨61,4,F⟩],101,(S 114),[2,7,17,11,59],(S 5)⟩
private def c60 : Cert := (.b 108 (.b 104 (.q 101 .l (.n (.x 3 (.d 3 7 1093) .l))) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) (.q 109 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 9 757) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.x 61 (.d 61 5 131) (.x 61 (.u 61) (.x 109 (.u 109) (.x 109 (.d 109 3 7) (.x 109 (.u 109) (.x 109 (.d 109 5 31) (.x 109 (.u 109) (.x 109 (.d 109 7 113) (.x 109 (.u 109) (.x 109 (.d 109 3 7) (.x 109 (.u 109) (.k 3 (.x 13 .t .l))))))))))))))))))))))) .z))
private theorem o60 : G s60 c60 [s59] := by decide +kernel
private theorem i60 {m q} (h : Ctx m q) : V h s60 := cc h o60 (a1 (i59 h) (a0 h))
private def s61 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨13,2,F⟩],65,(S 68),[2,7,17,11],(S 5)⟩
private def c61 : Cert := (.x 13 (.d 13 3 61) (.x 13 (.u 13) (.k 5 (.n (.x 67 (.u 67) (.x 67 (.d 67 3 7) (.x 67 (.u 67) (.k 3 (.b 98 (.b 84 .a (.k 5 (.k 3 (.b 94 (.q 89 .l (.k 7 (.g 3))) (.k 5 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 9 757) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.x 13 (.d 13 5 30941) (.x 13 (.u 13) (.x 67 (.d 67 5 761) (.x 67 (.u 67) (.x 97 (.u 97) .l))))))))))))))))))))) .t)))))))))
private theorem o61 : G s61 c61 [] := by decide +kernel
private theorem i61 {m q} (h : Ctx m q) : V h s61 := cc h o61 (a0 h)
private def s62 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨13,2,F⟩],69,(S 78),[2,7,17,11],(S 5)⟩
private def c62 : Cert := (.x 13 (.d 13 3 61) (.x 13 (.u 13) (.k 3 (.b 74 (.q 71 (.x 71 (.u 71) (.b 90 (.b 82 .a (.b 86 (.q 83 .l (.g 5)) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 9 757) .l))))))) .t)) (.n (.x 73 (.u 73) (.k 3 (.k 7 (.b 88 (.b 84 (.q 79 .l (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 5 (.g 3))) .t)))))) (.k 3 (.g 7))))))
private theorem o62 : G s62 c62 [] := by decide +kernel
private theorem i62 {m q} (h : Ctx m q) : V h s62 := cc h o62 (a0 h)
private def s63 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨13,2,F⟩],57,(S 78),[2,7,17,11],(S 5)⟩
private def c63 : Cert := (.k 3 (.b 68 (.b 64 (.q 59 (.x 59 (.u 59) (.b 122 (.b 86 .a (.x 13 (.d 13 3 61) (.x 13 (.u 13) (.k 3 (.b 104 .a (.k 3 (.b 114 .a (.k 5 (.k 3 (.k 7 (.g 11))))))))))) .t)) (.q 61 (.x 61 (.u 61) (.k 3 (.k 5 (.b 114 (.b 88 .a (.b 100 .a (.x 61 (.d 61 3 97) (.x 61 (.u 61) .z)))) .t)))) (.x 13 (.d 13 3 61) (.x 13 (.u 13) (.g 3))))) .z) .z))
private theorem o63 : G s63 c63 [s60,s61,s62] := by decide +kernel
private theorem i63 {m q} (h : Ctx m q) : V h s63 := cc h o63 (a1 (i60 h) (a1 (i61 h) (a1 (i62 h) (a0 h))))
private def s64 : State := ⟨[⟨3,4,F⟩,⟨5,1,T⟩,⟨11,1,F⟩],13,N,[2,7,17],(S 5)⟩
private def c64 : Cert := (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.b 198 (.b 50 .a (.k 3 (.b 102 .z (.x 3 (.b 142 (.b 120 (.b 112 .z (.b 116 (.q 113 (.x 113 (.u 113) (.x 113 (.d 113 3 13) (.x 113 (.u 113) (.k 5 (.k 3 (.k 7 (.k 11 (.k 3 (.k 5 (.b 190 (.b 156 .a (.b 172 .a (.b 182 .a (.k 3 (.k 5 (.k 11 (.g 3))))))) .t)))))))))) (.g 5)) (.k 3 (.g 7)))) .z) .t) .z)))) .t))))
private theorem o64 : G s64 c64 [s49,s14,s16,s48] := by decide +kernel
private theorem i64 {m q} (h : Ctx m q) : V h s64 := cc h o64 (a1 (i49 h) (a1 (i14 h) (a1 (i16 h) (a1 (i48 h) (a0 h)))))
private def s65 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨19,2,F⟩],23,(S 26),[2,7,17],(S 5)⟩
private def c65 : Cert := (.q 23 (.x 23 (.u 23) (.x 23 (.d 23 3 7) (.x 23 (.u 23) (.k 5 (.k 3 (.b 146 (.b 66 .a (.b 98 .a (.k 3 (.b 122 .a (.k 3 (.k 5 (.b 136 (.b 132 .a (.x 19 (.d 19 3 127) .a)) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.b 142 (.q 137 (.x 3 (.d 3 7 1093) .l) (.q 139 (.x 3 (.d 3 7 1093) .l) (.g 3))) (.k 11 (.g 5)))))))))))) .t)))))) (.g 5))
private theorem o65 : G s65 c65 [] := by decide +kernel
private theorem i65 {m q} (h : Ctx m q) : V h s65 := cc h o65 (a0 h)
private def s66 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨19,2,F⟩],31,(S 38),[2,7,17],(S 5)⟩
private def c66 : Cert := (.b 34 (.q 31 (.x 31 (.u 31) (.k 3 (.k 5 (.b 54 (.b 44 .a (.k 3 (.b 50 .a (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .l))))))))) .t)))) (.g 3)) (.k 5 (.n (.x 37 (.u 37) (.x 37 (.d 37 3 7) (.x 37 (.u 37) (.x 37 (.d 37 5 11) (.x 37 (.u 37) (.k 3 (.b 42 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))) .t))))))))))
private theorem o66 : G s66 c66 [] := by decide +kernel
private theorem i66 {m q} (h : Ctx m q) : V h s66 := cc h o66 (a0 h)
private def s67 : State := ⟨[⟨3,4,F⟩,⟨5,1,T⟩],17,(S 22),[2,7,17],(S 5)⟩
private def c67 : Cert := (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.k 0 (.q 19 (.x 19 (.u 19) (.k 3 (.b 38 (.b 30 (.b 26 .z (.k 3 (.n (.x 29 (.u 29) (.x 29 (.d 29 3 13) (.x 29 (.u 29) (.b 62 (.b 44 .a (.k 3 (.b 54 .a (.k 5 (.k 3 (.q 59 .l (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 19 (.d 19 3 127) .l)))))))))))))))))) .t))))))) .z) .t))) (.g 3)))))
private theorem o67 : G s67 c67 [s65,s66] := by decide +kernel
private theorem i67 {m q} (h : Ctx m q) : V h s67 := cc h o67 (a1 (i65 h) (a1 (i66 h) (a0 h)))
private def s68 : State := ⟨[⟨3,4,F⟩,⟨5,1,T⟩],11,(S 22),[2,7,17],(S 5)⟩
private def c68 : Cert := (.b 16 (.q 11 .z (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.q 13 (.x 13 (.u 13) (.k 3 (.k 0 (.b 78 (.b 38 (.b 26 .a (.k 3 (.b 34 .a (.k 5 (.n .l))))) (.k 3 (.b 56 (.b 48 (.b 44 .z (.k 3 (.n (.x 47 (.u 47) (.x 47 (.d 47 3 37) (.x 47 (.u 47) (.x 47 (.d 47 5 11) (.x 47 (.u 47) (.x 47 (.d 47 7 43) .z))))))))) .z) .z))) .t)))) (.g 3))))) .z)
private theorem o68 : G s68 c68 [s64,s57,s56,s58,s63,s67] := by decide +kernel
private theorem i68 {m q} (h : Ctx m q) : V h s68 := cc h o68 (a1 (i64 h) (a1 (i57 h) (a1 (i56 h) (a1 (i58 h) (a1 (i63 h) (a1 (i67 h) (a0 h)))))))
private def s69 : State := ⟨[⟨3,3,F⟩,⟨5,1,T⟩],11,(S 46),[2,7,17],(S 5)⟩
private def c69 : Cert := (.x 3 (.u 3) (.b 22 .z (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.b 32 (.b 28 (.q 23 (.x 23 (.u 23) (.x 23 (.d 23 3 7) (.x 23 (.u 23) (.k 5 (.k 3 (.b 32 (.q 29 (.x 29 (.u 29) (.x 29 (.d 29 3 13) (.x 29 (.u 29) (.b 40 (.b 36 .a (.q 37 .l (.g 3))) .t)))) (.n (.x 31 (.u 31) (.k 3 (.k 5 .t))))) .t)))))) (.k 5 (.g 3))) .t) .t)))))
private theorem o69 : G s69 c69 [s68] := by decide +kernel
private theorem i69 {m q} (h : Ctx m q) : V h s69 := cc h o69 (a1 (i68 h) (a0 h))
private def s70 : State := ⟨[⟨3,2,T⟩,⟨5,6,F⟩,⟨13,2,F⟩,⟨47,10,F⟩],271,(S 1370),[2,7,17],N⟩
private def c70 : Cert := (.x 13 (.d 13 3 61) (.x 13 (.u 13) (.b 610 .a (.k 13 (.b 916 .a (.k 7 (.b 1122 .a (.b 1240 .a (.k 17 (.k 11 (.k 3 (.k 29 (.b 1308 .a (.k 7 (.k 3 (.k 13 (.k 5 (.k 3 (.b 1344 (.b 1332 .a (.k 31 (.k 3 (.k 7 (.k 13 (.k 3 (.g 17))))))) (.k 5 (.k 3 (.k 19 (.k 7 (.k 3 (.k 5 (.k 23 (.k 3 (.b 1366 (.q 1361 (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)) (.k 29 (.g 3))) (.q 1367 (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 13 (.d 13 5 30941) .l))))) (.g 37))))))))))))))))))))))))))))))
private theorem o70 : G s70 c70 [] := by decide +kernel
private theorem i70 {m q} (h : Ctx m q) : V h s70 := cc h o70 (a0 h)
private def s71 : State := ⟨[⟨3,2,T⟩,⟨5,6,F⟩,⟨13,4,F⟩,⟨53,1,F⟩],313,(S 314),[2,7,17,311],N⟩
private def c71 : Cert := (.n (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 13 (.d 13 5 30941) (.x 13 (.d 13 2 7) (.x 313 (.d 313 2 157) (.x 313 (.d 313 3 181) (.x 313 (.u 313) (.x 313 (.d 313 5 11) (.x 313 (.d 313 2 157) (.x 313 (.d 313 7 29) (.x 313 (.u 313) (.x 313 (.d 313 3 181) (.x 313 (.d 313 2 157) (.k 3 (.x 53 .t .l))))))))))))))))))
private theorem o71 : G s71 c71 [] := by decide +kernel
private theorem i71 {m q} (h : Ctx m q) : V h s71 := cc h o71 (a0 h)
private def s72 : State := ⟨[⟨3,2,T⟩,⟨5,6,F⟩,⟨13,4,F⟩,⟨53,1,F⟩],307,(S 310),[2,7,17],N⟩
private def c72 : Cert := (.q 307 (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 13 (.d 13 5 30941) (.x 13 (.d 13 2 7) (.x 307 (.u 307) (.x 307 (.d 307 3 43) (.x 307 (.u 307) (.x 307 (.d 307 5 1051) (.x 307 (.u 307) (.x 307 (.d 307 7 659) (.x 307 (.u 307) (.x 307 (.d 307 3 43) (.x 307 (.u 307) (.k 3 (.x 53 .t .l))))))))))))))))) (.g 3))
private theorem o72 : G s72 c72 [] := by decide +kernel
private theorem i72 {m q} (h : Ctx m q) : V h s72 := cc h o72 (a0 h)
private def s73 : State := ⟨[⟨3,2,T⟩,⟨5,6,F⟩,⟨13,4,F⟩,⟨53,1,F⟩],293,(S 304),[2,7,17],N⟩
private def c73 : Cert := (.b 298 (.q 293 (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 13 (.d 13 5 30941) (.x 13 (.d 13 2 7) (.x 293 (.d 293 2 7) (.x 293 (.d 293 3 86143) (.x 293 (.u 293) (.x 293 (.d 293 5 17911) (.x 293 (.d 293 2 7) (.x 293 (.d 293 7 43) (.x 293 (.u 293) (.x 293 (.d 293 3 86143) (.x 293 (.d 293 2 7) (.k 5 (.k 3 (.k 13 (.k 7 (.k 3 (.k 5 (.x 53 .t .l)))))))))))))))))))))) (.k 5 (.g 3))) (.k 13 (.k 7 (.g 3))))
private theorem o73 : G s73 c73 [] := by decide +kernel
private theorem i73 {m q} (h : Ctx m q) : V h s73 := cc h o73 (a0 h)
private def s74 : State := ⟨[⟨3,2,T⟩,⟨5,6,F⟩,⟨13,4,F⟩,⟨53,1,F⟩],263,(S 288),[2,7,17],N⟩
private def c74 : Cert := (.b 276 .a (.b 282 (.q 277 .l (.k 3 (.n (.x 5 (.d 5 7 19531) .l)))) (.q 283 (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 13 (.d 13 5 30941) (.x 13 (.d 13 2 7) (.x 283 (.u 283) (.x 283 (.d 283 3 73) (.x 283 (.u 283) (.x 283 (.d 283 5 31) (.x 283 (.u 283) (.x 283 (.d 283 7 239) (.x 283 (.u 283) (.x 283 (.d 283 3 73) (.x 283 (.u 283) (.k 3 (.k 7 (.k 17 (.k 3 (.x 53 .t .l)))))))))))))))))))) (.k 3 (.g 7)))))
private theorem o74 : G s74 c74 [] := by decide +kernel
private theorem i74 {m q} (h : Ctx m q) : V h s74 := cc h o74 (a0 h)
private def s75 : State := ⟨[⟨3,2,T⟩,⟨5,6,F⟩,⟨13,2,F⟩],53,(S 58),[2,7,17],N⟩
private def c75 : Cert := (.q 53 (.k 5 (.k 3 (.b 314 (.b 136 .a (.x 13 (.d 13 3 61) (.x 13 (.u 13) (.b 208 .a (.k 11 (.b 258 .a (.k 7 (.k 3 (.b 288 .z (.k 17 (.k 3 (.b 304 .z (.k 5 (.b 310 .z (.q 311 (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 13 (.d 13 5 30941) (.x 13 (.d 13 2 7) (.x 311 (.u 311) (.x 311 (.d 311 3 19) (.x 311 (.u 311) (.x 311 (.d 311 5 11) (.x 311 (.u 311) (.x 311 (.d 311 7 197) (.x 311 (.u 311) (.x 311 (.d 311 3 19) (.x 311 (.u 311) (.x 53 .t .l)))))))))))))))) .z))))))))))))))) .t))) (.k 5 (.g 3)))
private theorem o75 : G s75 c75 [s74,s73,s72,s71] := by decide +kernel
private theorem i75 {m q} (h : Ctx m q) : V h s75 := cc h o75 (a1 (i74 h) (a1 (i73 h) (a1 (i72 h) (a1 (i71 h) (a0 h)))))
private def s76 : State := ⟨[⟨3,2,T⟩,⟨5,6,F⟩,⟨13,2,F⟩,⟨61,6,F⟩],167,(S 176),[2,7,17,59],N⟩
private def c76 : Cert := (.b 172 (.q 167 (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 167 (.u 167) (.x 167 (.d 167 3 28057) (.x 167 (.u 167) (.x 167 (.d 167 5 71) (.x 167 (.u 167) (.x 167 (.d 167 7 701) (.x 167 (.u 167) (.x 167 (.d 167 3 28057) (.x 167 (.u 167) (.k 13 (.k 3 (.x 13 .t .l)))))))))))))))) (.k 13 (.g 3))) (.q 173 (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 173 (.d 173 2 29) (.x 173 (.d 173 3 30103) (.x 173 (.u 173) (.x 173 (.d 173 5 9431) (.x 173 (.d 173 2 29) (.k 5 (.k 3 (.x 13 .t .l)))))))))))) (.g 5)))
private theorem o76 : G s76 c76 [] := by decide +kernel
private theorem i76 {m q} (h : Ctx m q) : V h s76 := cc h o76 (a0 h)
private def s77 : State := ⟨[⟨3,2,T⟩,⟨5,6,F⟩,⟨13,2,F⟩],61,(S 62),[2,7,17,59],N⟩
private def c77 : Cert := (.n (.x 61 (.d 61 2 31) (.k 3 (.k 5 (.b 176 (.b 108 .a (.x 61 (.d 61 3 97) (.x 61 (.u 61) (.b 138 .a (.x 61 (.d 61 5 131) (.x 61 (.d 61 2 31) (.b 156 .a (.b 166 (.b 162 (.q 157 .l (.k 3 (.g 7))) (.q 163 (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 163 (.u 163) (.x 163 (.d 163 3 7) (.x 163 (.u 163) (.x 163 (.d 163 5 11) (.x 163 (.u 163) (.k 3 (.x 13 .t .l))))))))))) (.g 3))) .z)))))))) .t)))))
private theorem o77 : G s77 c77 [s76] := by decide +kernel
private theorem i77 {m q} (h : Ctx m q) : V h s77 := cc h o77 (a1 (i76 h) (a0 h))
private def s78 : State := ⟨[⟨3,2,T⟩,⟨5,6,F⟩,⟨13,2,F⟩],67,(S 72),[2,7,17],N⟩
private def c78 : Cert := (.x 13 (.d 13 3 61) (.x 13 (.u 13) (.q 67 (.x 67 (.u 67) (.x 67 (.d 67 3 7) (.x 67 (.u 67) (.k 3 (.b 140 (.b 100 .a (.b 118 .a (.k 7 (.k 11 (.k 3 (.k 5 (.b 134 .a (.k 3 (.q 137 .l (.n (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 13 (.d 13 5 30941) (.x 13 (.d 13 2 7) (.x 67 (.d 67 5 761) (.x 67 (.u 67) (.x 139 (.u 139) .l))))))))))))))))))) .t))))) (.k 3 (.n (.x 71 (.u 71) (.b 124 (.b 96 .a (.b 110 .a (.k 3 (.b 118 .a (.k 7 (.k 11 (.g 3))))))) .t)))))))
private theorem o78 : G s78 c78 [] := by decide +kernel
private theorem i78 {m q} (h : Ctx m q) : V h s78 := cc h o78 (a0 h)
private def s79 : State := ⟨[⟨3,2,T⟩,⟨5,6,F⟩,⟨13,4,F⟩],73,(S 90),[2,7,17],N⟩
private def c79 : Cert := (.b 82 (.b 78 (.q 73 (.x 73 (.d 73 2 37) (.k 3 (.k 7 (.b 118 (.b 96 .a (.b 106 .a (.b 112 .a (.q 113 .l (.k 5 (.g 3)))))) .t)))) (.k 3 (.g 7))) (.q 79 (.x 79 (.u 79) (.x 79 (.d 79 3 7) (.x 79 (.u 79) (.k 3 (.b 106 (.b 94 .a (.k 5 (.b 102 .a (.q 103 .l (.g 3))))) .t))))) (.g 3))) (.b 86 (.q 83 (.x 83 (.u 83) (.x 83 (.d 83 3 19) (.x 83 (.u 83) (.k 5 (.k 3 (.b 100 (.b 94 .a (.k 5 (.q 97 .l (.g 3)))) .t)))))) (.g 5)) (.k 3 (.n (.k 7 .t)))))
private theorem o79 : G s79 c79 [] := by decide +kernel
private theorem i79 {m q} (h : Ctx m q) : V h s79 := cc h o79 (a0 h)
private def s80 : State := ⟨[⟨3,2,T⟩,⟨5,6,F⟩,⟨13,2,F⟩],59,(S 90),[2,7,17],N⟩
private def c80 : Cert := (.b 72 (.b 66 (.b 62 (.q 59 (.x 59 (.u 59) (.b 194 (.b 108 .a (.x 13 (.d 13 3 61) (.x 13 (.u 13) (.b 146 .a (.k 3 (.b 170 .a (.k 3 (.b 184 .a (.k 5 (.k 11 (.k 3 (.q 191 .l (.n .l))))))))))))) .t)) .z) (.x 13 (.d 13 3 61) (.x 13 (.u 13) (.k 3 (.g 5))))) .z) (.x 13 (.d 13 3 61) (.x 13 (.u 13) .z)))
private theorem o80 : G s80 c80 [s77,s78,s79] := by decide +kernel
private theorem i80 {m q} (h : Ctx m q) : V h s80 := cc h o80 (a1 (i77 h) (a1 (i78 h) (a1 (i79 h) (a0 h))))
private def s81 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8287,(S 8302),[2,7,17],N⟩
private def c81 : Cert := (.b 8294 (.b 8290 (.q 8287 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.q 8291 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.q 8297 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 43 (.g 3)))))
private theorem o81 : G s81 c81 [] := by decide +kernel
private theorem i81 {m q} (h : Ctx m q) : V h s81 := cc h o81 (a0 h)
private def s82 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8233,(S 8268),[2,7,17],N⟩
private def c82 : Cert := (.b 8250 (.b 8242 (.b 8238 (.q 8233 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l))))) (.k 7 (.g 3))) (.b 8246 (.q 8243 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5)) (.k 3 (.g 73)))) (.k 37 (.k 3 (.k 5 (.k 23 (.k 3 (.k 11 (.q 8263 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 7))))))))))
private theorem o82 : G s82 c82 [] := by decide +kernel
private theorem i82 {m q} (h : Ctx m q) : V h s82 := cc h o82 (a0 h)
private def s83 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8161,(S 8232),[2,7,17],N⟩
private def c83 : Cert := (.b 8196 .a (.k 7 (.k 3 (.k 59 (.k 13 (.k 3 (.k 29 (.b 8220 (.b 8214 (.q 8209 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 43))) (.k 5 (.k 3 (.n (.x 3 (.d 3 13 797161) .l))))) (.b 8226 (.q 8221 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 5))) (.k 19 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l))))))))))))))
private theorem o83 : G s83 c83 [] := by decide +kernel
private theorem i83 {m q} (h : Ctx m q) : V h s83 := cc h o83 (a0 h)
private def s84 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8353,(S 8382),[2,7,17],N⟩
private def c84 : Cert := (.b 8368 (.b 8360 (.b 8356 (.q 8353 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 61 (.g 13))) (.k 3 (.q 8363 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))))) (.b 8376 (.b 8372 (.q 8369 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 11)) (.k 3 (.g 5))) (.q 8377 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 17)))))
private theorem o84 : G s84 c84 [] := by decide +kernel
private theorem i84 {m q} (h : Ctx m q) : V h s84 := cc h o84 (a0 h)
private def s85 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8423,(S 8438),[2,7,17],N⟩
private def c85 : Cert := (.b 8430 (.b 8426 (.q 8423 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.b 8434 (.q 8431 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 5 (.g 11))))
private theorem o85 : G s85 c85 [] := by decide +kernel
private theorem i85 {m q} (h : Ctx m q) : V h s85 := cc h o85 (a0 h)
private def s86 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8387,(S 8420),[2,7,17],N⟩
private def c86 : Cert := (.b 8404 (.b 8396 (.b 8392 (.q 8387 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 8389 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 7 (.g 5))) (.k 3 (.k 37 (.k 31 (.g 3))))) (.k 5 (.k 7 (.k 3 (.k 13 (.k 47 (.k 3 (.k 19 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))))
private theorem o86 : G s86 c86 [] := by decide +kernel
private theorem i86 {m q} (h : Ctx m q) : V h s86 := cc h o86 (a0 h)
private def s87 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8311,(S 8382),[2,7,17],N⟩
private def c87 : Cert := (.b 8346 (.b 8328 (.b 8320 (.b 8316 (.q 8311 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))) (.q 8317 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 53 (.k 7 (.k 3 (.g 11))))) (.b 8338 (.b 8334 (.q 8329 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 13))) (.k 5 (.g 3))) (.k 31 (.k 19 (.k 3 (.g 5)))))) (.k 17 (.k 3 (.k 7 .z))))
private theorem o87 : G s87 c87 [s84] := by decide +kernel
private theorem i87 {m q} (h : Ctx m q) : V h s87 := cc h o87 (a1 (i84 h) (a0 h))
private def s88 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8497,(S 8528),[2,7,17],N⟩
private def c88 : Cert := (.k 29 (.k 3 (.b 8514 (.b 8508 (.b 8504 (.q 8501 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 11)) (.k 3 (.g 47))) (.k 67 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))) (.k 5 (.k 3 (.k 7 (.b 8524 (.q 8521 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))))
private theorem o88 : G s88 c88 [] := by decide +kernel
private theorem i88 {m q} (h : Ctx m q) : V h s88 := cc h o88 (a0 h)
private def s89 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8537,(S 8566),[2,7,17],N⟩
private def c89 : Cert := (.b 8552 (.b 8544 (.b 8540 (.q 8537 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 5 (.k 3 (.k 83 (.g 17))))) (.k 3 (.k 5 (.k 43 (.k 3 (.k 7 (.q 8563 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))))))))
private theorem o89 : G s89 c89 [] := by decide +kernel
private theorem i89 {m q} (h : Ctx m q) : V h s89 := cc h o89 (a0 h)
private def s90 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8461,(S 8528),[2,7,17],N⟩
private def c90 : Cert := (.b 8494 (.b 8478 (.b 8470 (.b 8466 (.q 8461 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))) (.q 8467 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 43 (.k 37 (.k 3 (.g 7))))) (.k 61 (.k 3 (.k 17 (.k 5 (.k 3 (.k 13 (.k 7 (.g 3))))))))) (.k 5 .z))
private theorem o90 : G s90 c90 [s88] := by decide +kernel
private theorem i90 {m q} (h : Ctx m q) : V h s90 := cc h o90 (a1 (i88 h) (a0 h))
private def s91 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8453,(S 8596),[2,7,17],N⟩
private def c91 : Cert := (.k 79 (.k 5 (.k 3 (.k 11 (.b 8528 .z (.k 3 (.k 19 (.k 7 (.k 3 (.b 8566 .z (.k 13 (.k 11 (.k 3 (.b 8584 (.b 8578 (.q 8573 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.k 23 (.q 8581 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)))) (.k 5 (.k 31 (.k 3 (.k 11 (.k 13 (.g 3))))))))))))))))))))
private theorem o91 : G s91 c91 [s90,s89] := by decide +kernel
private theorem i91 {m q} (h : Ctx m q) : V h s91 := cc h o91 (a1 (i90 h) (a1 (i89 h) (a0 h)))
private def s92 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8303,(S 8596),[2,7,17],N⟩
private def c92 : Cert := (.k 19 (.k 5 (.k 3 (.k 7 (.b 8452 (.b 8382 .z (.k 83 (.k 3 (.b 8420 .z (.k 3 (.b 8438 .z (.k 3 (.k 23 (.b 8448 (.q 8443 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 7 (.g 3))))))))))) .z)))))
private theorem o92 : G s92 c92 [s87,s86,s85,s91] := by decide +kernel
private theorem i92 {m q} (h : Ctx m q) : V h s92 := cc h o92 (a1 (i87 h) (a1 (i86 h) (a1 (i85 h) (a1 (i91 h) (a0 h)))))
private def s93 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8597,(S 8616),[2,7,17],N⟩
private def c93 : Cert := (.b 8606 (.b 8602 (.q 8597 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 8599 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 7 (.g 5))) (.k 3 (.b 8612 (.q 8609 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 79)) (.k 3 (.g 5)))))
private theorem o93 : G s93 c93 [] := by decide +kernel
private theorem i93 {m q} (h : Ctx m q) : V h s93 := cc h o93 (a0 h)
private def s94 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8641,(S 8672),[2,7,17],N⟩
private def c94 : Cert := (.b 8656 (.b 8648 (.b 8644 (.q 8641 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.k 41 (.k 17 (.g 3))))) (.k 11 (.k 7 (.k 3 (.b 8668 (.q 8663 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.q 8669 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 13)))))))
private theorem o94 : G s94 c94 [] := by decide +kernel
private theorem i94 {m q} (h : Ctx m q) : V h s94 := cc h o94 (a0 h)
private def s95 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8677,(S 8694),[2,7,17],N⟩
private def c95 : Cert := (.b 8686 (.b 8682 (.q 8677 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 19 (.g 3))) (.k 7 (.q 8689 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))
private theorem o95 : G s95 c95 [] := by decide +kernel
private theorem i95 {m q} (h : Ctx m q) : V h s95 := cc h o95 (a0 h)
private def s96 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8731,(S 8748),[2,7,17],N⟩
private def c96 : Cert := (.b 8740 (.b 8736 (.q 8731 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))) (.q 8737 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.b 8744 (.q 8741 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 7)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))
private theorem o96 : G s96 c96 [] := by decide +kernel
private theorem i96 {m q} (h : Ctx m q) : V h s96 := cc h o96 (a0 h)
private def s97 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8677,(S 8712),[2,7,17],N⟩
private def c97 : Cert := (.b 8694 .z (.k 5 (.k 3 (.b 8706 (.b 8702 (.q 8699 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 7)) (.k 3 (.g 5))) (.q 8707 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 31)))))))
private theorem o97 : G s97 c97 [s95] := by decide +kernel
private theorem i97 {m q} (h : Ctx m q) : V h s97 := cc h o97 (a1 (i95 h) (a0 h))
private def s98 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8597,(S 8672),[2,7,17],N⟩
private def c98 : Cert := (.b 8634 (.b 8616 .z (.k 7 (.k 3 (.k 37 (.b 8628 (.q 8623 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.q 8629 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 89)))))))) (.k 5 (.k 3 (.k 53 .z))))
private theorem o98 : G s98 c98 [s93,s94] := by decide +kernel
private theorem i98 {m q} (h : Ctx m q) : V h s98 := cc h o98 (a1 (i93 h) (a1 (i94 h) (a0 h)))
private def s99 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8753,(S 8772),[2,7,17],N⟩
private def c99 : Cert := (.b 8762 (.b 8758 (.q 8753 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.k 19 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.k 5 (.k 11 (.k 3 (.g 7))))))
private theorem o99 : G s99 c99 [] := by decide +kernel
private theorem i99 {m q} (h : Ctx m q) : V h s99 := cc h o99 (a0 h)
private def s100 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8797,(S 8828),[2,7,17],N⟩
private def c100 : Cert := (.k 19 (.k 3 (.k 13 (.b 8816 (.b 8810 (.b 8806 (.q 8803 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.q 8807 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 23))) (.k 3 (.k 7 (.g 5)))) (.k 3 (.b 8824 (.q 8819 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 8821 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 5 (.g 7))))))))
private theorem o100 : G s100 c100 [] := by decide +kernel
private theorem i100 {m q} (h : Ctx m q) : V h s100 := cc h o100 (a0 h)
private def s101 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8831,(S 8848),[2,7,17],N⟩
private def c101 : Cert := (.b 8840 (.b 8836 (.q 8831 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 11 (.g 3))) (.q 8837 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.k 37 (.k 5 (.g 3)))))
private theorem o101 : G s101 c101 [] := by decide +kernel
private theorem i101 {m q} (h : Ctx m q) : V h s101 := cc h o101 (a0 h)
private def s102 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8867,(S 8902),[2,7,17],N⟩
private def c102 : Cert := (.b 8884 (.b 8876 (.b 8872 (.q 8867 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 7 (.g 3))) (.k 19 (.g 5))) (.k 3 (.k 13 (.k 83 (.g 3))))) (.k 5 (.b 8894 (.b 8890 (.q 8887 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 17 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.k 7 (.k 11 (.g 3)))))))
private theorem o102 : G s102 c102 [] := by decide +kernel
private theorem i102 {m q} (h : Ctx m q) : V h s102 := cc h o102 (a0 h)
private def s103 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8829,(S 8902),[2,7,17],N⟩
private def c103 : Cert := (.k 3 (.b 8866 (.b 8848 .z (.b 8858 (.b 8854 (.q 8849 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 53 (.g 3))) (.k 5 (.g 17))) (.k 3 (.q 8861 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 8863 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)))))) .z))
private theorem o103 : G s103 c103 [s101,s102] := by decide +kernel
private theorem i103 {m q} (h : Ctx m q) : V h s103 := cc h o103 (a1 (i101 h) (a1 (i102 h) (a0 h)))
private def s104 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8749,(S 8902),[2,7,17],N⟩
private def c104 : Cert := (.k 13 (.k 3 (.b 8828 (.b 8790 (.b 8772 .z (.k 31 (.k 3 (.k 67 (.b 8784 (.q 8779 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 5 (.k 3 (.g 11)))))))) (.k 59 (.k 3 (.k 5 .z)))) .z)))
private theorem o104 : G s104 c104 [s99,s100,s103] := by decide +kernel
private theorem i104 {m q} (h : Ctx m q) : V h s104 := cc h o104 (a1 (i99 h) (a1 (i100 h) (a1 (i103 h) (a0 h))))
private def s105 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8923,(S 8942),[2,7,17],N⟩
private def c105 : Cert := (.b 8932 (.b 8928 (.q 8923 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 79))) (.q 8929 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.b 8938 (.q 8933 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.k 7 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))
private theorem o105 : G s105 c105 [] := by decide +kernel
private theorem i105 {m q} (h : Ctx m q) : V h s105 := cc h o105 (a0 h)
private def s106 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8961,(S 8996),[2,7,17],N⟩
private def c106 : Cert := (.k 3 (.b 8980 (.b 8972 (.b 8968 (.q 8963 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.q 8969 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.k 5 (.k 47 (.g 3))))) (.k 7 (.k 13 (.k 3 (.k 11 (.k 89 (.k 3 (.k 17 (.g 5))))))))))
private theorem o106 : G s106 c106 [] := by decide +kernel
private theorem i106 {m q} (h : Ctx m q) : V h s106 := cc h o106 (a0 h)
private def s107 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8999,(S 9008),[2,7,17],N⟩
private def c107 : Cert := (.b 9004 (.q 8999 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 9001 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))))))
private theorem o107 : G s107 c107 [] := by decide +kernel
private theorem i107 {m q} (h : Ctx m q) : V h s107 := cc h o107 (a0 h)
private def s108 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],9041,(S 9054),[2,7,17],N⟩
private def c108 : Cert := (.b 9048 (.b 9044 (.q 9041 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))))) (.k 3 (.g 83))) (.q 9049 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 3 (.g 11))))
private theorem o108 : G s108 c108 [] := by decide +kernel
private theorem i108 {m q} (h : Ctx m q) : V h s108 := cc h o108 (a0 h)
private def s109 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8999,(S 9034),[2,7,17],N⟩
private def c109 : Cert := (.b 9016 (.b 9008 .z (.k 3 (.q 9011 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.q 9013 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3))))) (.k 71 (.k 29 (.k 3 (.k 7 (.k 5 (.k 3 (.q 9029 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 11 (.g 3))))))))))
private theorem o109 : G s109 c109 [s107] := by decide +kernel
private theorem i109 {m q} (h : Ctx m q) : V h s109 := cc h o109 (a1 (i107 h) (a0 h))
private def s110 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8997,(S 9068),[2,7,17],N⟩
private def c110 : Cert := (.k 3 (.b 9034 .z (.k 5 (.k 7 (.k 3 (.b 9054 .z (.k 5 (.k 3 (.b 9064 (.q 9059 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 13 (.g 3))) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))))))))))))))
private theorem o110 : G s110 c110 [s109,s108] := by decide +kernel
private theorem i110 {m q} (h : Ctx m q) : V h s110 := cc h o110 (a1 (i109 h) (a1 (i108 h) (a0 h)))
private def s111 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],9127,(S 9140),[2,7,17],N⟩
private def c111 : Cert := (.b 9134 (.b 9130 (.q 9127 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)) (.k 23 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l))))))))) (.k 3 (.q 9137 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 13))))
private theorem o111 : G s111 c111 [] := by decide +kernel
private theorem i111 {m q} (h : Ctx m q) : V h s111 := cc h o111 (a0 h)
private def s112 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],9091,(S 9122),[2,7,17],N⟩
private def c112 : Cert := (.b 9106 (.b 9098 (.b 9094 (.q 9091 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)) (.k 5 (.g 11))) (.k 3 (.k 19 (.q 9103 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3))))) (.k 7 (.b 9116 (.b 9112 (.q 9109 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)) (.k 13 (.g 5))) (.k 3 (.k 11 (.g 7))))))
private theorem o112 : G s112 c112 [] := by decide +kernel
private theorem i112 {m q} (h : Ctx m q) : V h s112 := cc h o112 (a0 h)
private def s113 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],9173,(S 9186),[2,7,17],N⟩
private def c113 : Cert := (.b 9180 (.b 9176 (.q 9173 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.g 5)) (.k 3 (.g 67))) (.q 9181 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.k 3 (.g 5))))
private theorem o113 : G s113 c113 [] := by decide +kernel
private theorem i113 {m q} (h : Ctx m q) : V h s113 := cc h o113 (a0 h)
private def s114 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],9203,(S 9216),[2,7,17],N⟩
private def c114 : Cert := (.b 9210 (.b 9206 (.q 9203 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.g 5)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) .l))))))))))) (.k 61 (.k 3 (.g 5))))
private theorem o114 : G s114 c114 [] := by decide +kernel
private theorem i114 {m q} (h : Ctx m q) : V h s114 := cc h o114 (a0 h)
private def s115 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],9187,(S 9216),[2,7,17],N⟩
private def c115 : Cert := (.b 9202 (.b 9194 (.b 9190 (.q 9187 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.g 3)) (.k 7 (.g 29))) (.k 3 (.k 17 (.q 9199 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.g 3))))) .z)
private theorem o115 : G s115 c115 [s114] := by decide +kernel
private theorem i115 {m q} (h : Ctx m q) : V h s115 := cc h o115 (a1 (i114 h) (a0 h))
private def s116 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],9155,(S 9216),[2,7,17],N⟩
private def c116 : Cert := (.k 5 (.b 9186 (.b 9172 (.b 9164 (.b 9160 (.q 9157 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)) (.q 9161 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 7))) (.k 3 (.k 89 (.k 53 (.g 3))))) .z) .z))
private theorem o116 : G s116 c116 [s113,s115] := by decide +kernel
private theorem i116 {m q} (h : Ctx m q) : V h s116 := cc h o116 (a1 (i113 h) (a1 (i115 h) (a0 h)))
private def s117 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],9069,(S 9216),[2,7,17],N⟩
private def c117 : Cert := (.k 3 (.k 47 (.k 43 (.k 3 (.k 29 (.k 7 (.k 3 (.k 31 (.k 5 (.k 3 (.k 61 (.b 9154 (.b 9122 .z (.k 3 (.k 5 (.b 9140 .z (.k 3 (.k 41 (.k 5 (.k 3 (.k 7 (.q 9151 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3))))))))))) .z))))))))))))
private theorem o117 : G s117 c117 [s112,s111,s116] := by decide +kernel
private theorem i117 {m q} (h : Ctx m q) : V h s117 := cc h o117 (a1 (i112 h) (a1 (i111 h) (a1 (i116 h) (a0 h))))
private def s118 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8597,(S 8902),[2,7,17],N⟩
private def c118 : Cert := (.b 8748 (.b 8672 .z (.k 3 (.k 5 (.b 8712 .z (.b 8730 (.b 8722 (.b 8718 (.q 8713 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 23))) (.q 8719 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 11 (.k 5 (.k 3 (.g 7))))) .z))))) .z)
private theorem o118 : G s118 c118 [s98,s97,s96,s104] := by decide +kernel
private theorem i118 {m q} (h : Ctx m q) : V h s118 := cc h o118 (a1 (i98 h) (a1 (i97 h) (a1 (i96 h) (a1 (i104 h) (a0 h)))))
private def s119 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,10,F⟩],8017,(S 8596),[2,7,17],N⟩
private def c119 : Cert := (.b 8302 (.b 8158 .a (.k 41 (.b 8232 .z (.b 8268 .z (.b 8286 (.b 8278 (.b 8274 (.q 8269 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 5 (.g 3))) (.k 17 (.k 7 (.k 3 (.g 5))))) .z))))) .z)
private theorem o119 : G s119 c119 [s83,s82,s81,s92] := by decide +kernel
private theorem i119 {m q} (h : Ctx m q) : V h s119 := cc h o119 (a1 (i83 h) (a1 (i82 h) (a1 (i81 h) (a1 (i92 h) (a0 h)))))
private def s120 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨97,4,F⟩],5259,(S 9216),[2,7,17],N⟩
private def c120 : Cert := (.x 97 (.d 97 5 11) (.x 97 (.d 97 2 7) (.x 97 (.d 97 7 43) (.x 97 (.u 97) (.x 97 (.d 97 3 3169) (.x 97 (.d 97 2 7) (.k 3 (.b 6964 .a (.k 5 (.b 8012 .a (.k 3 (.k 5 (.b 8596 .z (.b 8902 .z (.k 29 (.k 5 (.k 3 (.k 59 (.k 7 (.k 3 (.k 5 (.k 37 (.k 3 (.k 11 (.b 9068 (.b 8996 (.b 8960 (.b 8942 .z (.k 3 (.k 5 (.k 23 (.k 3 (.b 8956 (.q 8951 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 7 (.g 3))) (.k 13 (.g 17)))))))) .z) .z) .z)))))))))))))))))))))))))
private theorem o120 : G s120 c120 [s119,s118,s105,s106,s110,s117] := by decide +kernel
private theorem i120 {m q} (h : Ctx m q) : V h s120 := cc h o120 (a1 (i119 h) (a1 (i118 h) (a1 (i105 h) (a1 (i106 h) (a1 (i110 h) (a1 (i117 h) (a0 h)))))))
private def s121 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨101,2,F⟩],1877,(S 1890),[2,7,17],N⟩
private def c121 : Cert := (.b 1884 (.b 1880 (.q 1877 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.g 7))) (.k 5 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))
private theorem o121 : G s121 c121 [] := by decide +kernel
private theorem i121 {m q} (h : Ctx m q) : V h s121 := cc h o121 (a0 h)
private def s122 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨101,2,F⟩],1891,(S 1920),[2,7,17],N⟩
private def c122 : Cert := (.k 31 (.k 3 (.k 5 (.k 7 (.k 3 (.b 1910 (.b 1906 (.q 1901 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 11 (.g 3))) (.q 1907 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 23))) (.k 3 (.b 1916 (.q 1913 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 5)) (.k 3 (.g 19))))))))))
private theorem o122 : G s122 c122 [] := by decide +kernel
private theorem i122 {m q} (h : Ctx m q) : V h s122 := cc h o122 (a0 h)
private def s123 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨101,2,F⟩],1343,(S 1920),[2,7,17],N⟩
private def c123 : Cert := (.k 17 (.k 5 (.k 3 (.k 19 (.k 7 (.k 3 (.k 5 (.k 23 (.k 3 (.b 1616 .a (.k 3 (.b 1764 .a (.k 5 (.k 3 (.k 29 (.k 7 (.k 3 (.k 5 (.b 1848 .a (.k 43 (.k 3 (.k 17 (.k 5 (.k 3 (.k 11 (.b 1890 (.b 1876 (.b 1868 (.b 1864 .a (.k 5 (.n .l))) (.k 3 (.q 1871 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 1873 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))))) .z) .z))))))))))))))))))))))))))
private theorem o123 : G s123 c123 [s121,s122] := by decide +kernel
private theorem i123 {m q} (h : Ctx m q) : V h s123 := cc h o123 (a1 (i121 h) (a1 (i122 h) (a0 h)))
private def s124 : State := ⟨[⟨3,11,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨103,2,F⟩],739,(S 1398),[2,7,17,101],N⟩
private def c124 : Cert := (.x 3 (.u 3) (.b 1016 .a (.k 3 (.b 1194 .a (.k 5 (.k 3 (.k 11 (.b 1296 .a (.b 1346 .a (.k 3 (.k 19 (.k 7 (.k 3 (.k 5 (.k 23 (.k 3 (.b 1380 (.b 1370 .a (.k 3 (.b 1376 (.q 1373 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5)) (.k 3 (.g 7))))) (.b 1390 (.b 1386 (.q 1381 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))) (.k 19 (.g 3))) (.k 13 (.k 7 (.k 3 (.g 11))))))))))))))))))))))
private theorem o124 : G s124 c124 [] := by decide +kernel
private theorem i124 {m q} (h : Ctx m q) : V h s124 := cc h o124 (a0 h)
private def s125 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,2,F⟩,⟨101,1,F⟩],103,N,[2,7,17],N⟩
private def c125 : Cert := (.x 101 (.d 101 2 17) (.b 1920 (.b 444 .a (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 19 (.d 19 5 151) (.x 19 (.u 19) (.k 5 (.k 3 (.b 928 .a (.x 19 (.d 19 7 701) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 3 (.r 3 1093 F .t) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 1336 .a (.k 7 (.k 13 (.k 3 .z)))))))))))))))))))))) .t))
private theorem o125 : G s125 c125 [s123] := by decide +kernel
private theorem i125 {m q} (h : Ctx m q) : V h s125 := cc h o125 (a1 (i123 h) (a0 h))
private def s126 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,6,F⟩,⟨107,10,F⟩],679,(S 718),[2,7,17],N⟩
private def c126 : Cert := (.k 7 (.k 3 (.b 700 (.b 692 (.b 688 (.x 3 .t .a) (.k 13 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.k 5 (.k 17 (.g 3))))) (.b 710 (.b 706 (.x 3 .t .a) (.x 19 (.d 19 7 701) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.k 7 (.n (.x 3 (.d 3 7 1093) .l)))))))) (.x 19 (.d 19 7 701) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.k 3 (.k 23 (.k 5 (.g 3))))))))))))
private theorem o126 : G s126 c126 [] := by decide +kernel
private theorem i126 {m q} (h : Ctx m q) : V h s126 := cc h o126 (a0 h)
private def s127 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨107,10,F⟩],817,(S 926),[2,7,17],N⟩
private def c127 : Cert := (.k 19 (.k 3 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 872 .a (.k 3 (.k 5 (.b 902 .a (.k 3 (.k 5 (.b 916 (.b 912 .a (.k 11 (.g 3))) (.k 7 (.b 922 (.q 919 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 13 (.g 5)))))))))))))))))))
private theorem o127 : G s127 c127 [] := by decide +kernel
private theorem i127 {m q} (h : Ctx m q) : V h s127 := cc h o127 (a0 h)
private def s128 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,6,F⟩,⟨107,10,F⟩],557,(S 718),[2,7,17],N⟩
private def c128 : Cert := (.b 632 .a (.k 3 (.k 5 (.k 7 (.k 3 (.b 678 (.b 660 (.b 650 (.b 646 (.x 3 (.r 3 1093 F .t) .a) (.x 3 (.r 3 1093 F .t) .a)) (.k 3 (.b 656 (.x 3 .t .a) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))))) (.b 670 (.b 666 (.x 3 .t .a) (.k 23 (.g 3))) (.k 11 (.x 3 .t .a)))) .z))))))
private theorem o128 : G s128 c128 [s126] := by decide +kernel
private theorem i128 {m q} (h : Ctx m q) : V h s128 := cc h o128 (a1 (i126 h) (a0 h))
private def s129 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,3,F⟩,⟨107,4,F⟩],319,(S 926),[2,7,17],N⟩
private def c129 : Cert := (.x 19 (.u 19) (.x 19 (.d 19 5 151) (.x 19 (.u 19) (.x 107 (.d 107 5 211) (.x 107 (.u 107) (.x 107 (.d 107 7 29) (.x 107 (.u 107) (.x 107 (.d 107 3 7) (.x 107 (.u 107) (.k 11 (.k 3 (.k 17 (.k 5 (.k 3 (.k 7 (.b 554 .a (.k 3 (.b 718 .z (.x 19 (.d 19 7 701) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.b 816 (.b 766 (.b 742 (.b 730 (.b 724 (.x 3 .t .a) (.k 5 (.x 3 .t .a))) (.k 17 (.x 3 .t .a))) (.x 3 .t .a)) (.k 13 (.x 3 .t (.x 3 (.u 3) .a)))) .z)))))))))))))))))))))))
private theorem o129 : G s129 c129 [s128,s127] := by decide +kernel
private theorem i129 {m q} (h : Ctx m q) : V h s129 := cc h o129 (a1 (i128 h) (a1 (i127 h) (a0 h)))
private def s130 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,6,F⟩,⟨109,10,F⟩],679,(S 716),[2,7,17,107],N⟩
private def c130 : Cert := (.k 7 (.k 3 (.b 700 (.b 692 (.b 688 (.x 3 .t .a) (.k 13 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.k 5 (.k 17 (.g 3))))) (.b 708 (.b 704 (.x 3 .t (.x 3 (.u 3) .a)) (.x 19 (.d 19 7 701) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.k 3 (.g 7))))))) (.x 19 (.d 19 7 701) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.b 712 (.x 3 .t (.x 3 (.u 3) .a)) (.k 23 (.g 5)))))))))))
private theorem o130 : G s130 c130 [] := by decide +kernel
private theorem i130 {m q} (h : Ctx m q) : V h s130 := cc h o130 (a0 h)
private def s131 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,10,F⟩,⟨109,10,F⟩],759,(S 798),[2,7,17,107],N⟩
private def c131 : Cert := (.k 3 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 780 .a (.k 11 (.k 3 (.k 5 (.b 792 (.q 787 .l (.k 3 (.g 7))) (.k 13 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 797 (.d 797 2 7) .l))))))))))))))))))))))))
private theorem o131 : G s131 c131 [] := by decide +kernel
private theorem i131 {m q} (h : Ctx m q) : V h s131 := cc h o131 (a0 h)
private def s132 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,6,F⟩,⟨109,10,F⟩],717,(S 798),[2,7,17,107],N⟩
private def c132 : Cert := (.x 19 (.d 19 7 701) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.k 3 (.b 758 (.b 738 (.b 728 (.b 724 (.x 3 .t (.x 3 (.u 3) .a)) (.k 5 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) (.k 3 (.k 17 (.x 3 .t (.x 3 (.u 3) .a))))) (.x 3 .t (.x 3 (.u 3) .a))) .z))))))
private theorem o132 : G s132 c132 [s131] := by decide +kernel
private theorem i132 {m q} (h : Ctx m q) : V h s132 := cc h o132 (a1 (i131 h) (a0 h))
private def s133 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,6,F⟩,⟨109,10,F⟩],499,(S 632),[2,7,17,107],N⟩
private def c133 : Cert := (.b 562 .a (.b 596 (.b 580 (.b 572 .a (.k 3 (.k 5 (.x 3 (.r 3 1093 F .t) .a)))) (.k 7 (.k 11 (.k 3 (.b 592 (.x 3 .t .a) (.x 3 .t .a)))))) (.k 3 (.b 616 (.b 608 (.b 604 (.x 3 .t .a) (.k 5 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.k 13 (.x 3 .t .a)))) (.b 624 (.b 620 (.x 3 .t .a) (.k 3 (.g 7))) (.k 5 (.k 3 (.k 17 (.n (.x 3 (.d 3 7 1093) .l))))))))))
private theorem o133 : G s133 c133 [] := by decide +kernel
private theorem i133 {m q} (h : Ctx m q) : V h s133 := cc h o133 (a0 h)
private def s134 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,2,F⟩,⟨109,6,F⟩],301,(S 798),[2,7,17,107],N⟩
private def c134 : Cert := (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 19 (.d 19 5 151) (.x 19 (.u 19) (.x 109 (.d 109 7 113) (.x 109 (.u 109) (.x 109 (.d 109 3 7) (.x 109 (.d 109 2 11) (.k 7 (.k 3 (.k 5 (.b 494 .a (.k 3 (.k 7 (.b 632 .z (.k 3 (.k 5 (.k 7 (.k 3 (.b 716 (.b 678 (.b 660 (.b 650 (.b 646 (.x 3 .t .a) (.x 3 .t .a)) (.k 3 (.b 656 (.x 3 .t .a) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))))) (.b 670 (.b 666 (.x 3 .t .a) (.k 23 (.g 3))) (.k 11 (.x 3 .t .a)))) .z) .z))))))))))))))))))))
private theorem o134 : G s134 c134 [s133,s130,s132] := by decide +kernel
private theorem i134 {m q} (h : Ctx m q) : V h s134 := cc h o134 (a1 (i133 h) (a1 (i130 h) (a1 (i132 h) (a0 h))))
private def s135 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,2,F⟩],101,(S 106),[2,7,17],N⟩
private def c135 : Cert := (.q 101 .z (.q 103 (.x 103 (.u 103) (.k 3 (.b 1398 (.b 386 .a (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 19 (.d 19 5 151) (.x 19 (.u 19) (.k 3 (.b 738 .a (.x 19 (.d 19 7 701) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 3 (.r 3 1093 F .t) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) .z)))))))))))))))) .t))) (.g 3)))
private theorem o135 : G s135 c135 [s125,s124] := by decide +kernel
private theorem i135 {m q} (h : Ctx m q) : V h s135 := cc h o135 (a1 (i125 h) (a1 (i124 h) (a0 h)))
private def s136 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,2,F⟩],89,(S 100),[2,7,17],N⟩
private def c136 : Cert := (.b 94 (.q 89 .l (.k 7 (.g 3))) (.k 5 (.q 97 (.x 97 (.d 97 2 7) (.k 3 (.b 9216 (.b 964 .a (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 19 (.d 19 5 151) (.x 19 (.u 19) (.x 19 (.d 19 7 701) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.k 5 (.x 3 (.r 3 1093 F .l) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 2986 .a (.k 29 (.k 7 (.k 3 (.k 41 (.k 5 (.k 3 (.b 5258 .a (.x 97 (.d 97 3 3169) (.x 97 (.u 97) .z)))))))))))))))))))))))))) .t))) (.g 3))))
private theorem o136 : G s136 c136 [s120] := by decide +kernel
private theorem i136 {m q} (h : Ctx m q) : V h s136 := cc h o136 (a1 (i120 h) (a0 h))
private def s137 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,6,F⟩,⟨113,1,F⟩],591,(S 604),[2,7,17],N⟩
private def c137 : Cert := (.k 3 (.b 598 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 593 .l (.k 5 (.g 3))))))))) (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 599 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 601 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)))))))))))
private theorem o137 : G s137 c137 [] := by decide +kernel
private theorem i137 {m q} (h : Ctx m q) : V h s137 := cc h o137 (a0 h)
private def s138 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,6,F⟩,⟨113,1,F⟩],607,(S 610),[2,7,17],N⟩
private def c138 : Cert := (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 607 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 19 (.d 19 7 701) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 607 (.u 607) (.x 607 (.d 607 3 13) (.x 607 (.u 607) (.x 607 (.d 607 5 61) (.x 607 (.u 607) (.k 3 (.k 13 (.x 113 .t .l)))))))))))))))))))) (.g 3))))))))
private theorem o138 : G s138 c138 [] := by decide +kernel
private theorem i138 {m q} (h : Ctx m q) : V h s138 := cc h o138 (a0 h)
private def s139 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨19,6,F⟩,⟨113,1,F⟩],619,(S 620),[2,7,17,617],N⟩
private def c139 : Cert := (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 19 (.d 19 7 701) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 619 (.u 619) (.x 619 (.d 619 3 6733) (.x 619 (.u 619) (.x 619 (.d 619 5 11) (.x 619 (.u 619) (.k 3 (.k 7 (.k 5 (.k 3 (.k 17 (.x 113 .t .l))))))))))))))))))))))))
private theorem o139 : G s139 c139 [] := by decide +kernel
private theorem i139 {m q} (h : Ctx m q) : V h s139 := cc h o139 (a0 h)
private def s140 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,6,F⟩,⟨113,1,F⟩],607,(S 614),[2,7,17],N⟩
private def c140 : Cert := (.b 610 .z (.k 13 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 19 (.d 19 7 701) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 613 (.d 613 2 307) (.x 613 (.d 613 3 7) (.x 613 (.u 613) (.x 613 (.d 613 5 131) (.x 613 (.d 613 2 307) (.k 3 (.x 113 .t .l))))))))))))))))))))))))))))
private theorem o140 : G s140 c140 [s138] := by decide +kernel
private theorem i140 {m q} (h : Ctx m q) : V h s140 := cc h o140 (a1 (i138 h) (a0 h))
private def s141 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,6,F⟩,⟨113,1,F⟩],621,(S 632),[2,7,17],N⟩
private def c141 : Cert := (.k 3 (.k 7 (.k 5 (.k 3 (.k 17 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 19 (.d 19 7 701) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 631 (.u 631) (.x 631 (.d 631 3 307) (.x 631 (.u 631) (.x 631 (.d 631 5 11) (.x 631 (.u 631) (.k 3 (.k 5 (.k 7 (.k 3 (.x 113 .t .l))))))))))))))))))))))))))))))))))
private theorem o141 : G s141 c141 [] := by decide +kernel
private theorem i141 {m q} (h : Ctx m q) : V h s141 := cc h o141 (a0 h)
private def s142 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,6,F⟩,⟨113,1,F⟩],605,(S 632),[2,7,17],N⟩
private def c142 : Cert := (.k 5 (.b 620 (.b 614 .z (.k 3 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 617 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 19 (.d 19 7 701) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 617 (.d 617 2 103) (.x 617 (.d 617 3 97) (.x 617 (.u 617) (.x 113 .t .l)))))))))))))))) .z))))))))) .z))
private theorem o142 : G s142 c142 [s140,s139,s141] := by decide +kernel
private theorem i142 {m q} (h : Ctx m q) : V h s142 := cc h o142 (a1 (i140 h) (a1 (i139 h) (a1 (i141 h) (a0 h))))
private def s143 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,6,F⟩,⟨113,1,F⟩],523,(S 574),[2,7,17],N⟩
private def c143 : Cert := (.b 548 (.b 536 (.b 530 (.b 526 (.q 523 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.k 17 (.g 23))) (.k 3 (.k 13 (.g 5)))) (.k 3 (.k 7 (.b 544 (.q 541 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.k 5 (.n (.x 3 (.d 3 7 1093) .l))))))) (.k 3 (.k 19 (.k 7 (.k 3 (.b 566 (.b 562 (.x 3 .t (.x 3 (.u 3) .a)) (.x 3 .t (.x 3 (.u 3) .a))) (.k 3 (.x 3 .t (.x 3 (.u 3) .a)))))))))
private theorem o143 : G s143 c143 [] := by decide +kernel
private theorem i143 {m q} (h : Ctx m q) : V h s143 := cc h o143 (a0 h)
private def s144 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,6,F⟩,⟨113,1,F⟩],431,(S 522),[2,7,17],N⟩
private def c144 : Cert := (.b 474 (.b 452 .a (.k 3 (.k 5 (.b 466 .a (.b 470 (.q 467 .l (.g 7)) (.k 3 (.g 11))))))) (.k 5 (.k 3 (.b 500 (.b 490 (.b 484 (.q 479 (.x 3 (.d 3 7 1093) .l) (.k 13 (.g 3))) (.k 5 (.q 487 (.x 3 (.d 3 7 1093) .l) (.g 3)))) (.b 496 (.q 491 (.x 3 (.d 3 7 1093) .l) (.k 17 (.g 3))) (.k 7 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 3 (.b 512 (.b 508 (.q 503 (.x 3 (.d 3 7 1093) .l) (.k 5 (.g 3))) (.q 509 (.x 3 (.d 3 7 1093) .l) (.g 7))) (.k 3 (.k 5 (.k 11 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))))))))))
private theorem o144 : G s144 c144 [] := by decide +kernel
private theorem i144 {m q} (h : Ctx m q) : V h s144 := cc h o144 (a0 h)
private def s145 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,2,F⟩,⟨127,2,F⟩],379,(S 382),[2,7,17],N⟩
private def c145 : Cert := (.q 379 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 127 (.d 127 3 5419) (.x 127 (.u 127) (.x 379 (.u 379) (.x 379 (.d 379 3 61) (.x 379 (.u 379) (.x 379 (.d 379 5 11) (.x 379 (.u 379) (.k 3 (.x 19 .t .l))))))))))))))))))))))) (.g 3))
private theorem o145 : G s145 c145 [] := by decide +kernel
private theorem i145 {m q} (h : Ctx m q) : V h s145 := cc h o145 (a0 h)
private def s146 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,2,F⟩,⟨127,2,F⟩],387,(S 390),[2,7,17],N⟩
private def c146 : Cert := (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 127 (.d 127 3 5419) (.x 127 (.u 127) (.x 389 (.d 389 2 13) (.x 389 (.d 389 3 7) (.x 389 (.u 389) (.x 389 (.d 389 5 11) (.x 389 (.d 389 2 13) (.k 17 (.k 3 (.k 5 (.x 19 .t .l)))))))))))))))))))))))))))
private theorem o146 : G s146 c146 [] := by decide +kernel
private theorem i146 {m q} (h : Ctx m q) : V h s146 := cc h o146 (a0 h)
private def s147 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,2,F⟩,⟨127,2,F⟩],383,(S 390),[2,7,17],N⟩
private def c147 : Cert := (.b 386 (.q 383 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 127 (.d 127 3 5419) (.x 127 (.u 127) (.x 383 (.u 383) (.x 383 (.d 383 3 147073) (.x 383 (.u 383) (.x 383 (.d 383 5 11) (.x 383 (.u 383) (.k 5 (.k 3 (.x 19 .t .l)))))))))))))))))))))))) (.g 5)) .z)
private theorem o147 : G s147 c147 [s146] := by decide +kernel
private theorem i147 {m q} (h : Ctx m q) : V h s147 := cc h o147 (a1 (i146 h) (a0 h))
private def s148 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,2,F⟩,⟨127,2,F⟩],347,(S 368),[2,7,17],N⟩
private def c148 : Cert := (.b 358 (.b 352 (.q 347 (.x 3 (.d 3 7 1093) .l) (.q 349 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3))) (.q 353 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 5 (.g 3)))) (.b 364 (.q 359 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 19 (.g 3))) (.k 5 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))))))))
private theorem o148 : G s148 c148 [] := by decide +kernel
private theorem i148 {m q} (h : Ctx m q) : V h s148 := cc h o148 (a0 h)
private def s149 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,2,F⟩,⟨127,2,F⟩],347,(S 390),[2,7,17],N⟩
private def c149 : Cert := (.b 368 .z (.k 3 (.k 7 (.b 382 (.b 378 (.q 373 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 127 (.d 127 3 5419) (.x 127 (.u 127) (.x 373 (.d 373 2 11) (.x 373 (.d 373 3 7) (.x 373 (.u 373) (.k 3 (.k 13 (.x 19 .t .l)))))))))))))))))))))) (.k 3 (.g 13))) .z) .z))))
private theorem o149 : G s149 c149 [s148,s145,s147] := by decide +kernel
private theorem i149 {m q} (h : Ctx m q) : V h s149 := cc h o149 (a1 (i148 h) (a1 (i145 h) (a1 (i147 h) (a0 h))))
private def s150 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,2,F⟩],113,(S 120),[2,7,17],N⟩
private def c150 : Cert := (.b 116 (.q 113 (.k 5 (.k 3 (.k 7 (.k 11 (.k 3 (.k 5 (.b 632 (.b 284 .a (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 19 (.d 19 5 151) (.x 19 (.u 19) (.k 3 (.k 7 (.k 17 (.k 3 (.b 430 .a (.b 522 .z (.b 574 .z (.k 5 (.b 604 (.b 590 (.b 584 (.b 580 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))) (.k 7 (.g 11))) (.k 3 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))))) .z) .z)))))))))))))) .t))))))) (.g 5)) (.k 3 (.g 7)))
private theorem o150 : G s150 c150 [s144,s143,s137,s142] := by decide +kernel
private theorem i150 {m q} (h : Ctx m q) : V h s150 := cc h o150 (a1 (i144 h) (a1 (i143 h) (a1 (i137 h) (a1 (i142 h) (a0 h)))))
private def s151 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,6,F⟩,⟨131,2,F⟩],319,(S 356),[2,7,17],N⟩
private def c151 : Cert := (.k 11 (.k 3 (.k 17 (.k 5 (.k 3 (.k 7 (.b 344 (.b 338 (.b 334 (.q 331 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.k 5 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) (.k 3 (.k 11 (.g 7)))) (.k 3 (.b 352 (.q 347 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.q 349 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 3))) (.q 353 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .l)))) (.g 5)))))))))))
private theorem o151 : G s151 c151 [] := by decide +kernel
private theorem i151 {m q} (h : Ctx m q) : V h s151 := cc h o151 (a0 h)
private def s152 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,6,F⟩,⟨137,6,F⟩],291,(S 318),[2,7,17],N⟩
private def c152 : Cert := (.k 3 (.b 306 (.b 300 (.b 296 (.q 293 (.x 3 (.d 3 7 1093) .l) (.g 5)) (.k 3 (.g 13))) (.k 7 (.k 3 (.g 5)))) (.b 312 (.q 307 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) (.q 313 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))))))))))
private theorem o152 : G s152 c152 [] := by decide +kernel
private theorem i152 {m q} (h : Ctx m q) : V h s152 := cc h o152 (a0 h)
private def s153 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,4,F⟩],135,(S 138),[2,7,17],N⟩
private def c153 : Cert := (.k 3 (.n (.x 137 (.d 137 2 23) (.x 137 (.d 137 3 7) (.x 137 (.u 137) (.x 137 (.d 137 5 11) (.x 137 (.d 137 2 23) (.b 318 (.b 210 .a (.x 19 (.d 19 5 151) (.x 19 (.u 19) (.b 260 .a (.k 3 (.b 290 (.b 276 .a (.b 284 (.b 280 (.q 277 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.q 281 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.k 7 (.g 17))))) .z)))))) .t))))))))
private theorem o153 : G s153 c153 [s152] := by decide +kernel
private theorem i153 {m q} (h : Ctx m q) : V h s153 := cc h o153 (a1 (i152 h) (a0 h))
private def s154 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,6,F⟩,⟨139,10,F⟩],285,(S 308),[2,7,17],N⟩
private def c154 : Cert := (.k 3 (.k 7 (.k 17 (.k 3 (.b 300 (.b 296 (.q 293 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 5)) (.k 3 (.g 13))) (.k 7 (.k 3 (.k 5 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))))))))))))))))))
private theorem o154 : G s154 c154 [] := by decide +kernel
private theorem i154 {m q} (h : Ctx m q) : V h s154 := cc h o154 (a0 h)
private def s155 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,4,F⟩,⟨139,2,F⟩],141,N,[2,7,17],N⟩
private def c155 : Cert := (.x 139 (.d 139 3 13) (.x 139 (.u 139) (.x 139 (.d 139 5 41) (.x 139 (.u 139) (.x 139 (.d 139 7 29) (.x 139 (.u 139) (.x 139 (.d 139 3 13) (.x 139 (.u 139) (.k 3 (.k 11 (.k 5 (.k 3 (.b 308 (.b 214 .a (.x 19 (.d 19 5 151) (.x 19 (.u 19) (.k 5 (.k 7 (.k 3 (.k 13 (.b 262 .a (.b 284 (.b 274 (.b 268 .a (.q 269 (.x 3 (.d 3 7 1093) .l) (.q 271 (.x 3 (.d 3 7 1093) .l) (.g 3)))) (.k 5 (.b 280 (.q 277 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.q 281 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l)))))) .z))))))))) .t)))))))))))))
private theorem o155 : G s155 c155 [s154] := by decide +kernel
private theorem i155 {m q} (h : Ctx m q) : V h s155 := cc h o155 (a1 (i154 h) (a0 h))
private def s156 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,2,F⟩],129,(S 146),[2,7,17],N⟩
private def c156 : Cert := (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.k 3 (.b 138 (.b 134 (.q 131 (.x 131 (.u 131) (.k 7 (.k 3 (.b 356 (.b 220 .a (.x 19 (.d 19 5 151) (.x 19 (.u 19) (.k 13 (.b 282 .a (.b 318 (.b 300 .a (.k 7 (.k 3 (.k 5 (.b 312 (.q 307 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.q 313 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))))))) .z)))))) .t)))) (.g 7)) .z) (.b 142 (.q 139 (.x 139 (.u 139) .z) (.g 3)) (.k 11 (.g 5)))))))
private theorem o156 : G s156 c156 [s151,s153,s155] := by decide +kernel
private theorem i156 {m q} (h : Ctx m q) : V h s156 := cc h o156 (a1 (i151 h) (a1 (i153 h) (a1 (i155 h) (a0 h))))
private def s157 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,6,F⟩,⟨149,1,F⟩],239,(S 268),[2,7,17],N⟩
private def c157 : Cert := (.b 254 (.b 246 (.b 242 (.q 239 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l))) (.k 3 (.g 5))) (.k 13 (.k 3 (.q 251 (.x 3 (.d 3 7 1093) .l) (.g 11))))) (.k 3 (.b 262 (.q 257 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 7 (.g 3))) (.q 263 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))) (.k 5 (.g 3))))))
private theorem o157 : G s157 c157 [] := by decide +kernel
private theorem i157 {m q} (h : Ctx m q) : V h s157 := cc h o157 (a0 h)
private def s158 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,4,F⟩,⟨151,1,F⟩],153,N,[2,7,17,149],N⟩
private def c158 : Cert := (.x 151 (.u 151) (.x 151 (.d 151 3 7) (.x 151 (.u 151) (.k 3 (.k 5 (.b 262 (.b 202 .a (.k 7 (.k 5 (.k 3 (.k 11 (.b 236 (.b 224 .a (.k 3 (.b 232 .a (.q 233 (.x 3 (.d 3 7 1093) .l) (.g 5))))) (.k 3 (.b 250 (.b 244 (.q 239 (.x 3 (.d 3 7 1093) .l) (.q 241 (.x 3 (.d 3 7 1093) .l) (.g 3))) (.k 5 (.k 13 (.g 3)))) (.b 256 (.q 251 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 11 (.g 3))) (.q 257 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.k 7 (.g 3)))))))))))) .t))))))
private theorem o158 : G s158 c158 [] := by decide +kernel
private theorem i158 {m q} (h : Ctx m q) : V h s158 := cc h o158 (a0 h)
private def s159 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,5,F⟩],155,(S 158),[2,7,17],N⟩
private def c159 : Cert := (.x 19 (.u 19) (.k 5 (.n (.x 157 (.d 157 2 79) (.k 3 (.k 7 (.b 246 (.b 200 .a (.k 3 (.k 7 (.k 5 (.k 3 (.k 11 (.b 228 (.b 220 (.b 216 .a (.k 7 (.g 3))) (.k 13 (.q 223 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))))) (.b 238 (.b 234 (.q 229 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 5 (.g 3))) (.b 242 (.q 239 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))))) (.k 3 (.g 5))))))))))) .t)))))))
private theorem o159 : G s159 c159 [] := by decide +kernel
private theorem i159 {m q} (h : Ctx m q) : V h s159 := cc h o159 (a0 h)
private def s160 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,6,F⟩],165,(S 168),[2,7,17,163],N⟩
private def c160 : Cert := (.k 3 (.n (.x 167 (.u 167) (.k 13 (.k 3 (.b 224 (.b 196 .a (.b 210 (.b 204 (.b 200 .a (.k 3 (.g 7))) (.k 5 (.k 3 (.g 11)))) (.b 218 (.b 214 (.q 211 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.k 5 (.g 7))) (.k 3 (.k 13 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))))))) .t))))))
private theorem o160 : G s160 c160 [] := by decide +kernel
private theorem i160 {m q} (h : Ctx m q) : V h s160 := cc h o160 (a0 h)
private def s161 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,4,F⟩],159,(S 168),[2,7,17],N⟩
private def c161 : Cert := (.x 19 (.d 19 5 151) (.x 19 (.u 19) (.k 3 (.k 7 (.q 163 (.x 163 (.u 163) (.x 163 (.d 163 3 7) (.x 163 (.u 163) (.x 163 (.d 163 5 11) (.x 163 (.u 163) (.k 3 (.b 232 (.b 196 .a (.b 214 (.b 206 .a (.k 3 (.k 11 (.q 211 (.x 3 (.d 3 7 1093) .l) (.g 3))))) (.k 5 (.k 7 (.k 3 (.k 13 (.b 228 (.q 223 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) (.q 229 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 3))))))))) .t))))))) .z)))))
private theorem o161 : G s161 c161 [s160] := by decide +kernel
private theorem i161 {m q} (h : Ctx m q) : V h s161 := cc h o161 (a1 (i160 h) (a0 h))
private def s162 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,6,F⟩,⟨179,1,F⟩],181,N,[2,7,17],N⟩
private def c162 : Cert := (.x 179 (.u 179) (.x 179 (.d 179 3 7) (.x 179 (.u 179) (.x 179 (.d 179 5 11) (.x 179 (.u 179) (.x 179 (.d 179 7 71) (.x 179 (.u 179) (.x 179 (.d 179 3 7) (.x 179 (.u 179) (.b 206 (.b 194 (.b 188 (.b 184 .a (.k 5 (.g 11))) (.k 3 (.q 191 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l))))) (.k 3 (.b 202 (.q 197 (.x 3 (.d 3 7 1093) .l) (.q 199 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3))) (.k 7 (.g 5))))) .t))))))))))
private theorem o162 : G s162 c162 [] := by decide +kernel
private theorem i162 {m q} (h : Ctx m q) : V h s162 := cc h o162 (a0 h)
private def s163 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,6,F⟩],179,(S 182),[2,7,17],N⟩
private def c163 : Cert := (.q 179 .z (.n (.x 181 (.d 181 2 7) (.x 181 (.d 181 3 79) (.x 181 (.u 181) (.x 181 (.d 181 5 11) (.x 181 (.d 181 2 7) (.x 181 (.d 181 7 29) (.x 181 (.u 181) (.x 181 (.d 181 3 79) (.x 181 (.d 181 2 7) (.k 3 (.k 5 (.k 11 (.k 3 (.b 204 (.b 198 (.b 194 (.q 191 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l))) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) (.q 199 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 3 (.g 7)))) .t))))))))))))))))
private theorem o163 : G s163 c163 [s162] := by decide +kernel
private theorem i163 {m q} (h : Ctx m q) : V h s163 := cc h o163 (a1 (i162 h) (a0 h))
private def s164 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,4,F⟩],169,(S 190),[2,7,17],N⟩
private def c164 : Cert := (.x 19 (.d 19 5 151) (.x 19 (.u 19) (.k 13 (.k 3 (.b 182 (.b 178 (.q 173 (.x 173 (.d 173 2 29) (.k 5 (.k 3 (.b 214 (.b 196 (.b 188 .a (.k 3 (.q 191 .l (.q 193 .l (.g 3))))) (.b 206 (.b 202 (.q 197 (.x 3 (.d 3 7 1093) .l) (.q 199 (.x 3 (.d 3 7 1093) .l) (.g 3))) (.k 7 (.g 5))) (.k 3 (.k 11 (.q 211 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 3)))))) .t)))) (.k 5 (.g 3))) .z) (.k 3 (.k 5 (.k 11 (.g 3)))))))))
private theorem o164 : G s164 c164 [s163] := by decide +kernel
private theorem i164 {m q} (h : Ctx m q) : V h s164 := cc h o164 (a1 (i163 h) (a0 h))
private def s165 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,2,F⟩],113,(S 146),[2,7,17],N⟩
private def c165 : Cert := (.b 128 (.b 120 .z (.k 11 (.k 3 (.k 5 (.n (.x 127 (.u 127) (.k 3 (.b 390 (.b 226 .a (.b 298 .a (.k 13 (.k 7 (.k 3 (.k 5 (.b 346 (.b 326 (.b 316 (.b 312 .a (.q 313 .l (.g 3))) (.b 322 (.q 317 (.x 3 (.d 3 7 1093) .l) (.k 11 (.g 3))) (.k 17 (.g 5)))) (.k 3 (.k 7 (.b 338 (.b 334 (.q 331 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.k 5 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.k 11 (.k 7 (.g 3)))))))) .z))))))) .t)))))))) .z)
private theorem o165 : G s165 c165 [s150,s149,s156] := by decide +kernel
private theorem i165 {m q} (h : Ctx m q) : V h s165 := cc h o165 (a1 (i150 h) (a1 (i149 h) (a1 (i156 h) (a0 h))))
private def s166 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨19,2,F⟩],113,(S 190),[2,7,17],N⟩
private def c166 : Cert := (.b 146 .z (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.k 3 (.b 168 (.b 158 (.b 154 (.q 149 (.b 268 (.b 202 .a (.x 19 (.d 19 5 151) (.x 19 (.u 19) (.k 7 (.k 5 (.k 3 (.k 11 (.b 238 (.b 224 .a (.k 3 (.b 232 .a (.q 233 .l (.k 5 (.g 3)))))) .z)))))))) .t) (.q 151 .z (.x 19 (.d 19 5 151) (.x 19 (.u 19) (.g 3))))) (.x 19 (.d 19 5 151) .z)) .z) .z)))))
private theorem o166 : G s166 c166 [s165,s157,s158,s159,s161,s164] := by decide +kernel
private theorem i166 {m q} (h : Ctx m q) : V h s166 := cc h o166 (a1 (i165 h) (a1 (i157 h) (a1 (i158 h) (a1 (i159 h) (a1 (i161 h) (a1 (i164 h) (a0 h)))))))
private def s167 : State := ⟨[⟨3,6,F⟩,⟨5,2,F⟩],17,(S 22),[2,7,17],N⟩
private def c167 : Cert := (.k 0 (.q 19 (.x 19 (.u 19) (.k 3 (.b 190 (.b 66 (.b 38 .a (.x 5 (.d 5 3 31) .a)) (.x 5 (.d 5 3 31) (.x 5 (.u 5) (.x 5 (.d 5 5 11) (.x 5 (.d 5 3 31) (.b 112 (.b 86 .a (.k 3 (.b 100 .z (.b 106 .z (.q 107 (.x 107 (.u 107) (.x 107 (.d 107 3 7) (.x 107 (.u 107) (.b 926 (.b 318 .a (.x 19 (.d 19 3 127) .z)) .t)))) (.q 109 (.x 109 (.d 109 2 11) (.x 109 (.d 109 3 7) (.x 109 (.u 109) (.x 109 (.d 109 5 31) (.x 109 (.d 109 2 11) (.k 3 (.b 798 (.b 300 .a .z) .t))))))) (.g 3))))))) .z)))))) .t))) (.g 3)))
private theorem o167 : G s167 c167 [s136,s135,s129,s134,s166] := by decide +kernel
private theorem i167 {m q} (h : Ctx m q) : V h s167 := cc h o167 (a1 (i136 h) (a1 (i135 h) (a1 (i129 h) (a1 (i134 h) (a1 (i166 h) (a0 h))))))
private def s168 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨23,4,F⟩,⟨53,1,F⟩],635,(S 686),[2,7,17],N⟩
private def c168 : Cert := (.k 5 (.k 7 (.k 3 (.b 664 (.b 652 (.b 646 (.x 3 (.r 3 1093 F .t) (.x 3 (.u 3) .a)) (.x 3 (.r 3 1093 F .t) (.x 3 (.u 3) .a))) (.b 658 (.x 3 (.r 3 1093 F .t) (.x 3 (.u 3) .a)) (.x 3 (.r 3 1093 F .t) (.x 3 (.u 3) .a)))) (.k 5 (.k 23 (.k 3 (.k 11 (.b 680 (.b 676 (.x 3 .t (.x 3 (.u 3) .a)) (.x 3 .t (.x 3 (.u 3) .a))) (.k 3 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a)))))))))))))
private theorem o168 : G s168 c168 [] := by decide +kernel
private theorem i168 {m q} (h : Ctx m q) : V h s168 := cc h o168 (a0 h)
private def s169 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨23,4,F⟩,⟨53,1,F⟩],487,(S 578),[2,7,17],N⟩
private def c169 : Cert := (.b 530 .a (.k 3 (.k 13 (.k 5 (.k 3 (.k 7 (.b 560 (.b 550 (.b 546 (.q 541 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 5))) (.x 3 (.r 3 1093 F .t) .a)) (.k 19 (.k 7 (.k 3 (.x 3 (.r 3 1093 F .t) .a))))) (.k 3 (.b 570 (.b 566 (.x 3 (.r 3 1093 F .t) .a) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.b 574 (.x 3 (.r 3 1093 F .t) .a) (.k 5 (.n (.x 3 (.d 3 7 1093) .l)))))))))))))
private theorem o169 : G s169 c169 [] := by decide +kernel
private theorem i169 {m q} (h : Ctx m q) : V h s169 := cc h o169 (a0 h)
private def s170 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨23,4,F⟩,⟨53,1,F⟩],715,(S 720),[2,7,17],N⟩
private def c170 : Cert := (.k 5 (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 3851) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 23 (.d 23 5 292561) (.x 23 (.u 23) (.x 23 (.d 23 7 29) (.x 23 (.u 23) (.x 23 (.d 23 3 7) (.x 23 (.u 23) (.x 23 (.d 23 11 11) (.x 23 (.u 23) (.x 719 (.u 719) (.x 719 (.d 719 3 487) (.x 719 (.u 719) (.x 719 (.d 719 5 11) (.x 719 (.u 719) (.k 7 (.k 3 (.k 5 (.x 53 .t .l))))))))))))))))))))))))))))))))))
private theorem o170 : G s170 c170 [] := by decide +kernel
private theorem i170 {m q} (h : Ctx m q) : V h s170 := cc h o170 (a0 h)
private def s171 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨23,4,F⟩,⟨53,1,F⟩],691,(S 720),[2,7,17],N⟩
private def c171 : Cert := (.b 706 (.b 698 (.b 694 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))) (.k 5 (.g 17))) (.k 3 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .a)))))) (.k 7 (.b 714 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 53 (.s 53 (.q 709 (.x 3 (.d 3 11 3851) (.x 3 (.u 3) .l)) (.k 3 (.g 23)))) .a))))) .z)))
private theorem o171 : G s171 c171 [s170] := by decide +kernel
private theorem i171 {m q} (h : Ctx m q) : V h s171 := cc h o171 (a1 (i170 h) (a0 h))
private def s172 : State := ⟨[⟨3,10,F⟩,⟨5,6,F⟩,⟨23,4,F⟩,⟨53,1,F⟩],751,(S 766),[2,7,17],N⟩
private def c172 : Cert := (.b 758 (.b 754 (.x 53 .t .a) (.k 5 (.n (.x 3 (.d 3 11 3851) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 23 (.d 23 5 292561) (.x 23 (.u 23) (.x 23 (.d 23 7 29) (.x 23 (.u 23) (.x 23 (.d 23 3 7) (.x 23 (.u 23) (.x 23 (.d 23 11 11) (.x 23 (.u 23) (.x 757 (.d 757 2 379) (.x 757 (.d 757 3 13) (.x 757 (.u 757) (.x 757 (.d 757 5 11) (.x 757 (.d 757 2 379) (.k 3 (.x 53 .t .l)))))))))))))))))))))))))))) (.k 3 (.x 53 .t .a)))
private theorem o172 : G s172 c172 [] := by decide +kernel
private theorem i172 {m q} (h : Ctx m q) : V h s172 := cc h o172 (a0 h)
private def s173 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨23,4,F⟩,⟨53,1,F⟩],751,(S 816),[2,7,17],N⟩
private def c173 : Cert := (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.b 782 (.b 766 .z (.k 13 (.b 776 (.b 772 (.x 53 .t .a) (.x 53 .t .a)) (.k 3 (.k 19 (.g 11)))))) (.k 3 (.k 5 (.b 802 (.b 794 (.b 790 (.x 53 .t .a) (.k 7 (.g 13))) (.k 3 (.x 53 .t .a))) (.k 11 (.k 5 (.k 3 (.b 812 (.x 53 .t .a) (.k 3 (.g 5))))))))))))))
private theorem o173 : G s173 c173 [s172] := by decide +kernel
private theorem i173 {m q} (h : Ctx m q) : V h s173 := cc h o173 (a1 (i172 h) (a0 h))
private def s174 : State := ⟨[⟨3,10,F⟩,⟨5,6,F⟩,⟨23,4,F⟩,⟨53,1,F⟩],839,(S 854),[2,7,17],N⟩
private def c174 : Cert := (.b 846 (.b 842 (.x 53 .t .a) (.k 3 (.g 5))) (.k 7 (.k 3 (.k 23 (.n (.x 3 (.d 3 11 3851) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 23 (.d 23 5 292561) (.x 23 (.u 23) (.x 23 (.d 23 7 29) (.x 23 (.u 23) (.x 23 (.d 23 3 7) (.x 23 (.u 23) (.x 23 (.d 23 11 11) (.x 23 (.u 23) (.x 853 (.d 853 2 7) (.x 853 (.d 853 3 43) (.x 853 (.u 853) (.x 853 (.d 853 5 31) (.x 853 (.d 853 2 7) (.k 3 (.x 53 .t .l))))))))))))))))))))))))))))))
private theorem o174 : G s174 c174 [] := by decide +kernel
private theorem i174 {m q} (h : Ctx m q) : V h s174 := cc h o174 (a0 h)
private def s175 : State := ⟨[⟨3,10,F⟩,⟨5,6,F⟩,⟨23,4,F⟩,⟨53,1,F⟩],937,(S 964),[2,7,17],N⟩
private def c175 : Cert := (.x 53 .t (.x 53 (.d 53 3 7) (.x 53 (.u 53) (.x 53 (.d 53 5 11) (.x 53 (.d 53 3 7) (.x 53 (.d 53 7 29) (.x 53 (.u 53) (.x 53 (.d 53 3 7) (.x 53 (.d 53 5 11) (.b 950 (.b 944 .a (.k 3 (.q 947 (.x 3 (.d 3 11 3851) .l) (.g 13)))) (.k 3 (.b 958 (.q 953 (.x 3 (.d 3 11 3851) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 5 (.g 3))) (.k 7 (.k 31 (.g 3)))))))))))))))
private theorem o175 : G s175 c175 [] := by decide +kernel
private theorem i175 {m q} (h : Ctx m q) : V h s175 := cc h o175 (a0 h)
private def s176 : State := ⟨[⟨3,10,F⟩,⟨5,6,F⟩,⟨23,4,F⟩,⟨53,1,F⟩],821,(S 890),[2,7,17],N⟩
private def c176 : Cert := (.b 854 (.b 838 (.b 830 (.b 826 (.x 53 .t .a) (.x 53 .t .a)) (.k 3 (.k 7 (.k 5 (.g 3))))) .z) (.k 3 (.b 874 (.b 866 (.b 862 (.x 53 .t .a) (.x 53 .t .a)) (.k 3 (.k 11 (.k 13 (.g 3))))) (.k 5 (.b 884 (.b 880 (.x 53 .t .a) (.x 53 .t .a)) (.k 3 (.x 53 .t .a)))))))
private theorem o176 : G s176 c176 [s174] := by decide +kernel
private theorem i176 {m q} (h : Ctx m q) : V h s176 := cc h o176 (a1 (i174 h) (a0 h))
private def s177 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨23,4,F⟩,⟨53,1,F⟩],691,(S 816),[2,7,17],N⟩
private def c177 : Cert := (.b 750 (.b 720 .z (.k 7 (.k 3 (.k 5 (.b 738 (.b 732 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 53 .t .a))))) (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 53 .t .a)))))) (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.b 744 (.x 53 .t .a) (.k 5 (.k 3 (.g 7))))))))))))) .z)
private theorem o177 : G s177 c177 [s171,s173] := by decide +kernel
private theorem i177 {m q} (h : Ctx m q) : V h s177 := cc h o177 (a1 (i171 h) (a1 (i173 h) (a0 h)))
private def s178 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨23,4,F⟩,⟨53,1,F⟩],687,(S 964),[2,7,17],N⟩
private def c178 : Cert := (.k 3 (.k 13 (.b 816 .z (.k 19 (.k 3 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.b 890 .z (.k 3 (.k 19 (.k 5 (.k 3 (.k 29 (.k 17 (.k 3 (.k 5 (.b 936 (.b 922 (.b 914 (.b 910 (.x 53 .t .a) (.x 53 .t .a)) (.k 3 (.k 7 (.x 53 .t .a)))) (.k 13 (.k 5 (.k 3 (.b 932 (.x 53 .t .a) (.k 3 (.g 5))))))) .z)))))))))))))))))))
private theorem o178 : G s178 c178 [s177,s176,s175] := by decide +kernel
private theorem i178 {m q} (h : Ctx m q) : V h s178 := cc h o178 (a1 (i177 h) (a1 (i176 h) (a1 (i175 h) (a0 h))))
private def s179 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨23,4,F⟩],49,(S 54),[2,7,17],N⟩
private def c179 : Cert := (.k 7 (.k 3 (.n (.k 5 (.k 3 (.b 964 (.b 238 .a (.b 480 .a (.k 13 (.k 3 (.k 5 (.b 686 (.b 578 .z (.k 3 (.k 7 (.k 11 (.k 3 (.b 634 (.b 610 (.b 598 (.b 592 (.x 3 (.r 3 1093 F .t) .a) (.x 3 (.r 3 1093 F .t) .a)) (.b 604 (.x 3 (.r 3 1093 F .t) .a) (.k 5 (.x 3 (.r 3 1093 F .t) .a)))) (.k 13 (.b 624 (.b 618 (.x 3 (.r 3 1093 F .t) .a) (.x 3 (.r 3 1093 F .t) .a)) (.k 5 (.k 3 (.k 17 (.x 3 (.r 3 1093 F .t) .a))))))) .z)))))) .z)))))) .t))))))
private theorem o179 : G s179 c179 [s169,s168,s178] := by decide +kernel
private theorem i179 {m q} (h : Ctx m q) : V h s179 := cc h o179 (a1 (i169 h) (a1 (i168 h) (a1 (i178 h) (a0 h))))
private def s180 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨23,4,F⟩,⟨59,2,F⟩],149,(S 334),[2,7,17],N⟩
private def c180 : Cert := (.b 224 .a (.k 3 (.b 276 .a (.b 304 (.b 290 (.b 284 .a (.k 3 (.k 7 (.g 17)))) (.k 3 (.b 298 (.q 293 (.x 3 (.d 3 7 1093) .l) (.k 5 (.g 3))) (.k 13 (.k 7 (.g 3)))))) (.k 5 (.b 320 (.b 314 (.b 310 (.q 307 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.q 311 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.q 317 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 11)))) (.k 3 (.k 17 (.k 5 (.k 3 (.k 7 (.q 331 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .l)))) (.g 3)))))))))))))
private theorem o180 : G s180 c180 [] := by decide +kernel
private theorem i180 {m q} (h : Ctx m q) : V h s180 := cc h o180 (a0 h)
private def s181 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨23,4,F⟩,⟨61,6,F⟩],273,(S 282),[2,7,17,59],N⟩
private def c181 : Cert := (.k 3 (.k 5 (.q 277 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 3851) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 23 (.d 23 5 292561) (.x 23 (.u 23) (.x 23 (.d 23 7 29) (.x 23 (.u 23) (.x 23 (.d 23 3 7) (.x 23 (.u 23) (.x 23 (.d 23 11 11) (.x 23 (.u 23) (.x 281 (.d 281 2 47) .l))))))))))))))))))))))))))))
private theorem o181 : G s181 c181 [] := by decide +kernel
private theorem i181 {m q} (h : Ctx m q) : V h s181 := cc h o181 (a0 h)
private def s182 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨23,4,F⟩],61,(S 62),[2,7,17,59],N⟩
private def c182 : Cert := (.n (.x 61 (.d 61 2 31) (.x 61 (.d 61 3 13) (.x 61 (.u 61) (.k 3 (.k 5 (.b 282 (.b 138 .a (.x 61 (.d 61 5 131) (.x 61 (.d 61 2 31) (.b 198 .a (.b 236 .a (.k 3 (.b 260 (.b 250 (.b 244 .a (.k 5 (.k 13 (.g 3)))) (.b 256 (.q 251 (.x 3 (.d 3 7 1093) .l) (.k 11 (.g 3))) (.q 257 (.x 3 (.d 3 7 1093) .l) (.g 7)))) (.k 3 (.b 272 (.b 268 (.q 263 (.x 3 (.d 3 7 1093) .l) (.k 5 (.g 3))) (.q 269 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) .z))))))))) .t)))))))
private theorem o182 : G s182 c182 [s181] := by decide +kernel
private theorem i182 {m q} (h : Ctx m q) : V h s182 := cc h o182 (a1 (i181 h) (a0 h))
private def s183 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨23,4,F⟩,⟨67,1,F⟩],69,N,[2,7,17],N⟩
private def c183 : Cert := (.x 67 (.u 67) (.x 67 (.d 67 3 7) (.x 67 (.u 67) (.k 3 (.b 198 (.b 118 .a (.k 7 (.k 11 (.k 3 (.k 5 (.b 158 .a (.k 3 (.k 7 (.b 180 .a (.b 190 (.b 186 (.q 181 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 5))) (.k 11 (.g 3))) (.b 194 (.q 191 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)))) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 3851) (.x 3 (.u 3) .l))))))))))))))))))) .t)))))
private theorem o183 : G s183 c183 [] := by decide +kernel
private theorem i183 {m q} (h : Ctx m q) : V h s183 := cc h o183 (a0 h)
private def s184 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨23,4,F⟩],73,(S 76),[2,7,17],N⟩
private def c184 : Cert := (.q 73 (.x 73 (.d 73 2 37) (.k 3 (.k 7 (.b 160 (.b 112 .a (.b 134 .a (.k 3 (.b 148 (.b 142 .a (.k 11 (.k 5 (.g 3)))) (.b 154 (.q 149 (.x 3 (.d 3 7 1093) .l) (.q 151 (.x 3 (.d 3 7 1093) .l) (.g 3))) (.k 5 (.q 157 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 3)))))))) .t)))) (.g 3))
private theorem o184 : G s184 c184 [] := by decide +kernel
private theorem i184 {m q} (h : Ctx m q) : V h s184 := cc h o184 (a0 h)
private def s185 : State := ⟨[⟨3,10,F⟩,⟨5,6,F⟩,⟨23,4,F⟩,⟨89,1,F⟩,⟨113,1,F⟩],115,N,[2,7,17],N⟩
private def c185 : Cert := (.x 3 (.d 3 11 3851) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 23 (.d 23 5 292561) (.x 23 (.u 23) (.x 23 (.d 23 7 29) (.x 23 (.u 23) (.x 23 (.d 23 3 7) (.x 23 (.u 23) (.x 23 (.d 23 11 11) (.x 23 (.u 23) (.x 113 (.d 113 2 19) (.x 113 (.d 113 3 13) (.x 113 (.u 113) (.x 113 (.d 113 5 11) (.x 113 (.d 113 2 19) (.x 113 (.d 113 7 7) (.x 113 (.u 113) (.x 113 (.d 113 3 13) (.x 113 (.d 113 2 19) (.k 5 (.k 3 (.k 7 (.k 11 (.k 3 (.k 5 (.x 89 .t .l))))))))))))))))))))))))))))))))))
private theorem o185 : G s185 c185 [] := by decide +kernel
private theorem i185 {m q} (h : Ctx m q) : V h s185 := cc h o185 (a0 h)
private def s186 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨23,4,F⟩,⟨97,2,F⟩],103,(S 104),[2,7,17,101],N⟩
private def c186 : Cert := (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 3851) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 23 (.d 23 5 292561) (.x 23 (.u 23) (.x 23 (.d 23 7 29) (.x 23 (.u 23) (.x 23 (.d 23 3 7) (.x 23 (.u 23) (.x 23 (.d 23 11 11) (.x 23 (.u 23) (.x 97 (.d 97 3 3169) (.x 97 (.u 97) (.x 97 (.d 97 5 11) (.x 97 (.d 97 2 7) (.x 97 (.d 97 7 43) (.x 97 (.u 97) (.x 97 (.d 97 3 3169) (.x 97 (.d 97 2 7) (.x 103 (.u 103) .l))))))))))))))))))))))))))))))))
private theorem o186 : G s186 c186 [] := by decide +kernel
private theorem i186 {m q} (h : Ctx m q) : V h s186 := cc h o186 (a0 h)
private def s187 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨23,4,F⟩],79,(S 88),[2,7,17],N⟩
private def c187 : Cert := (.b 84 (.q 79 (.x 79 (.u 79) (.x 79 (.d 79 3 7) (.x 79 (.u 79) (.k 3 (.b 136 (.b 106 .a (.b 120 .a (.k 11 (.k 3 (.k 5 (.b 132 (.q 127 .l (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 7 (.g 3)))))))) .t))))) (.k 3 (.n (.x 83 (.u 83) (.x 83 (.d 83 3 19) (.x 83 (.u 83) (.k 5 (.k 3 (.b 126 (.b 106 .a (.b 116 .a (.k 3 (.k 7 (.k 11 (.k 3 (.g 5))))))) .t))))))))) (.k 5 (.g 3)))
private theorem o187 : G s187 c187 [] := by decide +kernel
private theorem i187 {m q} (h : Ctx m q) : V h s187 := cc h o187 (a0 h)
private def s188 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨23,4,F⟩],59,(S 76),[2,7,17],N⟩
private def c188 : Cert := (.b 66 (.b 62 (.q 59 (.x 59 (.u 59) (.b 334 (.b 142 .a (.k 11 (.k 5 (.k 3 .z)))) .t)) .z) (.k 3 (.g 5))) (.b 72 (.q 67 .z (.k 3 (.n (.x 71 (.u 71) (.b 170 (.b 112 .a (.b 138 .a (.b 154 .a (.k 5 (.b 164 (.b 160 (.q 157 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.k 7 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.q 167 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 13)))))))) .t))))) .z))
private theorem o188 : G s188 c188 [s180,s182,s183,s184] := by decide +kernel
private theorem i188 {m q} (h : Ctx m q) : V h s188 := cc h o188 (a1 (i180 h) (a1 (i182 h) (a1 (i183 h) (a1 (i184 h) (a0 h)))))
private def s189 : State := ⟨[⟨3,6,F⟩,⟨5,2,F⟩,⟨23,4,F⟩],55,(S 100),[2,7,17],N⟩
private def c189 : Cert := (.x 5 (.d 5 3 31) (.x 5 (.u 5) (.x 5 (.d 5 5 11) (.x 5 (.d 5 3 31) (.k 5 (.k 3 (.b 76 .z (.k 7 (.b 88 .z (.b 94 (.q 89 (.k 7 (.k 3 (.k 5 (.b 114 (.b 106 .a (.b 110 (.q 107 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l))) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .z)))))))) .t)))) (.k 7 (.g 3))) (.k 5 (.q 97 (.x 97 (.d 97 2 7) (.k 3 (.b 104 (.q 101 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) .z) .t))) (.g 3)))))))))))))
private theorem o189 : G s189 c189 [s188,s187,s185,s186] := by decide +kernel
private theorem i189 {m q} (h : Ctx m q) : V h s189 := cc h o189 (a1 (i188 h) (a1 (i187 h) (a1 (i185 h) (a1 (i186 h) (a0 h)))))
private def s190 : State := ⟨[⟨3,6,F⟩,⟨5,2,T⟩,⟨29,1,F⟩,⟨31,2,F⟩],181,(S 182),[2,7,17,179],N⟩
private def c190 : Cert := (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 31 (.d 31 3 331) (.x 31 (.u 31) (.x 31 (.d 31 5 11) (.x 31 (.u 31) (.x 181 (.d 181 2 7) (.x 181 (.d 181 3 79) (.x 181 (.u 181) (.x 181 (.d 181 5 11) (.x 181 (.d 181 2 7) (.x 181 (.d 181 7 281) (.x 181 (.u 181) (.x 181 (.d 181 3 79) (.x 181 (.d 181 2 7) (.k 3 (.k 5 (.k 11 (.k 3 (.x 29 .t .l)))))))))))))))))))))))))))))
private theorem o190 : G s190 c190 [] := by decide +kernel
private theorem i190 {m q} (h : Ctx m q) : V h s190 := cc h o190 (a0 h)
private def s191 : State := ⟨[⟨3,6,F⟩,⟨5,2,T⟩,⟨29,1,F⟩,⟨31,2,F⟩],179,(S 182),[2,7,17],N⟩
private def c191 : Cert := (.q 179 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 31 (.d 31 3 331) (.x 31 (.u 31) (.x 31 (.d 31 5 11) (.x 31 (.u 31) (.x 179 (.u 179) (.x 179 (.d 179 3 7) (.x 179 (.u 179) (.x 179 (.d 179 5 11) (.x 179 (.u 179) (.x 179 (.d 179 7 71) (.x 179 (.u 179) (.x 179 (.d 179 3 7) (.x 179 (.u 179) (.x 29 .t .l)))))))))))))))))))))))) .z)
private theorem o191 : G s191 c191 [s190] := by decide +kernel
private theorem i191 {m q} (h : Ctx m q) : V h s191 := cc h o191 (a1 (i190 h) (a0 h))
private def s192 : State := ⟨[⟨3,6,F⟩,⟨5,2,T⟩,⟨29,1,F⟩,⟨31,2,F⟩],183,(S 192),[2,7,17],N⟩
private def c192 : Cert := (.k 3 (.k 5 (.k 11 (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 31 (.d 31 3 331) (.x 31 (.u 31) (.x 31 (.d 31 5 11) (.x 31 (.u 31) (.x 191 (.u 191) (.x 191 (.d 191 3 7) (.x 191 (.u 191) (.x 191 (.d 191 5 11) (.x 191 (.u 191) (.x 191 (.d 191 7 127) (.x 191 (.u 191) (.x 191 (.d 191 3 7) (.x 191 (.u 191) (.x 29 .t .l)))))))))))))))))))))))))))))
private theorem o192 : G s192 c192 [] := by decide +kernel
private theorem i192 {m q} (h : Ctx m q) : V h s192 := cc h o192 (a0 h)
private def s193 : State := ⟨[⟨3,6,F⟩,⟨5,2,T⟩,⟨29,1,F⟩,⟨31,2,F⟩],195,(S 198),[2,7,17,193],N⟩
private def c193 : Cert := (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 31 (.d 31 3 331) (.x 31 (.u 31) (.x 31 (.d 31 5 11) (.x 31 (.u 31) (.x 197 (.d 197 2 11) (.x 197 (.d 197 3 19) (.x 197 (.u 197) (.x 197 (.d 197 5 661) (.x 197 (.d 197 2 11) (.x 197 (.d 197 7 7) (.x 197 (.u 197) (.x 197 (.d 197 3 19) (.x 197 (.d 197 2 11) (.x 29 .t .l))))))))))))))))))))))))))
private theorem o193 : G s193 c193 [] := by decide +kernel
private theorem i193 {m q} (h : Ctx m q) : V h s193 := cc h o193 (a0 h)
private def s194 : State := ⟨[⟨3,6,F⟩,⟨5,2,T⟩,⟨29,1,F⟩,⟨31,2,F⟩],199,(S 204),[2,7,17],N⟩
private def c194 : Cert := (.q 199 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 31 (.d 31 3 331) (.x 31 (.u 31) (.x 31 (.d 31 5 11) (.x 31 (.u 31) (.x 199 (.u 199) (.x 199 (.d 199 3 13267) (.x 199 (.u 199) (.x 199 (.d 199 5 71) (.x 199 (.u 199) (.x 199 (.d 199 7 211) (.x 199 (.u 199) (.x 199 (.d 199 3 13267) (.x 199 (.u 199) (.k 3 (.k 7 (.k 5 (.k 3 (.k 11 (.x 29 .t .l))))))))))))))))))))))))))))) (.k 3 (.g 7)))
private theorem o194 : G s194 c194 [] := by decide +kernel
private theorem i194 {m q} (h : Ctx m q) : V h s194 := cc h o194 (a0 h)
private def s195 : State := ⟨[⟨3,6,F⟩,⟨5,2,T⟩,⟨29,1,F⟩,⟨31,2,F⟩],193,(S 204),[2,7,17],N⟩
private def c195 : Cert := (.b 198 (.q 193 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 31 (.d 31 3 331) (.x 31 (.u 31) (.x 31 (.d 31 5 11) (.x 31 (.u 31) (.x 193 (.d 193 2 97) (.x 193 (.d 193 3 7) (.x 193 (.u 193) (.k 3 (.x 29 .t .l))))))))))))))))))) .z) .z)
private theorem o195 : G s195 c195 [s193,s194] := by decide +kernel
private theorem i195 {m q} (h : Ctx m q) : V h s195 := cc h o195 (a1 (i193 h) (a1 (i194 h) (a0 h)))
private def s196 : State := ⟨[⟨3,6,F⟩,⟨5,2,T⟩,⟨29,1,F⟩,⟨31,2,F⟩],173,(S 192),[2,7,17],N⟩
private def c196 : Cert := (.b 182 (.b 178 (.q 173 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 31 (.d 31 3 331) (.x 31 (.u 31) (.x 31 (.d 31 5 11) (.x 31 (.u 31) (.k 5 (.k 3 (.x 29 .t .l))))))))))))))))) (.k 5 (.g 3))) .z) .z)
private theorem o196 : G s196 c196 [s191,s192] := by decide +kernel
private theorem i196 {m q} (h : Ctx m q) : V h s196 := cc h o196 (a1 (i191 h) (a1 (i192 h) (a0 h)))
private def s197 : State := ⟨[⟨3,6,F⟩,⟨5,2,F⟩,⟨29,1,F⟩,⟨31,1,F⟩],33,N,[2,7,17],N⟩
private def c197 : Cert := (.x 31 (.u 31) (.k 3 (.k 5 (.x 5 (.b 214 (.b 88 .a (.b 138 .a (.b 172 (.b 154 .a (.k 5 (.b 164 (.b 160 (.q 157 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.k 7 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.q 167 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 13 (.g 3))))))) (.b 192 .z (.b 204 .z (.k 5 (.k 3 (.k 11 (.x 29 .t (.x 29 (.d 29 3 13) (.x 29 (.u 29) (.q 211 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) .l))))) (.g 3))))))))))))) .t) .l))))
private theorem o197 : G s197 c197 [s196,s195] := by decide +kernel
private theorem i197 {m q} (h : Ctx m q) : V h s197 := cc h o197 (a1 (i196 h) (a1 (i195 h) (a0 h)))
private def s198 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨29,1,F⟩,⟨37,10,F⟩],271,(S 292),[2,7,17],N⟩
private def c198 : Cert := (.b 282 (.b 276 (.x 29 (.s 29 (.q 271 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 5)))) .a) (.x 29 (.s 29 (.q 277 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))) .a)) (.x 29 (.s 29 (.b 288 (.q 283 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 7))) (.k 17 (.g 3)))) .a))
private theorem o198 : G s198 c198 [] := by decide +kernel
private theorem i198 {m q} (h : Ctx m q) : V h s198 := cc h o198 (a0 h)
private def s199 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨29,4,F⟩,⟨37,10,F⟩],459,(S 488),[2,7,17],N⟩
private def c199 : Cert := (.k 3 (.b 474 (.b 468 (.b 464 (.q 461 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)))) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) (.k 7 (.k 3 (.g 11)))) (.k 5 (.k 3 (.b 484 (.q 479 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.k 13 (.g 3))) (.k 5 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))))))))
private theorem o199 : G s199 c199 [] := by decide +kernel
private theorem i199 {m q} (h : Ctx m q) : V h s199 := cc h o199 (a0 h)
private def s200 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨29,4,F⟩,⟨37,10,F⟩],425,(S 488),[2,7,17],N⟩
private def c200 : Cert := (.k 5 (.k 7 (.k 3 (.b 458 (.b 444 (.b 438 (.b 434 (.q 431 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l))) (.k 3 (.g 19))) (.q 439 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 5 (.k 3 (.b 454 (.q 449 (.x 3 (.d 3 7 1093) .l) (.k 11 (.g 3))) (.k 5 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)))))))) .z))))
private theorem o200 : G s200 c200 [s199] := by decide +kernel
private theorem i200 {m q} (h : Ctx m q) : V h s200 := cc h o200 (a1 (i199 h) (a0 h))
private def s201 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨29,1,F⟩,⟨37,10,F⟩],365,(S 488),[2,7,17],N⟩
private def c201 : Cert := (.k 5 (.x 29 .t (.x 29 (.d 29 3 13) (.x 29 (.u 29) (.b 424 (.b 394 .a (.k 5 (.b 410 (.b 404 (.b 400 (.q 397 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.q 401 (.x 3 (.d 3 7 1093) .l) (.g 13))) (.k 3 (.k 11 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 3 (.k 7 (.k 5 (.k 3 (.q 419 (.x 3 (.d 3 7 1093) .l) (.q 421 (.x 3 (.d 3 7 1093) .l) (.g 3)))))))))) .z)))))
private theorem o201 : G s201 c201 [s200] := by decide +kernel
private theorem i201 {m q} (h : Ctx m q) : V h s201 := cc h o201 (a1 (i200 h) (a0 h))
private def s202 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨29,1,F⟩,⟨37,10,F⟩],143,(S 488),[2,7,17],N⟩
private def c202 : Cert := (.k 11 (.k 5 (.k 3 (.b 270 (.b 200 .a (.k 3 (.k 7 (.k 5 (.k 3 (.k 11 (.b 238 .a (.b 254 .a (.k 3 (.b 264 .a (.k 5 (.k 3 (.n .l))))))))))))) (.b 364 (.b 314 (.b 292 .z (.x 29 (.s 29 (.b 304 (.b 298 (.q 293 (.x 3 (.d 3 7 1093) .l) (.k 5 (.g 3))) (.k 13 (.k 7 (.g 3)))) (.k 5 (.b 310 (.q 307 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) .l)))))) (.g 3)) .t)))) .a)) (.k 3 (.x 29 .t .a))) .z)))))
private theorem o202 : G s202 c202 [s198,s201] := by decide +kernel
private theorem i202 {m q} (h : Ctx m q) : V h s202 := cc h o202 (a1 (i198 h) (a1 (i201 h) (a0 h)))
private def s203 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨29,1,F⟩,⟨41,2,F⟩],171,(S 176),[2,7,17],N⟩
private def c203 : Cert := (.k 3 (.q 173 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 41 (.d 41 3 1723) (.x 41 (.u 41) (.x 41 (.d 41 5 579281) (.x 41 (.d 41 2 7) (.x 41 (.d 41 7 43) (.x 41 (.u 41) (.x 41 (.d 41 3 1723) (.x 41 (.d 41 2 7) (.x 41 (.d 41 11 23) (.x 41 (.u 41) (.k 5 (.k 3 (.x 29 .t .l))))))))))))))))))))))))))) (.g 5)))
private theorem o203 : G s203 c203 [] := by decide +kernel
private theorem i203 {m q} (h : Ctx m q) : V h s203 := cc h o203 (a0 h)
private def s204 : State := ⟨[⟨3,9,F⟩,⟨5,6,F⟩,⟨29,1,F⟩,⟨41,2,F⟩,⟨179,1,F⟩],181,N,[2,7,17],N⟩
private def c204 : Cert := (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 41 (.d 41 3 1723) (.x 41 (.u 41) (.x 41 (.d 41 5 579281) (.x 41 (.d 41 2 7) (.x 41 (.d 41 7 43) (.x 41 (.u 41) (.x 41 (.d 41 3 1723) (.x 41 (.d 41 2 7) (.x 41 (.d 41 11 23) (.x 41 (.u 41) (.x 179 (.u 179) (.x 179 (.d 179 3 7) (.x 179 (.u 179) (.x 179 (.d 179 5 11) (.x 179 (.u 179) (.x 179 (.d 179 7 71) (.x 179 (.u 179) (.x 179 (.d 179 3 7) (.x 179 (.u 179) (.x 29 .t .l)))))))))))))))))))))))))))))))
private theorem o204 : G s204 c204 [] := by decide +kernel
private theorem i204 {m q} (h : Ctx m q) : V h s204 := cc h o204 (a0 h)
private def s205 : State := ⟨[⟨3,11,F⟩,⟨5,6,F⟩,⟨29,1,F⟩,⟨41,2,F⟩,⟨181,1,F⟩],183,N,[2,7,17,179],N⟩
private def c205 : Cert := (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 41 (.d 41 3 1723) (.x 41 (.u 41) (.x 41 (.d 41 5 579281) (.x 41 (.d 41 2 7) (.x 41 (.d 41 7 43) (.x 41 (.u 41) (.x 41 (.d 41 3 1723) (.x 41 (.d 41 2 7) (.x 41 (.d 41 11 23) (.x 41 (.u 41) (.x 181 (.d 181 2 7) (.x 181 (.d 181 3 79) (.x 181 (.u 181) (.x 181 (.d 181 5 11) (.x 181 (.d 181 2 7) (.x 181 (.d 181 7 281) (.x 181 (.u 181) (.x 181 (.d 181 3 79) (.x 181 (.d 181 2 7) (.k 3 (.k 5 (.k 11 (.k 3 (.x 29 .t .l)))))))))))))))))))))))))))))))))
private theorem o205 : G s205 c205 [] := by decide +kernel
private theorem i205 {m q} (h : Ctx m q) : V h s205 := cc h o205 (a0 h)
private def s206 : State := ⟨[⟨3,9,F⟩,⟨5,6,F⟩,⟨29,1,F⟩,⟨41,2,F⟩,⟨191,1,F⟩],193,N,[2,7,17],N⟩
private def c206 : Cert := (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 41 (.d 41 3 1723) (.x 41 (.u 41) (.x 41 (.d 41 5 579281) (.x 41 (.d 41 2 7) (.x 41 (.d 41 7 43) (.x 41 (.u 41) (.x 41 (.d 41 3 1723) (.x 41 (.d 41 2 7) (.x 41 (.d 41 11 23) (.x 41 (.u 41) (.x 191 (.u 191) (.x 191 (.d 191 3 7) (.x 191 (.u 191) (.x 191 (.d 191 5 11) (.x 191 (.u 191) (.x 191 (.d 191 7 127) (.x 191 (.u 191) (.x 191 (.d 191 3 7) (.x 191 (.u 191) (.x 29 .t .l)))))))))))))))))))))))))))))))
private theorem o206 : G s206 c206 [] := by decide +kernel
private theorem i206 {m q} (h : Ctx m q) : V h s206 := cc h o206 (a0 h)
private def s207 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨29,1,F⟩,⟨41,2,F⟩],193,(S 194),[2,7,17,191],N⟩
private def c207 : Cert := (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 41 (.d 41 3 1723) (.x 41 (.u 41) (.x 41 (.d 41 5 579281) (.x 41 (.d 41 2 7) (.x 41 (.d 41 7 43) (.x 41 (.u 41) (.x 41 (.d 41 3 1723) (.x 41 (.d 41 2 7) (.x 41 (.d 41 11 23) (.x 41 (.u 41) (.x 193 (.d 193 2 97) (.x 193 (.d 193 3 7) (.x 193 (.u 193) (.k 3 (.x 29 .t .l))))))))))))))))))))))))))))))
private theorem o207 : G s207 c207 [] := by decide +kernel
private theorem i207 {m q} (h : Ctx m q) : V h s207 := cc h o207 (a0 h)
private def s208 : State := ⟨[⟨3,9,F⟩,⟨5,6,F⟩,⟨29,1,F⟩,⟨41,2,F⟩,⟨197,1,F⟩],199,N,[2,7,17],N⟩
private def c208 : Cert := (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 41 (.d 41 3 1723) (.x 41 (.u 41) (.x 41 (.d 41 5 579281) (.x 41 (.d 41 2 7) (.x 41 (.d 41 7 43) (.x 41 (.u 41) (.x 41 (.d 41 3 1723) (.x 41 (.d 41 2 7) (.x 41 (.d 41 11 23) (.x 41 (.u 41) (.x 197 (.d 197 2 11) (.x 197 (.d 197 3 19) (.x 197 (.u 197) (.x 197 (.d 197 5 661) (.x 197 (.d 197 2 11) (.x 197 (.d 197 7 7) (.x 197 (.u 197) (.x 197 (.d 197 3 19) (.x 197 (.d 197 2 11) (.x 29 .t .l)))))))))))))))))))))))))))))))
private theorem o208 : G s208 c208 [] := by decide +kernel
private theorem i208 {m q} (h : Ctx m q) : V h s208 := cc h o208 (a0 h)
private def s209 : State := ⟨[⟨3,11,F⟩,⟨5,6,F⟩,⟨29,1,F⟩,⟨41,2,F⟩,⟨199,1,F⟩],201,N,[2,7,17,197],N⟩
private def c209 : Cert := (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 41 (.d 41 3 1723) (.x 41 (.u 41) (.x 41 (.d 41 5 579281) (.x 41 (.d 41 2 7) (.x 41 (.d 41 7 43) (.x 41 (.u 41) (.x 41 (.d 41 3 1723) (.x 41 (.d 41 2 7) (.x 41 (.d 41 11 23) (.x 41 (.u 41) (.x 199 (.u 199) (.x 199 (.d 199 3 13267) (.x 199 (.u 199) (.x 199 (.d 199 5 71) (.x 199 (.u 199) (.x 199 (.d 199 7 211) (.x 199 (.u 199) (.x 199 (.d 199 3 13267) (.x 199 (.u 199) (.k 3 (.k 7 (.k 5 (.k 3 (.k 11 (.x 29 .t .l))))))))))))))))))))))))))))))))))
private theorem o209 : G s209 c209 [] := by decide +kernel
private theorem i209 {m q} (h : Ctx m q) : V h s209 := cc h o209 (a0 h)
private def s210 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨29,1,F⟩,⟨41,2,F⟩],179,(S 210),[2,7,17],N⟩
private def c210 : Cert := (.b 194 (.b 186 (.b 182 (.q 179 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .z))) (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) .z))))))) (.k 3 (.g 5))) (.k 11 (.k 3 (.q 191 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .z))) .z)))) (.k 3 (.b 204 (.b 200 (.q 197 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .z))) (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) .z))))))) (.k 3 (.g 7))) (.k 5 (.k 3 (.g 11))))))
private theorem o210 : G s210 c210 [s204,s205,s206,s207,s208,s209] := by decide +kernel
private theorem i210 {m q} (h : Ctx m q) : V h s210 := cc h o210 (a1 (i204 h) (a1 (i205 h) (a1 (i206 h) (a1 (i207 h) (a1 (i208 h) (a1 (i209 h) (a0 h)))))))
private def s211 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨29,1,F⟩,⟨43,2,F⟩],157,(S 160),[2,7,17,41],N⟩
private def c211 : Cert := (.q 157 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 43 (.d 43 3 631) (.x 43 (.u 43) (.x 157 (.d 157 2 79) (.x 157 (.d 157 3 8269) (.x 157 (.u 157) (.x 157 (.d 157 5 11) (.x 157 (.d 157 2 79) (.x 157 (.d 157 7 12503) (.x 157 (.u 157) (.x 157 (.d 157 3 8269) (.x 157 (.d 157 2 79) (.k 3 (.k 7 (.x 29 .t .l)))))))))))))))))))))))))))) (.g 3))
private theorem o211 : G s211 c211 [] := by decide +kernel
private theorem i211 {m q} (h : Ctx m q) : V h s211 := cc h o211 (a0 h)
private def s212 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨29,1,F⟩,⟨43,2,F⟩],167,(S 170),[2,7,17,41],N⟩
private def c212 : Cert := (.q 167 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 43 (.d 43 3 631) (.x 43 (.u 43) (.x 167 (.u 167) (.x 167 (.d 167 3 28057) (.x 167 (.u 167) (.x 167 (.d 167 5 71) (.x 167 (.u 167) (.x 167 (.d 167 7 701) (.x 167 (.u 167) (.x 167 (.d 167 3 28057) (.x 167 (.u 167) (.k 13 (.k 3 (.x 29 .t .l)))))))))))))))))))))))))))) (.g 13))
private theorem o212 : G s212 c212 [] := by decide +kernel
private theorem i212 {m q} (h : Ctx m q) : V h s212 := cc h o212 (a0 h)
private def s213 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨29,1,F⟩,⟨43,2,F⟩],161,(S 170),[2,7,17,41],N⟩
private def c213 : Cert := (.k 7 (.b 166 (.q 163 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 43 (.d 43 3 631) (.x 43 (.u 43) (.x 163 (.u 163) (.x 163 (.d 163 3 7) (.x 163 (.u 163) (.x 163 (.d 163 5 11) (.x 163 (.u 163) (.k 3 (.x 29 .t .l))))))))))))))))))))))) (.g 3)) .z))
private theorem o213 : G s213 c213 [s212] := by decide +kernel
private theorem i213 {m q} (h : Ctx m q) : V h s213 := cc h o213 (a1 (i212 h) (a0 h))
private def s214 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨29,1,F⟩,⟨43,2,F⟩],131,(S 150),[2,7,17,41],N⟩
private def c214 : Cert := (.b 140 (.b 136 (.q 131 .l (.k 7 (.g 3))) (.q 137 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l)))))) (.k 3 (.k 11 (.k 5 (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 43 (.d 43 3 631) (.x 43 (.u 43) (.x 29 .t .l)))))))))))))))))))))))
private theorem o214 : G s214 c214 [] := by decide +kernel
private theorem i214 {m q} (h : Ctx m q) : V h s214 := cc h o214 (a0 h)
private def s215 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨29,1,F⟩,⟨43,2,F⟩],45,N,[2,7,17,41],N⟩
private def c215 : Cert := (.k 3 (.b 170 (.b 90 .a (.k 7 (.k 3 (.k 5 (.b 128 .a (.k 3 (.b 150 .z (.b 160 (.b 156 (.q 151 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 43 (.d 43 3 631) (.x 43 (.u 43) (.x 151 (.u 151) (.x 151 (.d 151 3 7) (.x 151 (.u 151) (.k 3 (.k 5 (.x 29 .t .l)))))))))))))))))))))) (.k 3 (.g 5))) .z) .z)))))))) .t))
private theorem o215 : G s215 c215 [s214,s211,s213] := by decide +kernel
private theorem i215 {m q} (h : Ctx m q) : V h s215 := cc h o215 (a1 (i214 h) (a1 (i211 h) (a1 (i213 h) (a0 h))))
private def s216 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨29,1,F⟩,⟨41,1,F⟩],43,N,[2,7,17],N⟩
private def c216 : Cert := (.x 41 (.d 41 2 7) (.b 210 (.b 96 .a (.b 142 .a (.k 11 (.k 5 (.k 3 (.b 176 (.b 162 (.b 156 (.b 152 .a (.k 3 (.g 5))) (.q 157 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 7)))) (.b 170 (.b 166 (.q 163 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3)) (.q 167 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))) (.g 13))) .z)) (.k 3 .z))))))) .t))
private theorem o216 : G s216 c216 [s203,s210] := by decide +kernel
private theorem i216 {m q} (h : Ctx m q) : V h s216 := cc h o216 (a1 (i203 h) (a1 (i210 h) (a0 h)))
private def s217 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨29,1,F⟩,⟨47,10,F⟩],111,(S 114),[2,7,17,109],N⟩
private def c217 : Cert := (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 113 (.d 113 2 19) (.x 113 (.d 113 3 13) (.x 113 (.u 113) (.x 113 (.d 113 5 11) (.x 113 (.d 113 2 19) (.x 113 (.d 113 7 7) (.x 113 (.u 113) (.x 113 (.d 113 3 13) (.x 113 (.d 113 2 19) (.k 5 (.k 3 (.k 7 (.k 11 (.k 3 (.k 5 (.x 29 .t .l))))))))))))))))))))))))))))))))
private theorem o217 : G s217 c217 [] := by decide +kernel
private theorem i217 {m q} (h : Ctx m q) : V h s217 := cc h o217 (a0 h)
private def s218 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨29,1,F⟩,⟨47,3,F⟩],49,N,[2,7,17],N⟩
private def c218 : Cert := (.x 47 (.u 47) (.x 47 (.d 47 5 11) (.x 47 (.u 47) (.x 47 (.d 47 7 43) (.x 47 (.u 47) (.x 47 (.d 47 3 37) (.x 47 (.u 47) (.k 7 (.k 3 (.b 126 (.b 82 .a (.b 102 .a (.b 114 (.b 108 (.q 103 .l (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.q 109 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))))))))) .z)) (.k 5 (.k 3 (.k 7 (.k 11 (.k 3 (.g 5))))))))) .t))))))))))
private theorem o218 : G s218 c218 [s217] := by decide +kernel
private theorem i218 {m q} (h : Ctx m q) : V h s218 := cc h o218 (a1 (i217 h) (a0 h))
private def s219 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨29,1,F⟩,⟨59,2,F⟩],77,(S 82),[2,7,17],N⟩
private def c219 : Cert := (.k 7 (.q 79 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 59 (.d 59 3 3541) (.x 59 (.u 59) (.x 59 (.d 59 5 11) (.x 59 (.u 59) (.x 59 (.d 59 7 43) (.x 59 (.u 59) (.x 59 (.d 59 3 3541) (.x 59 (.u 59) (.x 79 (.u 79) (.x 79 (.d 79 3 7) (.x 79 (.u 79) (.k 3 (.x 29 .t .l))))))))))))))))))))))))))) (.g 3)))
private theorem o219 : G s219 c219 [] := by decide +kernel
private theorem i219 {m q} (h : Ctx m q) : V h s219 := cc h o219 (a0 h)
private def s220 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨29,1,F⟩,⟨61,4,F⟩],73,(S 78),[2,7,17,59],N⟩
private def c220 : Cert := (.q 73 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 61 (.d 61 5 131) (.x 61 (.d 61 2 31) (.x 73 (.d 73 2 37) (.x 73 (.d 73 3 1801) (.x 73 (.u 73) (.k 3 (.k 7 (.x 29 .t .l)))))))))))))))))))))) (.k 3 (.g 7)))
private theorem o220 : G s220 c220 [] := by decide +kernel
private theorem i220 {m q} (h : Ctx m q) : V h s220 := cc h o220 (a0 h)
private def s221 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨29,1,F⟩],61,(S 64),[2,7,17,59],N⟩
private def c221 : Cert := (.q 61 (.x 61 (.d 61 2 31) (.x 61 (.d 61 3 13) (.x 61 (.u 61) (.k 3 (.k 5 (.b 78 (.b 72 (.q 67 .l (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 61 (.d 61 5 131) (.x 61 (.d 61 2 31) (.x 71 (.u 71) .l)))))))))))))))))))) .z) .t)))))) (.g 3))
private theorem o221 : G s221 c221 [s220] := by decide +kernel
private theorem i221 {m q} (h : Ctx m q) : V h s221 := cc h o221 (a1 (i220 h) (a0 h))
private def s222 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨29,1,F⟩],47,(S 56),[2,7,17],N⟩
private def c222 : Cert := (.b 52 (.q 47 (.x 47 (.u 47) (.x 47 (.d 47 3 37) .z)) (.k 7 (.g 3))) (.q 53 (.k 5 (.k 3 (.b 96 (.x 29 (.s 29 (.x 53 (.u 53) (.x 53 (.d 53 3 7) (.x 53 (.u 53) (.x 53 (.d 53 5 11) (.x 53 (.u 53) (.b 76 .a (.k 7 (.b 88 (.b 84 (.q 79 .l (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 5 .t)) .t))))))))) (.x 29 (.d 29 3 13) (.x 29 (.u 29) (.b 76 .a (.k 7 (.b 88 .a (.b 92 (.q 89 (.x 3 (.d 3 7 1093) .l) (.g 7)) (.k 3 (.g 5))))))))) .t))) (.g 5)))
private theorem o222 : G s222 c222 [s218] := by decide +kernel
private theorem i222 {m q} (h : Ctx m q) : V h s222 := cc h o222 (a1 (i218 h) (a0 h))
private def s223 : State := ⟨[⟨3,6,F⟩,⟨5,2,F⟩,⟨29,1,F⟩],31,(S 46),[2,7,17],N⟩
private def c223 : Cert := (.b 38 (.b 34 (.q 31 .z (.x 5 (.d 5 3 31) (.x 5 (.u 5) (.x 5 (.d 5 5 11) (.x 5 (.d 5 3 31) (.g 3)))))) (.x 5 (.d 5 3 31) (.x 5 (.u 5) (.x 5 (.d 5 5 11) (.x 5 (.d 5 3 31) (.k 5 (.n (.x 37 (.d 37 2 19) (.x 37 (.d 37 3 7) (.x 37 (.u 37) (.x 37 (.d 37 5 11) (.x 37 (.d 37 2 19) (.k 3 (.b 488 (.b 142 .a (.x 37 (.d 37 7 71) (.x 37 (.u 37) (.x 37 (.d 37 3 7) (.x 37 (.d 37 2 19) .z))))) .t)))))))))))))) (.x 5 (.d 5 3 31) (.x 5 (.u 5) (.x 5 (.d 5 5 11) (.x 5 (.d 5 3 31) (.k 3 (.q 41 .z (.q 43 (.x 43 (.u 43) .z) (.g 3)))))))))
private theorem o223 : G s223 c223 [s197,s202,s216,s215] := by decide +kernel
private theorem i223 {m q} (h : Ctx m q) : V h s223 := cc h o223 (a1 (i197 h) (a1 (i202 h) (a1 (i216 h) (a1 (i215 h) (a0 h)))))
private def s224 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨31,2,F⟩,⟨37,10,F⟩],223,(S 230),[2,7,17,29],N⟩
private def c224 : Cert := (.b 226 (.q 223 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3)) (.q 227 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))) (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 9 19) (.x 5 (.d 5 5 11) (.x 31 (.d 31 3 331) .l))))))))))))))))))
private theorem o224 : G s224 c224 [] := by decide +kernel
private theorem i224 {m q} (h : Ctx m q) : V h s224 := cc h o224 (a0 h)
private def s225 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨31,2,F⟩,⟨37,1,F⟩],39,N,[2,7,17,29],N⟩
private def c225 : Cert := (.x 37 (.d 37 2 19) (.x 37 (.d 37 3 7) (.x 37 (.u 37) (.x 37 (.d 37 5 11) (.x 37 (.d 37 2 19) (.k 3 (.b 230 (.b 98 .a (.x 37 (.d 37 7 71) (.x 37 (.u 37) (.x 37 (.d 37 3 7) (.x 37 (.d 37 2 19) (.k 3 (.b 152 .a (.k 3 (.k 5 (.b 190 .a (.b 210 (.b 200 .a (.k 3 (.k 7 (.k 5 (.k 3 (.g 11)))))) (.b 220 (.b 216 (.q 211 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 5))) (.k 7 (.g 3))) (.k 13 .z))))))))))))) .t)))))))
private theorem o225 : G s225 c225 [s224] := by decide +kernel
private theorem i225 {m q} (h : Ctx m q) : V h s225 := cc h o225 (a1 (i224 h) (a0 h))
private def s226 : State := ⟨[⟨3,6,F⟩,⟨5,2,T⟩,⟨31,2,F⟩],37,(S 42),[2,7,17,29],N⟩
private def c226 : Cert := (.q 37 (.x 37 (.d 37 2 19) (.x 37 (.d 37 3 7) (.x 37 (.u 37) (.x 37 (.d 37 5 11) (.x 37 (.d 37 2 19) (.k 3 (.b 82 (.b 58 .a (.b 70 .a (.b 76 .a (.x 37 (.d 37 7 71) (.x 37 (.u 37) (.x 37 (.d 37 3 7) (.x 37 (.d 37 2 19) (.k 7 (.q 79 (.x 3 (.d 3 7 1093) .l) (.g 3)))))))))) .t))))))) (.k 3 (.n (.x 41 (.d 41 2 7) (.b 66 (.b 54 .a (.k 5 (.k 3 (.b 62 .a (.k 3 (.g 5)))))) .t)))))
private theorem o226 : G s226 c226 [] := by decide +kernel
private theorem i226 {m q} (h : Ctx m q) : V h s226 := cc h o226 (a0 h)
private def s227 : State := ⟨[⟨3,6,F⟩,⟨5,2,T⟩,⟨31,2,F⟩,⟨43,1,F⟩],45,N,[2,7,17,29],N⟩
private def c227 : Cert := (.x 43 (.u 43) (.k 3 (.b 62 (.b 54 .a (.k 5 (.k 3 (.q 59 .l (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 31 (.d 31 3 331) (.x 31 (.u 31) (.x 31 (.d 31 5 11) (.x 31 (.u 31) (.x 43 (.d 43 3 631) .l)))))))))))))))))))) .t)))
private theorem o227 : G s227 c227 [] := by decide +kernel
private theorem i227 {m q} (h : Ctx m q) : V h s227 := cc h o227 (a0 h)
private def s228 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨31,2,F⟩,⟨47,2,F⟩],49,N,[2,7,17,29,43],N⟩
private def c228 : Cert := (.x 47 (.d 47 3 37) (.x 47 (.u 47) (.x 47 (.d 47 5 11) (.x 47 (.u 47) (.x 47 (.d 47 7 43) (.x 47 (.u 47) (.x 47 (.d 47 3 37) (.x 47 (.u 47) (.k 7 (.k 3 (.b 98 (.b 72 .a (.b 84 .a (.k 5 (.k 3 (.b 94 (.q 89 .l (.k 7 (.g 3))) (.k 5 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 9 19) (.x 5 (.d 5 5 11) (.x 31 (.d 31 3 331) .l)))))))))))))))))))))) .t)))))))))))
private theorem o228 : G s228 c228 [] := by decide +kernel
private theorem i228 {m q} (h : Ctx m q) : V h s228 := cc h o228 (a0 h)
private def s229 : State := ⟨[⟨3,6,F⟩,⟨5,2,F⟩,⟨31,2,F⟩],43,(S 48),[2,7,17,29],N⟩
private def c229 : Cert := (.x 5 (.q 43 .z (.k 3 (.n (.x 47 (.u 47) (.x 47 (.d 47 3 37) (.x 47 (.u 47) (.x 47 (.d 47 5 11) (.x 47 (.u 47) (.x 47 (.d 47 7 43) (.x 47 (.u 47) (.x 47 (.d 47 3 37) (.x 47 (.u 47) (.k 7 (.k 3 (.b 56 (.q 53 (.x 3 (.d 3 7 1093) .l) (.g 5)) .t))))))))))))))) (.x 5 (.u 5) (.x 5 (.d 5 5 11) (.x 5 (.d 5 6 7) (.q 43 (.x 43 (.u 43) (.k 3 (.b 122 (.b 76 .a (.k 7 (.b 98 .a (.k 3 (.b 112 .a (.b 118 (.q 113 .l (.k 5 (.g 3))) (.k 7 (.g 11)))))))) .t))) (.k 3 (.n (.x 47 (.u 47) .z))))))))
private theorem o229 : G s229 c229 [s227,s228] := by decide +kernel
private theorem i229 {m q} (h : Ctx m q) : V h s229 := cc h o229 (a1 (i227 h) (a1 (i228 h) (a0 h)))
private def s230 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨31,2,F⟩],53,(S 58),[2,7,17,29],N⟩
private def c230 : Cert := (.q 53 (.k 5 (.k 3 (.b 80 (.b 68 .a (.k 3 (.b 76 (.q 71 .l (.q 73 .l (.g 3))) (.k 7 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 9 19) (.x 5 (.d 5 5 11) (.x 31 (.d 31 3 331) (.x 31 (.u 31) (.x 31 (.d 31 5 11) (.x 31 (.u 31) (.x 79 (.u 79) (.x 79 (.d 79 3 7) (.x 79 (.u 79) (.k 3 (.x 53 .t .l)))))))))))))))))))))))))))) .t))) (.k 5 (.g 3)))
private theorem o230 : G s230 c230 [] := by decide +kernel
private theorem i230 {m q} (h : Ctx m q) : V h s230 := cc h o230 (a0 h)
private def s231 : State := ⟨[⟨3,6,F⟩,⟨5,2,F⟩,⟨31,2,F⟩],37,(S 48),[2,7,17,29],N⟩
private def c231 : Cert := (.b 42 (.x 5 .z (.x 5 (.u 5) (.x 5 (.d 5 5 11) (.x 5 (.d 5 6 7) (.q 37 .z (.k 3 (.n (.x 41 (.d 41 2 7) (.b 142 (.b 78 .a (.b 106 .a (.b 124 .a (.k 5 (.b 134 (.b 130 .a (.q 131 .l (.g 7))) (.k 3 (.q 137 (.x 3 (.d 3 7 1093) .l) (.q 139 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3))))))))) .t))))))))) .z)
private theorem o231 : G s231 c231 [s226,s225,s229] := by decide +kernel
private theorem i231 {m q} (h : Ctx m q) : V h s231 := cc h o231 (a1 (i226 h) (a1 (i225 h) (a1 (i229 h) (a0 h))))
private def s232 : State := ⟨[⟨3,6,F⟩,⟨5,2,F⟩,⟨29,1,F⟩],31,N,[2,7,17],N⟩
private def c232 : Cert := (.b 68 (.b 46 .z (.x 5 (.d 5 3 31) (.x 5 (.u 5) (.x 5 (.d 5 5 11) (.x 5 (.d 5 3 31) (.b 56 .z (.k 3 (.b 64 (.q 59 (.x 59 (.u 59) (.b 82 (.b 70 .a (.b 76 (.q 71 (.x 3 (.d 3 7 1093) .l) (.q 73 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 3))) .z)) .t)) .z) (.k 5 (.n (.x 67 (.u 67) (.x 67 (.d 67 3 7) (.x 67 (.u 67) (.k 3 .t)))))))))))))) .t)
private theorem o232 : G s232 c232 [s223,s222,s219,s221] := by decide +kernel
private theorem i232 {m q} (h : Ctx m q) : V h s232 := cc h o232 (a1 (i223 h) (a1 (i222 h) (a1 (i219 h) (a1 (i221 h) (a0 h)))))
private def s233 : State := ⟨[⟨3,6,F⟩,⟨5,2,F⟩],29,(S 32),[2,7,17],N⟩
private def c233 : Cert := (.q 29 .z (.n (.x 31 (.u 31) (.k 3 (.k 5 (.b 62 (.b 48 .z (.k 7 (.k 3 (.x 5 .t (.x 5 (.u 5) (.x 5 (.d 5 5 11) (.x 5 (.d 5 6 7) (.b 58 .z (.q 59 (.x 59 (.u 59) (.b 68 (.b 64 .a (.k 5 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) .t)) (.n (.k 3 (.k 5 .t)))))))))))) .t))))))
private theorem o233 : G s233 c233 [s232,s231,s230] := by decide +kernel
private theorem i233 {m q} (h : Ctx m q) : V h s233 := cc h o233 (a1 (i232 h) (a1 (i231 h) (a1 (i230 h) (a0 h))))
private def s234 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨37,6,F⟩,⟨43,2,F⟩],45,N,[2,7,17,41],N⟩
private def c234 : Cert := (.k 3 (.b 74 (.b 58 .a (.b 66 .a (.b 70 .a (.q 71 (.x 3 (.d 3 7 1093) .l) (.x 37 (.d 37 7 71) (.x 37 (.u 37) (.x 37 (.d 37 3 7) (.x 37 (.d 37 2 19) (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 37 (.d 37 11 2663) (.x 37 (.u 37) (.x 43 (.d 43 3 631) (.x 43 (.u 43) (.k 3 (.k 7 (.x 73 .t .l)))))))))))))))))))))))))))))) .t))
private theorem o234 : G s234 c234 [] := by decide +kernel
private theorem i234 {m q} (h : Ctx m q) : V h s234 := cc h o234 (a0 h)
private def s235 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨37,6,F⟩],41,(S 48),[2,7,17],N⟩
private def c235 : Cert := (.b 44 (.q 41 (.x 41 (.d 41 2 7) (.b 80 (.b 58 .a (.b 68 .a (.k 3 (.b 76 .a (.x 37 (.d 37 7 71) (.x 37 (.u 37) (.x 37 (.d 37 3 7) (.x 37 (.d 37 2 19) (.k 7 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)))))))))))) .t)) (.n (.x 43 (.u 43) .z))) (.k 3 (.n (.x 47 (.u 47) (.k 7 (.k 3 (.b 64 (.b 58 .a (.q 59 .l (.q 61 .l (.x 47 (.d 47 3 61) (.x 47 (.u 47) (.x 47 (.d 47 5 11) (.x 47 (.u 47) (.x 47 (.d 47 7 43) (.x 47 (.u 47) (.x 47 (.d 47 3 61) (.x 47 (.u 47) (.g 3)))))))))))) .t)))))))
private theorem o235 : G s235 c235 [s234] := by decide +kernel
private theorem i235 {m q} (h : Ctx m q) : V h s235 := cc h o235 (a1 (i234 h) (a0 h))
private def s236 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨41,2,F⟩],43,(S 46),[2,7,17,37],N⟩
private def c236 : Cert := (.q 43 (.x 43 (.u 43) (.k 3 (.b 62 (.b 54 .a (.k 5 (.k 3 (.q 59 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 41 (.d 41 3 1723) (.x 41 (.u 41) (.x 41 (.d 41 5 579281) (.x 41 (.d 41 2 7) (.x 43 (.d 43 3 631) (.x 43 (.u 43) (.x 61 (.d 61 2 31) .l)))))))))))))))))))))))))) .t))) (.g 3))
private theorem o236 : G s236 c236 [] := by decide +kernel
private theorem i236 {m q} (h : Ctx m q) : V h s236 := cc h o236 (a0 h)
private def s237 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩],37,(S 42),[2,7,17],N⟩
private def c237 : Cert := (.q 37 (.x 37 (.d 37 2 19) (.x 37 (.d 37 3 7) (.x 37 (.u 37) (.x 37 (.d 37 5 11) (.x 37 (.d 37 2 19) (.k 3 (.b 54 (.b 48 .z (.k 7 (.k 3 (.n (.k 5 .t))))) .t))))))) (.k 3 (.n (.x 41 (.d 41 2 7) (.b 50 (.b 46 .z (.q 47 (.x 47 (.u 47) (.x 47 (.d 47 3 37) (.x 47 (.u 47) (.x 47 (.d 47 5 11) (.x 47 (.u 47) (.x 47 (.d 47 7 43) (.x 47 (.u 47) (.x 47 (.d 47 3 37) (.x 47 (.u 47) (.k 7 (.k 3 (.b 56 (.q 53 (.x 3 (.d 3 7 1093) .l) (.g 5)) .t)))))))))))) (.g 7))) .t)))))
private theorem o237 : G s237 c237 [s235,s236] := by decide +kernel
private theorem i237 {m q} (h : Ctx m q) : V h s237 := cc h o237 (a1 (i235 h) (a1 (i236 h) (a0 h)))
private def s238 : State := ⟨[⟨3,6,F⟩,⟨5,2,F⟩],23,(S 32),[2,7,17],N⟩
private def c238 : Cert := (.b 28 (.q 23 (.x 23 (.u 23) (.x 23 (.d 23 3 7) (.x 23 (.u 23) (.k 5 (.k 3 (.b 100 (.b 54 (.b 40 (.b 34 .a (.x 5 (.d 5 3 31) .a)) (.x 5 (.d 5 3 31) (.x 5 (.u 5) (.x 5 (.d 5 5 11) (.x 5 (.d 5 3 31) (.b 48 .a .z)))))) .z) .t)))))) (.k 5 (.g 3))) .z)
private theorem o238 : G s238 c238 [s179,s189,s233] := by decide +kernel
private theorem i238 {m q} (h : Ctx m q) : V h s238 := cc h o238 (a1 (i179 h) (a1 (i189 h) (a1 (i233 h) (a0 h))))
private def s239 : State := ⟨[⟨3,3,F⟩,⟨5,2,F⟩],11,(S 46),[2,7,17],N⟩
private def c239 : Cert := (.x 3 (.u 3) (.b 22 (.b 16 (.q 11 .l (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.q 13 .l (.g 3))))) (.x 3 (.d 3 5 11) (.x 3 (.u 3) .z))) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.b 32 .z (.x 5 (.d 5 3 31) (.x 5 (.u 5) (.x 5 (.d 5 5 11) (.x 5 (.d 5 3 31) (.k 3 (.k 5 (.b 42 .z (.q 43 (.x 43 (.u 43) (.k 3 (.b 48 (.n (.x 47 (.u 47) (.x 47 (.d 47 3 37) (.x 47 (.u 47) (.x 47 (.d 47 5 11) (.x 47 (.u 47) (.k 7 (.k 3 .t)))))))) .t))) (.g 3))))))))))))))
private theorem o239 : G s239 c239 [s167,s238,s237] := by decide +kernel
private theorem i239 {m q} (h : Ctx m q) : V h s239 := cc h o239 (a1 (i167 h) (a1 (i238 h) (a1 (i237 h) (a0 h))))
private def s240 : State := ⟨[⟨3,2,F⟩,⟨5,2,F⟩],11,(S 46),[2,7,17],N⟩
private def c240 : Cert := (.x 3 (.r 3 13 F (.x 13 (.d 13 2 7) (.b 90 (.b 32 .a (.x 5 (.d 5 3 31) (.x 5 (.u 5) (.x 5 (.d 5 5 11) (.x 5 (.d 5 3 31) (.k 3 (.k 5 (.b 58 (.b 46 (.b 42 .a (.q 43 .l (.g 3))) (.b 52 (.q 47 (.x 47 (.u 47) (.x 47 (.d 47 3 37) (.x 47 (.u 47) (.x 47 (.d 47 5 11) (.x 47 (.u 47) (.x 47 (.d 47 7 43) (.x 47 (.u 47) (.x 47 (.d 47 3 37) (.x 47 (.u 47) (.k 7 (.k 3 (.b 1370 (.b 270 .a .z) .t)))))))))))) (.k 7 (.g 3))) .z)) .z)))))))) .t))) .z)
private theorem o240 : G s240 c240 [s70,s75,s80,s239] := by decide +kernel
private theorem i240 {m q} (h : Ctx m q) : V h s240 := cc h o240 (a1 (i70 h) (a1 (i75 h) (a1 (i80 h) (a1 (i239 h) (a0 h)))))
private def s241 : State := ⟨[⟨3,1,F⟩,⟨5,1,F⟩],11,N,[2,7,17],N⟩
private def c241 : Cert := (.x 3 (.u 3) (.b 46 (.x 5 (.s 5 (.x 3 (.r 3 13 F (.x 13 (.u 13) (.b 32 (.b 18 (.b 14 .a (.k 3 (.g 0))) (.b 24 .z (.k 5 (.k 3 (.q 29 (.x 29 (.u 29) (.b 36 (.q 31 .l (.k 3 (.g 5))) .t)) (.n (.x 31 (.u 31) (.k 3 .t)))))))) .t))) .z)) .z) .t))
private theorem o241 : G s241 c241 [s0,s69,s240] := by decide +kernel
private theorem i241 {m q} (h : Ctx m q) : V h s241 := cc h o241 (a1 (i0 h) (a1 (i69 h) (a1 (i240 h) (a0 h))))

private theorem prove_target : OMA.R_mo_516513_R2_H1_R3_H1_R1.H2 := by
  intro m hodd h3 h5 hno7 hno17 hcard hperf
  obtain ⟨q_sp, ctx⟩ := exists_ctx m hodd hperf hcard
  apply i241 ctx
  refine
    { nodup := by decide +kernel
      entries_ok := by
        intro x hx
        simp only [s241, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨by norm_num, rfl, le_rfl, by simpa using h3, fun h => by simp at h⟩
        · exact ⟨by norm_num, rfl, le_rfl, by simpa using h5, fun h => by simp at h⟩
      lower_L := by
        refine ⟨rfl, by decide +kernel, fun q hq => ?_⟩
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqd := Nat.dvd_of_mem_primeFactors hq
        have hqo := ctx_prime_odd ctx hq
        have hq2 := hqp.two_le
        have hne7 : q ≠ 7 := fun heq => hno7 (heq ▸ hqd)
        have hne9 : q ≠ 9 := fun heq => by subst heq; norm_num at hqp
        simp only [s241, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        omega
      upper_R := trivial
      forb_ok := by
        intro r hr
        simp only [s241, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · intro h2; obtain ⟨a, ha⟩ := hodd; obtain ⟨b, hb⟩ := h2; omega
        · exact hno7
        · exact hno17
      sp_ok := trivial }

end OMA.P_mo_516513_R2_H1_R3_H1_R1_H2

theorem OMA.solution : OMA.R_mo_516513_R2_H1_R3_H1_R1.H2 :=
  OMA.P_mo_516513_R2_H1_R3_H1_R1_H2.prove_target
