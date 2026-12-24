import OMAReductions.R_mo_516513_R2_H1_R3_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_516513_R2_H1_R3_H1_R1_H3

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

private def s0 : State := ⟨[⟨3,10,F⟩,⟨5,1,T⟩,⟨17,4,F⟩,⟨23,4,F⟩],3495,(S 3520),[2,7,19],(S 5)⟩
private def c0 : Cert := (.k 3 (.k 13 (.b 3510 (.b 3504 (.q 3499 (.x 3 (.d 3 11 3851) (.x 3 (.u 3) .l)) (.k 3 (.g 31))) (.k 5 (.k 3 (.g 11)))) (.b 3516 (.q 3511 (.x 3 (.d 3 11 3851) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))))) (.k 3 (.g 5))) (.q 3517 (.x 3 (.d 3 11 3851) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.u 17) (.x 23 (.d 23 5 292561) .l))))))))) (.g 3))))))
private theorem o0 : G s0 c0 [] := by decide +kernel
private theorem i0 {m q} (h : Ctx m q) : V h s0 := cc h o0 (a0 h)
private def s1 : State := ⟨[⟨3,10,F⟩,⟨5,1,T⟩,⟨17,4,F⟩,⟨23,4,F⟩],3299,(S 3520),[2,7,19],(S 5)⟩
private def c1 : Cert := (.b 3408 .a (.k 7 (.k 3 (.b 3466 (.b 3440 .a (.k 3 (.k 11 (.k 5 (.k 3 (.b 3458 (.b 3454 (.q 3449 (.x 3 (.d 3 11 3851) .l) (.k 7 (.g 3))) (.k 5 (.n (.x 3 (.d 3 11 3851) .l)))) (.k 3 (.q 3461 (.x 3 (.d 3 11 3851) .l) (.q 3463 (.x 3 (.d 3 11 3851) .l) (.g 3)))))))))) (.b 3494 (.b 3480 (.b 3474 (.b 3470 (.q 3467 (.x 3 (.d 3 11 3851) .l) (.n (.x 3 (.d 3 11 3851) .l))) (.k 3 (.g 23))) (.k 5 (.k 3 (.g 7)))) (.k 59 (.k 3 (.k 5 (.k 11 (.k 3 (.q 3491 (.x 3 (.d 3 11 3851) (.x 3 (.u 3) .l)) (.g 7)))))))) .z)))))
private theorem o1 : G s1 c1 [s0] := by decide +kernel
private theorem i1 {m q} (h : Ctx m q) : V h s1 := cc h o1 (a1 (i0 h) (a0 h))
private def s2 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨17,2,F⟩,⟨23,4,F⟩],25,N,[2,7,19],(S 5)⟩
private def c2 : Cert := (.k 5 (.k 3 (.b 3520 (.b 320 .a (.x 17 (.d 17 3 307) (.x 17 (.u 17) (.k 3 (.k 17 (.k 5 (.k 3 (.k 7 (.b 1080 .a (.k 23 (.k 3 (.k 5 (.x 3 (.r 3 1093 F .l) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.b 1956 .a (.k 19 (.k 3 (.k 37 (.k 13 (.k 3 (.k 7 (.k 11 (.k 3 (.b 2636 .a (.k 3 (.k 7 (.k 19 (.k 3 (.k 5 (.b 3052 .a (.k 43 (.k 5 (.k 3 (.k 7 (.b 3282 .a (.k 7 (.k 3 (.k 19 (.k 11 (.k 3 (.k 37 (.k 5 (.k 3 .z))))))))))))))))))))))))))))))))))))))))))))) .t)))
private theorem o2 : G s2 c2 [s1] := by decide +kernel
private theorem i2 {m q} (h : Ctx m q) : V h s2 := cc h o2 (a1 (i1 h) (a0 h))
private def s3 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨17,2,F⟩,⟨29,1,F⟩],31,N,[2,7],(S 5)⟩
private def c3 : Cert := (.x 29 (.u 29) (.x 29 (.d 29 3 13) (.x 29 (.u 29) (.b 104 (.b 56 .a (.k 3 (.b 78 .a (.b 90 .a (.k 7 (.k 3 (.k 5 (.b 100 (.q 97 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.q 101 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) .l))))) (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 3 307) .l))))))))))))))))))))) .t))))
private theorem o3 : G s3 c3 [] := by decide +kernel
private theorem i3 {m q} (h : Ctx m q) : V h s3 := cc h o3 (a0 h)
private def s4 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨17,2,F⟩],43,(S 46),[2,7],(S 5)⟩
private def c4 : Cert := (.q 43 (.x 43 (.u 43) (.k 3 (.b 48 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 3 307) (.x 17 (.u 17) (.x 17 (.d 17 5 88741) (.x 17 (.u 17) (.x 43 (.d 43 3 631) (.x 43 (.u 43) (.x 47 (.u 47) .l)))))))))))))))))) .t))) .t)
private theorem o4 : G s4 c4 [] := by decide +kernel
private theorem i4 {m q} (h : Ctx m q) : V h s4 := cc h o4 (a0 h)
private def s5 : State := ⟨[⟨3,6,F⟩,⟨5,1,T⟩,⟨17,2,F⟩],29,(S 36),[2,7],(S 5)⟩
private def c5 : Cert := (.b 32 (.q 29 .z (.n (.x 31 (.u 31) (.k 3 (.k 5 (.b 84 (.b 56 .a (.k 3 (.b 70 .a (.b 78 .a (.q 79 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 3 307) (.x 17 (.u 17) (.x 17 (.d 17 5 88741) (.x 17 (.u 17) (.x 31 (.d 31 3 331) .l)))))))))))))))))))))) .t)))))) (.k 3 (.g 5)))
private theorem o5 : G s5 c5 [s3] := by decide +kernel
private theorem i5 {m q} (h : Ctx m q) : V h s5 := cc h o5 (a1 (i3 h) (a0 h))
private def s6 : State := ⟨[⟨3,4,F⟩,⟨5,1,T⟩,⟨17,2,F⟩],11,(S 74),[2,7],(S 5)⟩
private def c6 : Cert := (.b 28 (.b 18 .a (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.b 24 (.q 19 .l (.k 3 (.n (.x 23 (.u 23) (.x 23 (.d 23 3 7) (.x 23 (.u 23) .z)))))) (.k 5 (.g 3)))))) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.b 46 (.b 36 .z (.b 42 (.q 37 (.x 37 (.u 37) (.x 37 (.d 37 3 7) (.x 37 (.u 37) (.x 37 (.d 37 5 11) (.x 37 (.u 37) (.k 3 (.b 58 (.b 48 .a (.k 7 (.k 3 (.q 53 .l (.k 5 (.g 3)))))) .t))))))) (.k 3 (.n (.x 41 (.u 41) (.b 50 (.b 46 .a (.q 47 .l (.g 7))) .t))))) .z)) .t))))
private theorem o6 : G s6 c6 [s2,s5,s4] := by decide +kernel
private theorem i6 {m q} (h : Ctx m q) : V h s6 := cc h o6 (a1 (i2 h) (a1 (i5 h) (a1 (i4 h) (a0 h))))
private def s7 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],14805,(S 14870),[2,7],(S 17)⟩
private def c7 : Cert := (.k 3 (.k 13 (.k 59 (.k 3 (.b 14842 (.b 14828 (.b 14820 (.b 14816 (.q 14813 .l (.g 5)) (.k 3 (.g 7))) (.b 14824 (.q 14821 (.x 3 (.d 3 13 797161) .l) (.g 3)) (.k 5 (.n (.x 3 (.d 3 13 797161) .l))))) (.k 3 (.b 14836 (.q 14831 (.x 3 (.d 3 13 797161) .l) (.k 7 (.g 3))) (.k 37 (.k 11 (.g 3)))))) (.b 14856 (.b 14850 (.b 14846 (.q 14843 (.x 3 (.d 3 13 797161) .l) (.g 5)) (.k 3 (.g 31))) (.q 14851 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 5)))) (.k 83 (.k 3 (.k 7 (.k 89 (.k 3 (.q 14867 (.x 3 (.d 3 13 797161) .l) (.n (.x 3 (.d 3 13 797161) .l))))))))))))))
private theorem o7 : G s7 c7 [] := by decide +kernel
private theorem i7 {m q} (h : Ctx m q) : V h s7 := cc h o7 (a0 h)
private def s8 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],14913,(S 14946),[2,7],(S 17)⟩
private def c8 : Cert := (.k 3 (.k 5 (.k 7 (.k 3 (.k 43 (.b 14934 (.b 14928 (.q 14923 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 3 (.g 11))) (.q 14929 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 3 (.g 109)))) (.k 5 (.k 3 (.b 14942 (.q 14939 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 67)) (.k 3 (.g 5)))))))))))
private theorem o8 : G s8 c8 [] := by decide +kernel
private theorem i8 {m q} (h : Ctx m q) : V h s8 := cc h o8 (a0 h)
private def s9 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],14947,(S 14980),[2,7],(S 17)⟩
private def c9 : Cert := (.b 14964 (.b 14956 (.b 14952 (.q 14947 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .l))))))) (.k 19 (.g 3))) (.b 14960 (.q 14957 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 7)) (.k 3 (.g 13)))) (.k 5 (.k 3 (.b 14974 (.q 14969 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 11 (.g 3))) (.k 5 (.k 17 (.g 3)))))))
private theorem o9 : G s9 c9 [] := by decide +kernel
private theorem i9 {m q} (h : Ctx m q) : V h s9 := cc h o9 (a0 h)
private def s10 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],14879,(S 14946),[2,7],(S 17)⟩
private def c10 : Cert := (.b 14912 (.b 14896 (.b 14888 (.b 14884 (.q 14879 (.x 3 (.d 3 13 797161) .l) (.k 23 (.g 3))) (.k 5 (.n (.x 3 (.d 3 13 797161) .l)))) (.k 3 (.q 14891 (.x 3 (.d 3 13 797161) .l) (.k 53 (.g 3))))) (.b 14904 (.b 14900 (.q 14897 (.x 3 (.d 3 13 797161) .l) (.g 47)) (.k 3 (.g 7))) (.k 5 (.k 3 (.k 17 (.g 13)))))) .z)
private theorem o10 : G s10 c10 [s8] := by decide +kernel
private theorem i10 {m q} (h : Ctx m q) : V h s10 := cc h o10 (a1 (i8 h) (a0 h))
private def s11 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15069,(S 15084),[2,7],(S 17)⟩
private def c11 : Cert := (.k 3 (.k 7 (.b 15078 (.q 15073 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 17 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))))
private theorem o11 : G s11 c11 [] := by decide +kernel
private theorem i11 {m q} (h : Ctx m q) : V h s11 := cc h o11 (a0 h)
private def s12 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15013,(S 15048),[2,7],(S 17)⟩
private def c12 : Cert := (.b 15030 (.b 15022 (.b 15018 (.q 15013 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 23 (.g 3))) (.k 83 (.k 5 (.k 3 (.g 7))))) (.b 15040 (.b 15036 (.q 15031 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))) (.k 11 (.g 3))) (.k 13 (.k 7 (.k 3 (.g 41))))))
private theorem o12 : G s12 c12 [] := by decide +kernel
private theorem i12 {m q} (h : Ctx m q) : V h s12 := cc h o12 (a0 h)
private def s13 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15091,(S 15106),[2,7],(S 17)⟩
private def c13 : Cert := (.b 15098 (.b 15094 (.q 15091 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 5 (.g 31))) (.k 3 (.q 15101 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 11 (.g 3)))))
private theorem o13 : G s13 c13 [] := by decide +kernel
private theorem i13 {m q} (h : Ctx m q) : V h s13 := cc h o13 (a0 h)
private def s14 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15123,(S 15154),[2,7],(S 17)⟩
private def c14 : Cert := (.k 3 (.k 5 (.k 7 (.k 3 (.b 15142 (.b 15136 (.q 15131 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 37 (.g 3))) (.q 15137 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 15139 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)))) (.k 19 (.k 5 (.k 3 (.q 15149 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 109 (.g 3)))))))))))
private theorem o14 : G s14 c14 [] := by decide +kernel
private theorem i14 {m q} (h : Ctx m q) : V h s14 := cc h o14 (a0 h)
private def s15 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15013,(S 15084),[2,7],(S 17)⟩
private def c15 : Cert := (.b 15048 .z (.k 101 (.k 3 (.b 15068 (.b 15060 (.b 15056 (.q 15053 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5)) (.k 3 (.g 11))) (.b 15064 (.q 15061 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 5 (.g 13)))) .z))))
private theorem o15 : G s15 c15 [s12,s11] := by decide +kernel
private theorem i15 {m q} (h : Ctx m q) : V h s15 := cc h o15 (a1 (i12 h) (a1 (i11 h) (a0 h)))
private def s16 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15161,(S 15178),[2,7],(S 17)⟩
private def c16 : Cert := (.b 15170 (.b 15166 (.q 15161 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 59 (.g 3))) (.k 29 (.g 7))) (.k 3 (.q 15173 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3)))))
private theorem o16 : G s16 c16 [] := by decide +kernel
private theorem i16 {m q} (h : Ctx m q) : V h s16 := cc h o16 (a0 h)
private def s17 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15197,(S 15230),[2,7],(S 17)⟩
private def c17 : Cert := (.k 7 (.b 15214 (.b 15206 (.b 15202 (.q 15199 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 23 (.g 5))) (.k 3 (.k 67 (.k 7 (.g 3))))) (.k 5 (.b 15224 (.b 15220 (.q 15217 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 31 (.g 13))) (.k 3 (.q 15227 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 97)))))))
private theorem o17 : G s17 c17 [] := by decide +kernel
private theorem i17 {m q} (h : Ctx m q) : V h s17 := cc h o17 (a0 h)
private def s18 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15233,(S 15250),[2,7],(S 17)⟩
private def c18 : Cert := (.b 15242 (.b 15238 (.q 15233 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.k 7 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.k 5 (.k 79 (.g 3)))))
private theorem o18 : G s18 c18 [] := by decide +kernel
private theorem i18 {m q} (h : Ctx m q) : V h s18 := cc h o18 (a0 h)
private def s19 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15269,(S 15284),[2,7],(S 17)⟩
private def c19 : Cert := (.b 15276 (.b 15272 (.q 15269 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.g 5))) (.b 15280 (.q 15277 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 7 (.g 17))))
private theorem o19 : G s19 c19 [] := by decide +kernel
private theorem i19 {m q} (h : Ctx m q) : V h s19 := cc h o19 (a0 h)
private def s20 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15233,(S 15266),[2,7],(S 17)⟩
private def c20 : Cert := (.b 15250 .z (.k 101 (.k 7 (.k 3 (.k 11 (.b 15262 (.q 15259 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.q 15263 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5))))))))
private theorem o20 : G s20 c20 [s18] := by decide +kernel
private theorem i20 {m q} (h : Ctx m q) : V h s20 := cc h o20 (a1 (i18 h) (a0 h))
private def s21 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15161,(S 15230),[2,7],(S 17)⟩
private def c21 : Cert := (.b 15196 (.b 15178 .z (.k 43 (.k 17 (.k 3 (.k 5 (.b 15192 (.q 15187 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 11))) (.q 15193 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)))))))) .z)
private theorem o21 : G s21 c21 [s16,s17] := by decide +kernel
private theorem i21 {m q} (h : Ctx m q) : V h s21 := cc h o21 (a1 (i16 h) (a1 (i17 h) (a0 h)))
private def s22 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15013,(S 15154),[2,7],(S 17)⟩
private def c22 : Cert := (.b 15084 .z (.k 5 (.k 3 (.k 79 (.b 15122 (.b 15106 .z (.b 15114 (.b 15110 (.q 15107 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 29)) (.k 3 (.g 7))) (.k 5 (.k 3 (.k 13 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))) .z)))))
private theorem o22 : G s22 c22 [s15,s13,s14] := by decide +kernel
private theorem i22 {m q} (h : Ctx m q) : V h s22 := cc h o22 (a1 (i15 h) (a1 (i13 h) (a1 (i14 h) (a0 h))))
private def s23 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],14731,(S 15012),[2,7],(S 17)⟩
private def c23 : Cert := (.b 14870 (.b 14800 .a (.k 19 (.k 113 .z))) (.k 3 (.k 107 (.k 5 (.k 3 (.b 14946 .z (.b 14980 .z (.k 71 (.b 14998 (.b 14990 (.b 14986 (.q 14983 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 7 (.g 13))) (.k 3 (.k 11 (.k 5 (.g 3))))) (.k 53 (.k 7 (.k 3 (.k 5 (.k 43 (.k 3 (.g 17))))))))))))))))
private theorem o23 : G s23 c23 [s7,s10,s9] := by decide +kernel
private theorem i23 {m q} (h : Ctx m q) : V h s23 := cc h o23 (a1 (i7 h) (a1 (i10 h) (a1 (i9 h) (a0 h))))
private def s24 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15299,(S 15318),[2,7],(S 17)⟩
private def c24 : Cert := (.b 15308 (.b 15304 (.q 15299 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 11 (.g 3))) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.k 61 (.q 15313 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 17))))))
private theorem o24 : G s24 c24 [] := by decide +kernel
private theorem i24 {m q} (h : Ctx m q) : V h s24 := cc h o24 (a0 h)
private def s25 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15337,(S 15372),[2,7],(S 17)⟩
private def c25 : Cert := (.k 7 (.k 3 (.k 23 (.k 67 (.k 3 (.k 103 (.b 15360 (.b 15354 (.q 15349 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 13))) (.k 5 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))) (.b 15366 (.q 15361 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))) (.k 11 (.k 3 (.g 19)))))))))))
private theorem o25 : G s25 c25 [] := by decide +kernel
private theorem i25 {m q} (h : Ctx m q) : V h s25 := cc h o25 (a0 h)
private def s26 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15373,(S 15390),[2,7],(S 17)⟩
private def c26 : Cert := (.b 15382 (.b 15378 (.q 15373 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 7 (.g 3))) (.b 15386 (.q 15383 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5)) (.k 3 (.g 11))))
private theorem o26 : G s26 c26 [] := by decide +kernel
private theorem i26 {m q} (h : Ctx m q) : V h s26 := cc h o26 (a0 h)
private def s27 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15411,(S 15444),[2,7],(S 17)⟩
private def c27 : Cert := (.k 3 (.b 15428 (.b 15420 (.b 15416 (.q 15413 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5)) (.k 3 (.g 17))) (.k 7 (.k 3 (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))) (.k 3 (.k 13 (.k 11 (.k 3 (.k 43 (.q 15439 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))))))))
private theorem o27 : G s27 c27 [] := by decide +kernel
private theorem i27 {m q} (h : Ctx m q) : V h s27 := cc h o27 (a0 h)
private def s28 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15299,(S 15372),[2,7],(S 17)⟩
private def c28 : Cert := (.b 15336 (.b 15318 .z (.b 15328 (.b 15324 (.q 15319 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 7))) (.k 5 (.g 3))) (.b 15332 (.q 15329 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.g 5))))) .z)
private theorem o28 : G s28 c28 [s24,s25] := by decide +kernel
private theorem i28 {m q} (h : Ctx m q) : V h s28 := cc h o28 (a1 (i24 h) (a1 (i25 h) (a0 h)))
private def s29 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15451,(S 15468),[2,7],(S 17)⟩
private def c29 : Cert := (.b 15460 (.b 15456 (.q 15451 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))) (.k 13 (.g 3))) (.b 15464 (.q 15461 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 7)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))
private theorem o29 : G s29 c29 [] := by decide +kernel
private theorem i29 {m q} (h : Ctx m q) : V h s29 := cc h o29 (a0 h)
private def s30 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15487,(S 15520),[2,7],(S 17)⟩
private def c30 : Cert := (.k 17 (.k 3 (.k 7 (.b 15506 (.b 15500 (.b 15496 (.q 15493 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.q 15497 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 11))) (.k 3 (.k 37 (.g 5)))) (.k 3 (.k 13 (.b 15516 (.q 15511 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))) (.k 59 (.g 3)))))))))
private theorem o30 : G s30 c30 [] := by decide +kernel
private theorem i30 {m q} (h : Ctx m q) : V h s30 := cc h o30 (a0 h)
private def s31 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15559,(S 15590),[2,7],(S 17)⟩
private def c31 : Cert := (.b 15574 (.b 15566 (.b 15562 (.q 15559 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 79 (.g 5))) (.k 3 (.q 15569 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 23 (.g 3))))) (.k 5 (.k 37 (.k 3 (.b 15586 (.q 15581 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 15583 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 11 (.g 7)))))))
private theorem o31 : G s31 c31 [] := by decide +kernel
private theorem i31 {m q} (h : Ctx m q) : V h s31 := cc h o31 (a0 h)
private def s32 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15521,(S 15590),[2,7],(S 17)⟩
private def c32 : Cert := (.k 11 (.k 19 (.k 3 (.b 15558 (.b 15542 (.b 15534 (.b 15530 (.q 15527 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 53)) (.k 3 (.g 7))) (.k 5 (.k 3 (.k 41 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))) (.k 3 (.k 5 (.k 7 (.k 3 (.b 15554 (.q 15551 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 103)) (.k 3 (.g 47)))))))) .z))))
private theorem o32 : G s32 c32 [s31] := by decide +kernel
private theorem i32 {m q} (h : Ctx m q) : V h s32 := cc h o32 (a1 (i31 h) (a0 h))
private def s33 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15299,(S 15444),[2,7],(S 17)⟩
private def c33 : Cert := (.b 15372 .z (.b 15408 (.b 15390 .z (.b 15400 (.b 15396 (.q 15391 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))) (.k 89 (.g 3))) (.b 15404 (.q 15401 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 73)) (.k 3 (.g 7))))) (.k 19 .z)))
private theorem o33 : G s33 c33 [s28,s26,s27] := by decide +kernel
private theorem i33 {m q} (h : Ctx m q) : V h s33 := cc h o33 (a1 (i28 h) (a1 (i26 h) (a1 (i27 h) (a0 h))))
private def s34 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15619,(S 15636),[2,7],(S 17)⟩
private def c34 : Cert := (.b 15628 (.b 15624 (.q 15619 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 17))) (.k 5 (.g 3))) (.b 15632 (.q 15629 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 7)) (.k 3 (.g 5))))
private theorem o34 : G s34 c34 [] := by decide +kernel
private theorem i34 {m q} (h : Ctx m q) : V h s34 := cc h o34 (a0 h)
private def s35 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15641,(S 15656),[2,7],(S 17)⟩
private def c35 : Cert := (.b 15648 (.b 15644 (.q 15641 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.b 15652 (.q 15649 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 11 (.g 5))))
private theorem o35 : G s35 c35 [] := by decide +kernel
private theorem i35 {m q} (h : Ctx m q) : V h s35 := cc h o35 (a0 h)
private def s36 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15637,(S 15672),[2,7],(S 17)⟩
private def c36 : Cert := (.k 19 (.k 3 (.b 15656 .z (.k 3 (.k 7 (.b 15666 (.q 15661 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))) (.q 15667 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))))
private theorem o36 : G s36 c36 [s35] := by decide +kernel
private theorem i36 {m q} (h : Ctx m q) : V h s36 := cc h o36 (a1 (i35 h) (a0 h))
private def s37 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15727,(S 15736),[2,7],(S 17)⟩
private def c37 : Cert := (.b 15732 (.q 15727 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.q 15733 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)))
private theorem o37 : G s37 c37 [] := by decide +kernel
private theorem i37 {m q} (h : Ctx m q) : V h s37 := cc h o37 (a0 h)
private def s38 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15679,(S 15712),[2,7],(S 17)⟩
private def c38 : Cert := (.b 15696 (.b 15688 (.b 15684 (.q 15679 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 5 (.g 3))) (.k 29 (.k 13 (.k 3 (.g 5))))) (.k 11 (.k 3 (.k 7 (.k 41 (.k 3 (.k 113 (.k 23 (.g 3)))))))))
private theorem o38 : G s38 c38 [] := by decide +kernel
private theorem i38 {m q} (h : Ctx m q) : V h s38 := cc h o38 (a0 h)
private def s39 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15673,(S 15744),[2,7],(S 17)⟩
private def c39 : Cert := (.k 7 (.k 3 (.k 61 (.b 15712 .z (.k 19 (.k 5 (.k 3 (.k 11 (.k 79 (.k 3 (.k 5 (.b 15736 .z (.b 15740 (.q 15737 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.g 7)))))))))))))))
private theorem o39 : G s39 c39 [s38,s37] := by decide +kernel
private theorem i39 {m q} (h : Ctx m q) : V h s39 := cc h o39 (a1 (i38 h) (a1 (i37 h) (a0 h)))
private def s40 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15749,(S 15766),[2,7],(S 17)⟩
private def c40 : Cert := (.b 15758 (.b 15754 (.q 15749 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 19 (.g 3))) (.k 5 (.g 7))) (.k 3 (.q 15761 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 11 (.g 3)))))
private theorem o40 : G s40 c40 [] := by decide +kernel
private theorem i40 {m q} (h : Ctx m q) : V h s40 := cc h o40 (a0 h)
private def s41 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15787,(S 15802),[2,7],(S 17)⟩
private def c41 : Cert := (.b 15794 (.b 15790 (.q 15787 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.q 15791 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 17))) (.k 3 (.q 15797 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 7 (.g 3)))))
private theorem o41 : G s41 c41 [] := by decide +kernel
private theorem i41 {m q} (h : Ctx m q) : V h s41 := cc h o41 (a0 h)
private def s42 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15785,(S 15818),[2,7],(S 17)⟩
private def c42 : Cert := (.k 5 (.b 15802 .z (.b 15810 (.b 15806 (.q 15803 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 97 (.k 3 (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))
private theorem o42 : G s42 c42 [s41] := by decide +kernel
private theorem i42 {m q} (h : Ctx m q) : V h s42 := cc h o42 (a1 (i41 h) (a0 h))
private def s43 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15857,(S 15888),[2,7],(S 17)⟩
private def c43 : Cert := (.k 101 (.b 15874 (.b 15866 (.b 15862 (.q 15859 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 29 (.g 5))) (.k 3 (.k 7 (.k 59 (.g 3))))) (.k 5 (.b 15882 (.q 15877 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 7 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))
private theorem o43 : G s43 c43 [] := by decide +kernel
private theorem i43 {m q} (h : Ctx m q) : V h s43 := cc h o43 (a0 h)
private def s44 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15749,(S 15818),[2,7],(S 17)⟩
private def c44 : Cert := (.b 15784 (.b 15766 .z (.b 15776 (.b 15772 (.q 15767 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 13 (.g 3))) (.q 15773 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5))) (.k 3 (.k 31 (.k 43 (.g 3)))))) .z)
private theorem o44 : G s44 c44 [s40,s42] := by decide +kernel
private theorem i44 {m q} (h : Ctx m q) : V h s44 := cc h o44 (a1 (i40 h) (a1 (i42 h) (a0 h)))
private def s45 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15601,(S 15744),[2,7],(S 17)⟩
private def c45 : Cert := (.b 15672 (.b 15636 (.b 15618 (.b 15610 (.b 15606 (.q 15601 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))) (.q 15607 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 67 (.k 13 (.k 3 (.g 7))))) .z) .z) .z)
private theorem o45 : G s45 c45 [s34,s36,s39] := by decide +kernel
private theorem i45 {m q} (h : Ctx m q) : V h s45 := cc h o45 (a1 (i34 h) (a1 (i36 h) (a1 (i39 h) (a0 h))))
private def s46 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15591,(S 15888),[2,7],(S 17)⟩
private def c46 : Cert := (.k 3 (.k 31 (.k 5 (.k 3 (.k 19 (.b 15744 .z (.k 5 (.k 3 (.b 15818 .z (.k 3 (.k 13 (.b 15856 (.b 15840 (.b 15832 (.b 15828 (.q 15823 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 7))) (.k 11 (.g 3))) (.k 71 (.k 5 (.k 3 (.g 47))))) (.k 7 (.k 3 (.k 5 (.k 13 (.k 3 (.k 11 (.k 83 (.g 3))))))))) .z))))))))))))
private theorem o46 : G s46 c46 [s45,s44,s43] := by decide +kernel
private theorem i46 {m q} (h : Ctx m q) : V h s46 := cc h o46 (a1 (i45 h) (a1 (i44 h) (a1 (i43 h) (a0 h))))
private def s47 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],14731,(S 15298),[2,7],(S 17)⟩
private def c47 : Cert := (.b 15012 .z (.b 15154 .z (.k 5 (.k 23 (.k 3 (.b 15230 .z (.k 3 (.b 15266 .z (.k 3 (.b 15284 .z (.k 3 (.b 15292 (.q 15287 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 15289 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 41 (.k 5 (.g 3)))))))))))))))
private theorem o47 : G s47 c47 [s23,s22,s21,s20,s19] := by decide +kernel
private theorem i47 {m q} (h : Ctx m q) : V h s47 := cc h o47 (a1 (i23 h) (a1 (i22 h) (a1 (i21 h) (a1 (i20 h) (a1 (i19 h) (a0 h))))))
private def s48 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15889,(S 15908),[2,7],(S 17)⟩
private def c48 : Cert := (.b 15898 (.b 15894 (.q 15889 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 23))) (.k 5 (.g 3))) (.k 13 (.b 15904 (.q 15901 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))
private theorem o48 : G s48 c48 [] := by decide +kernel
private theorem i48 {m q} (h : Ctx m q) : V h s48 := cc h o48 (a0 h)
private def s49 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15889,(S 15926),[2,7],(S 17)⟩
private def c49 : Cert := (.b 15908 .z (.k 3 (.k 7 (.b 15920 (.b 15916 (.q 15913 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 11 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.q 15923 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5)))))))
private theorem o49 : G s49 c49 [s48] := by decide +kernel
private theorem i49 {m q} (h : Ctx m q) : V h s49 := cc h o49 (a1 (i48 h) (a0 h))
private def s50 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15971,(S 15988),[2,7],(S 17)⟩
private def c50 : Cert := (.b 15980 (.b 15976 (.q 15971 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 15973 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 13 (.g 19))) (.k 3 (.k 11 (.k 5 (.g 3)))))
private theorem o50 : G s50 c50 [] := by decide +kernel
private theorem i50 {m q} (h : Ctx m q) : V h s50 := cc h o50 (a0 h)
private def s51 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16007,(S 16040),[2,7],(S 17)⟩
private def c51 : Cert := (.b 16024 (.b 16016 (.b 16012 (.q 16007 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 7 (.g 3))) (.k 67 (.g 5))) (.k 3 (.k 83 (.k 37 (.g 3))))) (.k 5 (.k 11 (.k 3 (.k 17 (.b 16036 (.q 16033 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 7 (.g 43))))))))
private theorem o51 : G s51 c51 [] := by decide +kernel
private theorem i51 {m q} (h : Ctx m q) : V h s51 := cc h o51 (a0 h)
private def s52 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15889,(S 15964),[2,7],(S 17)⟩
private def c52 : Cert := (.b 15926 .z (.k 3 (.k 17 (.k 89 (.k 3 (.k 5 (.b 15950 (.b 15944 (.b 15940 (.q 15937 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 19 (.g 107))) (.k 3 (.k 37 (.g 41)))) (.k 3 (.k 7 (.k 5 (.k 3 (.q 15959 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 11 (.g 3))))))))))))))
private theorem o52 : G s52 c52 [s49] := by decide +kernel
private theorem i52 {m q} (h : Ctx m q) : V h s52 := cc h o52 (a1 (i49 h) (a0 h))
private def s53 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16057,(S 16066),[2,7],(S 17)⟩
private def c53 : Cert := (.b 16062 (.q 16057 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.q 16063 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)))
private theorem o53 : G s53 c53 [] := by decide +kernel
private theorem i53 {m q} (h : Ctx m q) : V h s53 := cc h o53 (a0 h)
private def s54 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16057,(S 16074),[2,7],(S 17)⟩
private def c54 : Cert := (.b 16066 .z (.b 16070 (.q 16067 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))
private theorem o54 : G s54 c54 [s53] := by decide +kernel
private theorem i54 {m q} (h : Ctx m q) : V h s54 := cc h o54 (a1 (i53 h) (a0 h))
private def s55 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16093,(S 16126),[2,7],(S 17)⟩
private def c55 : Cert := (.k 7 (.k 3 (.b 16112 (.b 16104 (.b 16100 (.q 16097 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 17)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 5 (.k 3 (.k 89 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))) (.k 3 (.k 5 (.k 71 (.k 3 (.k 7 (.k 23 (.g 3))))))))))
private theorem o55 : G s55 c55 [] := by decide +kernel
private theorem i55 {m q} (h : Ctx m q) : V h s55 := cc h o55 (a0 h)
private def s56 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16161,(S 16194),[2,7],(S 17)⟩
private def c56 : Cert := (.k 3 (.k 7 (.k 5 (.k 3 (.k 19 (.k 103 (.k 3 (.k 5 (.k 7 (.k 3 (.k 11 (.b 16188 (.q 16183 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.q 16189 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))))))))))
private theorem o56 : G s56 c56 [] := by decide +kernel
private theorem i56 {m q} (h : Ctx m q) : V h s56 := cc h o56 (a0 h)
private def s57 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16127,(S 16194),[2,7],(S 17)⟩
private def c57 : Cert := (.b 16160 (.b 16144 (.b 16136 (.b 16132 (.q 16127 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 127 (.g 3))) (.k 13 (.g 5))) (.k 3 (.q 16139 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 16141 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))))) (.k 5 (.k 67 (.k 3 (.k 31 (.k 29 (.k 3 (.k 107 (.g 11))))))))) .z)
private theorem o57 : G s57 c57 [s56] := by decide +kernel
private theorem i57 {m q} (h : Ctx m q) : V h s57 := cc h o57 (a1 (i56 h) (a0 h))
private def s58 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16041,(S 16194),[2,7],(S 17)⟩
private def c58 : Cert := (.k 3 (.k 61 (.k 5 (.k 3 (.k 11 (.k 7 (.k 3 (.k 5 (.b 16126 (.b 16092 (.b 16074 .z (.k 5 (.k 3 (.k 7 (.k 13 (.k 3 (.k 5 (.q 16087 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))))) .z) .z)))))))))
private theorem o58 : G s58 c58 [s54,s55,s57] := by decide +kernel
private theorem i58 {m q} (h : Ctx m q) : V h s58 := cc h o58 (a1 (i54 h) (a1 (i55 h) (a1 (i57 h) (a0 h))))
private def s59 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16217,(S 16234),[2,7],(S 17)⟩
private def c59 : Cert := (.b 16226 (.b 16222 (.q 16217 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 7 (.g 3))) (.q 16223 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5))) (.k 3 (.q 16229 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 16231 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)))))
private theorem o59 : G s59 c59 [] := by decide +kernel
private theorem i59 {m q} (h : Ctx m q) : V h s59 := cc h o59 (a0 h)
private def s60 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16253,(S 16288),[2,7],(S 17)⟩
private def c60 : Cert := (.b 16270 (.b 16262 (.b 16258 (.q 16253 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.k 71 (.g 7))) (.k 3 (.k 5 (.q 16267 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))))) (.k 53 (.b 16280 (.b 16276 (.q 16273 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 41 (.g 73))) (.k 3 (.k 19 (.k 5 (.g 3)))))))
private theorem o60 : G s60 c60 [] := by decide +kernel
private theorem i60 {m q} (h : Ctx m q) : V h s60 := cc h o60 (a0 h)
private def s61 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16331,(S 16360),[2,7],(S 17)⟩
private def c61 : Cert := (.k 7 (.b 16346 (.b 16340 (.b 16336 (.q 16333 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 17 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.k 59 (.g 5)))) (.k 3 (.b 16354 (.q 16349 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 83 (.g 3))) (.k 5 (.k 11 (.g 3)))))))
private theorem o61 : G s61 c61 [] := by decide +kernel
private theorem i61 {m q} (h : Ctx m q) : V h s61 := cc h o61 (a0 h)
private def s62 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16289,(S 16360),[2,7],(S 17)⟩
private def c62 : Cert := (.k 7 (.k 11 (.k 3 (.k 5 (.k 43 (.k 3 (.b 16330 (.b 16316 (.b 16308 (.b 16304 (.q 16301 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 7)) (.k 3 (.g 23))) (.k 47 (.k 3 (.k 11 (.g 5))))) (.k 3 (.b 16324 (.q 16319 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 19 (.g 3))) (.k 5 (.k 29 (.g 3)))))) .z)))))))
private theorem o62 : G s62 c62 [s61] := by decide +kernel
private theorem i62 {m q} (h : Ctx m q) : V h s62 := cc h o62 (a1 (i61 h) (a0 h))
private def s63 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16361,(S 16378),[2,7],(S 17)⟩
private def c63 : Cert := (.b 16370 (.b 16366 (.q 16361 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 16363 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 13 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.k 7 (.k 5 (.g 3)))))
private theorem o63 : G s63 c63 [] := by decide +kernel
private theorem i63 {m q} (h : Ctx m q) : V h s63 := cc h o63 (a0 h)
private def s64 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16397,(S 16432),[2,7],(S 17)⟩
private def c64 : Cert := (.k 19 (.k 23 (.k 3 (.k 47 (.k 5 (.k 3 (.k 61 (.b 16422 (.b 16416 (.q 16411 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))) (.q 16417 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))) (.k 11 (.k 3 (.q 16427 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 7 (.g 3)))))))))))))
private theorem o64 : G s64 c64 [] := by decide +kernel
private theorem i64 {m q} (h : Ctx m q) : V h s64 := cc h o64 (a0 h)
private def s65 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16433,(S 16450),[2,7],(S 17)⟩
private def c65 : Cert := (.b 16442 (.b 16438 (.q 16433 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.k 17 (.g 41))) (.k 3 (.k 5 (.q 16447 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)))))
private theorem o65 : G s65 c65 [] := by decide +kernel
private theorem i65 {m q} (h : Ctx m q) : V h s65 := cc h o65 (a0 h)
private def s66 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16473,(S 16504),[2,7],(S 17)⟩
private def c66 : Cert := (.k 3 (.k 5 (.b 16490 (.b 16484 (.b 16480 (.q 16477 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.q 16481 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 53))) (.k 3 (.q 16487 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 11)))) (.k 3 (.b 16498 (.q 16493 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.k 7 (.k 29 (.g 3))))))))
private theorem o66 : G s66 c66 [] := by decide +kernel
private theorem i66 {m q} (h : Ctx m q) : V h s66 := cc h o66 (a0 h)
private def s67 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16433,(S 16504),[2,7],(S 17)⟩
private def c67 : Cert := (.b 16468 (.b 16450 .z (.b 16460 (.b 16456 (.q 16451 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 16453 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 7 (.g 109))) (.k 3 (.k 101 (.k 5 (.g 3)))))) (.k 43 (.k 7 .z)))
private theorem o67 : G s67 c67 [s65,s66] := by decide +kernel
private theorem i67 {m q} (h : Ctx m q) : V h s67 := cc h o67 (a1 (i65 h) (a1 (i66 h) (a0 h)))
private def s68 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16199,(S 16504),[2,7],(S 17)⟩
private def c68 : Cert := (.k 97 (.k 17 (.k 3 (.k 5 (.k 19 (.k 3 (.k 13 (.k 31 (.k 3 (.b 16360 (.b 16288 (.b 16252 (.b 16234 .z (.k 5 (.k 13 (.k 3 (.k 109 (.k 37 (.k 3 (.k 7 (.q 16249 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)))))))))) .z) .z) (.b 16432 (.b 16396 (.b 16378 .z (.k 11 (.b 16388 (.b 16384 (.q 16381 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 5 (.g 7))) (.k 3 (.k 37 (.k 13 (.g 3))))))) .z) .z)))))))))))
private theorem o68 : G s68 c68 [s59,s60,s62,s63,s64,s67] := by decide +kernel
private theorem i68 {m q} (h : Ctx m q) : V h s68 := cc h o68 (a1 (i59 h) (a1 (i60 h) (a1 (i62 h) (a1 (i63 h) (a1 (i64 h) (a1 (i67 h) (a0 h)))))))
private def s69 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16519,(S 16538),[2,7],(S 17)⟩
private def c69 : Cert := (.b 16528 (.b 16524 (.q 16519 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 13))) (.k 5 (.g 3))) (.b 16534 (.q 16529 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 61 (.g 3))) (.k 5 (.g 23))))
private theorem o69 : G s69 c69 [] := by decide +kernel
private theorem i69 {m q} (h : Ctx m q) : V h s69 := cc h o69 (a0 h)
private def s70 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16559,(S 16596),[2,7],(S 17)⟩
private def c70 : Cert := (.k 29 (.b 16578 (.b 16570 (.b 16566 (.q 16561 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))) (.q 16567 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 73 (.q 16573 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 11))))) (.k 59 (.k 3 (.k 7 (.k 5 (.k 3 (.k 53 (.k 47 (.k 3 (.g 5)))))))))))
private theorem o70 : G s70 c70 [] := by decide +kernel
private theorem i70 {m q} (h : Ctx m q) : V h s70 := cc h o70 (a0 h)
private def s71 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16603,(S 16620),[2,7],(S 17)⟩
private def c71 : Cert := (.b 16612 (.b 16608 (.q 16603 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 17 (.g 3))) (.k 37 (.k 5 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))
private theorem o71 : G s71 c71 [] := by decide +kernel
private theorem i71 {m q} (h : Ctx m q) : V h s71 := cc h o71 (a0 h)
private def s72 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16639,(S 16672),[2,7],(S 17)⟩
private def c72 : Cert := (.k 7 (.k 3 (.k 11 (.k 5 (.k 3 (.b 16660 (.b 16654 (.q 16649 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 16651 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 5 (.q 16657 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)))) (.b 16666 (.q 16661 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 19 (.g 3))) (.k 7 (.k 79 (.g 3))))))))))
private theorem o72 : G s72 c72 [] := by decide +kernel
private theorem i72 {m q} (h : Ctx m q) : V h s72 := cc h o72 (a0 h)
private def s73 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16597,(S 16672),[2,7],(S 17)⟩
private def c73 : Cert := (.k 7 (.k 3 (.k 13 (.b 16638 (.b 16620 .z (.k 11 (.k 3 (.k 5 (.k 13 (.k 3 (.b 16634 (.q 16631 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.g 127))))))))) .z))))
private theorem o73 : G s73 c73 [s71,s72] := by decide +kernel
private theorem i73 {m q} (h : Ctx m q) : V h s73 := cc h o73 (a1 (i71 h) (a1 (i72 h) (a0 h)))
private def s74 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16693,(S 16712),[2,7],(S 17)⟩
private def c74 : Cert := (.b 16702 (.b 16698 (.q 16693 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 59))) (.q 16699 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.b 16708 (.q 16703 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.k 7 (.g 17))))
private theorem o74 : G s74 c74 [] := by decide +kernel
private theorem i74 {m q} (h : Ctx m q) : V h s74 := cc h o74 (a0 h)
private def s75 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16713,(S 16750),[2,7],(S 17)⟩
private def c75 : Cert := (.k 3 (.k 5 (.k 73 (.k 3 (.k 23 (.k 7 (.k 3 (.k 43 (.b 16740 (.b 16734 (.q 16729 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 29))) (.k 5 (.k 3 (.g 19)))) (.b 16746 (.q 16741 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))) (.q 16747 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))))))))))))
private theorem o75 : G s75 c75 [] := by decide +kernel
private theorem i75 {m q} (h : Ctx m q) : V h s75 := cc h o75 (a0 h)
private def s76 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16759,(S 16794),[2,7],(S 17)⟩
private def c76 : Cert := (.b 16776 (.b 16768 (.b 16764 (.q 16759 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 5 (.g 3))) (.k 41 (.k 31 (.k 3 (.g 5))))) (.k 19 (.k 3 (.k 97 (.k 13 (.k 3 (.b 16790 (.q 16787 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 103)) (.k 3 (.g 7)))))))))
private theorem o76 : G s76 c76 [] := by decide +kernel
private theorem i76 {m q} (h : Ctx m q) : V h s76 := cc h o76 (a0 h)
private def s77 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16751,(S 16828),[2,7],(S 17)⟩
private def c77 : Cert := (.k 7 (.k 11 (.k 3 (.k 13 (.b 16794 .z (.k 5 (.k 3 (.k 107 (.k 53 (.k 3 (.k 5 (.k 7 (.k 3 (.b 16820 (.b 16816 (.q 16811 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 17 (.g 3))) (.k 67 (.g 11))) (.k 3 (.q 16823 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))))))))))))))))))
private theorem o77 : G s77 c77 [s76] := by decide +kernel
private theorem i77 {m q} (h : Ctx m q) : V h s77 := cc h o77 (a1 (i76 h) (a0 h))
private def s78 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16673,(S 16828),[2,7],(S 17)⟩
private def c78 : Cert := (.b 16750 (.b 16712 (.b 16692 (.b 16682 (.b 16678 (.q 16673 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.k 13 (.g 7))) (.k 3 (.k 5 (.k 11 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))) .z) .z) .z)
private theorem o78 : G s78 c78 [s74,s75,s77] := by decide +kernel
private theorem i78 {m q} (h : Ctx m q) : V h s78 := cc h o78 (a1 (i74 h) (a1 (i75 h) (a1 (i77 h) (a0 h))))
private def s79 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16871,(S 16890),[2,7],(S 17)⟩
private def c79 : Cert := (.b 16880 (.b 16876 (.q 16871 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 47 (.g 3))) (.k 7 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.b 16886 (.q 16883 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))
private theorem o79 : G s79 c79 [] := by decide +kernel
private theorem i79 {m q} (h : Ctx m q) : V h s79 := cc h o79 (a0 h)
private def s80 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16829,(S 16868),[2,7],(S 17)⟩
private def c80 : Cert := (.b 16848 (.b 16838 (.b 16834 (.q 16829 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 16831 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 5 (.g 113))) (.k 3 (.k 11 (.q 16843 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 17)))))) (.k 7 (.k 3 (.k 19 (.k 5 (.k 3 (.k 23 (.k 13 (.k 3 (.k 5 (.g 101)))))))))))
private theorem o80 : G s80 c80 [] := by decide +kernel
private theorem i80 {m q} (h : Ctx m q) : V h s80 := cc h o80 (a0 h)
private def s81 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16921,(S 16938),[2,7],(S 17)⟩
private def c81 : Cert := (.b 16930 (.b 16926 (.q 16921 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))) (.q 16927 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.b 16934 (.q 16931 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 7)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))
private theorem o81 : G s81 c81 [] := by decide +kernel
private theorem i81 {m q} (h : Ctx m q) : V h s81 := cc h o81 (a0 h)
private def s82 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16955,(S 16986),[2,7],(S 17)⟩
private def c82 : Cert := (.k 5 (.k 31 (.k 3 (.k 7 (.b 16974 (.b 16968 (.q 16963 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 19))) (.k 71 (.k 3 (.g 11)))) (.k 5 (.k 3 (.b 16982 (.q 16979 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.g 5))))))))))
private theorem o82 : G s82 c82 [] := by decide +kernel
private theorem i82 {m q} (h : Ctx m q) : V h s82 := cc h o82 (a0 h)
private def s83 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16829,(S 16908),[2,7],(S 17)⟩
private def c83 : Cert := (.b 16868 .z (.k 3 (.b 16890 .z (.k 7 (.k 3 (.k 5 (.k 61 (.k 3 (.b 16904 (.q 16901 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.g 11)))))))))))
private theorem o83 : G s83 c83 [s80,s79] := by decide +kernel
private theorem i83 {m q} (h : Ctx m q) : V h s83 := cc h o83 (a1 (i80 h) (a1 (i79 h) (a0 h)))
private def s84 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16987,(S 17006),[2,7],(S 17)⟩
private def c84 : Cert := (.b 16996 (.b 16992 (.q 16987 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 13))) (.q 16993 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 23 (.k 89 (.k 3 (.k 7 (.g 5))))))
private theorem o84 : G s84 c84 [] := by decide +kernel
private theorem i84 {m q} (h : Ctx m q) : V h s84 := cc h o84 (a0 h)
private def s85 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17027,(S 17046),[2,7],(S 17)⟩
private def c85 : Cert := (.b 17036 (.b 17032 (.q 17027 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 17029 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.q 17033 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5))) (.k 3 (.k 11 (.q 17041 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))))))
private theorem o85 : G s85 c85 [] := by decide +kernel
private theorem i85 {m q} (h : Ctx m q) : V h s85 := cc h o85 (a0 h)
private def s86 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16987,(S 17026),[2,7],(S 17)⟩
private def c86 : Cert := (.b 17006 .z (.k 3 (.k 73 (.b 17018 (.b 17014 (.q 17011 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 5 (.g 7))) (.k 3 (.q 17021 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 29 (.g 3))))))))
private theorem o86 : G s86 c86 [s84] := by decide +kernel
private theorem i86 {m q} (h : Ctx m q) : V h s86 := cc h o86 (a1 (i84 h) (a0 h))
private def s87 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17077,(S 17094),[2,7],(S 17)⟩
private def c87 : Cert := (.b 17086 (.b 17082 (.q 17077 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 19))) (.k 11 (.g 3))) (.k 7 (.k 23 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))
private theorem o87 : G s87 c87 [] := by decide +kernel
private theorem i87 {m q} (h : Ctx m q) : V h s87 := cc h o87 (a0 h)
private def s88 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17111,(S 17144),[2,7],(S 17)⟩
private def c88 : Cert := (.k 71 (.k 109 (.k 3 (.b 17130 (.b 17124 (.b 17120 (.q 17117 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 17)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 5 (.k 3 (.g 7)))) (.k 37 (.k 3 (.k 5 (.b 17140 (.q 17137 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 61 (.g 7))))))))))
private theorem o88 : G s88 c88 [] := by decide +kernel
private theorem i88 {m q} (h : Ctx m q) : V h s88 := cc h o88 (a0 h)
private def s89 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17067,(S 17144),[2,7],(S 17)⟩
private def c89 : Cert := (.k 3 (.k 13 (.k 43 (.k 3 (.k 5 (.b 17110 (.b 17094 .z (.k 5 (.k 3 (.b 17104 (.q 17099 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 7 (.g 3))) (.k 5 (.q 17107 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))))))) .z))))))
private theorem o89 : G s89 c89 [s87,s88] := by decide +kernel
private theorem i89 {m q} (h : Ctx m q) : V h s89 := cc h o89 (a1 (i87 h) (a1 (i88 h) (a0 h)))
private def s90 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16987,(S 17144),[2,7],(S 17)⟩
private def c90 : Cert := (.b 17066 (.b 17026 .z (.b 17046 .z (.b 17056 (.b 17052 (.q 17047 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 17))) (.q 17053 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 37 (.k 7 (.k 3 (.k 113 (.g 5)))))))) .z)
private theorem o90 : G s90 c90 [s86,s85,s89] := by decide +kernel
private theorem i90 {m q} (h : Ctx m q) : V h s90 := cc h o90 (a1 (i86 h) (a1 (i85 h) (a1 (i89 h) (a0 h))))
private def s91 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],16519,(S 16828),[2,7],(S 17)⟩
private def c91 : Cert := (.b 16672 (.b 16596 (.b 16558 (.b 16538 .z (.k 3 (.k 7 (.k 71 (.k 3 (.b 16552 (.q 16547 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 13 (.g 3))) (.q 16553 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))))))))) .z) .z) .z)
private theorem o91 : G s91 c91 [s69,s70,s73,s78] := by decide +kernel
private theorem i91 {m q} (h : Ctx m q) : V h s91 := cc h o91 (a1 (i69 h) (a1 (i70 h) (a1 (i73 h) (a1 (i78 h) (a0 h)))))
private def s92 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15889,(S 16504),[2,7],(S 17)⟩
private def c92 : Cert := (.b 16194 (.b 16040 (.b 15964 .z (.k 5 (.k 7 (.k 3 (.b 16006 (.b 15988 .z (.k 59 (.b 15998 (.b 15994 (.q 15991 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 5 (.g 17))) (.k 3 (.q 16001 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 13 (.g 3))))))) .z))))) .z) (.k 5 (.k 3 .z)))
private theorem o92 : G s92 c92 [s52,s50,s51,s58,s68] := by decide +kernel
private theorem i92 {m q} (h : Ctx m q) : V h s92 := cc h o92 (a1 (i52 h) (a1 (i50 h) (a1 (i51 h) (a1 (i58 h) (a1 (i68 h) (a0 h))))))
private def s93 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17181,(S 17200),[2,7],(S 17)⟩
private def c93 : Cert := (.k 3 (.b 17192 (.b 17188 (.q 17183 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.q 17189 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.k 5 (.k 29 (.g 3))))))
private theorem o93 : G s93 c93 [] := by decide +kernel
private theorem i93 {m q} (h : Ctx m q) : V h s93 := cc h o93 (a0 h)
private def s94 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17203,(S 17222),[2,7],(S 17)⟩
private def c94 : Cert := (.b 17212 (.b 17208 (.q 17203 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.q 17209 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 7 (.k 5 (.k 3 (.k 67 (.g 17))))))
private theorem o94 : G s94 c94 [] := by decide +kernel
private theorem i94 {m q} (h : Ctx m q) : V h s94 := cc h o94 (a0 h)
private def s95 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17159,(S 17200),[2,7],(S 17)⟩
private def c95 : Cert := (.b 17180 (.b 17170 (.b 17164 (.q 17159 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 131 (.g 3))) (.k 5 (.q 17167 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)))) (.k 7 (.k 13 (.k 3 (.k 89 (.g 41)))))) .z)
private theorem o95 : G s95 c95 [s93] := by decide +kernel
private theorem i95 {m q} (h : Ctx m q) : V h s95 := cc h o95 (a1 (i93 h) (a0 h))
private def s96 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17289,(S 17320),[2,7],(S 17)⟩
private def c96 : Cert := (.k 3 (.b 17306 (.b 17298 (.b 17294 (.q 17291 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.g 7))) (.b 17302 (.q 17299 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 11 (.g 5)))) (.k 3 (.k 19 (.k 7 (.k 3 (.k 5 (.q 17317 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)))))))))
private theorem o96 : G s96 c96 [] := by decide +kernel
private theorem i96 {m q} (h : Ctx m q) : V h s96 := cc h o96 (a0 h)
private def s97 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17241,(S 17320),[2,7],(S 17)⟩
private def c97 : Cert := (.k 3 (.k 43 (.k 5 (.k 3 (.k 47 (.k 13 (.k 3 (.k 5 (.b 17288 (.b 17272 (.b 17264 (.b 17260 (.q 17257 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 41 (.g 61))) (.k 3 (.k 31 (.k 7 (.g 3))))) (.k 23 (.k 5 (.k 3 (.k 37 (.k 11 (.k 3 (.k 5 (.g 59))))))))) .z)))))))))
private theorem o97 : G s97 c97 [s96] := by decide +kernel
private theorem i97 {m q} (h : Ctx m q) : V h s97 := cc h o97 (a1 (i96 h) (a0 h))
private def s98 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17321,(S 17342),[2,7],(S 17)⟩
private def c98 : Cert := (.b 17332 (.b 17326 (.q 17321 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 17 (.g 3))) (.q 17327 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 13 (.g 3)))) (.b 17338 (.q 17333 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.k 7 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))
private theorem o98 : G s98 c98 [] := by decide +kernel
private theorem i98 {m q} (h : Ctx m q) : V h s98 := cc h o98 (a0 h)
private def s99 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17377,(S 17390),[2,7],(S 17)⟩
private def c99 : Cert := (.b 17384 (.b 17380 (.q 17377 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 7 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.q 17387 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))
private theorem o99 : G s99 c99 [] := by decide +kernel
private theorem i99 {m q} (h : Ctx m q) : V h s99 := cc h o99 (a0 h)
private def s100 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17363,(S 17402),[2,7],(S 17)⟩
private def c100 : Cert := (.k 97 (.k 5 (.k 3 (.k 11 (.k 29 (.k 3 (.k 5 (.b 17390 .z (.k 3 (.b 17398 (.q 17393 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.k 127 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))))))))))
private theorem o100 : G s100 c100 [s99] := by decide +kernel
private theorem i100 {m q} (h : Ctx m q) : V h s100 := cc h o100 (a1 (i99 h) (a0 h))
private def s101 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17417,(S 17434),[2,7],(S 17)⟩
private def c101 : Cert := (.b 17426 (.b 17422 (.q 17417 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 17419 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 7 (.g 5))) (.k 3 (.k 29 (.q 17431 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)))))
private theorem o101 : G s101 c101 [] := by decide +kernel
private theorem i101 {m q} (h : Ctx m q) : V h s101 := cc h o101 (a0 h)
private def s102 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17451,(S 17484),[2,7],(S 17)⟩
private def c102 : Cert := (.k 3 (.k 31 (.k 5 (.k 3 (.k 13 (.k 19 (.k 3 (.k 5 (.b 17476 (.b 17472 (.q 17467 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 101 (.g 3))) (.b 17480 (.q 17477 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 7)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))))))))))
private theorem o102 : G s102 c102 [] := by decide +kernel
private theorem i102 {m q} (h : Ctx m q) : V h s102 := cc h o102 (a0 h)
private def s103 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17403,(S 17484),[2,7],(S 17)⟩
private def c103 : Cert := (.k 3 (.k 5 (.k 13 (.k 3 (.k 23 (.k 11 (.k 3 (.b 17450 (.b 17434 .z (.k 5 (.k 7 (.k 3 (.k 107 (.b 17446 (.q 17443 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 73 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))) .z))))))))
private theorem o103 : G s103 c103 [s101,s102] := by decide +kernel
private theorem i103 {m q} (h : Ctx m q) : V h s103 := cc h o103 (a1 (i101 h) (a1 (i102 h) (a0 h)))
private def s104 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17159,(S 17320),[2,7],(S 17)⟩
private def c104 : Cert := (.b 17240 (.b 17200 .z (.k 103 (.b 17222 .z (.k 3 (.k 5 (.k 7 (.k 3 (.b 17236 (.q 17231 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 19 (.g 3))) (.k 11 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))))) .z)
private theorem o104 : G s104 c104 [s95,s94,s97] := by decide +kernel
private theorem i104 {m q} (h : Ctx m q) : V h s104 := cc h o104 (a1 (i95 h) (a1 (i94 h) (a1 (i97 h) (a0 h))))
private def s105 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17489,(S 17510),[2,7],(S 17)⟩
private def c105 : Cert := (.b 17500 (.b 17494 (.q 17489 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 17491 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 5 (.q 17497 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)))) (.k 11 (.k 23 (.k 3 (.k 7 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))))
private theorem o105 : G s105 c105 [] := by decide +kernel
private theorem i105 {m q} (h : Ctx m q) : V h s105 := cc h o105 (a0 h)
private def s106 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17531,(S 17570),[2,7],(S 17)⟩
private def c106 : Cert := (.k 47 (.k 89 (.k 3 (.k 13 (.b 17554 (.b 17546 (.b 17542 (.q 17539 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 53 (.g 5))) (.k 3 (.k 7 (.q 17551 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))))) (.k 5 (.k 97 (.k 3 (.k 17 (.k 7 (.k 3 (.k 11 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))))))))
private theorem o106 : G s106 c106 [] := by decide +kernel
private theorem i106 {m q} (h : Ctx m q) : V h s106 := cc h o106 (a0 h)
private def s107 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17573,(S 17592),[2,7],(S 17)⟩
private def c107 : Cert := (.b 17582 (.b 17578 (.q 17573 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.q 17579 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.k 5 (.k 43 (.k 3 (.g 7))))))
private theorem o107 : G s107 c107 [] := by decide +kernel
private theorem i107 {m q} (h : Ctx m q) : V h s107 := cc h o107 (a0 h)
private def s108 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17573,(S 17612),[2,7],(S 17)⟩
private def c108 : Cert := (.b 17592 .z (.k 73 (.k 3 (.b 17604 (.b 17600 (.q 17597 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.g 29))) (.k 5 (.k 3 (.q 17609 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 11))))))))
private theorem o108 : G s108 c108 [s107] := by decide +kernel
private theorem i108 {m q} (h : Ctx m q) : V h s108 := cc h o108 (a1 (i107 h) (a0 h))
private def s109 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17571,(S 17650),[2,7],(S 17)⟩
private def c109 : Cert := (.k 3 (.b 17612 .z (.k 3 (.k 5 (.k 79 (.k 3 (.k 67 (.b 17636 (.b 17630 (.b 17626 (.q 17623 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.q 17627 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 17))) (.k 3 (.k 7 (.g 5)))) (.k 3 (.k 31 (.k 13 (.k 3 (.k 5 (.k 7 (.g 3)))))))))))))))
private theorem o109 : G s109 c109 [s108] := by decide +kernel
private theorem i109 {m q} (h : Ctx m q) : V h s109 := cc h o109 (a1 (i108 h) (a0 h))
private def s110 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17657,(S 17676),[2,7],(S 17)⟩
private def c110 : Cert := (.b 17666 (.b 17662 (.q 17657 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.q 17659 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3))) (.k 17 (.g 5))) (.k 3 (.b 17672 (.q 17669 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 41)) (.k 3 (.g 5)))))
private theorem o110 : G s110 c110 [] := by decide +kernel
private theorem i110 {m q} (h : Ctx m q) : V h s110 := cc h o110 (a0 h)
private def s111 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17697,(S 17736),[2,7],(S 17)⟩
private def c111 : Cert := (.k 3 (.k 11 (.k 31 (.k 3 (.k 5 (.b 17722 (.b 17714 (.b 17710 (.q 17707 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)) (.k 89 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l))))))))) (.k 3 (.k 7 (.k 13 (.g 3))))) (.k 37 (.k 5 (.k 3 (.b 17732 (.q 17729 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 7)) (.k 3 (.g 5))))))))))))
private theorem o111 : G s111 c111 [] := by decide +kernel
private theorem i111 {m q} (h : Ctx m q) : V h s111 := cc h o111 (a0 h)
private def s112 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17737,(S 17756),[2,7],(S 17)⟩
private def c112 : Cert := (.b 17746 (.b 17742 (.q 17737 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 3 (.g 113))) (.k 11 (.g 3))) (.b 17752 (.q 17747 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.q 17749 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3))) (.k 41 (.g 5))))
private theorem o112 : G s112 c112 [] := by decide +kernel
private theorem i112 {m q} (h : Ctx m q) : V h s112 := cc h o112 (a0 h)
private def s113 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17783,(S 17798),[2,7],(S 17)⟩
private def c113 : Cert := (.b 17790 (.b 17786 (.q 17783 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 5)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l))))))))) (.b 17794 (.q 17791 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)) (.k 5 (.g 13))))
private theorem o113 : G s113 c113 [] := by decide +kernel
private theorem i113 {m q} (h : Ctx m q) : V h s113 := cc h o113 (a0 h)
private def s114 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17737,(S 17814),[2,7],(S 17)⟩
private def c114 : Cert := (.b 17776 (.b 17756 .z (.k 3 (.k 7 (.b 17768 (.b 17764 (.q 17761 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)) (.k 5 (.g 109))) (.k 3 (.k 13 (.k 7 (.g 3)))))))) (.k 29 (.k 23 (.k 3 (.b 17798 .z (.k 3 (.k 7 (.k 19 (.k 3 (.b 17810 (.q 17807 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 11)) (.k 3 (.g 47))))))))))))
private theorem o114 : G s114 c114 [s112,s113] := by decide +kernel
private theorem i114 {m q} (h : Ctx m q) : V h s114 := cc h o114 (a1 (i112 h) (a1 (i113 h) (a0 h)))
private def s115 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17651,(S 17814),[2,7],(S 17)⟩
private def c115 : Cert := (.k 19 (.k 127 (.k 3 (.b 17736 (.b 17696 (.b 17676 .z (.k 11 (.k 3 (.b 17688 (.b 17684 (.q 17681 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))))) (.k 3 (.g 23))) (.k 7 (.k 3 (.k 13 (.g 5)))))))) .z) .z))))
private theorem o115 : G s115 c115 [s110,s111,s114] := by decide +kernel
private theorem i115 {m q} (h : Ctx m q) : V h s115 := cc h o115 (a1 (i110 h) (a1 (i111 h) (a1 (i114 h) (a0 h))))
private def s116 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17159,(S 17484),[2,7],(S 17)⟩
private def c116 : Cert := (.b 17320 .z (.b 17402 (.b 17362 (.b 17342 .z (.k 3 (.k 5 (.k 11 (.k 3 (.b 17356 (.q 17351 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 7 (.g 3))) (.k 17 (.q 17359 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))))))))) .z) .z))
private theorem o116 : G s116 c116 [s104,s98,s100,s103] := by decide +kernel
private theorem i116 {m q} (h : Ctx m q) : V h s116 := cc h o116 (a1 (i104 h) (a1 (i98 h) (a1 (i100 h) (a1 (i103 h) (a0 h)))))
private def s117 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17827,(S 17848),[2,7],(S 17)⟩
private def c117 : Cert := (.b 17838 (.b 17832 (.q 17827 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 3 (.g 11))) (.k 17 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))))))) (.b 17844 (.q 17839 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 3 (.g 7))) (.k 5 (.g 3))))
private theorem o117 : G s117 c117 [] := by decide +kernel
private theorem i117 {m q} (h : Ctx m q) : V h s117 := cc h o117 (a0 h)
private def s118 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17881,(S 17896),[2,7],(S 17)⟩
private def c118 : Cert := (.b 17888 (.b 17884 (.q 17881 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)) (.k 5 (.g 31))) (.k 3 (.q 17891 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 29 (.g 3)))))
private theorem o118 : G s118 c118 [] := by decide +kernel
private theorem i118 {m q} (h : Ctx m q) : V h s118 := cc h o118 (a0 h)
private def s119 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17869,(S 17910),[2,7],(S 17)⟩
private def c119 : Cert := (.k 107 (.k 3 (.k 61 (.k 5 (.k 3 (.k 19 (.b 17896 .z (.k 11 (.k 7 (.k 3 (.b 17906 (.q 17903 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 5)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))))))))))))))))
private theorem o119 : G s119 c119 [s118] := by decide +kernel
private theorem i119 {m q} (h : Ctx m q) : V h s119 := cc h o119 (a1 (i118 h) (a0 h))
private def s120 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17911,(S 17922),[2,7],(S 17)⟩
private def c120 : Cert := (.b 17916 (.q 17911 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 3 (.g 5))) (.k 19 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l))))))))))
private theorem o120 : G s120 c120 [] := by decide +kernel
private theorem i120 {m q} (h : Ctx m q) : V h s120 := cc h o120 (a0 h)
private def s121 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17975,(S 17992),[2,7],(S 17)⟩
private def c121 : Cert := (.k 5 (.b 17984 (.b 17980 (.q 17977 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)) (.q 17981 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 7))) (.k 3 (.q 17987 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.q 17989 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3))))))
private theorem o121 : G s121 c121 [] := by decide +kernel
private theorem i121 {m q} (h : Ctx m q) : V h s121 := cc h o121 (a0 h)
private def s122 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17911,(S 17952),[2,7],(S 17)⟩
private def c122 : Cert := (.b 17932 (.b 17922 .z (.b 17928 (.q 17923 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 3 (.g 7))) (.q 17929 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)))) (.k 79 (.k 5 (.k 3 (.b 17946 (.b 17942 (.q 17939 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 7)) (.k 3 (.g 5))) (.k 131 (.k 3 (.g 29))))))))
private theorem o122 : G s122 c122 [s120] := by decide +kernel
private theorem i122 {m q} (h : Ctx m q) : V h s122 := cc h o122 (a1 (i120 h) (a0 h))
private def s123 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17911,(S 17992),[2,7],(S 17)⟩
private def c123 : Cert := (.b 17952 .z (.k 13 (.k 3 (.b 17974 (.b 17966 (.b 17962 (.q 17957 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.q 17959 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3))) (.k 11 (.g 5))) (.k 3 (.k 7 (.q 17971 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3))))) .z))))
private theorem o123 : G s123 c123 [s122,s121] := by decide +kernel
private theorem i123 {m q} (h : Ctx m q) : V h s123 := cc h o123 (a1 (i122 h) (a1 (i121 h) (a0 h)))
private def s124 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],18033,(S 18050),[2,7],(S 17)⟩
private def c124 : Cert := (.k 3 (.k 5 (.k 17 (.k 3 (.b 18046 (.q 18041 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.q 18043 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3))) (.q 18047 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))))))))))
private theorem o124 : G s124 c124 [] := by decide +kernel
private theorem i124 {m q} (h : Ctx m q) : V h s124 := cc h o124 (a0 h)
private def s125 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],18051,(S 18086),[2,7],(S 17)⟩
private def c125 : Cert := (.k 3 (.k 7 (.k 5 (.k 3 (.b 18072 (.b 18066 (.b 18062 (.q 18059 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))))) (.k 3 (.g 5))) (.k 7 (.k 3 (.g 17)))) (.k 11 (.k 3 (.b 18082 (.q 18077 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 101 (.g 3))) (.k 13 (.g 5))))))))))
private theorem o125 : G s125 c125 [] := by decide +kernel
private theorem i125 {m q} (h : Ctx m q) : V h s125 := cc h o125 (a0 h)
private def s126 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],18089,(S 18106),[2,7],(S 17)⟩
private def c126 : Cert := (.b 18098 (.b 18094 (.q 18089 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 79 (.g 3))) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l))))))))) (.k 3 (.k 23 (.k 43 (.g 3)))))
private theorem o126 : G s126 c126 [] := by decide +kernel
private theorem i126 {m q} (h : Ctx m q) : V h s126 := cc h o126 (a0 h)
private def s127 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],18127,(S 18142),[2,7],(S 17)⟩
private def c127 : Cert := (.b 18134 (.b 18130 (.q 18127 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)) (.q 18131 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l))))))))) (.k 3 (.k 7 (.k 11 (.g 3)))))
private theorem o127 : G s127 c127 [] := by decide +kernel
private theorem i127 {m q} (h : Ctx m q) : V h s127 := cc h o127 (a0 h)
private def s128 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],18125,(S 18158),[2,7],(S 17)⟩
private def c128 : Cert := (.k 5 (.b 18142 .z (.b 18150 (.b 18146 (.q 18143 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 5)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l))))))))) (.k 7 (.k 3 (.k 5 (.g 67)))))))
private theorem o128 : G s128 c128 [s127] := by decide +kernel
private theorem i128 {m q} (h : Ctx m q) : V h s128 := cc h o128 (a1 (i127 h) (a0 h))
private def s129 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],18087,(S 18158),[2,7],(S 17)⟩
private def c129 : Cert := (.k 3 (.b 18124 (.b 18106 .z (.k 19 (.k 7 (.k 3 (.k 59 (.k 5 (.k 3 (.q 18119 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.q 18121 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)))))))))) .z))
private theorem o129 : G s129 c129 [s126,s128] := by decide +kernel
private theorem i129 {m q} (h : Ctx m q) : V h s129 := cc h o129 (a1 (i126 h) (a1 (i128 h) (a0 h)))
private def s130 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17827,(S 17992),[2,7],(S 17)⟩
private def c130 : Cert := (.b 17910 (.b 17868 (.b 17848 .z (.k 13 (.b 17860 (.b 17856 (.q 17851 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 3 (.g 5))) (.k 7 (.g 3))) (.k 53 (.q 17863 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 3 (.g 17))))))) .z) .z)
private theorem o130 : G s130 c130 [s117,s119,s123] := by decide +kernel
private theorem i130 {m q} (h : Ctx m q) : V h s130 := cc h o130 (a1 (i117 h) (a1 (i119 h) (a1 (i123 h) (a0 h))))
private def s131 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],18169,(S 18190),[2,7],(S 17)⟩
private def c131 : Cert := (.b 18180 (.b 18174 (.q 18169 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 3 (.g 17))) (.k 5 (.k 3 (.g 7)))) (.b 18186 (.q 18181 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 3 (.g 5))) (.k 13 (.g 3))))
private theorem o131 : G s131 c131 [] := by decide +kernel
private theorem i131 {m q} (h : Ctx m q) : V h s131 := cc h o131 (a0 h)
private def s132 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],18211,(S 18220),[2,7],(S 17)⟩
private def c132 : Cert := (.b 18216 (.q 18211 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 3 (.g 5))) (.q 18217 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)))
private theorem o132 : G s132 c132 [] := by decide +kernel
private theorem i132 {m q} (h : Ctx m q) : V h s132 := cc h o132 (a0 h)
private def s133 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],18211,(S 18250),[2,7],(S 17)⟩
private def c133 : Cert := (.b 18230 (.b 18220 .z (.k 7 (.b 18226 (.q 18223 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)) (.k 11 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l))))))))))) (.k 3 (.b 18242 (.b 18238 (.q 18233 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 5 (.g 3))) (.k 13 (.g 17))) (.k 3 (.k 5 (.k 71 (.g 3)))))))
private theorem o133 : G s133 c133 [s132] := by decide +kernel
private theorem i133 {m q} (h : Ctx m q) : V h s133 := cc h o133 (a1 (i132 h) (a0 h))
private def s134 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],18251,(S 18262),[2,7],(S 17)⟩
private def c134 : Cert := (.b 18256 (.q 18251 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.q 18253 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3))) (.q 18257 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 19 (.g 3))))
private theorem o134 : G s134 c134 [] := by decide +kernel
private theorem i134 {m q} (h : Ctx m q) : V h s134 := cc h o134 (a0 h)
private def s135 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],18301,(S 18316),[2,7],(S 17)⟩
private def c135 : Cert := (.b 18308 (.b 18304 (.q 18301 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l))))))))) (.k 3 (.q 18311 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.q 18313 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)))))
private theorem o135 : G s135 c135 [] := by decide +kernel
private theorem i135 {m q} (h : Ctx m q) : V h s135 := cc h o135 (a0 h)
private def s136 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],18251,(S 18292),[2,7],(S 17)⟩
private def c136 : Cert := (.b 18272 (.b 18262 .z (.k 7 (.k 5 (.k 3 (.q 18269 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 11)))))) (.k 3 (.k 5 (.k 7 (.k 3 (.k 101 (.k 47 (.k 3 (.q 18287 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.q 18289 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)))))))))))
private theorem o136 : G s136 c136 [s134] := by decide +kernel
private theorem i136 {m q} (h : Ctx m q) : V h s136 := cc h o136 (a1 (i134 h) (a0 h))
private def s137 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],18169,(S 18250),[2,7],(S 17)⟩
private def c137 : Cert := (.b 18210 (.b 18190 .z (.b 18200 (.b 18196 (.q 18191 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 7 (.g 3))) (.k 31 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l))))))))) (.k 3 (.k 109 (.k 5 (.k 3 (.g 131))))))) .z)
private theorem o137 : G s137 c137 [s131,s133] := by decide +kernel
private theorem i137 {m q} (h : Ctx m q) : V h s137 := cc h o137 (a1 (i131 h) (a1 (i133 h) (a0 h)))
private def s138 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],18361,(S 18380),[2,7],(S 17)⟩
private def c138 : Cert := (.k 7 (.k 3 (.k 5 (.b 18374 (.b 18370 (.q 18367 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.g 3)) (.q 18371 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.g 19))) (.k 3 (.k 17 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))))))))))
private theorem o138 : G s138 c138 [] := by decide +kernel
private theorem i138 {m q} (h : Ctx m q) : V h s138 := cc h o138 (a0 h)
private def s139 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],18385,(S 18418),[2,7],(S 17)⟩
private def c139 : Cert := (.k 5 (.k 3 (.k 7 (.k 53 (.k 3 (.k 5 (.b 18408 (.b 18402 (.q 18397 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l)))))))))) (.k 7 (.k 3 (.g 79)))) (.k 41 (.k 3 (.q 18413 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.k 5 (.g 3))))))))))))
private theorem o139 : G s139 c139 [] := by decide +kernel
private theorem i139 {m q} (h : Ctx m q) : V h s139 := cc h o139 (a0 h)
private def s140 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],18427,(S 18436),[2,7],(S 17)⟩
private def c140 : Cert := (.b 18432 (.q 18427 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.k 3 (.g 7))) (.q 18433 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.g 3)))
private theorem o140 : G s140 c140 [] := by decide +kernel
private theorem i140 {m q} (h : Ctx m q) : V h s140 := cc h o140 (a0 h)
private def s141 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],18445,(S 18462),[2,7],(S 17)⟩
private def c141 : Cert := (.k 5 (.k 3 (.k 19 (.b 18456 (.q 18451 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.k 3 (.g 5))) (.q 18457 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.u 5) .l)))))))))))))))
private theorem o141 : G s141 c141 [] := by decide +kernel
private theorem i141 {m q} (h : Ctx m q) : V h s141 := cc h o141 (a0 h)
private def s142 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],18469,(S 18496),[2,7],(S 17)⟩
private def c142 : Cert := (.k 11 (.k 3 (.k 7 (.k 5 (.k 3 (.k 17 (.b 18488 (.b 18484 (.q 18481 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.u 5) .l)))))))) (.g 3)) (.k 5 (.g 7))) (.k 3 (.k 11 (.q 18493 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.u 5) (.x 18493 (.u 18493) (.x 18493 (.d 18493 3 103) (.x 18493 (.u 18493) (.k 3 (.k 53 (.k 13 (.k 3 (.x 5 .t (.x 5 (.u 5) .l))))))))))))))))) (.g 3)))))))))))
private theorem o142 : G s142 c142 [] := by decide +kernel
private theorem i142 {m q} (h : Ctx m q) : V h s142 := cc h o142 (a0 h)
private def s143 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],18341,(S 18418),[2,7],(S 17)⟩
private def c143 : Cert := (.b 18380 (.b 18360 (.b 18350 (.b 18346 (.q 18341 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.k 13 (.g 3))) (.k 7 (.g 59))) (.k 3 (.b 18356 (.q 18353 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.g 5)) (.k 3 (.g 11))))) .z) (.k 3 (.k 31 .z)))
private theorem o143 : G s143 c143 [s138,s139] := by decide +kernel
private theorem i143 {m q} (h : Ctx m q) : V h s143 := cc h o143 (a1 (i138 h) (a1 (i139 h) (a0 h)))
private def s144 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],18333,(S 18496),[2,7],(S 17)⟩
private def c144 : Cert := (.k 3 (.k 5 (.k 11 (.k 3 (.b 18418 .z (.k 113 (.k 13 (.k 3 (.k 5 (.b 18462 (.b 18444 (.b 18436 .z (.k 103 (.q 18439 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l)))))))))))) .z) (.k 37 (.k 3 (.k 59 .z)))))))))))))
private theorem o144 : G s144 c144 [s143,s140,s141,s142] := by decide +kernel
private theorem i144 {m q} (h : Ctx m q) : V h s144 := cc h o144 (a1 (i143 h) (a1 (i140 h) (a1 (i141 h) (a1 (i142 h) (a0 h)))))
private def s145 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17827,(S 18158),[2,7],(S 17)⟩
private def c145 : Cert := (.b 17992 .z (.k 19 (.k 5 (.k 3 (.k 41 (.k 47 (.k 3 (.k 5 (.k 11 (.k 3 (.k 7 (.b 18086 (.b 18050 (.b 18032 (.b 18022 (.b 18018 (.q 18013 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 3 (.g 43))) (.k 37 (.g 3))) (.k 67 (.k 5 (.k 3 (.k 11 (.g 13)))))) .z) .z) .z))))))))))))
private theorem o145 : G s145 c145 [s130,s124,s125,s129] := by decide +kernel
private theorem i145 {m q} (h : Ctx m q) : V h s145 := cc h o145 (a1 (i130 h) (a1 (i124 h) (a1 (i125 h) (a1 (i129 h) (a0 h)))))
private def s146 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],17815,(S 18496),[2,7],(S 17)⟩
private def c146 : Cert := (.k 5 (.k 3 (.k 103 (.k 71 (.k 3 (.k 5 (.b 18158 .z (.k 3 (.k 11 (.k 41 (.k 3 (.k 37 (.b 18332 (.b 18250 .z (.b 18292 .z (.k 11 (.k 5 (.k 3 (.k 29 (.b 18316 .z (.k 13 (.k 7 (.k 3 (.k 73 (.k 5 (.k 3 (.q 18329 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.g 23))))))))))))))) .z)))))))))))))
private theorem o146 : G s146 c146 [s145,s137,s136,s135,s144] := by decide +kernel
private theorem i146 {m q} (h : Ctx m q) : V h s146 := cc h o146 (a1 (i145 h) (a1 (i137 h) (a1 (i136 h) (a1 (i135 h) (a1 (i144 h) (a0 h))))))
private def s147 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15889,(S 17144),[2,7],(S 17)⟩
private def c147 : Cert := (.b 16504 .z (.k 5 (.k 17 (.k 3 (.k 11 (.k 7 (.k 3 (.k 83 (.b 16828 .z (.b 16986 (.b 16908 .z (.k 37 (.k 3 (.k 13 (.k 5 (.k 3 (.k 7 (.b 16954 (.b 16938 .z (.k 13 (.k 3 (.b 16948 (.q 16943 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.k 17 (.k 11 (.g 3))))))) .z)))))))) .z))))))))))
private theorem o147 : G s147 c147 [s92,s91,s83,s81,s82,s90] := by decide +kernel
private theorem i147 {m q} (h : Ctx m q) : V h s147 := cc h o147 (a1 (i92 h) (a1 (i91 h) (a1 (i83 h) (a1 (i81 h) (a1 (i82 h) (a1 (i90 h) (a0 h)))))))
private def s148 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,10,F⟩],15889,(S 18496),[2,7],(S 17)⟩
private def c148 : Cert := (.b 17144 .z (.k 3 (.k 13 (.k 11 (.k 3 (.k 17 (.k 5 (.k 3 (.b 17814 (.b 17484 .z (.k 5 (.k 3 (.b 17650 (.b 17570 (.b 17530 (.b 17510 .z (.k 3 (.k 83 (.k 5 (.k 3 (.b 17524 (.q 17519 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 7 (.g 3))) (.k 5 (.k 17 (.g 3))))))))) .z) .z) .z)))) .z)))))))))
private theorem o148 : G s148 c148 [s147,s116,s105,s106,s109,s115,s146] := by decide +kernel
private theorem i148 {m q} (h : Ctx m q) : V h s148 := cc h o148 (a1 (i147 h) (a1 (i116 h) (a1 (i105 h) (a1 (i106 h) (a1 (i109 h) (a1 (i115 h) (a1 (i146 h) (a0 h))))))))
private def s149 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨137,6,F⟩],5459,(S 18496),[2,7],(S 17)⟩
private def c149 : Cert := (.k 53 (.k 43 (.k 3 (.k 5 (.k 7 (.k 3 (.b 10060 .a (.x 137 (.d 137 7 8933) (.x 137 (.u 137) (.x 137 (.d 137 3 7) (.x 137 (.u 137) (.b 13642 .a (.k 7 (.k 5 (.k 3 (.b 15888 (.b 14726 .a (.k 3 (.k 11 (.b 15298 .z (.b 15590 (.b 15444 .z (.k 5 (.k 3 (.k 7 (.b 15520 (.b 15486 (.b 15468 .z (.k 31 (.k 3 (.b 15480 (.b 15476 (.q 15473 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5)) (.k 3 (.g 23))) (.k 113 (.k 3 (.g 5))))))) .z) .z))))) .z))))) .z))))))))))))))))
private theorem o149 : G s149 c149 [s47,s33,s29,s30,s32,s46,s148] := by decide +kernel
private theorem i149 {m q} (h : Ctx m q) : V h s149 := cc h o149 (a1 (i47 h) (a1 (i33 h) (a1 (i29 h) (a1 (i30 h) (a1 (i32 h) (a1 (i46 h) (a1 (i148 h) (a0 h))))))))
private def s150 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨139,10,F⟩],5791,(S 5808),[2,7,137],(S 17)⟩
private def c150 : Cert := (.b 5800 (.b 5796 (.q 5791 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))) (.k 11 (.g 3))) (.b 5804 (.q 5801 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 7)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))
private theorem o150 : G s150 c150 [] := by decide +kernel
private theorem i150 {m q} (h : Ctx m q) : V h s150 := cc h o150 (a0 h)
private def s151 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨139,10,F⟩],5849,(S 5858),[2,7,137],(S 17)⟩
private def c151 : Cert := (.b 5854 (.q 5849 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 5851 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))
private theorem o151 : G s151 c151 [] := by decide +kernel
private theorem i151 {m q} (h : Ctx m q) : V h s151 := cc h o151 (a0 h)
private def s152 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨139,10,F⟩],5827,(S 5848),[2,7,137],(S 17)⟩
private def c152 : Cert := (.b 5838 (.b 5832 (.q 5827 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 7))) (.k 19 (.k 3 (.g 13)))) (.b 5844 (.q 5839 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 5 (.g 3))))
private theorem o152 : G s152 c152 [] := by decide +kernel
private theorem i152 {m q} (h : Ctx m q) : V h s152 := cc h o152 (a0 h)
private def s153 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨139,10,F⟩],5869,(S 5888),[2,7,137],(S 17)⟩
private def c153 : Cert := (.b 5878 (.b 5874 (.q 5869 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 7))) (.k 5 (.g 3))) (.b 5884 (.q 5879 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 5881 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 5 (.g 7))))
private theorem o153 : G s153 c153 [] := by decide +kernel
private theorem i153 {m q} (h : Ctx m q) : V h s153 := cc h o153 (a0 h)
private def s154 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨139,10,F⟩],5869,(S 5908),[2,7,137],(S 17)⟩
private def c154 : Cert := (.b 5888 .z (.k 3 (.k 43 (.k 71 (.k 3 (.b 5902 (.q 5897 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 17 (.g 3))) (.q 5903 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3)))))))))
private theorem o154 : G s154 c154 [s153] := by decide +kernel
private theorem i154 {m q} (h : Ctx m q) : V h s154 := cc h o154 (a1 (i153 h) (a0 h))
private def s155 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨139,10,F⟩],5743,(S 5824),[2,7,137],(S 17)⟩
private def c155 : Cert := (.b 5784 (.b 5764 .a (.k 5 (.k 73 (.k 3 (.k 29 (.k 23 (.k 3 (.k 53 (.q 5779 (.x 3 (.d 3 13 797161) .l) (.k 3 (.n (.x 3 (.d 3 13 797161) .l)))))))))))) (.k 5 (.k 3 (.k 7 (.b 5808 .z (.k 37 (.k 3 (.b 5818 (.q 5813 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.k 11 (.q 5821 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)))))))))))
private theorem o155 : G s155 c155 [s150] := by decide +kernel
private theorem i155 {m q} (h : Ctx m q) : V h s155 := cc h o155 (a1 (i150 h) (a0 h))
private def s156 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨139,10,F⟩],5923,(S 5944),[2,7,137],(S 17)⟩
private def c156 : Cert := (.b 5934 (.b 5928 (.q 5923 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 7 (.k 3 (.g 17)))) (.k 5 (.k 3 (.q 5939 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 13 (.g 3))))))
private theorem o156 : G s156 c156 [] := by decide +kernel
private theorem i156 {m q} (h : Ctx m q) : V h s156 := cc h o156 (a0 h)
private def s157 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨139,10,F⟩],5965,(S 6004),[2,7,137],(S 17)⟩
private def c157 : Cert := (.k 5 (.k 3 (.k 47 (.k 7 (.k 3 (.k 5 (.k 43 (.k 3 (.b 5992 (.b 5986 (.q 5981 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 31 (.g 3))) (.q 5987 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 53 (.g 3)))) (.k 13 (.k 5 (.k 3 (.k 7 (.k 17 (.g 3)))))))))))))))
private theorem o157 : G s157 c157 [] := by decide +kernel
private theorem i157 {m q} (h : Ctx m q) : V h s157 := cc h o157 (a0 h)
private def s158 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨139,10,F⟩],6029,(S 6048),[2,7,137],(S 17)⟩
private def c158 : Cert := (.b 6038 (.b 6034 (.q 6029 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 37 (.g 3))) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.k 7 (.q 6043 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))))
private theorem o158 : G s158 c158 [] := by decide +kernel
private theorem i158 {m q} (h : Ctx m q) : V h s158 := cc h o158 (a0 h)
private def s159 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨139,10,F⟩],6053,(S 6070),[2,7,137],(S 17)⟩
private def c159 : Cert := (.b 6062 (.b 6058 (.q 6053 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.k 73 (.g 11))) (.k 3 (.k 5 (.q 6067 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)))))
private theorem o159 : G s159 c159 [] := by decide +kernel
private theorem i159 {m q} (h : Ctx m q) : V h s159 := cc h o159 (a0 h)
private def s160 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨139,10,F⟩],6007,(S 6048),[2,7,137],(S 17)⟩
private def c160 : Cert := (.b 6028 (.b 6018 (.b 6012 (.q 6007 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 7 (.k 3 (.g 11)))) (.k 13 (.k 3 (.k 19 (.k 5 (.g 3)))))) .z)
private theorem o160 : G s160 c160 [s158] := by decide +kernel
private theorem i160 {m q} (h : Ctx m q) : V h s160 := cc h o160 (a1 (i158 h) (a0 h))
private def s161 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨139,10,F⟩],6005,(S 6088),[2,7,137],(S 17)⟩
private def c161 : Cert := (.k 5 (.b 6048 .z (.k 23 (.k 3 (.b 6070 .z (.k 13 (.b 6080 (.b 6076 (.q 6073 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 59 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.k 7 (.k 5 (.g 3)))))))))))
private theorem o161 : G s161 c161 [s160,s159] := by decide +kernel
private theorem i161 {m q} (h : Ctx m q) : V h s161 := cc h o161 (a1 (i160 h) (a1 (i159 h) (a0 h)))
private def s162 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨139,10,F⟩],6089,(S 6110),[2,7,137],(S 17)⟩
private def c162 : Cert := (.b 6100 (.b 6094 (.q 6089 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 6091 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 5 (.k 7 (.g 3)))) (.b 6106 (.q 6101 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 17 (.g 3))) (.k 31 (.g 41))))
private theorem o162 : G s162 c162 [] := by decide +kernel
private theorem i162 {m q} (h : Ctx m q) : V h s162 := cc h o162 (a0 h)
private def s163 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨139,10,F⟩],6131,(S 6152),[2,7,137],(S 17)⟩
private def c163 : Cert := (.b 6142 (.b 6136 (.q 6131 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 6133 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 17 (.k 7 (.g 3)))) (.b 6148 (.q 6143 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.k 11 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))
private theorem o163 : G s163 c163 [] := by decide +kernel
private theorem i163 {m q} (h : Ctx m q) : V h s163 := cc h o163 (a0 h)
private def s164 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨139,10,F⟩],6195,(S 6214),[2,7,137],(S 17)⟩
private def c164 : Cert := (.k 3 (.b 6206 (.b 6202 (.q 6197 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.q 6199 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3))) (.q 6203 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 5))) (.k 3 (.k 7 (.q 6211 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3))))))
private theorem o164 : G s164 c164 [] := by decide +kernel
private theorem i164 {m q} (h : Ctx m q) : V h s164 := cc h o164 (a0 h)
private def s165 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨139,10,F⟩],6217,(S 6236),[2,7,137],(S 17)⟩
private def c165 : Cert := (.b 6226 (.b 6222 (.q 6217 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l))))))))) (.k 7 (.g 3))) (.k 13 (.b 6232 (.q 6229 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)) (.k 23 (.g 5)))))
private theorem o165 : G s165 c165 [] := by decide +kernel
private theorem i165 {m q} (h : Ctx m q) : V h s165 := cc h o165 (a0 h)
private def s166 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨139,10,F⟩],6089,(S 6172),[2,7,137],(S 17)⟩
private def c166 : Cert := (.b 6130 (.b 6110 .z (.k 3 (.b 6122 (.b 6118 (.q 6113 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.k 29 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.k 5 (.k 11 (.g 3))))))) (.b 6152 .z (.k 3 (.k 5 (.k 47 (.k 3 (.k 61 (.b 6168 (.q 6163 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 3 (.g 7))) (.k 31 (.g 3))))))))))
private theorem o166 : G s166 c166 [s162,s163] := by decide +kernel
private theorem i166 {m q} (h : Ctx m q) : V h s166 := cc h o166 (a1 (i162 h) (a1 (i163 h) (a0 h)))
private def s167 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨139,10,F⟩],6089,(S 6256),[2,7,137],(S 17)⟩
private def c167 : Cert := (.b 6172 .z (.b 6214 (.b 6194 (.b 6184 (.b 6178 (.q 6173 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 5 (.g 3))) (.k 37 (.k 7 (.g 3)))) (.k 5 (.k 23 (.k 3 (.k 41 (.g 11)))))) .z) (.k 5 (.b 6236 .z (.k 3 (.k 17 (.k 79 (.k 3 (.k 5 (.b 6252 (.q 6247 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.k 3 (.g 7))) (.k 13 (.g 3))))))))))))
private theorem o167 : G s167 c167 [s166,s164,s165] := by decide +kernel
private theorem i167 {m q} (h : Ctx m q) : V h s167 := cc h o167 (a1 (i166 h) (a1 (i164 h) (a1 (i165 h) (a0 h))))
private def s168 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨139,10,F⟩],5581,(S 5908),[2,7,137],(S 17)⟩
private def c168 : Cert := (.b 5742 .a (.b 5824 .z (.k 5 (.b 5868 (.b 5848 .z (.b 5858 .z (.k 3 (.b 5864 (.q 5861 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 11)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))) .z))))
private theorem o168 : G s168 c168 [s155,s152,s151,s154] := by decide +kernel
private theorem i168 {m q} (h : Ctx m q) : V h s168 := cc h o168 (a1 (i155 h) (a1 (i152 h) (a1 (i151 h) (a1 (i154 h) (a0 h)))))
private def s169 : State := ⟨[⟨3,9,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨139,10,F⟩],967,(S 6256),[2,7,137],(S 17)⟩
private def c169 : Cert := (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 2460 .a (.k 23 (.k 3 (.k 5 (.b 3928 .a (.b 4958 .a (.k 3 (.k 11 (.k 7 (.k 3 (.b 5574 .a (.k 5 (.k 3 (.k 7 (.b 5908 .z (.k 19 (.k 23 (.k 3 (.k 5 (.k 61 (.k 3 (.k 31 (.b 6088 (.b 6004 (.b 5964 (.b 5944 .z (.k 5 (.k 19 (.k 3 (.k 11 (.b 5958 (.q 5953 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 7))) (.k 59 (.k 3 (.g 67))))))))) .z) .z) .z))))))))))))))))))))))))))
private theorem o169 : G s169 c169 [s168,s156,s157,s161,s167] := by decide +kernel
private theorem i169 {m q} (h : Ctx m q) : V h s169 := cc h o169 (a1 (i168 h) (a1 (i156 h) (a1 (i157 h) (a1 (i161 h) (a1 (i167 h) (a0 h))))))
private def s170 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩],139,(S 142),[2,7,137],(S 17)⟩
private def c170 : Cert := (.q 139 (.x 139 (.u 139) (.x 139 (.d 139 3 13) (.x 139 (.u 139) (.x 139 (.d 139 5 41) (.x 139 (.u 139) (.x 139 (.d 139 7 29) (.x 139 (.u 139) (.x 139 (.d 139 3 13) (.x 139 (.u 139) (.k 3 (.k 11 (.k 5 (.k 3 (.b 6256 (.b 966 .a (.x 3 (.r 3 1093 F .l) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .z)))) .t)))))))))))))) (.g 3))
private theorem o170 : G s170 c170 [s169] := by decide +kernel
private theorem i170 {m q} (h : Ctx m q) : V h s170 := cc h o170 (a1 (i169 h) (a0 h))
private def s171 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨149,6,F⟩],1505,(S 1548),[2,7],(S 17)⟩
private def c171 : Cert := (.k 5 (.k 11 (.k 3 (.b 1530 (.b 1520 (.b 1516 (.q 1511 .l (.k 17 (.g 3))) (.k 37 (.g 7))) (.k 3 (.b 1526 (.q 1523 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5)) (.k 3 (.g 11))))) (.b 1540 (.b 1536 (.q 1531 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))) (.k 29 (.g 3))) (.k 23 (.q 1543 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 3 (.g 7)))))))))
private theorem o171 : G s171 c171 [] := by decide +kernel
private theorem i171 {m q} (h : Ctx m q) : V h s171 := cc h o171 (a0 h)
private def s172 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩],151,(S 154),[2,7,149],(S 17)⟩
private def c172 : Cert := (.q 151 (.x 151 (.u 151) (.x 151 (.d 151 3 7) (.x 151 (.u 151) (.k 3 (.k 5 (.b 1360 (.b 462 .a (.b 794 .a (.k 3 (.x 3 (.r 3 1093 F .t) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 1042 .a (.k 7 (.k 5 (.k 3 (.b 1194 .a (.k 5 (.k 3 (.k 11 (.b 1278 .a (.b 1318 .a (.b 1340 (.b 1330 .a (.k 11 (.k 31 (.k 3 (.k 7 (.g 13)))))) (.k 3 (.k 17 (.k 5 (.k 3 (.k 19 (.k 7 (.k 3 (.k 5 (.k 23 (.g 3)))))))))))))))))))))))))))))) .t)))))) (.g 3))
private theorem o172 : G s172 c172 [] := by decide +kernel
private theorem i172 {m q} (h : Ctx m q) : V h s172 := cc h o172 (a0 h)
private def s173 : State := ⟨[⟨3,8,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨157,2,F⟩],809,(S 1010),[2,7],(S 17)⟩
private def c173 : Cert := (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 904 .a (.k 5 (.b 958 .a (.k 7 (.k 31 (.k 3 (.k 5 (.b 988 .a (.k 23 (.b 1000 (.b 996 (.q 991 .l (.k 3 (.g 5))) (.q 997 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 7 (.k 17 (.k 3 (.k 19 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.u 5) (.x 157 (.d 157 3 8269) .l))))))))))))))))))))))))))))
private theorem o173 : G s173 c173 [] := by decide +kernel
private theorem i173 {m q} (h : Ctx m q) : V h s173 := cc h o173 (a0 h)
private def s174 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨157,2,F⟩],643,(S 806),[2,7],(S 17)⟩
private def c174 : Cert := (.b 720 (.b 680 .a (.k 3 (.b 702 (.b 692 (.b 688 (.x 3 (.r 3 1093 F .t) .a) (.k 13 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.k 5 (.k 17 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))))) (.k 19 (.k 3 (.k 7 (.b 714 (.x 3 .t .a) (.k 5 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))))))))) (.k 7 (.k 3 (.k 5 (.b 766 (.b 746 (.b 736 (.b 732 (.x 3 .t .a) (.x 3 .t .a)) (.k 11 (.x 3 .t .a))) (.k 3 (.k 7 (.x 3 .t .a)))) (.k 13 (.x 3 .t .a)))))))
private theorem o174 : G s174 c174 [] := by decide +kernel
private theorem i174 {m q} (h : Ctx m q) : V h s174 := cc h o174 (a0 h)
private def s175 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩],149,(S 154),[2,7],(S 17)⟩
private def c175 : Cert := (.q 149 (.x 149 (.u 149) (.x 149 (.d 149 3 7) (.x 149 (.u 149) (.b 1548 (.b 484 .a (.x 149 (.d 149 5 251) (.x 149 (.u 149) (.k 5 (.b 868 .a (.k 11 (.k 13 (.k 3 (.k 5 (.x 3 (.r 3 1093 F .t) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 1166 .a (.k 3 (.k 7 (.b 1346 .a (.k 3 (.k 19 (.k 7 (.k 3 (.k 5 (.k 23 (.k 3 (.b 1452 .a (.b 1500 .a (.k 19 (.k 3 .z)))))))))))))))))))))))))))))) .t)))) .z)
private theorem o175 : G s175 c175 [s171,s172] := by decide +kernel
private theorem i175 {m q} (h : Ctx m q) : V h s175 := cc h o175 (a1 (i171 h) (a1 (i172 h) (a0 h)))
private def s176 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩],127,(S 142),[2,7],(S 17)⟩
private def c176 : Cert := (.b 134 (.b 130 (.q 127 (.x 127 (.u 127) .l) (.g 3)) (.q 131 (.x 131 (.u 131) (.k 7 (.k 3 (.x 3 (.r 3 1093 F .l) .l)))) (.g 7))) (.k 3 (.q 137 (.x 137 (.u 137) (.x 137 (.d 137 3 7) (.x 137 (.u 137) (.x 137 (.d 137 5 11) (.x 137 (.u 137) (.b 18496 (.b 1604 .a (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.k 3 (.b 5452 .a (.k 7 (.k 5 (.k 3 .z)))))))))))) .t)))))) .z)))
private theorem o176 : G s176 c176 [s149,s170] := by decide +kernel
private theorem i176 {m q} (h : Ctx m q) : V h s176 := cc h o176 (a1 (i149 h) (a1 (i170 h) (a0 h)))
private def s177 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨163,6,F⟩],613,(S 674),[2,7],(S 17)⟩
private def c177 : Cert := (.b 642 (.b 628 (.b 620 (.b 616 (.x 3 .t .a) (.x 3 .t .a)) (.k 3 (.k 7 (.k 5 (.g 3))))) (.k 17 (.b 636 (.x 3 .t .a) (.k 7 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))))) (.b 658 (.b 650 (.b 646 (.x 3 .t .a) (.x 3 .t .a)) (.k 3 (.x 3 .t .a))) (.b 666 (.b 662 (.x 3 .t .a) (.k 3 (.g 5))) (.k 23 (.k 3 (.k 11 (.n (.x 3 (.d 3 7 1093) .l))))))))
private theorem o177 : G s177 c177 [] := by decide +kernel
private theorem i177 {m q} (h : Ctx m q) : V h s177 := cc h o177 (a0 h)
private def s178 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨163,6,F⟩],677,(S 744),[2,7],(S 17)⟩
private def c178 : Cert := (.b 710 (.b 694 (.b 686 (.b 682 (.x 3 .t .a) (.x 3 .t .a)) (.k 3 (.k 13 (.x 3 .t .a)))) (.k 5 (.k 17 (.k 3 (.b 706 (.x 3 .t .a) (.k 7 (.n (.x 3 (.d 3 7 1093) .l)))))))) (.k 3 (.k 23 (.k 5 (.k 3 (.b 732 (.b 726 (.b 722 (.x 3 .t (.x 3 (.u 3) .a)) (.k 3 (.g 5))) (.x 3 .t (.x 3 (.u 3) .a))) (.x 3 .t (.x 3 (.u 3) .a))))))))
private theorem o178 : G s178 c178 [] := by decide +kernel
private theorem i178 {m q} (h : Ctx m q) : V h s178 := cc h o178 (a0 h)
private def s179 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨163,6,F⟩],675,(S 816),[2,7],(S 17)⟩
private def c179 : Cert := (.k 3 (.b 744 .z (.k 5 (.k 3 (.k 7 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 782 .a (.k 3 (.k 5 (.b 802 .a (.k 11 (.k 5 (.k 3 (.b 812 (.q 809 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.g 5)))))))))))))))))))))
private theorem o179 : G s179 c179 [s178] := by decide +kernel
private theorem i179 {m q} (h : Ctx m q) : V h s179 := cc h o179 (a1 (i178 h) (a0 h))
private def s180 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨167,2,F⟩],715,(S 728),[2,7,163],(S 17)⟩
private def c180 : Cert := (.k 5 (.k 3 (.b 724 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 719 .l (.k 7 (.g 3))))))))) (.k 5 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))))))))))))))
private theorem o180 : G s180 c180 [] := by decide +kernel
private theorem i180 {m q} (h : Ctx m q) : V h s180 := cc h o180 (a0 h)
private def s181 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨167,2,F⟩],671,(S 728),[2,7,163],(S 17)⟩
private def c181 : Cert := (.k 11 (.b 700 (.b 686 (.b 680 (.b 676 (.x 3 .t (.x 3 (.u 3) .a)) (.x 3 .t (.x 3 (.u 3) .a))) (.k 3 (.x 3 .t (.x 3 (.u 3) .a)))) (.k 3 (.k 13 (.b 696 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))) (.k 17 (.g 3)))))) (.b 714 (.b 708 (.b 704 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))) (.k 3 (.g 7))) (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .a))))) .z)))
private theorem o181 : G s181 c181 [s180] := by decide +kernel
private theorem i181 {m q} (h : Ctx m q) : V h s181 := cc h o181 (a1 (i180 h) (a0 h))
private def s182 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨167,2,F⟩],521,(S 616),[2,7,163],(S 17)⟩
private def c182 : Cert := (.b 566 (.b 544 (.b 532 .a (.k 13 (.k 5 (.k 3 (.k 7 (.q 541 .l (.g 3))))))) (.k 5 (.b 556 (.b 552 (.x 3 .t .a) (.k 7 (.g 3))) (.b 562 (.x 3 .t .a) (.x 3 .t .a))))) (.k 3 (.b 592 (.b 580 (.b 574 (.x 3 .t .a) (.k 5 (.x 3 .t .a))) (.k 7 (.k 11 (.k 3 (.x 3 .t .a))))) (.b 604 (.b 598 (.x 3 .t .a) (.x 3 .t .a)) (.k 5 (.b 612 (.x 3 .t .a) (.x 3 .t .a)))))))
private theorem o182 : G s182 c182 [] := by decide +kernel
private theorem i182 {m q} (h : Ctx m q) : V h s182 := cc h o182 (a0 h)
private def s183 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨167,2,F⟩],173,(S 728),[2,7,163],(S 17)⟩
private def c183 : Cert := (.b 354 .a (.k 5 (.k 3 (.b 512 .a (.k 3 (.k 5 (.k 11 (.k 3 (.b 616 .z (.b 670 (.b 642 (.b 630 (.b 624 (.b 620 (.x 3 .t .a) (.k 3 (.g 7))) (.k 5 (.k 3 (.g 17)))) (.b 636 (.x 3 .t .a) (.k 7 (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))))) (.b 656 (.b 650 (.b 646 (.x 3 .t .a) (.x 3 .t (.x 3 (.u 3) .a))) (.k 3 (.x 3 .t (.x 3 (.u 3) .a)))) (.k 3 (.b 664 (.x 3 .t (.x 3 (.u 3) .a)) (.k 5 (.k 23 (.g 3))))))) .z))))))))))
private theorem o183 : G s183 c183 [s182,s181] := by decide +kernel
private theorem i183 {m q} (h : Ctx m q) : V h s183 := cc h o183 (a1 (i182 h) (a1 (i181 h) (a0 h)))
private def s184 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩],163,(S 168),[2,7],(S 17)⟩
private def c184 : Cert := (.q 163 (.x 163 (.u 163) (.x 163 (.d 163 3 7) (.x 163 (.u 163) (.x 163 (.d 163 5 11) (.x 163 (.u 163) (.k 3 (.b 816 (.b 370 .a (.k 7 (.b 552 .a (.k 7 (.k 3 (.b 674 (.b 612 (.b 584 .a (.k 3 (.b 600 (.b 594 (.b 590 (.x 3 (.r 3 1093 F .t) .a) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 5 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))) (.b 606 (.x 3 .t .a) (.x 3 .t .a))))) .z) .z)))))) .t))))))) (.k 3 (.n (.x 167 (.u 167) (.k 13 (.k 3 (.b 728 .z .t)))))))
private theorem o184 : G s184 c184 [s177,s179,s183] := by decide +kernel
private theorem i184 {m q} (h : Ctx m q) : V h s184 := cc h o184 (a1 (i177 h) (a1 (i179 h) (a1 (i183 h) (a0 h))))
private def s185 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨173,2,F⟩],611,(S 632),[2,7],(S 17)⟩
private def c185 : Cert := (.k 13 (.b 622 (.b 618 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))) (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .a))))) (.k 7 (.k 5 (.k 3 (.k 17 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))))))))))))))))
private theorem o185 : G s185 c185 [] := by decide +kernel
private theorem i185 {m q} (h : Ctx m q) : V h s185 := cc h o185 (a0 h)
private def s186 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨173,2,F⟩],541,(S 584),[2,7],(S 17)⟩
private def c186 : Cert := (.b 562 (.b 552 (.b 546 (.q 541 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 5))) (.x 3 .t .a)) (.k 7 (.k 3 (.x 3 .t .a)))) (.b 574 (.b 568 (.x 3 .t .a) (.x 3 .t (.x 3 (.u 3) .a))) (.k 5 (.b 580 (.x 3 .t (.x 3 (.u 3) .a)) (.k 7 (.g 11))))))
private theorem o186 : G s186 c186 [] := by decide +kernel
private theorem i186 {m q} (h : Ctx m q) : V h s186 := cc h o186 (a0 h)
private def s187 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨173,2,F⟩],463,(S 540),[2,7],(S 17)⟩
private def c187 : Cert := (.b 500 (.b 482 .a (.k 3 (.k 5 (.b 494 (.b 490 (.q 487 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.q 491 (.x 3 (.d 3 7 1093) .l) (.g 17))) (.k 3 (.k 7 (.n (.x 3 (.d 3 7 1093) .l)))))))) (.k 3 (.b 522 (.b 512 (.b 508 (.q 503 (.x 3 (.d 3 7 1093) .l) (.k 5 (.g 3))) (.q 509 (.x 3 (.d 3 7 1093) .l) (.g 7))) (.k 3 (.k 5 (.k 11 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))))) (.b 532 (.b 528 (.q 523 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 17))) (.k 23 (.g 3))) (.k 13 (.k 5 (.k 3 (.g 7))))))))
private theorem o187 : G s187 c187 [] := by decide +kernel
private theorem i187 {m q} (h : Ctx m q) : V h s187 := cc h o187 (a0 h)
private def s188 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨179,10,F⟩],531,(S 562),[2,7],(S 17)⟩
private def c188 : Cert := (.k 3 (.k 13 (.k 5 (.k 3 (.k 7 (.b 552 (.b 546 (.q 541 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 3 (.g 5))) (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a)))) (.k 7 (.k 3 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 557 .l (.k 13 (.g 3)))))))))))))))))
private theorem o188 : G s188 c188 [] := by decide +kernel
private theorem i188 {m q} (h : Ctx m q) : V h s188 := cc h o188 (a0 h)
private def s189 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨179,10,F⟩],433,(S 494),[2,7],(S 17)⟩
private def c189 : Cert := (.b 462 (.b 448 (.b 440 .a (.k 3 (.q 443 .l (.k 5 (.g 3))))) (.b 456 (.b 452 (.q 449 (.x 3 (.d 3 7 1093) .l) (.g 11)) (.k 3 (.g 5))) (.q 457 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))))) (.b 478 (.b 470 (.b 466 (.q 463 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.q 467 (.x 3 (.d 3 7 1093) .l) (.g 7))) (.k 3 (.k 11 (.k 5 (.g 3))))) (.b 486 (.b 482 (.q 479 (.x 3 (.d 3 7 1093) .l) (.g 13)) (.k 3 (.g 5))) (.b 490 (.q 487 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.q 491 (.x 3 (.d 3 7 1093) .l) (.g 17))))))
private theorem o189 : G s189 c189 [] := by decide +kernel
private theorem i189 {m q} (h : Ctx m q) : V h s189 := cc h o189 (a0 h)
private def s190 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨179,7,F⟩],181,N,[2,7],(S 17)⟩
private def c190 : Cert := (.x 179 (.u 179) (.x 179 (.d 179 3 7) (.x 179 (.u 179) (.b 562 (.b 318 .a (.k 11 (.k 3 (.k 17 (.k 5 (.k 3 (.k 7 (.b 432 .a (.b 494 .z (.k 3 (.k 7 (.b 530 (.b 514 (.b 506 (.b 502 (.q 499 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.q 503 (.x 3 (.d 3 7 1093) .l) (.g 5))) (.k 3 (.q 509 (.x 3 (.d 3 7 1093) .l) (.k 7 (.g 3))))) (.k 5 (.k 11 (.k 3 (.b 526 (.q 521 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.q 523 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3))) (.k 17 (.g 23))))))) .z)))))))))))) .t))))
private theorem o190 : G s190 c190 [s189,s188] := by decide +kernel
private theorem i190 {m q} (h : Ctx m q) : V h s190 := cc h o190 (a1 (i189 h) (a1 (i188 h) (a0 h)))
private def s191 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩],173,(S 180),[2,7],(S 17)⟩
private def c191 : Cert := (.b 176 (.q 173 (.x 173 (.u 173) (.k 5 (.k 3 (.b 632 (.b 336 .a (.b 462 .a (.b 540 .z (.b 584 .z (.k 3 (.b 610 (.b 598 (.b 592 (.x 3 .t (.x 3 (.u 3) .a)) (.x 3 .t (.x 3 (.u 3) .a))) (.b 604 (.x 3 .t (.x 3 (.u 3) .a)) (.k 5 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a)))))) .z)))))) .t)))) (.g 5)) (.k 3 (.n (.x 179 (.u 179) (.x 179 (.d 179 3 7) (.x 179 (.u 179) (.x 179 (.d 179 5 11) (.x 179 (.u 179) (.x 179 (.d 179 7 71) .z)))))))))
private theorem o191 : G s191 c191 [s187,s186,s185,s190] := by decide +kernel
private theorem i191 {m q} (h : Ctx m q) : V h s191 := cc h o191 (a1 (i187 h) (a1 (i186 h) (a1 (i185 h) (a1 (i190 h) (a0 h)))))
private def s192 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨181,10,F⟩],515,(S 544),[2,7],(S 17)⟩
private def c192 : Cert := (.k 5 (.k 11 (.k 3 (.b 532 (.b 526 (.q 521 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.q 523 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3))) (.k 17 (.k 23 (.g 3)))) (.k 13 (.k 5 (.k 3 (.k 7 (.q 541 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))) (.g 3))))))))))
private theorem o192 : G s192 c192 [] := by decide +kernel
private theorem i192 {m q} (h : Ctx m q) : V h s192 := cc h o192 (a0 h)
private def s193 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨181,10,F⟩],431,(S 484),[2,7],(S 17)⟩
private def c193 : Cert := (.b 456 (.b 444 (.b 438 (.b 434 (.q 431 .l (.n (.x 3 (.d 3 7 1093) .l))) (.k 3 (.g 19))) (.q 439 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 5 (.k 3 (.b 452 (.q 449 (.x 3 (.d 3 7 1093) .l) (.g 11)) (.k 3 (.g 5)))))) (.b 470 (.b 464 (.b 460 (.q 457 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.q 461 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.q 467 (.x 3 (.d 3 7 1093) .l) (.g 7)))) (.k 3 (.k 11 (.k 5 (.k 3 (.q 479 (.x 3 (.d 3 7 1093) .l) (.k 13 (.g 3)))))))))
private theorem o193 : G s193 c193 [] := by decide +kernel
private theorem i193 {m q} (h : Ctx m q) : V h s193 := cc h o193 (a0 h)
private def s194 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨181,9,F⟩],183,N,[2,7],(S 17)⟩
private def c194 : Cert := (.x 181 (.u 181) (.k 3 (.k 5 (.k 11 (.k 3 (.b 544 (.b 322 .a (.k 17 (.k 5 (.k 3 (.k 7 (.b 424 .a (.k 5 (.k 7 (.k 3 (.b 484 .z (.k 5 (.b 514 (.b 500 (.b 494 (.b 490 (.q 487 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.q 491 (.x 3 (.d 3 7 1093) .l) (.g 17))) (.k 3 (.k 7 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)))))) (.k 3 (.b 508 (.q 503 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 5 (.g 3))) (.q 509 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 7 (.g 3)))))) .z)))))))))))) .t))))))
private theorem o194 : G s194 c194 [s193,s192] := by decide +kernel
private theorem i194 {m q} (h : Ctx m q) : V h s194 := cc h o194 (a1 (i193 h) (a1 (i192 h) (a0 h)))
private def s195 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨191,10,F⟩],451,(S 470),[2,7],(S 17)⟩
private def c195 : Cert := (.k 11 (.k 3 (.k 5 (.b 464 (.b 460 (.q 457 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 3)) (.q 461 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .l))))))) (.k 3 (.q 467 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))) (.g 7)))))))
private theorem o195 : G s195 c195 [] := by decide +kernel
private theorem i195 {m q} (h : Ctx m q) : V h s195 := cc h o195 (a0 h)
private def s196 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨191,10,F⟩],383,(S 424),[2,7],(S 17)⟩
private def c196 : Cert := (.b 402 (.b 392 (.b 388 (.q 383 .l (.k 5 (.g 3))) (.q 389 (.x 3 (.d 3 7 1093) .l) (.g 17))) (.k 3 (.k 5 (.q 397 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))))) (.k 13 (.k 3 (.k 11 (.b 416 (.b 412 (.q 409 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.k 7 (.g 5))) (.k 3 (.q 419 (.x 3 (.d 3 7 1093) .l) (.q 421 (.x 3 (.d 3 7 1093) .l) (.g 3)))))))))
private theorem o196 : G s196 c196 [] := by decide +kernel
private theorem i196 {m q} (h : Ctx m q) : V h s196 := cc h o196 (a0 h)
private def s197 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨191,3,F⟩],193,N,[2,7],(S 17)⟩
private def c197 : Cert := (.x 191 (.u 191) (.x 191 (.d 191 5 11) (.x 191 (.u 191) (.x 191 (.d 191 7 127) (.x 191 (.u 191) (.x 191 (.d 191 3 7) (.x 191 (.u 191) (.b 470 (.b 302 .a (.k 3 (.k 5 (.b 380 .a (.k 3 (.b 424 .z (.k 5 (.k 7 (.k 3 (.b 450 (.b 440 (.b 436 (.q 431 (.x 3 (.d 3 7 1093) .l) (.q 433 (.x 3 (.d 3 7 1093) .l) (.g 3))) (.k 19 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) (.k 3 (.b 446 (.q 443 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 5)) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))))) .z)))))))))) .t))))))))
private theorem o197 : G s197 c197 [s196,s195] := by decide +kernel
private theorem i197 {m q} (h : Ctx m q) : V h s197 := cc h o197 (a1 (i196 h) (a1 (i195 h) (a0 h)))
private def s198 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨193,4,F⟩],439,(S 458),[2,7,191],(S 17)⟩
private def c198 : Cert := (.b 448 (.b 444 (.q 439 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) (.k 5 (.g 3))) (.b 454 (.q 449 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.k 11 (.g 3))) (.k 5 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l)))))))))))))))))
private theorem o198 : G s198 c198 [] := by decide +kernel
private theorem i198 {m q} (h : Ctx m q) : V h s198 := cc h o198 (a0 h)
private def s199 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨193,4,F⟩],379,(S 416),[2,7,191],(S 17)⟩
private def c199 : Cert := (.b 398 (.b 388 (.b 384 (.q 379 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 5 (.g 3))) (.b 394 (.q 389 (.x 3 (.d 3 7 1093) .l) (.k 17 (.g 3))) (.k 5 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 3 (.b 408 (.b 404 (.q 401 (.x 3 (.d 3 7 1093) .l) (.g 13)) (.k 3 (.g 11))) (.b 412 (.q 409 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.k 7 (.g 5))))))
private theorem o199 : G s199 c199 [] := by decide +kernel
private theorem i199 {m q} (h : Ctx m q) : V h s199 := cc h o199 (a0 h)
private def s200 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨197,4,F⟩],401,(S 436),[2,7],(S 17)⟩
private def c200 : Cert := (.b 418 (.b 410 (.b 406 (.q 401 (.x 3 (.d 3 7 1093) .l) (.k 13 (.g 3))) (.k 11 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) (.k 3 (.k 7 (.k 5 (.g 3))))) (.b 428 (.b 424 (.q 419 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.q 421 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3))) (.k 5 (.g 7))) (.k 3 (.q 431 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .l)))) (.q 433 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) .l))))) (.g 3))))))
private theorem o200 : G s200 c200 [] := by decide +kernel
private theorem i200 {m q} (h : Ctx m q) : V h s200 := cc h o200 (a0 h)
private def s201 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨197,3,F⟩],199,N,[2,7],(S 17)⟩
private def c201 : Cert := (.x 197 (.u 197) (.b 436 (.b 294 .a (.k 5 (.k 3 (.k 13 (.k 7 (.k 3 (.k 5 (.b 366 (.b 336 .a (.b 352 .a (.b 360 .a (.k 19 (.k 3 (.g 5)))))) (.b 400 (.b 384 (.b 376 (.b 372 (.q 367 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 7))) (.q 373 (.x 3 (.d 3 7 1093) .l) (.g 3))) (.k 13 (.q 379 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))))) (.k 5 (.k 3 (.b 394 (.q 389 (.x 3 (.d 3 7 1093) .l) (.k 17 (.g 3))) (.k 5 (.q 397 (.x 3 (.d 3 7 1093) .l) (.g 3))))))) .z))))))))) .t))
private theorem o201 : G s201 c201 [s200] := by decide +kernel
private theorem i201 {m q} (h : Ctx m q) : V h s201 := cc h o201 (a1 (i200 h) (a0 h))
private def s202 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨199,2,F⟩],397,(S 428),[2,7,197],(S 17)⟩
private def c202 : Cert := (.b 412 (.b 404 (.b 400 (.q 397 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.q 401 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 13))) (.k 3 (.k 11 (.q 409 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3))))) (.k 7 (.k 5 (.k 3 (.b 424 (.q 419 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.q 421 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 3))) (.k 5 (.g 7)))))))
private theorem o202 : G s202 c202 [] := by decide +kernel
private theorem i202 {m q} (h : Ctx m q) : V h s202 := cc h o202 (a0 h)
private def s203 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨199,2,F⟩],209,N,[2,7,197],(S 17)⟩
private def c203 : Cert := (.k 11 (.b 428 (.b 300 .a (.k 7 (.k 3 (.k 5 (.b 362 (.b 334 .a (.k 5 (.b 350 .a (.k 3 (.b 358 (.q 353 .l (.k 5 (.g 3))) (.q 359 (.x 3 (.d 3 7 1093) .l) (.g 19))))))) (.k 3 (.k 5 (.b 396 (.b 382 (.b 374 (.b 370 (.q 367 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.k 7 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.k 13 (.q 379 (.x 3 (.d 3 7 1093) .l) (.g 3))))) (.b 390 (.b 386 (.q 383 (.x 3 (.d 3 7 1093) .l) (.g 5)) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 17 (.k 3 (.g 5))))) .z)))))))) .t))
private theorem o203 : G s203 c203 [s202] := by decide +kernel
private theorem i203 {m q} (h : Ctx m q) : V h s203 := cc h o203 (a1 (i202 h) (a0 h))
private def s204 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩],191,(S 196),[2,7],(S 17)⟩
private def c204 : Cert := (.q 191 (.x 191 (.u 191) (.x 191 (.d 191 3 7) .z)) (.q 193 (.x 193 (.u 193) (.x 193 (.d 193 3 7) (.x 193 (.u 193) (.k 3 (.b 458 (.b 300 .a (.k 7 (.k 3 (.k 5 (.b 374 .a (.k 3 (.k 13 (.b 416 .z (.k 3 (.b 438 (.b 428 (.b 424 (.q 419 (.x 3 (.d 3 7 1093) .l) (.q 421 (.x 3 (.d 3 7 1093) .l) (.g 3))) (.k 5 (.g 7))) (.k 3 (.b 434 (.q 431 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)))) (.k 3 (.g 19))))) .z)))))))))) .t))))) (.g 3)))
private theorem o204 : G s204 c204 [s197,s199,s198] := by decide +kernel
private theorem i204 {m q} (h : Ctx m q) : V h s204 := cc h o204 (a1 (i197 h) (a1 (i199 h) (a1 (i198 h) (a0 h))))
private def s205 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩],161,(S 200),[2,7],(S 17)⟩
private def c205 : Cert := (.k 7 (.b 180 (.b 172 (.b 168 .z (.k 13 (.g 3))) .z) (.b 190 (.b 186 (.q 181 (.x 181 (.u 181) (.x 181 (.d 181 3 79) (.x 181 (.u 181) (.x 181 (.d 181 5 11) (.x 181 (.u 181) (.x 181 (.d 181 7 29) (.x 181 (.u 181) (.x 181 (.d 181 3 79) .z)))))))) (.k 3 (.g 5))) (.k 11 (.g 3))) (.b 196 .z (.q 197 (.x 197 (.u 197) (.x 197 (.d 197 3 19) .z)) (.n (.x 199 (.u 199) (.k 3 (.k 7 (.k 5 (.k 3 .z)))))))))))
private theorem o205 : G s205 c205 [s184,s191,s194,s204,s201,s203] := by decide +kernel
private theorem i205 {m q} (h : Ctx m q) : V h s205 := cc h o205 (a1 (i184 h) (a1 (i191 h) (a1 (i194 h) (a1 (i204 h) (a1 (i201 h) (a1 (i203 h) (a0 h)))))))
private def s206 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨211,4,F⟩],359,(S 380),[2,7],(S 17)⟩
private def c206 : Cert := (.b 370 (.b 364 (.q 359 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 19 (.g 3))) (.k 5 (.q 367 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3)))) (.k 7 (.b 376 (.q 373 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 3)) (.k 13 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))))))
private theorem o206 : G s206 c206 [] := by decide +kernel
private theorem i206 {m q} (h : Ctx m q) : V h s206 := cc h o206 (a0 h)
private def s207 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩],211,(S 214),[2,7],(S 17)⟩
private def c207 : Cert := (.q 211 (.x 211 (.u 211) (.x 211 (.d 211 3 13) (.x 211 (.u 211) (.k 3 (.k 5 (.k 7 (.k 3 (.k 13 (.b 380 (.b 292 .a (.b 334 (.b 312 .a (.b 324 (.b 318 .a (.k 11 (.k 3 (.g 17)))) (.k 5 (.k 3 (.k 7 (.q 331 (.x 3 (.d 3 7 1093) .l) (.g 3))))))) (.k 5 (.b 358 (.b 348 (.b 342 (.q 337 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 11))) (.k 7 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))) (.b 354 (.q 349 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 5 (.g 3)))) .z)))) .t))))))))) (.g 3))
private theorem o207 : G s207 c207 [s206] := by decide +kernel
private theorem i207 {m q} (h : Ctx m q) : V h s207 := cc h o207 (a1 (i206 h) (a0 h))
private def s208 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨223,2,F⟩],333,(S 348),[2,7],(S 17)⟩
private def c208 : Cert := (.k 3 (.k 5 (.b 342 (.q 337 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 3 (.g 11))) (.k 7 (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.u 5) (.x 223 (.d 223 3 16651) (.x 223 (.u 223) (.x 223 (.d 223 5 11) (.x 223 (.u 223) (.x 223 (.d 223 7 29) (.x 223 (.u 223) (.x 223 (.d 223 3 16651) (.x 223 (.u 223) (.x 347 (.u 347) .l)))))))))))))))))))))))))))))
private theorem o208 : G s208 c208 [] := by decide +kernel
private theorem i208 {m q} (h : Ctx m q) : V h s208 := cc h o208 (a0 h)
private def s209 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨227,4,F⟩],325,(S 338),[2,7],(S 17)⟩
private def c209 : Cert := (.k 5 (.k 3 (.k 7 (.b 334 (.q 331 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 3)) (.k 5 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.u 5) (.x 337 (.u 337) .l)))))))))))))))))))))
private theorem o209 : G s209 c209 [] := by decide +kernel
private theorem i209 {m q} (h : Ctx m q) : V h s209 := cc h o209 (a0 h)
private def s210 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨229,6,F⟩],307,(S 334),[2,7,227],(S 17)⟩
private def c210 : Cert := (.b 320 (.b 314 (.b 310 (.q 307 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.q 311 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.q 317 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 11)))) (.k 3 (.k 17 (.k 5 (.k 3 (.k 7 (.q 331 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))))))))) (.g 3))))))))
private theorem o210 : G s210 c210 [] := by decide +kernel
private theorem i210 {m q} (h : Ctx m q) : V h s210 := cc h o210 (a0 h)
private def s211 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨227,1,F⟩],229,N,[2,7],(S 17)⟩
private def c211 : Cert := (.x 227 (.u 227) (.x 227 (.d 227 3 73) (.x 227 (.u 227) (.b 338 (.b 278 .a (.k 3 (.b 308 (.b 294 (.b 288 .a (.k 17 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 5 (.k 3 (.k 13 (.k 7 (.k 3 (.k 5 (.n (.x 3 (.d 3 7 1093) .l))))))))) (.k 3 (.b 324 (.b 318 (.b 314 (.q 311 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l))) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 11 (.k 3 (.g 17)))) .z))))) .t))))
private theorem o211 : G s211 c211 [s209] := by decide +kernel
private theorem i211 {m q} (h : Ctx m q) : V h s211 := cc h o211 (a1 (i209 h) (a0 h))
private def s212 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨233,9,F⟩],235,N,[2,7],(S 17)⟩
private def c212 : Cert := (.x 233 (.u 233) (.k 5 (.k 3 (.b 326 (.b 280 .a (.b 302 (.b 292 (.b 286 (.q 281 .l (.q 283 (.x 3 (.d 3 7 1093) .l) (.g 3))) (.k 7 (.k 17 (.g 3)))) (.b 298 (.q 293 (.x 3 (.d 3 7 1093) .l) (.k 5 (.g 3))) (.k 13 (.g 7)))) (.k 3 (.k 5 (.b 316 (.b 312 (.q 307 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) (.q 313 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3))) (.b 322 (.q 317 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 11 (.g 3))) (.k 17 (.g 5)))))))) .t))))
private theorem o212 : G s212 c212 [] := by decide +kernel
private theorem i212 {m q} (h : Ctx m q) : V h s212 := cc h o212 (a0 h)
private def s213 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩],211,(S 224),[2,7],(S 17)⟩
private def c213 : Cert := (.b 218 (.b 214 .z (.k 5 (.g 7))) (.k 3 (.k 13 (.n (.x 223 (.u 223) (.k 3 (.b 348 (.b 282 .a (.b 314 (.b 298 (.b 290 .a (.k 3 (.q 293 .l (.k 5 (.g 3))))) (.k 13 (.k 7 (.k 3 (.k 5 (.b 310 (.q 307 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.q 311 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l))))))))) (.k 3 (.b 332 (.b 324 (.b 320 (.q 317 (.x 3 (.d 3 7 1093) .l) (.g 11)) (.k 3 (.g 17))) (.k 5 (.k 3 (.k 7 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))))) .z)))) .t)))))))
private theorem o213 : G s213 c213 [s207,s208] := by decide +kernel
private theorem i213 {m q} (h : Ctx m q) : V h s213 := cc h o213 (a1 (i207 h) (a1 (i208 h) (a0 h)))
private def s214 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨239,4,F⟩],295,(S 314),[2,7],(S 17)⟩
private def c214 : Cert := (.k 5 (.k 3 (.k 13 (.k 7 (.k 3 (.k 5 (.b 310 (.q 307 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3)) (.q 311 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .l)))) (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))))))))))))))))))
private theorem o214 : G s214 c214 [] := by decide +kernel
private theorem i214 {m q} (h : Ctx m q) : V h s214 := cc h o214 (a0 h)
private def s215 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩],241,(S 242),[2,7,239],(S 17)⟩
private def c215 : Cert := (.n (.x 241 (.u 241) (.k 3 (.k 5 (.k 13 (.k 3 (.b 310 (.b 278 (.b 264 .a (.k 5 (.k 3 (.b 274 (.q 269 .l (.q 271 (.x 3 (.d 3 7 1093) .l) (.g 3))) (.k 5 (.n (.x 3 (.d 3 7 1093) .l))))))) (.k 3 (.b 296 (.b 288 (.b 284 (.q 281 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l))) (.k 3 (.g 7))) (.k 17 (.k 3 (.q 293 (.x 3 (.d 3 7 1093) .l) (.g 5))))) (.k 3 (.k 13 (.k 7 (.k 3 (.k 5 (.q 307 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 3)))))))))) .t)))))))
private theorem o215 : G s215 c215 [] := by decide +kernel
private theorem i215 {m q} (h : Ctx m q) : V h s215 := cc h o215 (a0 h)
private def s216 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨251,5,F⟩],253,N,[2,7],(S 17)⟩
private def c216 : Cert := (.x 251 (.u 251) (.k 11 (.k 3 (.b 296 (.b 276 (.b 266 (.b 262 (.q 257 .l (.k 7 (.g 3))) (.q 263 (.x 3 (.d 3 7 1093) .l) (.g 5))) (.k 3 (.b 272 (.q 269 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l))) (.k 3 (.g 5))))) (.b 286 (.b 282 (.q 277 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) (.q 283 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3))) (.k 7 (.k 17 (.k 3 (.q 293 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .l)))) (.g 5))))))) .t))))
private theorem o216 : G s216 c216 [] := by decide +kernel
private theorem i216 {m q} (h : Ctx m q) : V h s216 := cc h o216 (a0 h)
private def s217 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩,⟨257,2,F⟩],259,N,[2,7],(S 17)⟩
private def c217 : Cert := (.x 257 (.d 257 3 61) (.x 257 (.u 257) (.x 257 (.d 257 5 11) (.x 257 (.u 257) (.x 257 (.d 257 7 29) (.x 257 (.u 257) (.x 257 (.d 257 3 61) (.x 257 (.u 257) (.k 7 (.k 3 (.b 288 (.b 276 (.b 270 (.b 266 (.q 263 (.x 3 (.d 3 7 1093) .l) (.g 5)) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.q 271 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 5)))) (.b 282 (.q 277 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) (.q 283 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.k 3 (.g 7))))) .t)))))))))))
private theorem o217 : G s217 c217 [] := by decide +kernel
private theorem i217 {m q} (h : Ctx m q) : V h s217 := cc h o217 (a0 h)
private def s218 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩],239,(S 252),[2,7],(S 17)⟩
private def c218 : Cert := (.b 246 (.b 242 (.q 239 (.x 239 (.u 239) (.x 239 (.d 239 3 19) (.x 239 (.u 239) (.b 314 (.b 276 (.b 258 .a (.k 7 (.k 3 (.b 270 .a (.q 271 .l (.k 3 (.g 5))))))) (.b 294 (.b 286 (.b 282 (.q 277 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.q 283 (.x 3 (.d 3 7 1093) .l) (.g 3))) (.k 7 (.k 17 (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))))) .z)) .t)))) .z) (.k 3 (.g 5))) (.k 13 (.k 3 (.n (.x 251 (.u 251) (.x 251 (.d 251 3 43) (.x 251 (.u 251) (.x 251 (.d 251 5 11) .z))))))))
private theorem o218 : G s218 c218 [s214,s215,s216] := by decide +kernel
private theorem i218 {m q} (h : Ctx m q) : V h s218 := cc h o218 (a1 (i214 h) (a1 (i215 h) (a1 (i216 h) (a0 h))))
private def s219 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩],211,(S 236),[2,7],(S 17)⟩
private def c219 : Cert := (.b 224 .z (.k 3 (.b 232 (.q 227 .z (.q 229 (.x 229 (.u 229) (.x 229 (.d 229 3 97) (.x 229 (.u 229) (.x 229 (.d 229 5 11) (.x 229 (.u 229) (.k 3 (.b 334 (.b 278 .a (.k 3 (.b 306 (.b 294 (.b 288 (.b 284 .a (.k 3 (.g 7))) (.k 17 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 5 (.k 3 (.k 13 (.k 7 (.k 3 (.g 5))))))) .z))) .t))))))) (.g 3))) (.q 233 (.x 233 (.u 233) (.x 233 (.d 233 3 7) (.x 233 (.u 233) (.x 233 (.d 233 5 31) (.x 233 (.u 233) (.x 233 (.d 233 7 71) (.x 233 (.u 233) (.x 233 (.d 233 3 7) .z)))))))) (.g 5)))))
private theorem o219 : G s219 c219 [s213,s211,s210,s212] := by decide +kernel
private theorem i219 {m q} (h : Ctx m q) : V h s219 := cc h o219 (a1 (i213 h) (a1 (i211 h) (a1 (i210 h) (a1 (i212 h) (a0 h)))))
private def s220 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩],211,(S 264),[2,7],(S 17)⟩
private def c220 : Cert := (.b 236 .z (.k 3 (.b 252 .z (.k 11 (.k 3 (.b 260 (.q 257 (.x 257 (.u 257) .z) (.g 7)) (.k 3 (.n (.x 263 (.u 263) (.x 263 (.d 263 3 7) (.x 263 (.u 263) (.k 5 (.k 3 (.b 280 (.b 274 (.q 269 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.q 271 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3))) (.k 5 (.q 277 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 3)))) .t))))))))))))))
private theorem o220 : G s220 c220 [s219,s218,s217] := by decide +kernel
private theorem i220 {m q} (h : Ctx m q) : V h s220 := cc h o220 (a1 (i219 h) (a1 (i218 h) (a1 (i217 h) (a0 h))))
private def s221 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,2,F⟩],225,(S 236),[2,7],N⟩
private def c221 : Cert := (.k 3 (.b 232 (.q 227 (.x 227 (.u 227) (.x 227 (.d 227 3 73) (.x 227 (.u 227) (.x 3 (.r 3 1093 F .l) .l)))) (.q 229 (.x 229 (.d 229 2 23) (.x 229 (.d 229 3 97) (.x 229 (.u 229) (.x 229 (.d 229 5 11) (.x 229 (.d 229 2 23) (.k 3 (.x 3 (.r 3 1093 F .l) .l))))))) (.g 3))) (.q 233 (.x 233 (.d 233 2 13) (.x 233 (.d 233 3 7) (.x 233 (.u 233) (.x 233 (.d 233 5 31) (.x 233 (.d 233 2 13) (.x 233 (.d 233 7 71) (.x 233 (.u 233) (.x 233 (.d 233 3 7) (.x 233 (.d 233 2 13) (.k 5 (.k 3 (.x 3 (.r 3 1093 F .l) .l)))))))))))) (.g 5))))
private theorem o221 : G s221 c221 [] := by decide +kernel
private theorem i221 {m q} (h : Ctx m q) : V h s221 := cc h o221 (a0 h)
private def s222 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],60257,(S 60294),[2,7],N⟩
private def c222 : Cert := (.b 60276 (.b 60266 (.b 60262 (.q 60257 (.x 3 (.d 3 13 797161) .l) (.q 60259 (.x 3 (.d 3 13 797161) .l) (.g 3))) (.k 7 (.g 5))) (.k 3 (.k 11 (.q 60271 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 5)))))) (.k 7 (.k 3 (.k 13 (.k 23 (.k 3 (.k 19 (.q 60289 (.x 3 (.d 3 13 797161) .l) (.k 3 (.n (.x 3 (.d 3 13 797161) .l)))))))))))
private theorem o222 : G s222 c222 [] := by decide +kernel
private theorem i222 {m q} (h : Ctx m q) : V h s222 := cc h o222 (a0 h)
private def s223 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],60317,(S 60352),[2,7],N⟩
private def c223 : Cert := (.b 60334 (.b 60326 (.b 60322 (.q 60317 (.x 3 (.d 3 13 797161) .l) (.k 7 (.g 3))) (.k 179 (.g 5))) (.k 3 (.k 23 (.q 60331 (.x 3 (.d 3 13 797161) .l) (.g 3))))) (.k 5 (.b 60344 (.b 60340 (.q 60337 (.x 3 (.d 3 13 797161) .l) (.g 3)) (.k 83 (.n (.x 3 (.d 3 13 797161) .l)))) (.k 3 (.k 7 (.k 29 (.g 3)))))))
private theorem o223 : G s223 c223 [] := by decide +kernel
private theorem i223 {m q} (h : Ctx m q) : V h s223 := cc h o223 (a0 h)
private def s224 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],60387,(S 60456),[2,7],N⟩
private def c224 : Cert := (.k 3 (.k 7 (.k 131 (.k 3 (.k 5 (.b 60426 (.b 60412 (.b 60404 (.b 60400 (.q 60397 (.x 3 (.d 3 13 797161) .l) (.g 3)) (.k 11 (.g 7))) (.k 3 (.k 29 (.k 193 (.g 3))))) (.b 60420 (.b 60416 (.q 60413 (.x 3 (.d 3 13 797161) .l) (.g 5)) (.k 3 (.g 31))) (.k 23 (.k 3 (.g 5))))) (.b 60442 (.b 60434 (.b 60430 (.q 60427 (.x 3 (.d 3 13 797161) .l) (.g 3)) (.k 7 (.g 223))) (.k 3 (.k 13 (.k 19 (.g 3))))) (.b 60450 (.b 60446 (.q 60443 (.x 3 (.d 3 13 797161) .l) (.g 5)) (.k 3 (.n (.x 3 (.d 3 13 797161) .l)))) (.k 61 (.k 3 (.g 5)))))))))))
private theorem o224 : G s224 c224 [] := by decide +kernel
private theorem i224 {m q} (h : Ctx m q) : V h s224 := cc h o224 (a0 h)
private def s225 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],60133,(S 60294),[2,7],N⟩
private def c225 : Cert := (.b 60214 (.b 60174 .a (.k 5 (.k 3 (.k 7 (.k 11 (.k 3 (.k 5 (.k 139 (.k 3 (.k 23 (.k 7 (.k 3 (.k 17 (.k 37 (.k 3 (.k 11 (.k 5 (.k 3 (.q 60209 (.x 3 (.d 3 13 797161) .l) (.k 19 (.g 3))))))))))))))))))))) (.k 5 (.b 60256 (.b 60236 (.b 60226 (.b 60222 (.q 60217 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 7))) (.q 60223 (.x 3 (.d 3 13 797161) .l) (.g 3))) (.k 229 (.k 13 (.k 3 (.k 29 (.g 5)))))) (.k 3 (.k 59 (.k 107 (.k 3 (.k 5 (.k 11 (.k 3 (.q 60251 (.x 3 (.d 3 13 797161) .l) (.k 89 (.g 3))))))))))) .z)))
private theorem o225 : G s225 c225 [s222] := by decide +kernel
private theorem i225 {m q} (h : Ctx m q) : V h s225 := cc h o225 (a1 (i222 h) (a0 h))
private def s226 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],60457,(S 60498),[2,7],N⟩
private def c226 : Cert := (.b 60478 (.b 60468 (.b 60462 (.q 60457 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 103))) (.k 13 (.k 3 (.g 11)))) (.k 17 (.k 3 (.k 7 (.k 5 (.g 3)))))) (.k 197 (.k 31 (.k 3 (.k 5 (.k 7 (.k 3 (.k 241 (.q 60493 (.x 3 (.d 3 13 797161) .l) (.k 3 (.n (.x 3 (.d 3 13 797161) .l))))))))))))
private theorem o226 : G s226 c226 [] := by decide +kernel
private theorem i226 {m q} (h : Ctx m q) : V h s226 := cc h o226 (a0 h)
private def s227 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],60581,(S 60620),[2,7],N⟩
private def c227 : Cert := (.k 29 (.k 47 (.k 3 (.k 43 (.b 60604 (.b 60596 (.b 60592 (.q 60589 (.x 3 (.d 3 13 797161) .l) (.g 3)) (.k 13 (.g 5))) (.k 3 (.k 7 (.q 60601 (.x 3 (.d 3 13 797161) .l) (.g 3))))) (.k 5 (.b 60614 (.b 60610 (.q 60607 (.x 3 (.d 3 13 797161) .l) (.g 3)) (.q 60611 (.x 3 (.d 3 13 797161) .l) (.g 7))) (.k 3 (.q 60617 (.x 3 (.d 3 13 797161) .l) (.g 13))))))))))
private theorem o227 : G s227 c227 [] := by decide +kernel
private theorem i227 {m q} (h : Ctx m q) : V h s227 := cc h o227 (a0 h)
private def s228 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],60457,(S 60538),[2,7],N⟩
private def c228 : Cert := (.b 60498 .z (.k 101 (.k 3 (.k 17 (.k 5 (.k 3 (.b 60524 (.b 60516 (.b 60512 (.q 60509 (.x 3 (.d 3 13 797161) .l) (.g 11)) (.k 3 (.g 5))) (.k 73 (.k 3 (.q 60521 (.x 3 (.d 3 13 797161) .l) (.g 29))))) (.k 3 (.b 60532 (.q 60527 (.x 3 (.d 3 13 797161) .l) (.k 7 (.g 3))) (.k 11 (.k 5 (.g 3))))))))))))
private theorem o228 : G s228 c228 [s226] := by decide +kernel
private theorem i228 {m q} (h : Ctx m q) : V h s228 := cc h o228 (a1 (i226 h) (a0 h))
private def s229 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],60623,(S 60662),[2,7],N⟩
private def c229 : Cert := (.b 60642 (.b 60632 (.b 60628 (.q 60623 (.x 3 (.d 3 13 797161) .l) (.k 5 (.g 3))) (.k 19 (.n (.x 3 (.d 3 13 797161) .l)))) (.k 3 (.k 5 (.q 60637 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 7)))))) (.k 11 (.k 3 (.b 60654 (.b 60650 (.q 60647 (.x 3 (.d 3 13 797161) .l) (.n (.x 3 (.d 3 13 797161) .l))) (.k 3 (.g 131))) (.k 5 (.k 3 (.q 60659 (.x 3 (.d 3 13 797161) .l) (.n (.x 3 (.d 3 13 797161) .l)))))))))
private theorem o229 : G s229 c229 [] := by decide +kernel
private theorem i229 {m q} (h : Ctx m q) : V h s229 := cc h o229 (a0 h)
private def s230 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],60703,(S 60742),[2,7],N⟩
private def c230 : Cert := (.b 60722 (.b 60712 (.b 60708 (.q 60703 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 17))) (.k 11 (.g 3))) (.k 109 (.k 5 (.k 3 (.q 60719 (.x 3 (.d 3 13 797161) .l) (.g 41)))))) (.k 3 (.k 5 (.b 60734 (.b 60730 (.q 60727 (.x 3 (.d 3 13 797161) .l) (.g 3)) (.k 11 (.n (.x 3 (.d 3 13 797161) .l)))) (.k 3 (.q 60737 (.x 3 (.d 3 13 797161) .l) (.k 7 (.g 3))))))))
private theorem o230 : G s230 c230 [] := by decide +kernel
private theorem i230 {m q} (h : Ctx m q) : V h s230 := cc h o230 (a0 h)
private def s231 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],60703,(S 60782),[2,7],N⟩
private def c231 : Cert := (.b 60742 .z (.k 19 (.k 5 (.k 3 (.k 13 (.k 79 (.k 3 (.k 5 (.b 60770 (.b 60764 (.b 60760 (.q 60757 (.x 3 (.d 3 13 797161) .l) (.g 3)) (.q 60761 (.x 3 (.d 3 13 797161) .l) (.n (.x 3 (.d 3 13 797161) .l)))) (.k 3 (.k 7 (.g 67)))) (.k 3 (.b 60778 (.q 60773 (.x 3 (.d 3 13 797161) .l) (.k 5 (.g 3))) (.q 60779 (.x 3 (.d 3 13 797161) .l) (.g 7)))))))))))))
private theorem o231 : G s231 c231 [s230] := by decide +kernel
private theorem i231 {m q} (h : Ctx m q) : V h s231 := cc h o231 (a1 (i230 h) (a0 h))
private def s232 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],60621,(S 60782),[2,7],N⟩
private def c232 : Cert := (.k 3 (.b 60702 (.b 60662 .z (.k 3 (.k 5 (.k 19 (.k 3 (.k 13 (.k 17 (.k 3 (.k 47 (.b 60690 (.b 60684 (.q 60679 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 7))) (.k 5 (.k 3 (.n (.x 3 (.d 3 13 797161) .l))))) (.k 137 (.k 3 (.k 5 (.k 7 (.k 3 (.g 101)))))))))))))))) .z))
private theorem o232 : G s232 c232 [s229,s231] := by decide +kernel
private theorem i232 {m q} (h : Ctx m q) : V h s232 := cc h o232 (a1 (i229 h) (a1 (i231 h) (a0 h)))
private def s233 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],60133,(S 60456),[2,7],N⟩
private def c233 : Cert := (.b 60294 .z (.k 5 (.k 3 (.k 17 (.k 47 (.k 3 (.k 5 (.k 13 (.k 3 (.k 41 (.k 11 (.k 3 (.b 60386 (.b 60352 .z (.b 60370 (.b 60362 (.b 60358 (.q 60353 (.x 3 (.d 3 13 797161) .l) (.k 5 (.g 3))) (.k 13 (.g 7))) (.k 3 (.k 5 (.k 17 (.g 3))))) (.k 73 (.b 60380 (.b 60376 (.q 60373 (.x 3 (.d 3 13 797161) .l) (.g 3)) (.k 173 (.g 11))) (.k 3 (.q 60383 (.x 3 (.d 3 13 797161) .l) (.g 5))))))) .z)))))))))))))
private theorem o233 : G s233 c233 [s225,s223,s224] := by decide +kernel
private theorem i233 {m q} (h : Ctx m q) : V h s233 := cc h o233 (a1 (i225 h) (a1 (i223 h) (a1 (i224 h) (a0 h))))
private def s234 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],60887,(S 60920),[2,7],N⟩
private def c234 : Cert := (.b 60904 (.b 60896 (.b 60892 (.q 60887 (.x 3 (.d 3 13 797161) .l) (.q 60889 (.x 3 (.d 3 13 797161) .l) (.g 3))) (.k 7 (.g 5))) (.k 3 (.q 60899 (.x 3 (.d 3 13 797161) .l) (.q 60901 (.x 3 (.d 3 13 797161) .l) (.g 3))))) (.k 5 (.k 7 (.k 3 (.k 17 (.b 60916 (.q 60913 (.x 3 (.d 3 13 797161) .l) (.g 3)) (.q 60917 (.x 3 (.d 3 13 797161) .l) (.n (.x 3 (.d 3 13 797161) .l)))))))))
private theorem o234 : G s234 c234 [] := by decide +kernel
private theorem i234 {m q} (h : Ctx m q) : V h s234 := cc h o234 (a0 h)
private def s235 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],60793,(S 60874),[2,7],N⟩
private def c235 : Cert := (.b 60834 (.b 60814 (.b 60804 (.b 60798 (.q 60793 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 11))) (.k 163 (.k 3 (.g 41)))) (.k 5 (.k 3 (.k 7 (.q 60811 (.x 3 (.d 3 13 797161) .l) (.g 3)))))) (.k 5 (.k 61 (.k 3 (.b 60828 (.b 60824 (.q 60821 (.x 3 (.d 3 13 797161) .l) (.g 7)) (.k 3 (.g 13))) (.k 59 (.k 3 (.g 127)))))))) (.k 5 (.k 3 (.k 83 (.k 11 (.k 3 (.k 5 (.k 71 (.k 3 (.k 7 (.k 13 (.k 3 (.k 19 (.b 60866 (.b 60862 (.q 60859 (.x 3 (.d 3 13 797161) .l) (.g 3)) (.k 11 (.g 5))) (.k 3 (.q 60869 (.x 3 (.d 3 13 797161) .l) (.k 29 (.g 3))))))))))))))))))
private theorem o235 : G s235 c235 [] := by decide +kernel
private theorem i235 {m q} (h : Ctx m q) : V h s235 := cc h o235 (a0 h)
private def s236 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],60961,(S 61038),[2,7],N⟩
private def c236 : Cert := (.b 61000 (.b 60980 (.b 60970 (.b 60966 (.q 60961 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 5))) (.k 41 (.g 3))) (.k 19 (.k 11 (.k 3 (.k 7 (.g 17)))))) (.k 3 (.k 13 (.k 5 (.k 3 (.k 71 (.k 7 (.k 3 (.k 5 (.k 181 (.g 3))))))))))) (.b 61020 (.b 61010 (.b 61006 (.q 61001 (.x 3 (.d 3 13 797161) .l) (.k 53 (.g 3))) (.q 61007 (.x 3 (.d 3 13 797161) .l) (.g 13))) (.k 3 (.k 17 (.k 5 (.k 3 (.g 7)))))) (.k 139 (.k 3 (.k 5 (.b 61032 (.q 61027 (.x 3 (.d 3 13 797161) .l) (.k 3 (.n (.x 3 (.d 3 13 797161) .l)))) (.k 7 (.k 3 (.g 67)))))))))
private theorem o236 : G s236 c236 [] := by decide +kernel
private theorem i236 {m q} (h : Ctx m q) : V h s236 := cc h o236 (a0 h)
private def s237 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],60959,(S 61116),[2,7],N⟩
private def c237 : Cert := (.k 47 (.b 61038 .z (.k 11 (.k 3 (.b 61080 (.b 61062 (.b 61052 (.b 61048 (.q 61043 (.x 3 (.d 3 13 797161) .l) (.k 5 (.g 3))) (.k 41 (.n (.x 3 (.d 3 13 797161) .l)))) (.k 3 (.k 5 (.q 61057 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 7)))))) (.k 227 (.k 3 (.k 79 (.k 173 (.k 3 (.k 157 (.k 5 (.k 3 (.g 103)))))))))) (.k 17 (.k 3 (.k 5 (.k 13 (.k 3 (.b 61104 (.b 61098 (.b 61094 (.q 61091 (.x 3 (.d 3 13 797161) .l) (.g 199)) (.k 3 (.g 107))) (.q 61099 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 7)))) (.k 5 (.k 3 (.k 53 (.k 23 (.k 3 (.g 5)))))))))))))))))
private theorem o237 : G s237 c237 [s236] := by decide +kernel
private theorem i237 {m q} (h : Ctx m q) : V h s237 := cc h o237 (a1 (i236 h) (a0 h))
private def s238 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],61121,(S 61160),[2,7],N⟩
private def c238 : Cert := (.b 61140 (.b 61130 (.b 61126 (.q 61121 (.x 3 (.d 3 13 797161) .l) (.k 19 (.g 3))) (.k 11 (.n (.x 3 (.d 3 13 797161) .l)))) (.k 3 (.k 113 (.k 5 (.k 3 (.g 13)))))) (.b 61150 (.b 61146 (.q 61141 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 5))) (.k 47 (.g 3))) (.b 61156 (.q 61151 (.x 3 (.d 3 13 797161) .l) (.q 61153 (.x 3 (.d 3 13 797161) .l) (.g 3))) (.k 23 (.g 7)))))
private theorem o238 : G s238 c238 [] := by decide +kernel
private theorem i238 {m q} (h : Ctx m q) : V h s238 := cc h o238 (a0 h)
private def s239 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],61201,(S 61280),[2,7],N⟩
private def c239 : Cert := (.k 7 (.k 3 (.k 5 (.k 97 (.k 3 (.b 61246 (.b 61228 (.b 61220 (.b 61216 (.q 61211 (.x 3 (.d 3 13 797161) .l) (.k 41 (.g 3))) (.k 13 (.g 29))) (.k 3 (.q 61223 (.x 3 (.d 3 13 797161) .l) (.k 5 (.g 3))))) (.k 7 (.b 61238 (.b 61234 (.q 61231 (.x 3 (.d 3 13 797161) .l) (.g 3)) (.k 5 (.g 11))) (.k 3 (.k 47 (.k 7 (.g 3))))))) (.k 73 (.k 23 (.k 3 (.b 61266 (.b 61260 (.b 61256 (.q 61253 (.x 3 (.d 3 13 797161) .l) (.g 5)) (.k 3 (.g 11))) (.q 61261 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 5)))) (.k 197 (.k 3 (.k 7 (.k 71 (.k 3 (.k 29 (.g 233)))))))))))))))))
private theorem o239 : G s239 c239 [] := by decide +kernel
private theorem i239 {m q} (h : Ctx m q) : V h s239 := cc h o239 (a0 h)
private def s240 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],61323,(S 61362),[2,7],N⟩
private def c240 : Cert := (.k 3 (.k 5 (.k 7 (.k 3 (.b 61346 (.b 61338 (.b 61334 (.q 61331 (.x 3 (.d 3 13 797161) .l) (.n (.x 3 (.d 3 13 797161) .l))) (.k 3 (.g 83))) (.b 61342 (.q 61339 (.x 3 (.d 3 13 797161) .l) (.g 3)) (.q 61343 (.x 3 (.d 3 13 797161) .l) (.g 5)))) (.k 3 (.k 31 (.k 19 (.k 3 (.k 5 (.q 61357 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 43)))))))))))))
private theorem o240 : G s240 c240 [] := by decide +kernel
private theorem i240 {m q} (h : Ctx m q) : V h s240 := cc h o240 (a0 h)
private def s241 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],61363,(S 61440),[2,7],N⟩
private def c241 : Cert := (.b 61402 (.b 61382 (.b 61372 (.b 61368 (.q 61363 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 109))) (.k 7 (.g 3))) (.k 13 (.k 5 (.k 3 (.q 61379 (.x 3 (.d 3 13 797161) .l) (.n (.x 3 (.d 3 13 797161) .l))))))) (.k 3 (.k 5 (.k 17 (.k 3 (.k 11 (.k 29 (.k 3 (.k 7 (.k 13 (.g 3))))))))))) (.b 61422 (.b 61412 (.b 61408 (.q 61403 (.x 3 (.d 3 13 797161) .l) (.k 5 (.g 3))) (.q 61409 (.x 3 (.d 3 13 797161) .l) (.g 7))) (.k 3 (.k 5 (.q 61417 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 17)))))) (.k 239 (.k 3 (.k 19 (.k 47 (.k 3 (.k 23 (.k 5 (.k 3 (.g 7)))))))))))
private theorem o241 : G s241 c241 [] := by decide +kernel
private theorem i241 {m q} (h : Ctx m q) : V h s241 := cc h o241 (a0 h)
private def s242 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],61281,(S 61440),[2,7],N⟩
private def c242 : Cert := (.k 3 (.b 61362 (.b 61322 (.b 61302 (.b 61292 (.b 61288 (.q 61283 (.x 3 (.d 3 13 797161) .l) (.k 5 (.g 3))) (.k 167 (.n (.x 3 (.d 3 13 797161) .l)))) (.k 3 (.k 5 (.q 61297 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 59)))))) (.k 11 (.k 3 (.k 101 (.k 37 (.k 3 (.k 7 (.k 5 (.k 3 (.k 17 (.g 13))))))))))) .z) .z))
private theorem o242 : G s242 c242 [s240,s241] := by decide +kernel
private theorem i242 {m q} (h : Ctx m q) : V h s242 := cc h o242 (a1 (i240 h) (a1 (i241 h) (a0 h)))
private def s243 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],60793,(S 61116),[2,7],N⟩
private def c243 : Cert := (.b 60954 (.b 60874 .z (.k 5 (.k 17 (.k 3 (.k 23 (.k 107 (.k 3 (.b 60920 .z (.k 3 (.b 60938 (.b 60930 (.b 60926 (.q 60923 (.x 3 (.d 3 13 797161) .l) (.g 5)) (.k 3 (.g 11))) (.k 13 (.k 3 (.k 5 (.n (.x 3 (.d 3 13 797161) .l)))))) (.k 3 (.k 149 (.b 60948 (.q 60943 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 59))) (.k 7 (.k 3 (.n (.x 3 (.d 3 13 797161) .l))))))))))))))))) (.k 5 (.k 3 .z)))
private theorem o243 : G s243 c243 [s235,s234,s237] := by decide +kernel
private theorem i243 {m q} (h : Ctx m q) : V h s243 := cc h o243 (a1 (i235 h) (a1 (i234 h) (a1 (i237 h) (a0 h))))
private def s244 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],60783,(S 61440),[2,7],N⟩
private def c244 : Cert := (.k 3 (.k 5 (.k 89 (.k 3 (.k 31 (.b 61116 .z (.k 7 (.k 3 (.b 61280 (.b 61200 (.b 61160 .z (.k 3 (.k 31 (.k 5 (.k 3 (.b 61184 (.b 61176 (.b 61172 (.q 61169 (.x 3 (.d 3 13 797161) .l) (.g 11)) (.k 3 (.g 5))) (.k 131 (.k 3 (.k 193 (.g 17))))) (.k 3 (.k 7 (.k 43 (.k 3 (.k 11 (.k 5 (.k 3 (.g 19)))))))))))))) .z) .z)))))))))
private theorem o244 : G s244 c244 [s243,s238,s239,s242] := by decide +kernel
private theorem i244 {m q} (h : Ctx m q) : V h s244 := cc h o244 (a1 (i243 h) (a1 (i238 h) (a1 (i239 h) (a1 (i242 h) (a0 h)))))
private def s245 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],61483,(S 61524),[2,7],N⟩
private def c245 : Cert := (.b 61504 (.b 61494 (.b 61488 (.q 61483 (.x 3 (.d 3 13 797161) .l) (.k 3 (.n (.x 3 (.d 3 13 797161) .l)))) (.k 17 (.k 3 (.n (.x 3 (.d 3 13 797161) .l))))) (.k 5 (.k 3 (.k 89 (.k 11 (.g 3)))))) (.k 5 (.b 61516 (.b 61512 (.q 61507 (.x 3 (.d 3 13 797161) .l) (.k 3 (.n (.x 3 (.d 3 13 797161) .l)))) (.k 137 (.g 3))) (.k 227 (.q 61519 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 7)))))))
private theorem o245 : G s245 c245 [] := by decide +kernel
private theorem i245 {m q} (h : Ctx m q) : V h s245 := cc h o245 (a0 h)
private def s246 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],61537,(S 61606),[2,7],N⟩
private def c246 : Cert := (.k 7 (.k 3 (.k 19 (.b 61574 (.b 61558 (.b 61550 (.b 61546 (.q 61543 (.x 3 (.d 3 13 797161) .l) (.g 3)) (.q 61547 (.x 3 (.d 3 13 797161) .l) (.g 61))) (.k 3 (.q 61553 (.x 3 (.d 3 13 797161) .l) (.k 5 (.g 3))))) (.b 61566 (.b 61562 (.q 61559 (.x 3 (.d 3 13 797161) .l) (.n (.x 3 (.d 3 13 797161) .l))) (.k 3 (.g 5))) (.k 11 (.k 3 (.k 23 (.g 67)))))) (.k 3 (.k 139 (.k 7 (.k 3 (.b 61594 (.b 61588 (.q 61583 (.x 3 (.d 3 13 797161) .l) (.k 5 (.g 3))) (.k 11 (.k 17 (.g 3)))) (.k 5 (.k 31 (.k 3 (.k 229 (.q 61603 (.x 3 (.d 3 13 797161) .l) (.g 3)))))))))))))))
private theorem o246 : G s246 c246 [] := by decide +kernel
private theorem i246 {m q} (h : Ctx m q) : V h s246 := cc h o246 (a0 h)
private def s247 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],61609,(S 61650),[2,7],N⟩
private def c247 : Cert := (.b 61630 (.b 61620 (.b 61614 (.q 61609 (.x 3 (.d 3 13 797161) .l) (.k 3 (.n (.x 3 (.d 3 13 797161) .l)))) (.k 5 (.k 3 (.g 43)))) (.k 7 (.k 3 (.k 5 (.q 61627 (.x 3 (.d 3 13 797161) .l) (.g 3)))))) (.b 61640 (.b 61636 (.q 61631 (.x 3 (.d 3 13 797161) .l) (.k 11 (.g 3))) (.q 61637 (.x 3 (.d 3 13 797161) .l) (.g 53))) (.k 3 (.b 61646 (.q 61643 (.x 3 (.d 3 13 797161) .l) (.g 5)) (.k 3 (.g 7))))))
private theorem o247 : G s247 c247 [] := by decide +kernel
private theorem i247 {m q} (h : Ctx m q) : V h s247 := cc h o247 (a0 h)
private def s248 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],61701,(S 61772),[2,7],N⟩
private def c248 : Cert := (.k 3 (.b 61738 (.b 61720 (.b 61712 (.b 61708 (.q 61703 (.x 3 (.d 3 13 797161) .l) (.k 5 (.g 3))) (.k 23 (.g 13))) (.k 3 (.k 5 (.q 61717 (.x 3 (.d 3 13 797161) .l) (.g 3))))) (.k 11 (.b 61730 (.b 61726 (.q 61723 (.x 3 (.d 3 13 797161) .l) (.g 3)) (.k 17 (.n (.x 3 (.d 3 13 797161) .l)))) (.k 3 (.k 7 (.k 5 (.g 3))))))) (.k 107 (.k 29 (.k 3 (.k 5 (.k 7 (.k 3 (.b 61762 (.b 61756 (.q 61751 (.x 3 (.d 3 13 797161) .l) (.k 37 (.g 3))) (.q 61757 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 151 (.g 3)))) (.k 13 (.k 5 (.k 3 (.k 19 (.g 223))))))))))))))
private theorem o248 : G s248 c248 [] := by decide +kernel
private theorem i248 {m q} (h : Ctx m q) : V h s248 := cc h o248 (a0 h)
private def s249 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],61607,(S 61772),[2,7],N⟩
private def c249 : Cert := (.k 7 (.b 61690 (.b 61650 .z (.b 61670 (.b 61660 (.b 61656 (.q 61651 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 5))) (.q 61657 (.x 3 (.d 3 13 797161) .l) (.g 3))) (.k 197 (.k 7 (.k 3 (.q 61667 (.x 3 (.d 3 13 797161) .l) (.g 83)))))) (.k 3 (.b 61682 (.b 61678 (.q 61673 (.x 3 (.d 3 13 797161) .l) (.k 5 (.g 3))) (.k 37 (.n (.x 3 (.d 3 13 797161) .l)))) (.k 3 (.k 5 (.q 61687 (.x 3 (.d 3 13 797161) .l) (.g 3)))))))) (.k 7 (.k 17 (.k 3 (.k 103 (.k 11 .z)))))))
private theorem o249 : G s249 c249 [s247,s248] := by decide +kernel
private theorem i249 {m q} (h : Ctx m q) : V h s249 := cc h o249 (a1 (i247 h) (a1 (i248 h) (a0 h)))
private def s250 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],61781,(S 61822),[2,7],N⟩
private def c250 : Cert := (.b 61802 (.b 61792 (.b 61786 (.q 61781 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 31 (.g 3))) (.k 11 (.k 7 (.g 3)))) (.k 61 (.k 5 (.k 3 (.k 29 (.g 23)))))) (.k 3 (.k 5 (.k 19 (.k 3 (.k 113 (.b 61818 (.q 61813 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 3 (.g 7))) (.q 61819 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.g 3)))))))))
private theorem o250 : G s250 c250 [] := by decide +kernel
private theorem i250 {m q} (h : Ctx m q) : V h s250 := cc h o250 (a0 h)
private def s251 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],61907,(S 61942),[2,7],N⟩
private def c251 : Cert := (.k 31 (.b 61926 (.b 61918 (.b 61914 (.q 61909 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 3 (.g 101))) (.k 5 (.g 3))) (.k 11 (.k 19 (.k 3 (.g 5))))) (.b 61934 (.b 61930 (.q 61927 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.g 3)) (.k 17 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l))))) (.k 3 (.k 241 (.k 23 (.g 3)))))))
private theorem o251 : G s251 c251 [] := by decide +kernel
private theorem i251 {m q} (h : Ctx m q) : V h s251 := cc h o251 (a0 h)
private def s252 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],61781,(S 61862),[2,7],N⟩
private def c252 : Cert := (.b 61822 .z (.k 211 (.k 5 (.k 3 (.k 17 (.k 7 (.k 3 (.k 5 (.b 61850 (.b 61844 (.b 61840 (.q 61837 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.g 3)) (.k 13 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l))))) (.k 3 (.k 23 (.g 127)))) (.k 3 (.k 11 (.k 5 (.k 3 (.k 7 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)))))))))))))))))
private theorem o252 : G s252 c252 [s250] := by decide +kernel
private theorem i252 {m q} (h : Ctx m q) : V h s252 := cc h o252 (a1 (i250 h) (a0 h))
private def s253 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],61949,(S 61988),[2,7],N⟩
private def c253 : Cert := (.b 61968 (.b 61958 (.b 61954 (.q 61949 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 41 (.g 3))) (.k 5 (.g 7))) (.k 3 (.b 61964 (.q 61961 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.g 11)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l))))))) (.k 31 (.k 3 (.k 29 (.k 5 (.k 3 (.b 61984 (.q 61979 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.q 61981 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.g 3))) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)))))))))))
private theorem o253 : G s253 c253 [] := by decide +kernel
private theorem i253 {m q} (h : Ctx m q) : V h s253 := cc h o253 (a0 h)
private def s254 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62039,(S 62072),[2,7],N⟩
private def c254 : Cert := (.b 62056 (.b 62048 (.b 62044 (.q 62039 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 7 (.g 3))) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l))))) (.k 3 (.k 11 (.q 62053 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.g 3))))) (.b 62064 (.b 62060 (.q 62057 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.g 229)) (.k 3 (.g 53))) (.k 5 (.k 3 (.k 7 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l))))))))
private theorem o254 : G s254 c254 [] := by decide +kernel
private theorem i254 {m q} (h : Ctx m q) : V h s254 := cc h o254 (a0 h)
private def s255 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],61949,(S 62026),[2,7],N⟩
private def c255 : Cert := (.b 61988 .z (.k 3 (.b 62008 (.b 62000 (.b 61996 (.q 61991 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 47 (.g 3))) (.k 13 (.g 7))) (.k 3 (.q 62003 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 5 (.g 3))))) (.k 59 (.b 62018 (.b 62014 (.q 62011 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.g 3)) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l))))) (.k 3 (.k 109 (.k 13 (.g 3)))))))))
private theorem o255 : G s255 c255 [s253] := by decide +kernel
private theorem i255 {m q} (h : Ctx m q) : V h s255 := cc h o255 (a1 (i253 h) (a0 h))
private def s256 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],61943,(S 62104),[2,7],N⟩
private def c256 : Cert := (.k 7 (.k 5 (.k 3 (.b 62026 .z (.k 7 (.k 11 (.k 3 (.k 17 (.k 5 (.k 3 (.b 62072 .z (.k 3 (.k 5 (.k 23 (.k 3 (.b 62092 (.b 62086 (.q 62081 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 7 (.g 3))) (.k 47 (.k 29 (.g 3)))) (.k 31 (.k 5 (.k 3 (.q 62099 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 13 (.g 3))))))))))))))))))))))
private theorem o256 : G s256 c256 [s255,s254] := by decide +kernel
private theorem i256 {m q} (h : Ctx m q) : V h s256 := cc h o256 (a1 (i255 h) (a1 (i254 h) (a0 h)))
private def s257 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],61441,(S 61772),[2,7],N⟩
private def c257 : Cert := (.b 61606 (.b 61524 (.b 61482 (.b 61462 (.b 61452 (.b 61446 (.q 61441 (.x 3 (.d 3 13 797161) .l) (.k 3 (.g 5))) (.k 43 (.k 3 (.g 13)))) (.k 7 (.k 3 (.k 11 (.k 41 (.g 3)))))) (.b 61472 (.b 61468 (.q 61463 (.x 3 (.d 3 13 797161) .l) (.k 5 (.g 3))) (.q 61469 (.x 3 (.d 3 13 797161) .l) (.n (.x 3 (.d 3 13 797161) .l)))) (.k 3 (.k 5 (.k 13 (.k 3 (.g 7))))))) .z) (.k 5 (.k 3 (.k 13 (.k 37 (.k 3 (.k 5 .z))))))) .z)
private theorem o257 : G s257 c257 [s245,s246,s249] := by decide +kernel
private theorem i257 {m q} (h : Ctx m q) : V h s257 := cc h o257 (a1 (i245 h) (a1 (i246 h) (a1 (i249 h) (a0 h))))
private def s258 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62119,(S 62160),[2,7],N⟩
private def c258 : Cert := (.b 62140 (.b 62130 (.b 62124 (.q 62119 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 3 (.g 23))) (.k 5 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)))))) (.b 62136 (.q 62131 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 3 (.g 5))) (.q 62137 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.g 3)))) (.b 62150 (.b 62146 (.q 62141 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.q 62143 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.g 3))) (.k 29 (.g 19))) (.k 3 (.k 7 (.k 5 (.k 3 (.g 61)))))))
private theorem o258 : G s258 c258 [] := by decide +kernel
private theorem i258 {m q} (h : Ctx m q) : V h s258 := cc h o258 (a0 h)
private def s259 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62201,(S 62242),[2,7],N⟩
private def c259 : Cert := (.b 62222 (.b 62212 (.b 62206 (.q 62201 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 17 (.g 3))) (.q 62207 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 7 (.g 3)))) (.b 62218 (.q 62213 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 5 (.g 3))) (.q 62219 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.g 43)))) (.k 3 (.k 5 (.k 11 (.k 3 (.k 13 (.b 62238 (.q 62233 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 3 (.g 7))) (.k 109 (.g 3)))))))))
private theorem o259 : G s259 c259 [] := by decide +kernel
private theorem i259 {m q} (h : Ctx m q) : V h s259 := cc h o259 (a0 h)
private def s260 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62119,(S 62200),[2,7],N⟩
private def c260 : Cert := (.b 62160 .z (.k 11 (.k 3 (.k 5 (.k 7 (.k 3 (.b 62186 (.b 62178 (.b 62174 (.q 62171 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.g 79)) (.k 3 (.g 97))) (.k 13 (.k 3 (.k 11 (.g 5))))) (.k 3 (.b 62194 (.q 62189 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.q 62191 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.g 3))) (.k 5 (.k 37 (.g 3))))))))))))
private theorem o260 : G s260 c260 [s258] := by decide +kernel
private theorem i260 {m q} (h : Ctx m q) : V h s260 := cc h o260 (a1 (i258 h) (a0 h))
private def s261 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62297,(S 62316),[2,7],N⟩
private def c261 : Cert := (.b 62306 (.b 62302 (.q 62297 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.q 62299 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 3))) (.q 62303 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 5))) (.k 3 (.k 13 (.q 62311 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.k 3 (.g 5))))))
private theorem o261 : G s261 c261 [] := by decide +kernel
private theorem i261 {m q} (h : Ctx m q) : V h s261 := cc h o261 (a0 h)
private def s262 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62383,(S 62414),[2,7],N⟩
private def c262 : Cert := (.b 62398 (.b 62390 (.b 62386 (.q 62383 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 3)) (.k 13 (.g 89))) (.k 3 (.k 43 (.k 5 (.g 3))))) (.k 23 (.b 62408 (.b 62404 (.q 62401 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 3)) (.k 5 (.g 17))) (.k 3 (.k 139 (.g 13))))))
private theorem o262 : G s262 c262 [] := by decide +kernel
private theorem i262 {m q} (h : Ctx m q) : V h s262 := cc h o262 (a0 h)
private def s263 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62297,(S 62372),[2,7],N⟩
private def c263 : Cert := (.b 62334 (.b 62316 .z (.k 101 (.k 3 (.k 7 (.b 62328 (.q 62323 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l)))))) (.k 157 (.k 3 (.g 83)))))))) (.k 5 (.k 3 (.k 17 (.k 31 (.k 3 (.k 5 (.b 62360 (.b 62354 (.b 62350 (.q 62347 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 3)) (.q 62351 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 23))) (.k 3 (.k 127 (.g 11)))) (.k 3 (.k 7 (.k 5 (.k 3 (.k 47 (.g 97))))))))))))))
private theorem o263 : G s263 c263 [s261] := by decide +kernel
private theorem i263 {m q} (h : Ctx m q) : V h s263 := cc h o263 (a1 (i261 h) (a0 h))
private def s264 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62283,(S 62446),[2,7],N⟩
private def c264 : Cert := (.k 3 (.k 5 (.k 199 (.k 3 (.k 167 (.k 7 (.k 3 (.b 62372 .z (.k 3 (.k 5 (.k 7 (.k 3 (.k 11 (.b 62414 .z (.k 3 (.b 62432 (.b 62424 (.b 62420 (.q 62417 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 7)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l)))))) (.k 5 (.k 3 (.k 163 (.g 149))))) (.k 3 (.k 5 (.k 29 (.k 3 (.k 17 (.k 41 (.g 3)))))))))))))))))))))))
private theorem o264 : G s264 c264 [s263,s262] := by decide +kernel
private theorem i264 {m q} (h : Ctx m q) : V h s264 := cc h o264 (a1 (i263 h) (a1 (i262 h) (a0 h)))
private def s265 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62459,(S 62478),[2,7],N⟩
private def c265 : Cert := (.b 62468 (.b 62464 (.q 62459 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.k 7 (.g 3))) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l)))))) (.k 3 (.k 179 (.q 62473 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .l)))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .l))))))))))
private theorem o265 : G s265 c265 [] := by decide +kernel
private theorem i265 {m q} (h : Ctx m q) : V h s265 := cc h o265 (a0 h)
private def s266 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62499,(S 62538),[2,7],N⟩
private def c266 : Cert := (.k 3 (.b 62520 (.b 62510 (.b 62506 (.q 62501 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .l)))) (.k 7 (.g 3))) (.q 62507 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .l)))) (.g 17))) (.k 3 (.k 11 (.k 5 (.k 3 (.g 101)))))) (.k 103 (.k 3 (.k 5 (.k 31 (.k 3 (.k 7 (.q 62533 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .l)))) (.k 3 (.g 23)))))))))))
private theorem o266 : G s266 c266 [] := by decide +kernel
private theorem i266 {m q} (h : Ctx m q) : V h s266 := cc h o266 (a0 h)
private def s267 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62581,(S 62600),[2,7],N⟩
private def c267 : Cert := (.b 62590 (.b 62586 (.q 62581 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 5))) (.k 7 (.g 3))) (.b 62596 (.q 62591 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 53 (.g 3))) (.q 62597 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 59))))
private theorem o267 : G s267 c267 [] := by decide +kernel
private theorem i267 {m q} (h : Ctx m q) : V h s267 := cc h o267 (a0 h)
private def s268 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62539,(S 62578),[2,7],N⟩
private def c268 : Cert := (.b 62558 (.b 62548 (.b 62544 (.q 62539 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 13))) (.k 5 (.g 3))) (.b 62554 (.q 62549 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 71 (.g 3))) (.k 5 (.g 11)))) (.k 3 (.k 73 (.b 62570 (.b 62566 (.q 62563 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.k 19 (.g 13))) (.k 3 (.k 7 (.k 5 (.g 3))))))))
private theorem o268 : G s268 c268 [] := by decide +kernel
private theorem i268 {m q} (h : Ctx m q) : V h s268 := cc h o268 (a0 h)
private def s269 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62539,(S 62618),[2,7],N⟩
private def c269 : Cert := (.b 62578 .z (.k 11 (.b 62600 .z (.k 3 (.b 62610 (.b 62606 (.q 62603 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 5)) (.k 3 (.g 137))) (.k 17 (.k 3 (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))))))))))))
private theorem o269 : G s269 c269 [s268,s267] := by decide +kernel
private theorem i269 {m q} (h : Ctx m q) : V h s269 := cc h o269 (a1 (i268 h) (a1 (i267 h) (a0 h)))
private def s270 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62627,(S 62646),[2,7],N⟩
private def c270 : Cert := (.b 62636 (.b 62632 (.q 62627 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 7 (.g 3))) (.q 62633 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 5))) (.k 3 (.b 62642 (.q 62639 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 37)) (.k 3 (.g 5)))))
private theorem o270 : G s270 c270 [] := by decide +kernel
private theorem i270 {m q} (h : Ctx m q) : V h s270 := cc h o270 (a0 h)
private def s271 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62665,(S 62702),[2,7],N⟩
private def c271 : Cert := (.k 5 (.k 3 (.k 29 (.k 7 (.k 3 (.k 5 (.k 233 (.k 3 (.k 19 (.b 62692 (.b 62688 (.q 62683 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))) (.k 11 (.g 3))) (.k 71 (.k 5 (.k 3 (.k 7 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))))))))))))))))))
private theorem o271 : G s271 c271 [] := by decide +kernel
private theorem i271 {m q} (h : Ctx m q) : V h s271 := cc h o271 (a0 h)
private def s272 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62723,(S 62750),[2,7],N⟩
private def c272 : Cert := (.b 62736 (.b 62730 (.b 62726 (.q 62723 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 5)) (.k 3 (.g 149))) (.q 62731 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 5)))) (.k 43 (.k 3 (.k 7 (.b 62746 (.q 62743 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.k 17 (.g 131)))))))
private theorem o272 : G s272 c272 [] := by decide +kernel
private theorem i272 {m q} (h : Ctx m q) : V h s272 := cc h o272 (a0 h)
private def s273 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62703,(S 62776),[2,7],N⟩
private def c273 : Cert := (.k 3 (.k 5 (.k 73 (.k 3 (.k 11 (.k 7 (.k 3 (.k 59 (.k 19 (.k 3 (.b 62750 .z (.k 3 (.b 62764 (.b 62758 (.q 62753 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 5 (.g 3))) (.k 97 (.q 62761 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)))) (.k 5 (.k 23 (.k 3 (.k 41 (.q 62773 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)))))))))))))))))))
private theorem o273 : G s273 c273 [s272] := by decide +kernel
private theorem i273 {m q} (h : Ctx m q) : V h s273 := cc h o273 (a1 (i272 h) (a0 h))
private def s274 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62619,(S 62776),[2,7],N⟩
private def c274 : Cert := (.k 3 (.k 13 (.k 11 (.k 3 (.b 62702 (.b 62664 (.b 62646 .z (.k 13 (.k 3 (.k 31 (.b 62658 (.q 62653 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 7))) (.q 62659 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 223)))))))) .z) .z)))))
private theorem o274 : G s274 c274 [s270,s271,s273] := by decide +kernel
private theorem i274 {m q} (h : Ctx m q) : V h s274 := cc h o274 (a1 (i270 h) (a1 (i271 h) (a1 (i273 h) (a0 h))))
private def s275 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62447,(S 62776),[2,7],N⟩
private def c275 : Cert := (.k 7 (.k 197 (.k 3 (.k 19 (.k 5 (.k 3 (.b 62618 (.b 62538 (.b 62498 (.b 62478 .z (.k 43 (.k 3 (.b 62490 (.b 62486 (.q 62483 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .l)))) (.g 5)) (.k 3 (.g 7))) (.k 11 (.k 3 (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .l)))))))))))) .z) .z) .z)))))))
private theorem o275 : G s275 c275 [s265,s266,s269,s274] := by decide +kernel
private theorem i275 {m q} (h : Ctx m q) : V h s275 := cc h o275 (a1 (i265 h) (a1 (i266 h) (a1 (i269 h) (a1 (i274 h) (a0 h)))))
private def s276 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],61441,(S 62104),[2,7],N⟩
private def c276 : Cert := (.b 61772 .z (.k 3 (.k 5 (.k 163 (.k 3 (.b 61942 (.b 61862 .z (.k 3 (.k 5 (.k 13 (.k 3 (.b 61906 (.b 61888 (.b 61880 (.b 61876 (.q 61871 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 7 (.g 3))) (.k 43 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l))))) (.k 3 (.k 19 (.k 5 (.g 3))))) (.k 199 (.k 59 (.k 3 (.k 5 (.k 11 (.k 3 (.k 7 (.k 103 (.g 3)))))))))) .z)))))) .z))))))
private theorem o276 : G s276 c276 [s257,s252,s251,s256] := by decide +kernel
private theorem i276 {m q} (h : Ctx m q) : V h s276 := cc h o276 (a1 (i257 h) (a1 (i252 h) (a1 (i251 h) (a1 (i256 h) (a0 h)))))
private def s277 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],61441,(S 62776),[2,7],N⟩
private def c277 : Cert := (.b 62104 .z (.k 5 (.k 173 (.k 3 (.k 7 (.k 179 (.k 3 (.k 11 (.b 62446 (.b 62282 (.b 62200 .z (.b 62242 .z (.k 67 (.k 5 (.k 3 (.k 11 (.k 7 (.k 3 (.k 5 (.k 13 (.k 3 (.k 23 (.k 19 (.k 3 (.k 71 (.k 73 (.k 3 (.b 62278 (.q 62273 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 5 (.g 3))) (.k 7 (.g 61)))))))))))))))))))) .z) .z)))))))))
private theorem o277 : G s277 c277 [s276,s260,s259,s264,s275] := by decide +kernel
private theorem i277 {m q} (h : Ctx m q) : V h s277 := cc h o277 (a1 (i276 h) (a1 (i260 h) (a1 (i259 h) (a1 (i264 h) (a1 (i275 h) (a0 h))))))
private def s278 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62813,(S 62834),[2,7],N⟩
private def c278 : Cert := (.k 23 (.k 5 (.k 3 (.b 62826 (.b 62822 (.q 62819 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 11)) (.k 3 (.g 5))) (.b 62830 (.q 62827 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.k 83 (.g 19)))))))
private theorem o278 : G s278 c278 [] := by decide +kernel
private theorem i278 {m q} (h : Ctx m q) : V h s278 := cc h o278 (a0 h)
private def s279 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62845,(S 62876),[2,7],N⟩
private def c279 : Cert := (.k 5 (.k 3 (.k 17 (.b 62864 (.b 62858 (.b 62854 (.q 62851 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.k 5 (.g 239))) (.k 3 (.q 62861 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 37)))) (.k 3 (.k 7 (.b 62872 (.q 62869 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.q 62873 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 5)))))))))
private theorem o279 : G s279 c279 [] := by decide +kernel
private theorem i279 {m q} (h : Ctx m q) : V h s279 := cc h o279 (a0 h)
private def s280 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62897,(S 62928),[2,7],N⟩
private def c280 : Cert := (.b 62912 (.b 62904 (.b 62900 (.q 62897 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 31)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))) (.k 5 (.k 3 (.k 7 (.g 53))))) (.k 3 (.k 5 (.k 17 (.k 3 (.b 62924 (.q 62921 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 7)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))))))))
private theorem o280 : G s280 c280 [] := by decide +kernel
private theorem i280 {m q} (h : Ctx m q) : V h s280 := cc h o280 (a0 h)
private def s281 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62877,(S 62960),[2,7],N⟩
private def c281 : Cert := (.k 3 (.k 227 (.k 7 (.k 3 (.k 5 (.k 11 (.k 3 (.k 61 (.k 109 (.k 3 (.b 62928 .z (.b 62944 (.b 62936 (.b 62932 (.q 62929 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.k 13 (.g 5))) (.k 3 (.q 62939 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 113 (.g 3))))) (.k 5 (.k 19 (.k 3 (.k 7 (.k 11 (.k 3 (.k 157 (.g 13))))))))))))))))))))
private theorem o281 : G s281 c281 [s280] := by decide +kernel
private theorem i281 {m q} (h : Ctx m q) : V h s281 := cc h o281 (a1 (i280 h) (a0 h))
private def s282 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62979,(S 62988),[2,7],N⟩
private def c282 : Cert := (.k 3 (.b 62984 (.q 62981 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))))
private theorem o282 : G s282 c282 [] := by decide +kernel
private theorem i282 {m q} (h : Ctx m q) : V h s282 := cc h o282 (a0 h)
private def s283 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62969,(S 63008),[2,7],N⟩
private def c283 : Cert := (.b 62988 (.b 62978 (.b 62974 (.q 62969 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.q 62971 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3))) (.k 5 (.g 71))) .z) (.b 62998 (.b 62994 (.q 62989 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 7))) (.k 5 (.g 3))) (.k 73 (.k 251 (.k 3 (.k 5 (.g 7)))))))
private theorem o283 : G s283 c283 [s282] := by decide +kernel
private theorem i283 {m q} (h : Ctx m q) : V h s283 := cc h o283 (a1 (i282 h) (a0 h))
private def s284 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63059,(S 63076),[2,7],N⟩
private def c284 : Cert := (.b 63068 (.b 63064 (.q 63059 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 19 (.g 3))) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))) (.k 3 (.k 59 (.q 63073 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)))))
private theorem o284 : G s284 c284 [] := by decide +kernel
private theorem i284 {m q} (h : Ctx m q) : V h s284 := cc h o284 (a0 h)
private def s285 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63097,(S 63112),[2,7],N⟩
private def c285 : Cert := (.b 63104 (.b 63100 (.q 63097 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.k 89 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))) (.k 3 (.k 11 (.k 223 (.g 3)))))
private theorem o285 : G s285 c285 [] := by decide +kernel
private theorem i285 {m q} (h : Ctx m q) : V h s285 := cc h o285 (a0 h)
private def s286 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63051,(S 63128),[2,7],N⟩
private def c286 : Cert := (.k 3 (.k 17 (.k 5 (.k 3 (.b 63094 (.b 63076 .z (.k 7 (.b 63086 (.b 63082 (.q 63079 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.k 199 (.g 5))) (.k 3 (.k 13 (.k 7 (.g 3))))))) (.k 5 (.b 63112 .z (.b 63120 (.b 63116 (.q 63113 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 5)) (.k 3 (.g 7))) (.k 17 (.k 3 (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))))))))))))
private theorem o286 : G s286 c286 [s284,s285] := by decide +kernel
private theorem i286 {m q} (h : Ctx m q) : V h s286 := cc h o286 (a1 (i284 h) (a1 (i285 h) (a0 h)))
private def s287 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62961,(S 63128),[2,7],N⟩
private def c287 : Cert := (.k 3 (.k 79 (.k 5 (.k 3 (.b 63048 (.b 63008 .z (.k 3 (.k 13 (.k 61 (.k 3 (.k 29 (.k 11 (.k 3 (.k 19 (.k 5 (.k 3 (.b 63038 (.b 63034 (.q 63029 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.q 63031 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3))) (.k 5 (.g 13))) (.k 3 (.k 11 (.k 23 (.k 3 (.g 67))))))))))))))))) (.k 7 .z))))))
private theorem o287 : G s287 c287 [s283,s286] := by decide +kernel
private theorem i287 {m q} (h : Ctx m q) : V h s287 := cc h o287 (a1 (i283 h) (a1 (i286 h) (a0 h)))
private def s288 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63197,(S 63214),[2,7],N⟩
private def c288 : Cert := (.b 63206 (.b 63202 (.q 63197 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.q 63199 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3))) (.k 7 (.g 5))) (.k 3 (.k 31 (.q 63211 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)))))
private theorem o288 : G s288 c288 [] := by decide +kernel
private theorem i288 {m q} (h : Ctx m q) : V h s288 := cc h o288 (a0 h)
private def s289 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63131,(S 63172),[2,7],N⟩
private def c289 : Cert := (.b 63152 (.b 63142 (.b 63136 (.q 63131 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 7 (.g 3))) (.k 19 (.k 103 (.g 3)))) (.k 233 (.k 5 (.k 3 (.q 63149 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 11)))))) (.k 3 (.k 5 (.k 137 (.k 3 (.k 7 (.k 83 (.k 3 (.k 13 (.k 181 (.g 3)))))))))))
private theorem o289 : G s289 c289 [] := by decide +kernel
private theorem i289 {m q} (h : Ctx m q) : V h s289 := cc h o289 (a0 h)
private def s290 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63241,(S 63270),[2,7],N⟩
private def c290 : Cert := (.b 63256 (.b 63248 (.b 63244 (.q 63241 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))) (.k 3 (.k 19 (.k 43 (.g 3))))) (.k 17 (.k 7 (.k 3 (.k 41 (.k 5 (.k 3 (.g 151))))))))
private theorem o290 : G s290 c290 [] := by decide +kernel
private theorem i290 {m q} (h : Ctx m q) : V h s290 := cc h o290 (a0 h)
private def s291 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63215,(S 63298),[2,7],N⟩
private def c291 : Cert := (.k 5 (.k 7 (.k 3 (.k 191 (.k 17 (.k 3 (.k 23 (.k 53 (.k 3 (.k 37 (.k 5 (.k 3 (.k 11 (.b 63270 .z (.k 13 (.k 3 (.k 5 (.b 63288 (.b 63282 (.q 63277 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))) (.k 11 (.k 3 (.g 7)))) (.k 19 (.k 3 (.k 167 (.k 5 (.g 3)))))))))))))))))))))))
private theorem o291 : G s291 c291 [s290] := by decide +kernel
private theorem i291 {m q} (h : Ctx m q) : V h s291 := cc h o291 (a1 (i290 h) (a0 h))
private def s292 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63299,(S 63320),[2,7],N⟩
private def c292 : Cert := (.b 63310 (.b 63304 (.q 63299 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 7 (.g 3))) (.k 5 (.k 29 (.g 3)))) (.b 63316 (.q 63311 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.q 63313 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3))) (.q 63317 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 23))))
private theorem o292 : G s292 c292 [] := by decide +kernel
private theorem i292 {m q} (h : Ctx m q) : V h s292 := cc h o292 (a0 h)
private def s293 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63347,(S 63364),[2,7],N⟩
private def c293 : Cert := (.b 63356 (.b 63352 (.q 63347 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 11 (.g 3))) (.q 63353 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 5))) (.k 3 (.k 17 (.q 63361 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)))))
private theorem o293 : G s293 c293 [] := by decide +kernel
private theorem i293 {m q} (h : Ctx m q) : V h s293 := cc h o293 (a0 h)
private def s294 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63341,(S 63382),[2,7],N⟩
private def c294 : Cert := (.k 97 (.k 7 (.k 3 (.b 63364 .z (.k 5 (.b 63374 (.b 63370 (.q 63367 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.k 7 (.g 127))) (.k 3 (.q 63377 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 61 (.g 3))))))))))
private theorem o294 : G s294 c294 [s293] := by decide +kernel
private theorem i294 {m q} (h : Ctx m q) : V h s294 := cc h o294 (a1 (i293 h) (a0 h))
private def s295 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63409,(S 63428),[2,7],N⟩
private def c295 : Cert := (.b 63418 (.b 63414 (.q 63409 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 7))) (.k 5 (.g 3))) (.b 63424 (.q 63419 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.q 63421 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3))) (.k 5 (.g 7))))
private theorem o295 : G s295 c295 [] := by decide +kernel
private theorem i295 {m q} (h : Ctx m q) : V h s295 := cc h o295 (a0 h)
private def s296 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63429,(S 63466),[2,7],N⟩
private def c296 : Cert := (.k 3 (.k 137 (.k 229 (.k 3 (.k 11 (.b 63452 (.b 63446 (.b 63442 (.q 63439 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.q 63443 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 5))) (.k 3 (.k 67 (.g 107)))) (.k 3 (.k 5 (.k 23 (.k 3 (.k 17 (.q 63463 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)))))))))))))
private theorem o296 : G s296 c296 [] := by decide +kernel
private theorem i296 {m q} (h : Ctx m q) : V h s296 := cc h o296 (a0 h)
private def s297 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63383,(S 63466),[2,7],N⟩
private def c297 : Cert := (.k 241 (.k 5 (.k 3 (.b 63428 (.b 63408 (.b 63398 (.b 63394 (.q 63389 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.q 63391 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3))) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))) (.k 3 (.k 13 (.k 19 (.k 3 (.g 163)))))) .z) .z))))
private theorem o297 : G s297 c297 [s295,s296] := by decide +kernel
private theorem i297 {m q} (h : Ctx m q) : V h s297 := cc h o297 (a1 (i295 h) (a1 (i296 h) (a0 h)))
private def s298 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63299,(S 63466),[2,7],N⟩
private def c298 : Cert := (.b 63382 (.b 63340 (.b 63320 .z (.k 3 (.k 13 (.k 5 (.k 3 (.k 7 (.b 63336 (.q 63331 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 5))) (.q 63337 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3))))))))) .z) .z)
private theorem o298 : G s298 c298 [s292,s294,s297] := by decide +kernel
private theorem i298 {m q} (h : Ctx m q) : V h s298 := cc h o298 (a1 (i292 h) (a1 (i294 h) (a1 (i297 h) (a0 h))))
private def s299 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62791,(S 63128),[2,7],N⟩
private def c299 : Cert := (.b 62960 (.b 62876 (.b 62834 (.b 62812 (.b 62802 (.b 62796 (.q 62791 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 5))) (.k 7 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))))))) (.k 13 (.k 3 (.k 181 (.k 107 (.g 3)))))) .z) (.k 3 (.k 31 (.k 7 (.k 3 (.k 11 .z)))))) .z) .z)
private theorem o299 : G s299 c299 [s278,s279,s281,s287] := by decide +kernel
private theorem i299 {m q} (h : Ctx m q) : V h s299 := cc h o299 (a1 (i278 h) (a1 (i279 h) (a1 (i281 h) (a1 (i287 h) (a0 h)))))
private def s300 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63467,(S 63488),[2,7],N⟩
private def c300 : Cert := (.b 63478 (.b 63472 (.q 63467 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 7 (.g 3))) (.q 63473 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 5 (.g 3)))) (.k 13 (.k 11 (.k 3 (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))))))
private theorem o300 : G s300 c300 [] := by decide +kernel
private theorem i300 {m q} (h : Ctx m q) : V h s300 := cc h o300 (a0 h)
private def s301 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63521,(S 63552),[2,7],N⟩
private def c301 : Cert := (.b 63536 (.b 63528 (.b 63524 (.q 63521 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 139)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))) (.k 17 (.k 3 (.q 63533 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 5))))) (.k 3 (.k 7 (.b 63546 (.q 63541 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 5))) (.k 11 (.k 3 (.g 103)))))))
private theorem o301 : G s301 c301 [] := by decide +kernel
private theorem i301 {m q} (h : Ctx m q) : V h s301 := cc h o301 (a0 h)
private def s302 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63559,(S 63578),[2,7],N⟩
private def c302 : Cert := (.b 63568 (.b 63564 (.q 63559 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 17))) (.k 5 (.g 3))) (.k 11 (.k 151 (.k 3 (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))))))
private theorem o302 : G s302 c302 [] := by decide +kernel
private theorem i302 {m q} (h : Ctx m q) : V h s302 := cc h o302 (a0 h)
private def s303 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63599,(S 63608),[2,7],N⟩
private def c303 : Cert := (.b 63604 (.q 63599 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.q 63601 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3))) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))))))
private theorem o303 : G s303 c303 [] := by decide +kernel
private theorem i303 {m q} (h : Ctx m q) : V h s303 := cc h o303 (a0 h)
private def s304 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63599,(S 63636),[2,7],N⟩
private def c304 : Cert := (.b 63618 (.b 63608 .z (.k 3 (.b 63614 (.q 63611 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 11)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))))) (.k 113 (.k 3 (.k 7 (.k 5 (.k 3 (.b 63632 (.q 63629 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 17)) (.k 3 (.g 5)))))))))
private theorem o304 : G s304 c304 [s303] := by decide +kernel
private theorem i304 {m q} (h : Ctx m q) : V h s304 := cc h o304 (a1 (i303 h) (a0 h))
private def s305 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63467,(S 63552),[2,7],N⟩
private def c305 : Cert := (.b 63510 (.b 63488 .z (.k 3 (.k 173 (.b 63502 (.b 63498 (.q 63493 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 7))) (.q 63499 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3))) (.k 11 (.k 5 (.k 3 (.g 41)))))))) (.k 7 (.k 3 (.k 5 (.k 19 (.k 3 .z))))))
private theorem o305 : G s305 c305 [s300,s301] := by decide +kernel
private theorem i305 {m q} (h : Ctx m q) : V h s305 := cc h o305 (a1 (i300 h) (a1 (i301 h) (a0 h)))
private def s306 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63647,(S 63666),[2,7],N⟩
private def c306 : Cert := (.b 63656 (.b 63652 (.q 63647 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.q 63649 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3))) (.k 53 (.g 5))) (.k 3 (.b 63662 (.q 63659 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 13)) (.k 3 (.g 5)))))
private theorem o306 : G s306 c306 [] := by decide +kernel
private theorem i306 {m q} (h : Ctx m q) : V h s306 := cc h o306 (a0 h)
private def s307 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63689,(S 63708),[2,7],N⟩
private def c307 : Cert := (.b 63698 (.b 63694 (.q 63689 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.q 63691 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3))) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))) (.k 3 (.k 11 (.q 63703 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 7))))))
private theorem o307 : G s307 c307 [] := by decide +kernel
private theorem i307 {m q} (h : Ctx m q) : V h s307 := cc h o307 (a0 h)
private def s308 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63687,(S 63726),[2,7],N⟩
private def c308 : Cert := (.k 3 (.b 63708 .z (.b 63718 (.b 63714 (.q 63709 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 13))) (.k 5 (.g 3))) (.b 63722 (.q 63719 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 7)) (.k 3 (.g 5))))))
private theorem o308 : G s308 c308 [s307] := by decide +kernel
private theorem i308 {m q} (h : Ctx m q) : V h s308 := cc h o308 (a1 (i307 h) (a0 h))
private def s309 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63727,(S 63746),[2,7],N⟩
private def c309 : Cert := (.b 63736 (.b 63732 (.q 63727 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 101))) (.k 17 (.g 3))) (.b 63742 (.q 63737 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 13 (.g 3))) (.q 63743 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 5))))
private theorem o309 : G s309 c309 [] := by decide +kernel
private theorem i309 {m q} (h : Ctx m q) : V h s309 := cc h o309 (a0 h)
private def s310 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63791,(S 63806),[2,7],N⟩
private def c310 : Cert := (.k 7 (.b 63800 (.b 63796 (.q 63793 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.k 131 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))) (.k 3 (.q 63803 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 5)))))
private theorem o310 : G s310 c310 [] := by decide +kernel
private theorem i310 {m q} (h : Ctx m q) : V h s310 := cc h o310 (a0 h)
private def s311 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63727,(S 63806),[2,7],N⟩
private def c311 : Cert := (.b 63766 (.b 63746 .z (.k 3 (.k 7 (.k 37 (.k 3 (.k 5 (.k 103 (.k 3 (.q 63761 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 7 (.g 3))))))))))) (.k 11 (.k 43 (.k 3 (.b 63790 (.b 63782 (.b 63778 (.q 63773 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 5 (.g 3))) (.k 23 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))) (.k 3 (.k 5 (.k 227 (.g 3))))) .z)))))
private theorem o311 : G s311 c311 [s309,s310] := by decide +kernel
private theorem i311 {m q} (h : Ctx m q) : V h s311 := cc h o311 (a1 (i309 h) (a1 (i310 h) (a0 h)))
private def s312 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63637,(S 63806),[2,7],N⟩
private def c312 : Cert := (.k 7 (.k 3 (.k 23 (.k 31 (.k 3 (.b 63726 (.b 63686 (.b 63666 .z (.b 63676 (.b 63672 (.q 63667 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))) (.k 41 (.g 3))) (.k 37 (.k 7 (.k 3 (.k 43 (.g 5))))))) .z) .z))))))
private theorem o312 : G s312 c312 [s306,s308,s311] := by decide +kernel
private theorem i312 {m q} (h : Ctx m q) : V h s312 := cc h o312 (a1 (i306 h) (a1 (i308 h) (a1 (i311 h) (a0 h))))
private def s313 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63809,(S 63830),[2,7],N⟩
private def c313 : Cert := (.b 63820 (.b 63814 (.q 63809 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 11 (.g 3))) (.k 5 (.k 13 (.g 3)))) (.k 19 (.b 63826 (.q 63823 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.k 83 (.g 29)))))
private theorem o313 : G s313 c313 [] := by decide +kernel
private theorem i313 {m q} (h : Ctx m q) : V h s313 := cc h o313 (a0 h)
private def s314 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63853,(S 63894),[2,7],N⟩
private def c314 : Cert := (.b 63874 (.b 63864 (.b 63858 (.q 63853 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))) (.k 19 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))))))) (.k 5 (.k 3 (.k 13 (.k 23 (.g 3)))))) (.k 5 (.k 11 (.k 3 (.k 127 (.k 193 (.k 3 (.k 29 (.k 7 (.k 3 (.g 181)))))))))))
private theorem o314 : G s314 c314 [] := by decide +kernel
private theorem i314 {m q} (h : Ctx m q) : V h s314 := cc h o314 (a0 h)
private def s315 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63901,(S 63920),[2,7],N⟩
private def c315 : Cert := (.b 63910 (.b 63906 (.q 63901 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 5))) (.q 63907 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3))) (.k 79 (.b 63916 (.q 63913 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.k 7 (.g 41)))))
private theorem o315 : G s315 c315 [] := by decide +kernel
private theorem i315 {m q} (h : Ctx m q) : V h s315 := cc h o315 (a0 h)
private def s316 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63941,(S 63978),[2,7],N⟩
private def c316 : Cert := (.k 43 (.k 11 (.k 3 (.k 13 (.b 63964 (.b 63956 (.b 63952 (.q 63949 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.k 31 (.g 5))) (.k 3 (.k 7 (.k 167 (.g 3))))) (.k 5 (.k 47 (.k 3 (.k 17 (.k 7 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))))))))))))
private theorem o316 : G s316 c316 [] := by decide +kernel
private theorem i316 {m q} (h : Ctx m q) : V h s316 := cc h o316 (a0 h)
private def s317 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63809,(S 63894),[2,7],N⟩
private def c317 : Cert := (.b 63852 (.b 63830 .z (.k 3 (.k 7 (.k 5 (.k 3 (.b 63846 (.b 63842 (.q 63839 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))))) (.k 3 (.g 5))) (.k 7 (.k 3 (.g 67))))))))) .z)
private theorem o317 : G s317 c317 [s313,s314] := by decide +kernel
private theorem i317 {m q} (h : Ctx m q) : V h s317 := cc h o317 (a1 (i313 h) (a1 (i314 h) (a0 h)))
private def s318 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63997,(S 64016),[2,7],N⟩
private def c318 : Cert := (.b 64006 (.b 64002 (.q 63997 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 7))) (.k 29 (.g 3))) (.b 64012 (.q 64007 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 11 (.g 3))) (.q 64013 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 5))))
private theorem o318 : G s318 c318 [] := by decide +kernel
private theorem i318 {m q} (h : Ctx m q) : V h s318 := cc h o318 (a0 h)
private def s319 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64035,(S 64072),[2,7],N⟩
private def c319 : Cert := (.k 3 (.b 64054 (.b 64046 (.b 64042 (.q 64037 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 17 (.g 3))) (.k 7 (.g 5))) (.k 3 (.k 19 (.k 13 (.g 3))))) (.k 5 (.k 7 (.k 3 (.k 29 (.b 64068 (.q 64063 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))) (.k 79 (.g 3)))))))))
private theorem o319 : G s319 c319 [] := by decide +kernel
private theorem i319 {m q} (h : Ctx m q) : V h s319 := cc h o319 (a0 h)
private def s320 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64081,(S 64114),[2,7],N⟩
private def c320 : Cert := (.b 64098 (.b 64090 (.b 64086 (.q 64081 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 5))) (.k 19 (.g 3))) (.b 64094 (.q 64091 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 107)) (.k 3 (.g 11)))) (.k 7 (.k 3 (.k 13 (.k 5 (.k 3 (.q 64109 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 61 (.g 3)))))))))
private theorem o320 : G s320 c320 [] := by decide +kernel
private theorem i320 {m q} (h : Ctx m q) : V h s320 := cc h o320 (a0 h)
private def s321 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63997,(S 64072),[2,7],N⟩
private def c321 : Cert := (.b 64034 (.b 64016 .z (.k 3 (.b 64026 (.b 64022 (.q 64019 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 73)) (.k 3 (.g 5))) (.k 43 (.k 3 (.k 11 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))))))) .z)
private theorem o321 : G s321 c321 [s318,s319] := by decide +kernel
private theorem i321 {m q} (h : Ctx m q) : V h s321 := cc h o321 (a1 (i318 h) (a1 (i319 h) (a0 h)))
private def s322 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63979,(S 64148),[2,7],N⟩
private def c322 : Cert := (.k 137 (.k 3 (.k 109 (.k 5 (.k 3 (.k 61 (.k 89 (.k 3 (.k 5 (.b 64072 .z (.k 17 (.k 5 (.k 3 (.k 139 (.b 64114 .z (.k 5 (.k 97 (.k 3 (.k 37 (.b 64136 (.b 64130 (.b 64126 (.q 64123 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.k 7 (.g 13))) (.k 3 (.k 59 (.g 5)))) (.k 3 (.k 31 (.k 7 (.k 3 (.k 5 (.g 23))))))))))))))))))))))))))
private theorem o322 : G s322 c322 [s321,s320] := by decide +kernel
private theorem i322 {m q} (h : Ctx m q) : V h s322 := cc h o322 (a1 (i321 h) (a1 (i320 h) (a0 h)))
private def s323 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],63467,(S 63806),[2,7],N⟩
private def c323 : Cert := (.b 63636 (.b 63552 .z (.k 7 (.k 3 (.k 13 (.b 63598 (.b 63578 .z (.k 3 (.k 7 (.k 13 (.k 3 (.b 63592 (.q 63587 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.q 63589 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3))) (.k 19 (.k 5 (.g 3))))))))) .z))))) .z)
private theorem o323 : G s323 c323 [s305,s302,s304,s312] := by decide +kernel
private theorem i323 {m q} (h : Ctx m q) : V h s323 := cc h o323 (a1 (i305 h) (a1 (i302 h) (a1 (i304 h) (a1 (i312 h) (a0 h)))))
private def s324 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62791,(S 63466),[2,7],N⟩
private def c324 : Cert := (.b 63128 .z (.k 3 (.b 63298 (.b 63214 (.b 63172 .z (.k 11 (.k 5 (.k 3 (.b 63196 (.b 63188 (.b 63184 (.q 63179 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 23 (.g 3))) (.k 5 (.g 179))) (.k 3 (.k 29 (.k 13 (.g 3))))) .z))))) .z) .z)))
private theorem o324 : G s324 c324 [s299,s289,s288,s291,s298] := by decide +kernel
private theorem i324 {m q} (h : Ctx m q) : V h s324 := cc h o324 (a1 (i299 h) (a1 (i289 h) (a1 (i288 h) (a1 (i291 h) (a1 (i298 h) (a0 h))))))
private def s325 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64151,(S 64172),[2,7],N⟩
private def c325 : Cert := (.b 64162 (.b 64156 (.q 64151 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.q 64153 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3))) (.q 64157 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 83 (.g 3)))) (.k 11 (.k 5 (.k 3 (.k 7 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))))))
private theorem o325 : G s325 c325 [] := by decide +kernel
private theorem i325 {m q} (h : Ctx m q) : V h s325 := cc h o325 (a0 h)
private def s326 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64195,(S 64236),[2,7],N⟩
private def c326 : Cert := (.k 5 (.k 3 (.k 43 (.k 19 (.k 3 (.k 5 (.k 11 (.k 3 (.k 7 (.k 157 (.k 3 (.b 64226 (.b 64222 (.q 64217 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 149 (.g 3))) (.q 64223 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 5))) (.k 3 (.k 11 (.q 64231 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 5)))))))))))))))))
private theorem o326 : G s326 c326 [] := by decide +kernel
private theorem i326 {m q} (h : Ctx m q) : V h s326 := cc h o326 (a0 h)
private def s327 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64283,(S 64302),[2,7],N⟩
private def c327 : Cert := (.b 64292 (.b 64288 (.q 64283 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 5 (.g 3))) (.k 53 (.g 239))) (.k 3 (.k 5 (.k 113 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))))))
private theorem o327 : G s327 c327 [] := by decide +kernel
private theorem i327 {m q} (h : Ctx m q) : V h s327 := cc h o327 (a0 h)
private def s328 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64237,(S 64280),[2,7],N⟩
private def c328 : Cert := (.b 64258 (.b 64248 (.b 64242 (.q 64237 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 227))) (.k 17 (.k 3 (.g 41)))) (.k 47 (.k 3 (.k 7 (.k 5 (.g 3)))))) (.k 13 (.k 179 (.k 3 (.k 5 (.k 7 (.k 3 (.b 64276 (.q 64271 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 11 (.g 3))) (.k 17 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))))))))))
private theorem o328 : G s328 c328 [] := by decide +kernel
private theorem i328 {m q} (h : Ctx m q) : V h s328 := cc h o328 (a0 h)
private def s329 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64237,(S 64322),[2,7],N⟩
private def c329 : Cert := (.b 64280 .z (.k 3 (.b 64302 .z (.b 64312 (.b 64308 (.q 64303 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 107))) (.k 7 (.g 3))) (.k 73 (.k 5 (.k 3 (.q 64319 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 131)))))))))
private theorem o329 : G s329 c329 [s328,s327] := by decide +kernel
private theorem i329 {m q} (h : Ctx m q) : V h s329 := cc h o329 (a1 (i328 h) (a1 (i327 h) (a0 h)))
private def s330 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64373,(S 64392),[2,7],N⟩
private def c330 : Cert := (.b 64382 (.b 64378 (.q 64373 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 5 (.g 3))) (.k 7 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))) (.k 3 (.k 5 (.k 31 (.k 3 (.g 19))))))
private theorem o330 : G s330 c330 [] := by decide +kernel
private theorem i330 {m q} (h : Ctx m q) : V h s330 := cc h o330 (a0 h)
private def s331 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64327,(S 64368),[2,7],N⟩
private def c331 : Cert := (.b 64348 (.b 64338 (.b 64332 (.q 64327 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 23))) (.q 64333 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 7)))) (.k 11 (.k 3 (.k 37 (.k 5 (.g 3)))))) (.k 229 (.k 7 (.k 3 (.k 5 (.k 139 (.k 3 (.k 11 (.k 13 (.k 3 (.g 191)))))))))))
private theorem o331 : G s331 c331 [] := by decide +kernel
private theorem i331 {m q} (h : Ctx m q) : V h s331 := cc h o331 (a0 h)
private def s332 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64433,(S 64448),[2,7],N⟩
private def c332 : Cert := (.b 64440 (.b 64436 (.q 64433 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 5)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))) (.k 13 (.k 3 (.k 5 (.g 17)))))
private theorem o332 : G s332 c332 [] := by decide +kernel
private theorem i332 {m q} (h : Ctx m q) : V h s332 := cc h o332 (a0 h)
private def s333 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64465,(S 64494),[2,7],N⟩
private def c333 : Cert := (.k 5 (.k 3 (.k 23 (.k 11 (.k 3 (.k 5 (.k 7 (.k 3 (.k 17 (.b 64488 (.q 64483 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 59))) (.q 64489 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 11)))))))))))))
private theorem o333 : G s333 c333 [] := by decide +kernel
private theorem i333 {m q} (h : Ctx m q) : V h s333 := cc h o333 (a0 h)
private def s334 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64411,(S 64494),[2,7],N⟩
private def c334 : Cert := (.k 41 (.k 3 (.k 5 (.k 37 (.k 3 (.k 7 (.k 23 (.k 3 (.k 11 (.k 19 (.k 3 (.b 64464 (.b 64448 .z (.k 3 (.b 64458 (.b 64454 (.q 64451 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))))) (.k 3 (.g 43))) (.k 73 (.k 3 (.g 7)))))) .z))))))))))))
private theorem o334 : G s334 c334 [s332,s333] := by decide +kernel
private theorem i334 {m q} (h : Ctx m q) : V h s334 := cc h o334 (a1 (i332 h) (a1 (i333 h) (a0 h)))
private def s335 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64323,(S 64494),[2,7],N⟩
private def c335 : Cert := (.k 3 (.k 5 (.b 64410 (.b 64368 .z (.k 59 (.k 3 (.b 64392 .z (.k 7 (.k 3 (.k 71 (.b 64404 (.q 64399 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))) (.k 5 (.k 3 (.g 29))))))))))) .z)))
private theorem o335 : G s335 c335 [s331,s330,s334] := by decide +kernel
private theorem i335 {m q} (h : Ctx m q) : V h s335 := cc h o335 (a1 (i331 h) (a1 (i330 h) (a1 (i334 h) (a0 h))))
private def s336 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64553,(S 64584),[2,7],N⟩
private def c336 : Cert := (.b 64568 (.b 64560 (.b 64556 (.q 64553 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 5)) (.k 3 (.g 11))) (.k 7 (.k 3 (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))))) (.k 3 (.k 13 (.k 31 (.k 3 (.b 64580 (.q 64577 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))))) (.k 3 (.g 17))))))))
private theorem o336 : G s336 c336 [] := by decide +kernel
private theorem i336 {m q} (h : Ctx m q) : V h s336 := cc h o336 (a0 h)
private def s337 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64591,(S 64610),[2,7],N⟩
private def c337 : Cert := (.b 64600 (.b 64596 (.q 64591 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 5))) (.k 13 (.g 3))) (.b 64606 (.q 64601 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 7 (.g 3))) (.k 23 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))))
private theorem o337 : G s337 c337 [] := by decide +kernel
private theorem i337 {m q} (h : Ctx m q) : V h s337 := cc h o337 (a0 h)
private def s338 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64653,(S 64670),[2,7],N⟩
private def c338 : Cert := (.k 3 (.k 5 (.k 19 (.k 3 (.b 64666 (.q 64661 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.q 64663 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3))) (.q 64667 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 11)))))))
private theorem o338 : G s338 c338 [] := by decide +kernel
private theorem i338 {m q} (h : Ctx m q) : V h s338 := cc h o338 (a0 h)
private def s339 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64591,(S 64630),[2,7],N⟩
private def c339 : Cert := (.b 64610 .z (.k 3 (.b 64622 (.b 64618 (.q 64613 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 5 (.g 3))) (.k 19 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))) (.k 3 (.k 5 (.q 64627 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)))))))
private theorem o339 : G s339 c339 [s337] := by decide +kernel
private theorem i339 {m q} (h : Ctx m q) : V h s339 := cc h o339 (a1 (i337 h) (a0 h))
private def s340 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64499,(S 64584),[2,7],N⟩
private def c340 : Cert := (.b 64542 (.b 64520 (.b 64510 (.b 64504 (.q 64499 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 53 (.g 3))) (.k 5 (.k 251 (.g 3)))) (.k 31 (.b 64516 (.q 64513 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.k 149 (.g 7))))) (.k 3 (.k 113 (.k 5 (.k 3 (.k 173 (.k 47 (.k 3 (.k 5 (.k 11 (.k 3 (.g 233)))))))))))) (.k 19 (.k 3 (.k 7 (.k 17 (.k 3 .z))))))
private theorem o340 : G s340 c340 [s336] := by decide +kernel
private theorem i340 {m q} (h : Ctx m q) : V h s340 := cc h o340 (a1 (i336 h) (a0 h))
private def s341 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64679,(S 64700),[2,7],N⟩
private def c341 : Cert := (.b 64690 (.b 64684 (.q 64679 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 71 (.g 3))) (.k 5 (.k 7 (.g 3)))) (.k 11 (.b 64696 (.q 64693 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.k 31 (.g 23)))))
private theorem o341 : G s341 c341 [] := by decide +kernel
private theorem i341 {m q} (h : Ctx m q) : V h s341 := cc h o341 (a0 h)
private def s342 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64679,(S 64720),[2,7],N⟩
private def c342 : Cert := (.b 64700 .z (.k 3 (.k 89 (.k 5 (.k 3 (.b 64714 (.q 64709 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 163 (.g 3))) (.k 5 (.q 64717 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)))))))))
private theorem o342 : G s342 c342 [s341] := by decide +kernel
private theorem i342 {m q} (h : Ctx m q) : V h s342 := cc h o342 (a1 (i341 h) (a0 h))
private def s343 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64783,(S 64802),[2,7],N⟩
private def c343 : Cert := (.b 64792 (.b 64788 (.q 64783 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 17))) (.k 67 (.g 3))) (.b 64798 (.q 64793 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 5 (.g 3))) (.k 7 (.g 11))))
private theorem o343 : G s343 c343 [] := by decide +kernel
private theorem i343 {m q} (h : Ctx m q) : V h s343 := cc h o343 (a0 h)
private def s344 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64803,(S 64840),[2,7],N⟩
private def c344 : Cert := (.k 3 (.k 5 (.k 229 (.k 3 (.b 64826 (.b 64818 (.b 64814 (.q 64811 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 7)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))) (.k 53 (.k 3 (.k 11 (.g 5))))) (.k 3 (.k 241 (.k 13 (.k 3 (.k 5 (.k 23 (.g 3))))))))))))
private theorem o344 : G s344 c344 [] := by decide +kernel
private theorem i344 {m q} (h : Ctx m q) : V h s344 := cc h o344 (a0 h)
private def s345 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64761,(S 64840),[2,7],N⟩
private def c345 : Cert := (.k 3 (.b 64802 (.b 64782 (.b 64772 (.b 64768 (.q 64763 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 5 (.g 3))) (.k 239 (.g 7))) (.k 3 (.k 5 (.k 211 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))))))))) .z) .z))
private theorem o345 : G s345 c345 [s343,s344] := by decide +kernel
private theorem i345 {m q} (h : Ctx m q) : V h s345 := cc h o345 (a1 (i343 h) (a1 (i344 h) (a0 h)))
private def s346 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64671,(S 64840),[2,7],N⟩
private def c346 : Cert := (.k 3 (.k 7 (.k 5 (.k 3 (.b 64760 (.b 64720 .z (.k 61 (.k 59 (.k 3 (.k 13 (.k 7 (.k 3 (.k 19 (.k 5 (.k 3 (.k 41 (.k 101 (.k 3 (.k 5 (.b 64754 (.b 64750 (.q 64747 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.k 73 (.g 13))) (.k 3 (.k 7 (.g 31)))))))))))))))))) .z)))))
private theorem o346 : G s346 c346 [s342,s345] := by decide +kernel
private theorem i346 {m q} (h : Ctx m q) : V h s346 := cc h o346 (a1 (i342 h) (a1 (i345 h) (a0 h)))
private def s347 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64151,(S 64494),[2,7],N⟩
private def c347 : Cert := (.b 64322 (.b 64236 (.b 64194 (.b 64172 .z (.k 3 (.k 5 (.k 29 (.k 3 (.k 13 (.k 7 (.k 3 (.b 64190 (.q 64187 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))))) (.k 3 (.g 23))))))))))) .z) .z) .z)
private theorem o347 : G s347 c347 [s325,s326,s329,s335] := by decide +kernel
private theorem i347 {m q} (h : Ctx m q) : V h s347 := cc h o347 (a1 (i325 h) (a1 (i326 h) (a1 (i329 h) (a1 (i335 h) (a0 h)))))
private def s348 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64871,(S 64892),[2,7],N⟩
private def c348 : Cert := (.b 64882 (.b 64876 (.q 64871 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 29 (.g 3))) (.q 64877 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.q 64879 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)))) (.k 7 (.k 5 (.k 3 (.k 11 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))))))
private theorem o348 : G s348 c348 [] := by decide +kernel
private theorem i348 {m q} (h : Ctx m q) : V h s348 := cc h o348 (a0 h)
private def s349 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64919,(S 64934),[2,7],N⟩
private def c349 : Cert := (.b 64926 (.b 64922 (.q 64919 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))))) (.k 3 (.g 5))) (.b 64930 (.q 64927 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.k 29 (.g 11))))
private theorem o349 : G s349 c349 [] := by decide +kernel
private theorem i349 {m q} (h : Ctx m q) : V h s349 := cc h o349 (a0 h)
private def s350 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64849,(S 64892),[2,7],N⟩
private def c350 : Cert := (.b 64870 (.b 64860 (.b 64854 (.q 64849 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))) (.k 5 (.k 3 (.g 79)))) (.k 37 (.k 3 (.k 5 (.k 11 (.g 3)))))) .z)
private theorem o350 : G s350 c350 [s348] := by decide +kernel
private theorem i350 {m q} (h : Ctx m q) : V h s350 := cc h o350 (a1 (i348 h) (a0 h))
private def s351 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64937,(S 64978),[2,7],N⟩
private def c351 : Cert := (.b 64958 (.b 64948 (.b 64942 (.q 64937 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 7 (.g 3))) (.k 101 (.k 5 (.g 3)))) (.k 107 (.b 64954 (.q 64951 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.k 5 (.g 17))))) (.k 3 (.k 13 (.k 167 (.k 3 (.k 7 (.b 64974 (.q 64969 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 43))) (.k 5 (.g 3)))))))))
private theorem o351 : G s351 c351 [] := by decide +kernel
private theorem i351 {m q} (h : Ctx m q) : V h s351 := cc h o351 (a0 h)
private def s352 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64935,(S 65020),[2,7],N⟩
private def c352 : Cert := (.k 3 (.b 64978 .z (.k 181 (.k 7 (.k 3 (.k 5 (.k 13 (.k 3 (.k 17 (.k 103 (.k 3 (.b 65008 (.b 65002 (.q 64997 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 11 (.g 3))) (.q 65003 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 5 (.g 3)))) (.k 7 (.b 65016 (.q 65011 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 5))) (.k 79 (.g 3))))))))))))))))
private theorem o352 : G s352 c352 [s351] := by decide +kernel
private theorem i352 {m q} (h : Ctx m q) : V h s352 := cc h o352 (a1 (i351 h) (a0 h))
private def s353 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65027,(S 65048),[2,7],N⟩
private def c353 : Cert := (.b 65038 (.b 65032 (.q 65027 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.q 65029 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3))) (.q 65033 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 5 (.g 3)))) (.k 13 (.k 193 (.k 3 (.k 5 (.g 29))))))
private theorem o353 : G s353 c353 [] := by decide +kernel
private theorem i353 {m q} (h : Ctx m q) : V h s353 := cc h o353 (a0 h)
private def s354 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65071,(S 65090),[2,7],N⟩
private def c354 : Cert := (.b 65080 (.b 65076 (.q 65071 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 5))) (.k 59 (.g 3))) (.k 151 (.k 37 (.k 3 (.k 11 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))))))
private theorem o354 : G s354 c354 [] := by decide +kernel
private theorem i354 {m q} (h : Ctx m q) : V h s354 := cc h o354 (a0 h)
private def s355 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65027,(S 65068),[2,7],N⟩
private def c355 : Cert := (.b 65048 .z (.k 3 (.k 7 (.b 65060 (.b 65056 (.q 65053 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.k 67 (.g 17))) (.k 3 (.q 65063 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 5 (.g 3))))))))
private theorem o355 : G s355 c355 [s353] := by decide +kernel
private theorem i355 {m q} (h : Ctx m q) : V h s355 := cc h o355 (a1 (i353 h) (a0 h))
private def s356 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65111,(S 65132),[2,7],N⟩
private def c356 : Cert := (.b 65122 (.b 65116 (.q 65111 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 19 (.g 3))) (.k 13 (.q 65119 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)))) (.b 65128 (.q 65123 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 5 (.g 3))) (.q 65129 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 11))))
private theorem o356 : G s356 c356 [] := by decide +kernel
private theorem i356 {m q} (h : Ctx m q) : V h s356 := cc h o356 (a0 h)
private def s357 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65167,(S 65180),[2,7],N⟩
private def c357 : Cert := (.b 65174 (.b 65170 (.q 65167 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3)) (.q 65171 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))) (.k 3 (.k 7 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l)))))))))
private theorem o357 : G s357 c357 [] := by decide +kernel
private theorem i357 {m q} (h : Ctx m q) : V h s357 := cc h o357 (a0 h)
private def s358 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65111,(S 65192),[2,7],N⟩
private def c358 : Cert := (.b 65152 (.b 65132 .z (.k 3 (.k 5 (.k 53 (.k 3 (.b 65146 (.q 65141 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 13 (.g 3))) (.q 65147 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 7 (.g 3))))))))) (.k 11 (.k 5 (.k 3 (.k 23 (.k 17 (.k 3 (.k 5 (.b 65180 .z (.k 3 (.b 65188 (.q 65183 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 5 (.g 3))) (.k 19 (.g 7)))))))))))))
private theorem o358 : G s358 c358 [s356,s357] := by decide +kernel
private theorem i358 {m q} (h : Ctx m q) : V h s358 := cc h o358 (a1 (i356 h) (a1 (i357 h) (a0 h)))
private def s359 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65021,(S 65192),[2,7],N⟩
private def c359 : Cert := (.k 11 (.k 7 (.k 3 (.b 65110 (.b 65068 .z (.k 31 (.b 65090 .z (.k 3 (.k 7 (.k 5 (.k 3 (.b 65104 (.q 65099 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.q 65101 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.g 3))) (.k 5 (.k 7 (.g 3))))))))))) .z))))
private theorem o359 : G s359 c359 [s355,s354,s358] := by decide +kernel
private theorem i359 {m q} (h : Ctx m q) : V h s359 := cc h o359 (a1 (i355 h) (a1 (i354 h) (a1 (i358 h) (a0 h))))
private def s360 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65245,(S 65286),[2,7],N⟩
private def c360 : Cert := (.k 5 (.k 3 (.k 71 (.k 23 (.k 3 (.k 5 (.b 65272 (.b 65264 (.b 65260 (.q 65257 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) .l)))))) (.g 3)) (.k 7 (.g 11))) (.k 3 (.q 65267 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) .l)))))) (.q 65269 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) .l)))))) (.g 3))))) (.k 13 (.k 5 (.k 3 (.k 29 (.k 97 (.k 3 (.g 5))))))))))))))
private theorem o360 : G s360 c360 [] := by decide +kernel
private theorem i360 {m q} (h : Ctx m q) : V h s360 := cc h o360 (a0 h)
private def s361 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65309,(S 65328),[2,7],N⟩
private def c361 : Cert := (.b 65318 (.b 65314 (.q 65309 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) .l)))))) (.k 241 (.g 3))) (.k 5 (.g 7))) (.k 3 (.k 83 (.q 65323 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) .l)))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) .l))))))))))))
private theorem o361 : G s361 c361 [] := by decide +kernel
private theorem i361 {m q} (h : Ctx m q) : V h s361 := cc h o361 (a0 h)
private def s362 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65329,(S 65370),[2,7],N⟩
private def c362 : Cert := (.k 11 (.k 3 (.k 79 (.k 5 (.k 3 (.k 223 (.k 19 (.k 3 (.k 5 (.k 101 (.k 3 (.k 11 (.b 65362 (.b 65358 (.q 65353 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) .l)))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) .l))))))))) (.k 7 (.g 3))) (.k 163 (.k 5 (.k 3 (.g 131)))))))))))))))))
private theorem o362 : G s362 c362 [] := by decide +kernel
private theorem i362 {m q} (h : Ctx m q) : V h s362 := cc h o362 (a0 h)
private def s363 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65203,(S 65286),[2,7],N⟩
private def c363 : Cert := (.b 65244 (.b 65224 (.b 65214 (.b 65208 (.q 65203 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 197))) (.k 61 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))))))) (.k 5 (.k 3 (.k 7 (.k 13 (.g 3)))))) (.k 5 (.k 19 (.k 3 (.k 37 (.k 7 (.k 3 (.k 89 (.q 65239 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) .l)))))) (.k 3 (.g 53))))))))))) .z)
private theorem o363 : G s363 c363 [s360] := by decide +kernel
private theorem i363 {m q} (h : Ctx m q) : V h s363 := cc h o363 (a1 (i360 h) (a0 h))
private def s364 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65393,(S 65412),[2,7],N⟩
private def c364 : Cert := (.b 65402 (.b 65398 (.q 65393 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) .l)))))) (.k 5 (.g 3))) (.k 17 (.g 7))) (.k 3 (.k 5 (.q 65407 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 65407 (.u 65407) (.k 3 (.k 149 (.x 5 (.x 3 (.f 3 1871 F) .l) .l)))))))))) (.k 3 (.g 149))))))
private theorem o364 : G s364 c364 [] := by decide +kernel
private theorem i364 {m q} (h : Ctx m q) : V h s364 := cc h o364 (a0 h)
private def s365 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65419,(S 65424),[2,7],N⟩
private def c365 : Cert := (.q 65419 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 65419 (.u 65419) (.x 65419 (.d 65419 3 7) (.x 65419 (.u 65419) (.k 3 (.x 5 (.x 3 .t .l) .l))))))))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 65423 (.u 65423) (.x 65423 (.d 65423 3 2161) (.x 65423 (.u 65423) (.k 5 (.k 3 (.k 7 (.k 59 (.k 3 (.k 5 (.x 5 (.x 3 .t .l) .l)))))))))))))))))))
private theorem o365 : G s365 c365 [] := by decide +kernel
private theorem i365 {m q} (h : Ctx m q) : V h s365 := cc h o365 (a0 h)
private def s366 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩,⟨65447,1,F⟩],65449,N,[2,7],N⟩
private def c366 : Cert := (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 65447 (.u 65447) (.x 65447 (.d 65447 3 7) (.x 65447 (.u 65447) (.x 5 (.x 3 .t (.x 3 (.u 3) (.x 17 .t (.x 17 (.u 17) (.x 17 (.d 17 3 307) (.x 17 (.d 17 5 88741) (.x 3 .t (.x 3 (.u 3) .l)))))))) .l))))))))))
private theorem o366 : G s366 c366 [] := by decide +kernel
private theorem i366 {m q} (h : Ctx m q) : V h s366 := cc h o366 (a0 h)
private def s367 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65437,(S 65446),[2,7],N⟩
private def c367 : Cert := (.b 65442 (.q 65437 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 65437 (.d 65437 2 32719) (.x 65437 (.d 65437 3 8191) (.x 65437 (.u 65437) (.k 3 (.k 31 (.k 7 (.k 3 (.x 5 (.x 3 .t (.x 3 (.u 3) (.x 17 (.x 3 .t (.x 3 (.u 3) .l)) .l))) .l)))))))))))))) (.k 3 (.g 31))) (.k 7 (.g 3)))
private theorem o367 : G s367 c367 [] := by decide +kernel
private theorem i367 {m q} (h : Ctx m q) : V h s367 := cc h o367 (a0 h)
private def s368 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65435,(S 65454),[2,7],N⟩
private def c368 : Cert := (.k 5 (.b 65446 .z (.b 65450 (.q 65447 .z (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 65449 (.d 65449 2 7) (.k 3 (.k 29 (.k 5 (.k 3 (.k 67 (.k 11 (.k 3 (.k 5 (.k 17 (.k 3 (.k 7 (.k 233 (.k 3 (.k 41 (.x 5 .t .l)))))))))))))))))))))))) (.k 3 (.g 29)))))
private theorem o368 : G s368 c368 [s367,s366] := by decide +kernel
private theorem i368 {m q} (h : Ctx m q) : V h s368 := cc h o368 (a1 (i367 h) (a1 (i366 h) (a0 h)))
private def s369 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65371,(S 65412),[2,7],N⟩
private def c369 : Cert := (.b 65392 (.b 65382 (.b 65376 (.q 65371 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) .l)))))) (.k 3 (.g 5))) (.k 13 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) .l)))))))))) (.k 151 (.k 3 (.k 7 (.k 23 (.g 3)))))) .z)
private theorem o369 : G s369 c369 [s364] := by decide +kernel
private theorem i369 {m q} (h : Ctx m q) : V h s369 := cc h o369 (a1 (i364 h) (a0 h))
private def s370 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65495,(S 65508),[2,7],N⟩
private def c370 : Cert := (.k 5 (.b 65502 (.q 65497 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 65497 (.d 65497 2 32749) (.x 65497 (.d 65497 3 13) (.x 65497 (.u 65497) (.k 3 (.k 17 (.k 31 (.k 3 (.k 13 (.k 109 (.k 3 (.k 7 (.k 5 (.k 3 (.x 5 .t (.x 5 (.u 5) (.x 3 (.f 3 1871 F) .l)))))))))))))))))))))) (.k 3 (.g 17))) (.k 31 (.k 3 (.g 13)))))
private theorem o370 : G s370 c370 [] := by decide +kernel
private theorem i370 {m q} (h : Ctx m q) : V h s370 := cc h o370 (a0 h)
private def s371 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65521,(S 65524),[2,7,65519],N⟩
private def c371 : Cert := (.q 65521 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 65521 (.d 65521 2 181) (.k 3 (.k 5 (.k 7 (.k 3 (.k 19 (.k 13 (.k 3 (.x 5 .t (.x 5 (.u 5) (.x 3 .t (.x 3 (.u 3) (.x 17 (.x 3 (.f 3 1597 F) (.x 3 (.u 3) .l)) .l))))))))))))))))))) (.g 3))
private theorem o371 : G s371 c371 [] := by decide +kernel
private theorem i371 {m q} (h : Ctx m q) : V h s371 := cc h o371 (a0 h)
private def s372 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65509,(S 65536),[2,7],N⟩
private def c372 : Cert := (.k 109 (.k 3 (.k 7 (.k 5 (.k 3 (.b 65528 (.b 65524 (.q 65519 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 65519 (.u 65519) (.x 65519 (.d 65519 3 19) (.x 65519 (.u 65519) (.x 5 .t (.x 5 (.u 5) (.x 3 .t (.x 3 (.u 3) (.x 17 (.x 3 (.f 3 1597 F) .l) .l)))))))))))))) .z) (.k 5 (.g 7))) (.k 3 (.k 19 (.k 13 (.g 3))))))))))
private theorem o372 : G s372 c372 [s371] := by decide +kernel
private theorem i372 {m q} (h : Ctx m q) : V h s372 := cc h o372 (a1 (i371 h) (a0 h))
private def s373 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65455,(S 65536),[2,7],N⟩
private def c373 : Cert := (.k 5 (.k 3 (.k 67 (.k 11 (.k 3 (.k 5 (.k 17 (.k 3 (.k 7 (.k 233 (.k 3 (.k 41 (.b 65508 (.b 65494 (.b 65486 (.b 65482 (.q 65479 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 65479 (.u 65479) (.x 65479 (.d 65479 3 37) (.x 65479 (.u 65479) (.k 3 (.k 11 (.k 5 (.k 3 (.k 43 (.k 79 (.k 3 (.k 5 (.x 5 .t (.x 5 (.u 5) .l))))))))))))))))))) (.g 3)) (.k 11 (.g 5))) (.k 3 (.k 43 (.k 79 (.g 3))))) .z) .z)))))))))))))
private theorem o373 : G s373 c373 [s370,s372] := by decide +kernel
private theorem i373 {m q} (h : Ctx m q) : V h s373 := cc h o373 (a1 (i370 h) (a1 (i372 h) (a0 h)))
private def s374 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65203,(S 65370),[2,7],N⟩
private def c374 : Cert := (.b 65286 .z (.b 65328 (.b 65308 (.b 65298 (.b 65292 (.q 65287 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) .l)))))) (.k 3 (.g 109))) (.q 65293 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) .l)))))) (.k 3 (.g 17)))) (.k 13 (.k 3 (.k 7 (.k 5 (.g 3)))))) .z) .z))
private theorem o374 : G s374 c374 [s363,s361,s362] := by decide +kernel
private theorem i374 {m q} (h : Ctx m q) : V h s374 := cc h o374 (a1 (i363 h) (a1 (i361 h) (a1 (i362 h) (a0 h))))
private def s375 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],65193,(S 65536),[2,7],N⟩
private def c375 : Cert := (.k 3 (.k 5 (.k 11 (.k 3 (.k 113 (.b 65370 .z (.b 65454 (.b 65412 .z (.b 65434 (.b 65424 (.b 65418 (.q 65413 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 65413 (.d 65413 2 32707) (.x 65413 (.d 65413 3 97) (.x 65413 (.u 65413) (.k 3 (.k 11 (.x 5 (.x 3 (.f 3 1871 F) .l) .l)))))))))))) (.k 3 (.g 11))) .z) (.k 5 (.k 3 (.k 7 (.k 59 (.g 3)))))) .z)) .z)))))))
private theorem o375 : G s375 c375 [s374,s369,s365,s368,s373] := by decide +kernel
private theorem i375 {m q} (h : Ctx m q) : V h s375 := cc h o375 (a1 (i374 h) (a1 (i369 h) (a1 (i365 h) (a1 (i368 h) (a1 (i373 h) (a0 h))))))
private def s376 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64841,(S 65536),[2,7],N⟩
private def c376 : Cert := (.k 7 (.k 61 (.k 3 (.k 19 (.b 65192 (.b 65020 (.b 64934 (.b 64892 .z (.k 3 (.k 5 (.k 7 (.k 3 (.b 64918 (.b 64910 (.b 64906 (.q 64901 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 41 (.g 3))) (.k 47 (.g 13))) (.k 3 (.k 139 (.k 5 (.g 3))))) .z)))))) .z) .z) .z)))))
private theorem o376 : G s376 c376 [s350,s349,s352,s359,s375] := by decide +kernel
private theorem i376 {m q} (h : Ctx m q) : V h s376 := cc h o376 (a1 (i350 h) (a1 (i349 h) (a1 (i352 h) (a1 (i359 h) (a1 (i375 h) (a0 h))))))
private def s377 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],64149,(S 65536),[2,7],N⟩
private def c377 : Cert := (.k 3 (.b 64840 (.b 64494 .z (.k 5 (.k 3 (.b 64670 (.b 64584 .z (.k 5 (.k 3 (.k 7 (.b 64630 .z (.k 7 (.b 64652 (.b 64642 (.b 64638 (.q 64633 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 3 (.g 109))) (.k 37 (.g 3))) (.k 127 (.k 5 (.k 3 (.k 13 (.g 17)))))) .z))))))) .z)))) .z))
private theorem o377 : G s377 c377 [s347,s340,s339,s338,s346,s376] := by decide +kernel
private theorem i377 {m q} (h : Ctx m q) : V h s377 := cc h o377 (a1 (i347 h) (a1 (i340 h) (a1 (i339 h) (a1 (i338 h) (a1 (i346 h) (a1 (i376 h) (a0 h)))))))
private def s378 : State := ⟨[⟨3,12,F⟩,⟨5,10,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],62777,(S 65536),[2,7],N⟩
private def c378 : Cert := (.k 11 (.k 67 (.k 3 (.k 7 (.k 5 (.k 3 (.k 37 (.b 64148 (.b 63466 .z (.b 63806 .z (.k 3 (.b 63978 (.b 63894 .z (.k 5 (.k 3 (.k 11 (.b 63940 (.b 63920 .z (.k 3 (.k 97 (.k 5 (.k 3 (.b 63934 (.q 63929 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 17 (.d 17 5 88741) .l))))) (.k 7 (.g 3))) (.k 5 (.k 17 (.g 3))))))))) .z))))) .z)))) .z))))))))
private theorem o378 : G s378 c378 [s324,s323,s317,s315,s316,s322,s377] := by decide +kernel
private theorem i378 {m q} (h : Ctx m q) : V h s378 := cc h o378 (a1 (i324 h) (a1 (i323 h) (a1 (i317 h) (a1 (i315 h) (a1 (i316 h) (a1 (i322 h) (a1 (i377 h) (a0 h))))))))
private def s379 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨257,10,F⟩],16515,(S 65536),[2,7],N⟩
private def c379 : Cert := (.k 3 (.k 83 (.b 32902 .a (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.k 13 (.k 5 (.k 3 (.b 46440 .a (.b 55168 .a (.k 43 (.b 60130 .a (.k 157 (.b 62776 (.b 61440 (.b 60782 (.b 60456 .z (.b 60620 (.b 60538 .z (.b 60580 (.b 60560 (.b 60550 (.b 60544 (.q 60539 (.x 3 (.d 3 13 797161) .l) (.k 13 (.g 3))) (.k 5 (.k 191 (.g 3)))) (.k 151 (.k 19 (.k 3 (.k 7 (.g 23)))))) (.k 3 (.k 71 (.k 5 (.k 3 (.k 37 (.k 7 (.k 3 (.k 5 (.k 11 (.g 3))))))))))) .z)) .z)) .z) .z) .z))))))))))))))))
private theorem o379 : G s379 c379 [s233,s228,s227,s232,s244,s277,s378] := by decide +kernel
private theorem i379 {m q} (h : Ctx m q) : V h s379 := cc h o379 (a1 (i233 h) (a1 (i228 h) (a1 (i227 h) (a1 (i232 h) (a1 (i244 h) (a1 (i277 h) (a1 (i378 h) (a0 h))))))))
private def s380 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],8535,(S 8548),[2,7],N⟩
private def c380 : Cert := (.k 3 (.b 8542 (.q 8537 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 8539 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.q 8543 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3)))))
private theorem o380 : G s380 c380 [] := by decide +kernel
private theorem i380 {m q} (h : Ctx m q) : V h s380 := cc h o380 (a0 h)
private def s381 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],8549,(S 8574),[2,7],N⟩
private def c381 : Cert := (.k 83 (.k 17 (.k 3 (.k 5 (.k 43 (.k 3 (.k 7 (.b 8568 (.q 8563 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 13))) (.k 11 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))))))
private theorem o381 : G s381 c381 [] := by decide +kernel
private theorem i381 {m q} (h : Ctx m q) : V h s381 := cc h o381 (a0 h)
private def s382 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],8467,(S 8520),[2,7],N⟩
private def c382 : Cert := (.b 8494 (.b 8480 (.b 8474 (.b 8470 (.q 8467 (.x 3 (.d 3 13 797161) .l) (.g 3)) (.k 43 (.g 37))) (.k 3 (.k 7 (.g 61)))) (.k 3 (.k 17 (.k 5 (.k 3 (.k 13 (.k 7 (.g 3)))))))) (.k 5 (.k 29 (.k 3 (.b 8510 (.b 8506 (.q 8501 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 11 (.g 3))) (.k 47 (.g 67))) (.k 3 (.b 8516 (.q 8513 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5)) (.k 3 (.g 7)))))))))
private theorem o382 : G s382 c382 [] := by decide +kernel
private theorem i382 {m q} (h : Ctx m q) : V h s382 := cc h o382 (a0 h)
private def s383 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],8463,(S 8574),[2,7],N⟩
private def c383 : Cert := (.k 3 (.k 5 (.b 8520 .z (.b 8548 (.b 8534 (.b 8528 (.b 8524 (.q 8521 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.k 19 (.g 7)))) .z) .z))))
private theorem o383 : G s383 c383 [s382,s380,s381] := by decide +kernel
private theorem i383 {m q} (h : Ctx m q) : V h s383 := cc h o383 (a1 (i382 h) (a1 (i380 h) (a1 (i381 h) (a0 h))))
private def s384 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],8581,(S 8610),[2,7],N⟩
private def c384 : Cert := (.b 8596 (.b 8588 (.b 8584 (.q 8581 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 5 (.g 31))) (.k 3 (.k 11 (.k 13 (.g 3))))) (.b 8604 (.b 8600 (.q 8597 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.g 7))) (.k 5 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))
private theorem o384 : G s384 c384 [] := by decide +kernel
private theorem i384 {m q} (h : Ctx m q) : V h s384 := cc h o384 (a0 h)
private def s385 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],8689,(S 8700),[2,7],N⟩
private def c385 : Cert := (.b 8694 (.q 8689 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 5 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))
private theorem o385 : G s385 c385 [] := by decide +kernel
private theorem i385 {m q} (h : Ctx m q) : V h s385 := cc h o385 (a0 h)
private def s386 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],8641,(S 8670),[2,7],N⟩
private def c386 : Cert := (.b 8656 (.b 8648 (.b 8644 (.q 8641 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.k 41 (.k 17 (.g 3))))) (.k 11 (.k 7 (.k 3 (.b 8666 (.q 8663 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))
private theorem o386 : G s386 c386 [] := by decide +kernel
private theorem i386 {m q} (h : Ctx m q) : V h s386 := cc h o386 (a0 h)
private def s387 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],8581,(S 8640),[2,7],N⟩
private def c387 : Cert := (.b 8610 .z (.k 79 (.k 3 (.k 5 (.k 7 (.k 3 (.k 37 (.b 8632 (.b 8628 (.q 8623 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.q 8629 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 89 (.k 5 (.k 3 (.g 53))))))))))))
private theorem o387 : G s387 c387 [s384] := by decide +kernel
private theorem i387 {m q} (h : Ctx m q) : V h s387 := cc h o387 (a1 (i384 h) (a0 h))
private def s388 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],8737,(S 8750),[2,7],N⟩
private def c388 : Cert := (.b 8744 (.b 8740 (.q 8737 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.q 8741 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 7))) (.k 3 (.q 8747 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 13))))
private theorem o388 : G s388 c388 [] := by decide +kernel
private theorem i388 {m q} (h : Ctx m q) : V h s388 := cc h o388 (a0 h)
private def s389 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],8707,(S 8736),[2,7],N⟩
private def c389 : Cert := (.b 8722 (.b 8714 (.b 8710 (.q 8707 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 31 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.k 23 (.q 8719 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))))) (.k 11 (.k 5 (.k 3 (.k 7 (.q 8731 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))))))))
private theorem o389 : G s389 c389 [] := by decide +kernel
private theorem i389 {m q} (h : Ctx m q) : V h s389 := cc h o389 (a0 h)
private def s390 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],8801,(S 8822),[2,7],N⟩
private def c390 : Cert := (.k 13 (.b 8812 (.b 8808 (.q 8803 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 23 (.g 3))) (.k 7 (.k 5 (.k 3 (.q 8819 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))
private theorem o390 : G s390 c390 [] := by decide +kernel
private theorem i390 {m q} (h : Ctx m q) : V h s390 := cc h o390 (a0 h)
private def s391 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],8765,(S 8822),[2,7],N⟩
private def c391 : Cert := (.k 5 (.k 11 (.k 3 (.k 7 (.k 31 (.k 3 (.k 67 (.b 8800 (.b 8790 (.b 8784 (.q 8779 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 5 (.k 3 (.g 11)))) (.k 59 (.k 3 (.k 5 (.k 19 (.g 3)))))) .z))))))))
private theorem o391 : G s391 c391 [s390] := by decide +kernel
private theorem i391 {m q} (h : Ctx m q) : V h s391 := cc h o391 (a1 (i390 h) (a0 h))
private def s392 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],8701,(S 8822),[2,7],N⟩
private def c392 : Cert := (.k 7 (.k 3 (.k 5 (.b 8764 (.b 8736 .z (.b 8750 .z (.k 3 (.b 8758 (.q 8753 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.k 19 (.q 8761 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))))))) .z))))
private theorem o392 : G s392 c392 [s389,s388,s391] := by decide +kernel
private theorem i392 {m q} (h : Ctx m q) : V h s392 := cc h o392 (a1 (i389 h) (a1 (i388 h) (a1 (i391 h) (a0 h))))
private def s393 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],8831,(S 8860),[2,7],N⟩
private def c393 : Cert := (.b 8846 (.b 8838 (.b 8834 (.q 8831 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 11)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.b 8842 (.q 8839 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 37 (.g 5)))) (.k 3 (.b 8854 (.q 8849 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 53 (.g 3))) (.k 5 (.k 17 (.g 3))))))
private theorem o393 : G s393 c393 [] := by decide +kernel
private theorem i393 {m q} (h : Ctx m q) : V h s393 := cc h o393 (a0 h)
private def s394 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],8921,(S 8948),[2,7],N⟩
private def c394 : Cert := (.k 11 (.b 8936 (.b 8930 (.b 8926 (.q 8923 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 79 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.q 8933 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5)))) (.k 3 (.k 7 (.b 8944 (.q 8941 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 5 (.g 23)))))))
private theorem o394 : G s394 c394 [] := by decide +kernel
private theorem i394 {m q} (h : Ctx m q) : V h s394 := cc h o394 (a0 h)
private def s395 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],8831,(S 8890),[2,7],N⟩
private def c395 : Cert := (.b 8860 .z (.b 8876 (.b 8868 (.b 8864 (.q 8861 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 7 (.k 3 (.k 19 (.g 5))))) (.k 3 (.k 13 (.k 83 (.k 3 (.k 5 (.q 8887 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)))))))))
private theorem o395 : G s395 c395 [s393] := by decide +kernel
private theorem i395 {m q} (h : Ctx m q) : V h s395 := cc h o395 (a1 (i393 h) (a0 h))
private def s396 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],8951,(S 8980),[2,7],N⟩
private def c396 : Cert := (.b 8966 (.b 8958 (.b 8954 (.q 8951 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 7)) (.k 3 (.g 13))) (.k 17 (.k 3 (.q 8963 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5))))) (.k 3 (.b 8974 (.q 8969 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 8971 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 5 (.k 47 (.g 3))))))
private theorem o396 : G s396 c396 [] := by decide +kernel
private theorem i396 {m q} (h : Ctx m q) : V h s396 := cc h o396 (a0 h)
private def s397 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9041,(S 9054),[2,7],N⟩
private def c397 : Cert := (.b 9048 (.b 9044 (.q 9041 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.g 83))) (.q 9049 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 11))))
private theorem o397 : G s397 c397 [] := by decide +kernel
private theorem i397 {m q} (h : Ctx m q) : V h s397 := cc h o397 (a0 h)
private def s398 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9011,(S 9040),[2,7],N⟩
private def c398 : Cert := (.b 9026 (.b 9018 (.b 9014 (.q 9011 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.g 71))) (.k 29 (.k 3 (.k 7 (.g 5))))) (.k 3 (.b 9034 (.q 9029 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 11 (.g 3))) (.k 5 (.k 7 (.g 3))))))
private theorem o398 : G s398 c398 [] := by decide +kernel
private theorem i398 {m q} (h : Ctx m q) : V h s398 := cc h o398 (a0 h)
private def s399 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],8951,(S 9010),[2,7],N⟩
private def c399 : Cert := (.b 8980 .z (.k 7 (.k 13 (.k 3 (.k 11 (.k 89 (.k 3 (.k 17 (.k 5 (.k 3 (.b 9004 (.q 8999 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 9001 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 5 (.q 9007 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))))))))))))))
private theorem o399 : G s399 c399 [s396] := by decide +kernel
private theorem i399 {m q} (h : Ctx m q) : V h s399 := cc h o399 (a1 (i396 h) (a0 h))
private def s400 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],8949,(S 9068),[2,7],N⟩
private def c400 : Cert := (.k 3 (.b 9010 .z (.b 9040 .z (.b 9054 .z (.k 5 (.k 3 (.b 9064 (.q 9059 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 13 (.g 3))) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))))
private theorem o400 : G s400 c400 [s399,s398,s397] := by decide +kernel
private theorem i400 {m q} (h : Ctx m q) : V h s400 := cc h o400 (a1 (i399 h) (a1 (i398 h) (a1 (i397 h) (a0 h))))
private def s401 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],8581,(S 8822),[2,7],N⟩
private def c401 : Cert := (.b 8700 (.b 8640 .z (.b 8670 .z (.k 13 (.k 3 (.k 5 (.b 8688 (.b 8682 (.q 8677 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 19 (.k 3 (.g 7)))) .z)))))) .z)
private theorem o401 : G s401 c401 [s387,s386,s385,s392] := by decide +kernel
private theorem i401 {m q} (h : Ctx m q) : V h s401 := cc h o401 (a1 (i387 h) (a1 (i386 h) (a1 (i385 h) (a1 (i392 h) (a0 h)))))
private def s402 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9123,(S 9152),[2,7],N⟩
private def c402 : Cert := (.k 3 (.k 5 (.b 9140 (.b 9134 (.b 9130 (.q 9127 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 23 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.q 9137 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 13)))) (.k 3 (.k 41 (.k 5 (.k 3 (.k 7 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))))
private theorem o402 : G s402 c402 [] := by decide +kernel
private theorem i402 {m q} (h : Ctx m q) : V h s402 := cc h o402 (a0 h)
private def s403 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9157,(S 9184),[2,7],N⟩
private def c403 : Cert := (.b 9170 (.b 9164 (.b 9160 (.q 9157 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.q 9161 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 7))) (.k 3 (.k 89 (.g 53)))) (.k 3 (.b 9178 (.q 9173 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.k 67 (.q 9181 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))))))
private theorem o403 : G s403 c403 [] := by decide +kernel
private theorem i403 {m q} (h : Ctx m q) : V h s403 := cc h o403 (a0 h)
private def s404 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9157,(S 9212),[2,7],N⟩
private def c404 : Cert := (.b 9184 .z (.k 5 (.b 9200 (.b 9194 (.b 9190 (.q 9187 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 7 (.g 29))) (.k 3 (.k 17 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))) (.k 3 (.b 9208 (.q 9203 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.q 9209 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 61)))))))
private theorem o404 : G s404 c404 [s403] := by decide +kernel
private theorem i404 {m q} (h : Ctx m q) : V h s404 := cc h o404 (a1 (i403 h) (a0 h))
private def s405 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9221,(S 9250),[2,7],N⟩
private def c405 : Cert := (.b 9236 (.b 9228 (.b 9224 (.q 9221 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 23)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 11 (.k 3 (.k 7 (.g 5))))) (.k 3 (.b 9244 (.q 9239 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 9241 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 5 (.k 7 (.g 3))))))
private theorem o405 : G s405 c405 [] := by decide +kernel
private theorem i405 {m q} (h : Ctx m q) : V h s405 := cc h o405 (a0 h)
private def s406 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9309,(S 9334),[2,7],N⟩
private def c406 : Cert := (.k 3 (.b 9322 (.b 9316 (.q 9311 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 67 (.g 3))) (.k 7 (.q 9319 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)))) (.b 9328 (.q 9323 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 5 (.g 3))) (.k 19 (.k 7 (.g 3))))))
private theorem o406 : G s406 c406 [] := by decide +kernel
private theorem i406 {m q} (h : Ctx m q) : V h s406 := cc h o406 (a0 h)
private def s407 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9279,(S 9334),[2,7],N⟩
private def c407 : Cert := (.k 3 (.b 9308 (.b 9294 (.b 9288 (.b 9284 (.q 9281 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.g 37))) (.k 7 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))))))) (.k 5 (.k 3 (.k 17 (.k 71 (.k 3 (.k 5 (.g 41)))))))) .z))
private theorem o407 : G s407 c407 [s406] := by decide +kernel
private theorem i407 {m q} (h : Ctx m q) : V h s407 := cc h o407 (a1 (i406 h) (a0 h))
private def s408 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9091,(S 9212),[2,7],N⟩
private def c408 : Cert := (.b 9152 (.b 9122 (.b 9106 (.b 9098 (.b 9094 (.q 9091 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 5 (.g 11))) (.k 3 (.k 19 (.q 9103 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))))) (.k 7 (.b 9116 (.b 9112 (.q 9109 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 13 (.g 5))) (.k 3 (.k 11 (.g 7)))))) .z) (.k 3 (.k 5 .z)))
private theorem o408 : G s408 c408 [s402,s404] := by decide +kernel
private theorem i408 {m q} (h : Ctx m q) : V h s408 := cc h o408 (a1 (i402 h) (a1 (i404 h) (a0 h)))
private def s409 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9337,(S 9352),[2,7],N⟩
private def c409 : Cert := (.b 9344 (.b 9340 (.q 9337 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)) (.q 9341 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l))))))))) (.k 3 (.k 13 (.q 9349 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)))))
private theorem o409 : G s409 c409 [] := by decide +kernel
private theorem i409 {m q} (h : Ctx m q) : V h s409 := cc h o409 (a0 h)
private def s410 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9371,(S 9384),[2,7],N⟩
private def c410 : Cert := (.b 9378 (.b 9374 (.q 9371 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 7)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l))))))))) (.k 83 (.k 3 (.g 11))))
private theorem o410 : G s410 c410 [] := by decide +kernel
private theorem i410 {m q} (h : Ctx m q) : V h s410 := cc h o410 (a0 h)
private def s411 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9403,(S 9416),[2,7],N⟩
private def c411 : Cert := (.b 9410 (.b 9406 (.q 9403 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)) (.k 23 (.g 97))) (.k 3 (.q 9413 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 5))))
private theorem o411 : G s411 c411 [] := by decide +kernel
private theorem i411 {m q} (h : Ctx m q) : V h s411 := cc h o411 (a0 h)
private def s412 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9431,(S 9444),[2,7],N⟩
private def c412 : Cert := (.b 9438 (.b 9434 (.q 9431 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l))))))))) (.q 9439 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 3 (.g 7))))
private theorem o412 : G s412 c412 [] := by decide +kernel
private theorem i412 {m q} (h : Ctx m q) : V h s412 := cc h o412 (a0 h)
private def s413 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9337,(S 9398),[2,7],N⟩
private def c413 : Cert := (.b 9368 (.b 9352 .z (.k 47 (.k 5 (.k 3 (.k 7 (.k 11 (.k 3 (.k 5 (.g 17))))))))) (.k 3 (.b 9384 .z (.k 5 (.k 3 (.k 41 (.b 9394 (.q 9391 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))))))))))))
private theorem o413 : G s413 c413 [s409,s410] := by decide +kernel
private theorem i413 {m q} (h : Ctx m q) : V h s413 := cc h o413 (a1 (i409 h) (a1 (i410 h) (a0 h)))
private def s414 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9461,(S 9476),[2,7],N⟩
private def c414 : Cert := (.b 9468 (.b 9464 (.q 9461 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l))))))))) (.k 17 (.k 3 (.q 9473 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.g 5)))))
private theorem o414 : G s414 c414 [] := by decide +kernel
private theorem i414 {m q} (h : Ctx m q) : V h s414 := cc h o414 (a0 h)
private def s415 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9511,(S 9522),[2,7],N⟩
private def c415 : Cert := (.b 9516 (.q 9511 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) .l)))))))) (.k 3 (.g 5))) (.k 31 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) .l)))))))))))))
private theorem o415 : G s415 c415 [] := by decide +kernel
private theorem i415 {m q} (h : Ctx m q) : V h s415 := cc h o415 (a0 h)
private def s416 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9461,(S 9492),[2,7],N⟩
private def c416 : Cert := (.b 9476 .z (.k 3 (.b 9486 (.b 9482 (.q 9479 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.g 19)) (.k 3 (.g 5))) (.k 53 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l)))))))))))))
private theorem o416 : G s416 c416 [s414] := by decide +kernel
private theorem i416 {m q} (h : Ctx m q) : V h s416 := cc h o416 (a1 (i414 h) (a0 h))
private def s417 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9533,(S 9546),[2,7],N⟩
private def c417 : Cert := (.b 9540 (.b 9536 (.q 9533 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) .l))))))))) (.g 5)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) .l)))))))))))) (.k 7 (.k 3 (.g 5))))
private theorem o417 : G s417 c417 [] := by decide +kernel
private theorem i417 {m q} (h : Ctx m q) : V h s417 := cc h o417 (a0 h)
private def s418 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9525,(S 9582),[2,7],N⟩
private def c418 : Cert := (.k 3 (.k 7 (.k 13 (.k 3 (.b 9558 (.b 9546 .z (.b 9552 (.q 9547 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) .l))))))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) .l)))))))))))) (.k 41 (.k 3 (.g 19))))) (.k 11 (.k 3 (.k 73 (.k 5 (.k 3 (.k 7 (.k 17 (.k 3 (.k 5 (.k 61 (.k 3 (.g 11)))))))))))))))))
private theorem o418 : G s418 c418 [s417] := by decide +kernel
private theorem i418 {m q} (h : Ctx m q) : V h s418 := cc h o418 (a1 (i417 h) (a0 h))
private def s419 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9337,(S 9458),[2,7],N⟩
private def c419 : Cert := (.b 9398 .z (.k 3 (.k 7 (.b 9430 (.b 9416 .z (.k 3 (.b 9424 (.q 9419 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.q 9421 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3))) (.k 5 (.k 11 (.g 3)))))) (.b 9444 .z (.k 5 (.k 3 (.k 11 (.k 13 (.k 3 (.k 5 (.g 7))))))))))))
private theorem o419 : G s419 c419 [s413,s411,s412] := by decide +kernel
private theorem i419 {m q} (h : Ctx m q) : V h s419 := cc h o419 (a1 (i413 h) (a1 (i411 h) (a1 (i412 h) (a0 h))))
private def s420 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9091,(S 9334),[2,7],N⟩
private def c420 : Cert := (.b 9212 .z (.k 3 (.k 5 (.k 13 (.k 3 (.b 9278 (.b 9250 .z (.k 11 (.k 19 (.k 3 (.b 9268 (.b 9262 (.q 9257 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 47 (.g 3))) (.k 59 (.k 5 (.g 3)))) (.k 13 (.k 73 (.k 3 (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))))) .z))))))
private theorem o420 : G s420 c420 [s408,s405,s407] := by decide +kernel
private theorem i420 {m q} (h : Ctx m q) : V h s420 := cc h o420 (a1 (i408 h) (a1 (i405 h) (a1 (i407 h) (a0 h))))
private def s421 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],9069,(S 9582),[2,7],N⟩
private def c421 : Cert := (.k 3 (.k 47 (.k 43 (.k 3 (.k 29 (.k 7 (.k 3 (.k 31 (.k 5 (.k 3 (.k 61 (.b 9334 .z (.k 5 (.b 9458 .z (.k 3 (.b 9522 (.b 9492 .z (.k 11 (.k 3 (.b 9510 (.b 9504 (.b 9500 (.q 9497 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.g 7)) (.k 3 (.g 13))) (.k 5 (.k 3 (.g 37)))) .z)))) (.k 89 .z)))))))))))))))))
private theorem o421 : G s421 c421 [s420,s419,s416,s415,s418] := by decide +kernel
private theorem i421 {m q} (h : Ctx m q) : V h s421 := cc h o421 (a1 (i420 h) (a1 (i419 h) (a1 (i416 h) (a1 (i415 h) (a1 (i418 h) (a0 h))))))
private def s422 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨263,4,F⟩],7673,(S 8574),[2,7],N⟩
private def c422 : Cert := (.b 8110 .a (.b 8340 .a (.k 19 (.k 3 (.k 5 (.k 17 (.k 3 (.k 7 (.b 8462 (.b 8408 .a (.k 3 (.k 13 (.k 47 (.k 3 (.k 19 (.b 8440 (.b 8430 .a (.b 8436 .a (.k 11 (.g 3)))) (.k 23 (.b 8452 (.b 8448 (.q 8443 (.x 3 (.d 3 13 797161) .l) (.k 3 (.n (.x 3 (.d 3 13 797161) .l)))) (.k 7 (.g 3))) (.k 79 (.k 5 (.k 3 (.k 11 (.n (.x 3 (.d 3 13 797161) .l))))))))))))))) .z)))))))))
private theorem o422 : G s422 c422 [s383] := by decide +kernel
private theorem i422 {m q} (h : Ctx m q) : V h s422 := cc h o422 (a1 (i383 h) (a0 h))
private def s423 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,2,F⟩,⟨263,4,F⟩],1607,(S 9582),[2,7],N⟩
private def c423 : Cert := (.x 17 (.d 17 3 307) (.x 17 (.u 17) (.b 3924 .a (.k 5 (.k 3 (.b 6136 .a (.k 17 (.k 7 (.k 3 (.b 7672 .a (.b 8574 .z (.k 5 (.k 3 (.k 23 (.b 9068 (.b 8822 .z (.k 3 (.k 5 (.k 7 (.k 3 (.b 8948 (.b 8890 .z (.k 17 (.b 8920 (.b 8906 (.b 8900 (.b 8896 (.q 8893 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 7 (.g 11))) (.k 3 (.k 29 (.g 5)))) (.k 3 (.k 59 (.k 7 (.k 3 (.k 5 (.k 37 (.g 3)))))))) .z))) .z)))))) .z)))))))))))))))
private theorem o423 : G s423 c423 [s422,s401,s395,s394,s400,s421] := by decide +kernel
private theorem i423 {m q} (h : Ctx m q) : V h s423 := cc h o423 (a1 (i422 h) (a1 (i401 h) (a1 (i395 h) (a1 (i394 h) (a1 (i400 h) (a1 (i421 h) (a0 h)))))))
private def s424 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,2,F⟩],257,(S 260),[2,7],N⟩
private def c424 : Cert := (.q 257 (.x 257 (.d 257 2 43) (.x 257 (.d 257 3 61) (.x 257 (.u 257) (.x 257 (.d 257 5 11) (.x 257 (.d 257 2 43) (.x 257 (.d 257 7 29) (.x 257 (.u 257) (.x 257 (.d 257 3 61) (.x 257 (.d 257 2 43) (.k 7 (.k 3 (.b 65536 (.b 4152 (.b 1044 .a (.x 17 (.d 17 3 307) (.x 17 (.u 17) (.k 5 (.k 3 (.x 3 (.r 3 1093 F .l) .a)))))) (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 17 (.d 17 3 307) (.x 17 (.u 17) (.b 16498 .a (.k 7 (.k 29 (.k 3 (.k 5 (.k 17 (.k 3 (.k 11 (.k 7 .z)))))))))))))))))) .t)))))))))))) (.g 7))
private theorem o424 : G s424 c424 [s379] := by decide +kernel
private theorem i424 {m q} (h : Ctx m q) : V h s424 := cc h o424 (a1 (i379 h) (a0 h))
private def s425 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,2,F⟩],239,(S 252),[2,7],N⟩
private def c425 : Cert := (.b 246 (.b 242 (.q 239 (.x 239 (.u 239) (.x 239 (.d 239 3 19) (.x 239 (.u 239) (.x 3 (.r 3 1093 F .l) (.x 3 (.u 3) .l))))) (.n (.x 241 (.d 241 2 11) (.k 3 (.k 5 (.k 13 (.k 3 (.x 3 (.r 3 1093 F .l) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l)))))))))) (.k 3 (.g 5))) (.k 13 (.k 3 (.n (.x 251 (.u 251) (.x 251 (.d 251 3 43) (.x 251 (.u 251) (.x 251 (.d 251 5 11) (.x 251 (.u 251) (.k 11 (.k 3 (.x 3 (.r 3 1093 F .l) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 17 (.r 17 307 F .l) .l))))))))))))))))))
private theorem o425 : G s425 c425 [] := by decide +kernel
private theorem i425 {m q} (h : Ctx m q) : V h s425 := cc h o425 (a0 h)
private def s426 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4637,(S 4646),[2,7],N⟩
private def c426 : Cert := (.b 4642 (.q 4637 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 4639 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.q 4643 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5)))
private theorem o426 : G s426 c426 [] := by decide +kernel
private theorem i426 {m q} (h : Ctx m q) : V h s426 := cc h o426 (a0 h)
private def s427 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4631,(S 4656),[2,7],N⟩
private def c427 : Cert := (.k 11 (.k 41 (.k 3 (.b 4646 .z (.k 3 (.b 4652 (.q 4649 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.g 5))))))))
private theorem o427 : G s427 c427 [s426] := by decide +kernel
private theorem i427 {m q} (h : Ctx m q) : V h s427 := cc h o427 (a1 (i426 h) (a0 h))
private def s428 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4657,(S 4684),[2,7],N⟩
private def c428 : Cert := (.b 4670 (.b 4664 (.b 4660 (.q 4657 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 59 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.k 13 (.g 7)))) (.k 3 (.b 4678 (.q 4673 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.q 4679 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 31 (.g 3))))))
private theorem o428 : G s428 c428 [] := by decide +kernel
private theorem i428 {m q} (h : Ctx m q) : V h s428 := cc h o428 (a0 h)
private def s429 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4657,(S 4710),[2,7],N⟩
private def c429 : Cert := (.b 4684 .z (.k 5 (.k 43 (.k 3 (.b 4700 (.b 4696 (.q 4691 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 13 (.g 3))) (.k 7 (.g 37))) (.k 3 (.b 4706 (.q 4703 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5)) (.k 3 (.g 17)))))))))
private theorem o429 : G s429 c429 [s428] := by decide +kernel
private theorem i429 {m q} (h : Ctx m q) : V h s429 := cc h o429 (a1 (i428 h) (a0 h))
private def s430 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4721,(S 4746),[2,7],N⟩
private def c430 : Cert := (.b 4734 (.b 4728 (.b 4724 (.q 4721 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.g 29))) (.q 4729 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))) (.k 5 (.k 3 (.k 7 (.k 11 (.k 3 (.g 5)))))))
private theorem o430 : G s430 c430 [] := by decide +kernel
private theorem i430 {m q} (h : Ctx m q) : V h s430 := cc h o430 (a0 h)
private def s431 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4783,(S 4792),[2,7],N⟩
private def c431 : Cert := (.b 4788 (.q 4783 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.q 4789 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)))
private theorem o431 : G s431 c431 [] := by decide +kernel
private theorem i431 {m q} (h : Ctx m q) : V h s431 := cc h o431 (a0 h)
private def s432 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4801,(S 4818),[2,7],N⟩
private def c432 : Cert := (.b 4810 (.b 4806 (.q 4801 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))) (.k 11 (.g 3))) (.k 17 (.q 4813 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))
private theorem o432 : G s432 c432 [] := by decide +kernel
private theorem i432 {m q} (h : Ctx m q) : V h s432 := cc h o432 (a0 h)
private def s433 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4721,(S 4770),[2,7],N⟩
private def c433 : Cert := (.b 4746 .z (.k 47 (.k 3 (.b 4760 (.b 4756 (.q 4751 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 7 (.g 3))) (.k 67 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.k 11 (.k 5 (.k 3 (.g 19)))))))))
private theorem o433 : G s433 c433 [s430] := by decide +kernel
private theorem i433 {m q} (h : Ctx m q) : V h s433 := cc h o433 (a1 (i430 h) (a0 h))
private def s434 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4711,(S 4818),[2,7],N⟩
private def c434 : Cert := (.k 7 (.k 3 (.k 5 (.k 53 (.k 3 (.b 4770 .z (.k 13 (.k 3 (.k 5 (.k 17 (.k 3 (.k 7 (.b 4800 (.b 4792 .z (.b 4796 (.q 4793 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))) .z)))))))))))))
private theorem o434 : G s434 c434 [s433,s431,s432] := by decide +kernel
private theorem i434 {m q} (h : Ctx m q) : V h s434 := cc h o434 (a1 (i433 h) (a1 (i431 h) (a1 (i432 h) (a0 h))))
private def s435 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4859,(S 4886),[2,7],N⟩
private def c435 : Cert := (.k 43 (.b 4874 (.b 4868 (.b 4864 (.q 4861 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)) (.k 5 (.g 31))) (.k 3 (.q 4871 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 11)))) (.k 3 (.b 4882 (.q 4877 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 7 (.g 3))) (.k 19 (.g 5))))))
private theorem o435 : G s435 c435 [] := by decide +kernel
private theorem i435 {m q} (h : Ctx m q) : V h s435 := cc h o435 (a0 h)
private def s436 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4903,(S 4914),[2,7],N⟩
private def c436 : Cert := (.b 4908 (.q 4903 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) .l))))))))) (.k 3 (.g 7))) (.q 4909 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) .l))))))))) (.k 3 (.g 17))))
private theorem o436 : G s436 c436 [] := by decide +kernel
private theorem i436 {m q} (h : Ctx m q) : V h s436 := cc h o436 (a0 h)
private def s437 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4931,(S 4936),[2,7],N⟩
private def c437 : Cert := (.q 4931 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 4931 (.u 4931) (.x 4931 (.d 4931 3 37) (.x 4931 (.u 4931) (.x 269 .t .l)))))))))))))) (.q 4933 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 4933 (.d 4933 2 2467) (.x 4933 (.d 4933 3 127) (.x 4933 (.u 4933) (.k 3 (.x 269 .t .l))))))))))))))) (.g 3)))
private theorem o437 : G s437 c437 [] := by decide +kernel
private theorem i437 {m q} (h : Ctx m q) : V h s437 := cc h o437 (a0 h)
private def s438 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4919,(S 4930),[2,7],N⟩
private def c438 : Cert := (.b 4924 (.q 4919 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 4919 (.u 4919) (.x 4919 (.d 4919 3 907) (.x 4919 (.u 4919) (.k 7 (.k 3 (.k 5 (.k 13 (.k 3 (.x 269 .t .l))))))))))))))))))) (.k 7 (.g 3))) (.k 5 (.k 13 (.g 3))))
private theorem o438 : G s438 c438 [] := by decide +kernel
private theorem i438 {m q} (h : Ctx m q) : V h s438 := cc h o438 (a0 h)
private def s439 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4915,(S 4940),[2,7],N⟩
private def c439 : Cert := (.k 5 (.k 3 (.b 4930 .z (.b 4936 .z (.q 4937 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 4937 (.d 4937 2 823) (.x 4937 (.d 4937 3 7) (.x 4937 (.u 4937) (.k 11 (.k 3 (.x 269 .t .l)))))))))))))))) (.g 11))))))
private theorem o439 : G s439 c439 [s438,s437] := by decide +kernel
private theorem i439 {m q} (h : Ctx m q) : V h s439 := cc h o439 (a1 (i438 h) (a1 (i437 h) (a0 h)))
private def s440 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4943,(S 4950),[2,7],N⟩
private def c440 : Cert := (.b 4946 (.q 4943 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 4943 (.u 4943) (.x 4943 (.d 4943 3 13) (.x 4943 (.u 4943) (.k 5 (.k 3 (.k 7 (.x 269 .t .l))))))))))))))))) (.g 5)) (.k 3 (.g 7)))
private theorem o440 : G s440 c440 [] := by decide +kernel
private theorem i440 {m q} (h : Ctx m q) : V h s440 := cc h o440 (a0 h)
private def s441 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4965,(S 4970),[2,7],N⟩
private def c441 : Cert := (.k 3 (.q 4967 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 4967 (.u 4967) (.x 4967 (.d 4967 3 7) (.x 4967 (.u 4967) (.x 269 .t .l)))))))))))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 4969 (.d 4969 2 7) (.x 4969 (.d 4969 3 13) (.x 4969 (.u 4969) (.k 3 (.x 269 .t .l))))))))))))))))))
private theorem o441 : G s441 c441 [] := by decide +kernel
private theorem i441 {m q} (h : Ctx m q) : V h s441 := cc h o441 (a0 h)
private def s442 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4943,(S 4956),[2,7],N⟩
private def c442 : Cert := (.b 4950 .z (.q 4951 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 4951 (.u 4951) (.x 4951 (.d 4951 3 7) (.x 4951 (.u 4951) (.k 3 (.k 5 (.x 269 .t .l)))))))))))))))) (.k 3 (.g 5))))
private theorem o442 : G s442 c442 [s440] := by decide +kernel
private theorem i442 {m q} (h : Ctx m q) : V h s442 := cc h o442 (a1 (i440 h) (a0 h))
private def s443 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4987,(S 4992),[2,7],N⟩
private def c443 : Cert := (.q 4987 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 4987 (.u 4987) (.x 4987 (.d 4987 3 67) (.x 4987 (.u 4987) (.k 3 (.k 7 (.x 269 .t .l)))))))))))))))) (.k 3 (.g 7)))
private theorem o443 : G s443 c443 [] := by decide +kernel
private theorem i443 {m q} (h : Ctx m q) : V h s443 := cc h o443 (a0 h)
private def s444 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4973,(S 4984),[2,7],N⟩
private def c444 : Cert := (.b 4978 (.q 4973 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 4973 (.d 4973 2 829) (.k 5 (.k 3 (.k 13 (.k 17 (.k 3 (.k 5 (.x 269 .t .l)))))))))))))))))) (.k 5 (.g 3))) (.k 13 (.k 17 (.g 3))))
private theorem o444 : G s444 c444 [] := by decide +kernel
private theorem i444 {m q} (h : Ctx m q) : V h s444 := cc h o444 (a0 h)
private def s445 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4971,(S 4996),[2,7],N⟩
private def c445 : Cert := (.k 3 (.b 4984 .z (.k 5 (.b 4992 .z (.q 4993 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 4993 (.d 4993 2 11) (.x 4993 (.d 4993 3 7) (.x 4993 (.u 4993) (.k 3 (.k 19 (.x 269 .t .l)))))))))))))))) (.g 3))))))
private theorem o445 : G s445 c445 [s444,s443] := by decide +kernel
private theorem i445 {m q} (h : Ctx m q) : V h s445 := cc h o445 (a1 (i444 h) (a1 (i443 h) (a0 h)))
private def s446 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5009,(S 5012),[2,7],N⟩
private def c446 : Cert := (.q 5009 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5009 (.d 5009 2 167) (.x 5009 (.d 5009 3 7) (.x 5009 (.u 5009) (.x 269 .t .l)))))))))))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5011 (.u 5011) (.x 5011 (.d 5011 3 157) (.x 5011 (.u 5011) (.k 3 (.k 5 (.k 29 (.k 3 (.x 269 .t .l))))))))))))))))))))
private theorem o446 : G s446 c446 [] := by decide +kernel
private theorem i446 {m q} (h : Ctx m q) : V h s446 := cc h o446 (a0 h)
private def s447 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5023,(S 5024),[2,7,5021],N⟩
private def c447 : Cert := (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5023 (.u 5023) (.x 5023 (.d 5023 3 7) (.x 5023 (.u 5023) (.k 3 (.k 11 (.k 47 (.k 3 (.k 7 (.k 5 (.k 3 (.x 269 .t .l))))))))))))))))))))))
private theorem o447 : G s447 c447 [] := by decide +kernel
private theorem i447 {m q} (h : Ctx m q) : V h s447 := cc h o447 (a0 h)
private def s448 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4999,(S 5012),[2,7],N⟩
private def c448 : Cert := (.b 5006 (.b 5002 (.q 4999 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 4999 (.u 4999) (.k 3 (.x 269 .t .l))))))))))))) (.g 3)) (.q 5003 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5003 (.u 5003) (.k 5 (.k 3 (.x 269 .t .l)))))))))))))) (.g 5))) (.k 3 .z))
private theorem o448 : G s448 c448 [s446] := by decide +kernel
private theorem i448 {m q} (h : Ctx m q) : V h s448 := cc h o448 (a1 (i446 h) (a0 h))
private def s449 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5025,(S 5050),[2,7],N⟩
private def c449 : Cert := (.k 3 (.k 11 (.k 47 (.k 3 (.k 7 (.k 5 (.k 3 (.b 5044 (.q 5039 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5039 (.u 5039) (.k 71 (.k 3 (.k 5 (.k 7 (.k 3 (.x 269 .t .l))))))))))))))))) (.k 71 (.g 3))) (.k 5 (.k 7 (.g 3)))))))))))
private theorem o449 : G s449 c449 [] := by decide +kernel
private theorem i449 {m q} (h : Ctx m q) : V h s449 := cc h o449 (a0 h)
private def s450 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4943,(S 4996),[2,7],N⟩
private def c450 : Cert := (.b 4970 (.b 4956 .z (.b 4964 (.b 4960 (.q 4957 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 4957 (.d 4957 2 37) (.k 3 (.k 11 (.k 7 (.k 3 (.x 269 .t .l)))))))))))))))) (.g 3)) (.k 11 (.g 7))) .z)) .z)
private theorem o450 : G s450 c450 [s442,s441,s445] := by decide +kernel
private theorem i450 {m q} (h : Ctx m q) : V h s450 := cc h o450 (a1 (i442 h) (a1 (i441 h) (a1 (i445 h) (a0 h))))
private def s451 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4831,(S 4940),[2,7],N⟩
private def c451 : Cert := (.b 4886 (.b 4858 (.b 4844 (.b 4838 (.b 4834 (.q 4831 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 5 (.g 7))) (.k 3 (.k 47 (.g 29)))) (.k 3 (.k 37 (.k 13 (.k 3 (.k 23 (.k 5 (.g 3)))))))) .z) (.k 3 (.b 4914 (.b 4902 (.b 4896 (.b 4892 (.q 4889 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.g 67)) (.k 3 (.g 5))) (.k 59 (.k 3 (.g 13)))) .z) .z)))
private theorem o451 : G s451 c451 [s435,s436,s439] := by decide +kernel
private theorem i451 {m q} (h : Ctx m q) : V h s451 := cc h o451 (a1 (i435 h) (a1 (i436 h) (a1 (i439 h) (a0 h))))
private def s452 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5059,(S 5066),[2,7],N⟩
private def c452 : Cert := (.b 5062 (.q 5059 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5059 (.u 5059) (.x 5059 (.d 5059 3 109) (.x 5059 (.u 5059) (.k 3 (.k 61 (.k 5 (.k 3 (.k 37 (.k 11 (.k 3 (.k 5 (.x 269 .t .l)))))))))))))))))))))) (.g 3)) (.k 61 (.g 5)))
private theorem o452 : G s452 c452 [] := by decide +kernel
private theorem i452 {m q} (h : Ctx m q) : V h s452 := cc h o452 (a0 h)
private def s453 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5051,(S 5066),[2,7],N⟩
private def c453 : Cert := (.b 5058 (.b 5054 (.q 5051 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5051 (.u 5051) (.x 5051 (.d 5051 3 7) (.x 5051 (.u 5051) (.k 31 (.k 3 (.k 13 (.x 269 .t .l))))))))))))))))) (.g 31)) (.k 3 (.g 13))) .z)
private theorem o453 : G s453 c453 [s452] := by decide +kernel
private theorem i453 {m q} (h : Ctx m q) : V h s453 := cc h o453 (a1 (i452 h) (a0 h))
private def s454 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5081,(S 5084),[2,7],N⟩
private def c454 : Cert := (.q 5081 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5081 (.d 5081 2 7) (.x 5081 (.d 5081 3 199) (.x 5081 (.u 5081) (.k 13 (.k 3 (.x 269 .t .l)))))))))))))))) (.g 13))
private theorem o454 : G s454 c454 [] := by decide +kernel
private theorem i454 {m q} (h : Ctx m q) : V h s454 := cc h o454 (a0 h)
private def s455 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5099,(S 5104),[2,7],N⟩
private def c455 : Cert := (.q 5099 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5099 (.u 5099) (.x 5099 (.d 5099 3 13) (.x 5099 (.u 5099) (.x 269 .t .l)))))))))))))) (.q 5101 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5101 (.d 5101 2 2551) (.x 5101 (.d 5101 3 73) (.x 5101 (.u 5101) (.k 3 (.k 5 (.x 269 .t .l)))))))))))))))) (.g 3)))
private theorem o455 : G s455 c455 [] := by decide +kernel
private theorem i455 {m q} (h : Ctx m q) : V h s455 := cc h o455 (a0 h)
private def s456 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5081,(S 5094),[2,7],N⟩
private def c456 : Cert := (.b 5088 (.b 5084 .z (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5087 (.u 5087) (.k 7 (.k 3 (.k 11 (.k 5 (.k 3 (.x 269 .t .l)))))))))))))))))))) (.k 7 (.k 3 (.g 11))))
private theorem o456 : G s456 c456 [s454] := by decide +kernel
private theorem i456 {m q} (h : Ctx m q) : V h s456 := cc h o456 (a1 (i454 h) (a0 h))
private def s457 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5051,(S 5080),[2,7],N⟩
private def c457 : Cert := (.b 5066 .z (.k 3 (.k 37 (.k 11 (.k 3 (.k 5 (.q 5077 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5077 (.d 5077 2 2539) (.x 5077 (.d 5077 3 7) (.x 5077 (.u 5077) (.k 3 (.x 269 .t .l))))))))))))))) (.g 3))))))))
private theorem o457 : G s457 c457 [s453] := by decide +kernel
private theorem i457 {m q} (h : Ctx m q) : V h s457 := cc h o457 (a1 (i453 h) (a0 h))
private def s458 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5117,(S 5120),[2,7],N⟩
private def c458 : Cert := (.k 7 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5119 (.u 5119) (.x 5119 (.d 5119 3 7) (.x 5119 (.u 5119) (.k 3 (.k 47 (.k 5 (.k 3 (.k 23 (.k 7 (.k 3 (.k 5 (.k 11 (.k 3 (.k 53 (.k 37 (.k 3 (.x 269 .t .l)))))))))))))))))))))))))))))
private theorem o458 : G s458 c458 [] := by decide +kernel
private theorem i458 {m q} (h : Ctx m q) : V h s458 := cc h o458 (a0 h)
private def s459 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5153,(S 5156),[2,7],N⟩
private def c459 : Cert := (.q 5153 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5153 (.d 5153 2 859) (.x 5153 (.d 5153 3 37) (.x 5153 (.u 5153) (.k 5 (.k 3 (.k 7 (.k 13 (.k 3 (.k 5 (.x 269 .t .l)))))))))))))))))))) (.g 5))
private theorem o459 : G s459 c459 [] := by decide +kernel
private theorem i459 {m q} (h : Ctx m q) : V h s459 := cc h o459 (a0 h)
private def s460 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5139,(S 5164),[2,7],N⟩
private def c460 : Cert := (.k 3 (.k 53 (.k 37 (.k 3 (.b 5156 (.b 5152 (.q 5147 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5147 (.u 5147) (.x 5147 (.d 5147 3 7) (.x 5147 (.u 5147) (.k 19 (.k 3 (.x 269 .t .l)))))))))))))))) (.k 19 (.g 3))) .z) (.k 3 (.k 7 (.k 13 (.g 3)))))))))
private theorem o460 : G s460 c460 [s459] := by decide +kernel
private theorem i460 {m q} (h : Ctx m q) : V h s460 := cc h o460 (a1 (i459 h) (a0 h))
private def s461 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5109,(S 5164),[2,7],N⟩
private def c461 : Cert := (.k 3 (.k 19 (.b 5138 (.b 5126 (.b 5120 (.b 5116 (.q 5113 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5113 (.d 5113 2 2557) (.k 3 (.k 7 (.x 269 .t .l)))))))))))))) (.g 3)) .z) (.k 3 (.k 47 (.g 5)))) (.k 3 (.k 23 (.k 7 (.k 3 (.k 5 (.g 11))))))) .z)))
private theorem o461 : G s461 c461 [s458,s460] := by decide +kernel
private theorem i461 {m q} (h : Ctx m q) : V h s461 := cc h o461 (a1 (i458 h) (a1 (i460 h) (a0 h)))
private def s462 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5167,(S 5174),[2,7],N⟩
private def c462 : Cert := (.b 5170 (.q 5167 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5167 (.u 5167) (.k 3 (.x 269 .t .l))))))))))))) (.g 3)) (.q 5171 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5171 (.u 5171) (.x 5171 (.d 5171 3 31) (.x 5171 (.u 5171) (.k 7 (.k 3 (.k 31 (.x 269 .t .l))))))))))))))))) (.g 7)))
private theorem o462 : G s462 c462 [] := by decide +kernel
private theorem i462 {m q} (h : Ctx m q) : V h s462 := cc h o462 (a0 h)
private def s463 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5181,(S 5194),[2,7],N⟩
private def c463 : Cert := (.k 3 (.k 71 (.k 5 (.k 3 (.q 5189 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5189 (.d 5189 2 173) (.x 5189 (.d 5189 3 7) (.x 5189 (.u 5189) (.k 29 (.k 3 (.k 5 (.x 269 .t .l))))))))))))))))) (.k 29 (.g 3)))))))
private theorem o463 : G s463 c463 [] := by decide +kernel
private theorem i463 {m q} (h : Ctx m q) : V h s463 := cc h o463 (a0 h)
private def s464 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5205,(S 5210),[2,7],N⟩
private def c464 : Cert := (.k 3 (.k 41 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5209 (.d 5209 2 521) (.x 5209 (.d 5209 3 13) (.x 5209 (.u 5209) (.k 3 (.k 13 (.k 5 (.k 3 (.k 17 (.k 23 (.k 3 (.k 5 (.x 269 .t .l)))))))))))))))))))))))))
private theorem o464 : G s464 c464 [] := by decide +kernel
private theorem i464 {m q} (h : Ctx m q) : V h s464 := cc h o464 (a0 h)
private def s465 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5195,(S 5222),[2,7],N⟩
private def c465 : Cert := (.k 5 (.b 5210 (.b 5204 (.b 5200 (.q 5197 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5197 (.d 5197 2 23) (.k 3 (.k 7 (.k 11 (.k 3 (.k 41 (.x 269 .t .l))))))))))))))))) (.g 3)) (.k 7 (.g 11))) .z) (.k 3 (.k 13 (.k 5 (.k 3 (.k 17 (.g 23))))))))
private theorem o465 : G s465 c465 [s464] := by decide +kernel
private theorem i465 {m q} (h : Ctx m q) : V h s465 := cc h o465 (a1 (i464 h) (a0 h))
private def s466 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5231,(S 5234),[2,7],N⟩
private def c466 : Cert := (.q 5231 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5231 (.u 5231) (.x 5231 (.d 5231 3 7) (.x 5231 (.u 5231) (.x 269 .t .l)))))))))))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5233 (.d 5233 2 2617) (.x 5233 (.d 5233 3 7) (.x 5233 (.u 5233) (.k 3 (.x 269 .t .l)))))))))))))))))
private theorem o466 : G s466 c466 [] := by decide +kernel
private theorem i466 {m q} (h : Ctx m q) : V h s466 := cc h o466 (a0 h)
private def s467 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5235,(S 5240),[2,7],N⟩
private def c467 : Cert := (.k 3 (.q 5237 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5237 (.d 5237 2 97) (.x 5237 (.d 5237 3 79) (.x 5237 (.u 5237) (.k 13 (.k 3 (.k 7 (.k 5 (.k 3 (.k 29 (.k 59 (.k 3 (.k 5 (.k 7 (.k 3 (.x 269 .t .l))))))))))))))))))))))))) (.g 13)))
private theorem o467 : G s467 c467 [] := by decide +kernel
private theorem i467 {m q} (h : Ctx m q) : V h s467 := cc h o467 (a0 h)
private def s468 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5261,(S 5270),[2,7],N⟩
private def c468 : Cert := (.b 5266 (.q 5261 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5261 (.d 5261 2 877) (.x 5261 (.d 5261 3 7) (.x 5261 (.u 5261) (.k 19 (.k 3 (.k 23 (.k 11 (.k 3 (.x 269 .t .l))))))))))))))))))) (.k 19 (.g 3))) (.k 23 (.g 11)))
private theorem o468 : G s468 c468 [] := by decide +kernel
private theorem i468 {m q} (h : Ctx m q) : V h s468 := cc h o468 (a0 h)
private def s469 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5227,(S 5252),[2,7],N⟩
private def c469 : Cert := (.b 5240 (.b 5234 (.b 5230 (.q 5227 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5227 (.u 5227) (.x 5227 (.d 5227 3 37) (.x 5227 (.u 5227) (.k 3 (.x 269 .t .l))))))))))))))) (.g 3)) .z) .z) (.k 3 (.k 7 (.k 5 (.k 3 (.k 29 (.g 59)))))))
private theorem o469 : G s469 c469 [s466,s467] := by decide +kernel
private theorem i469 {m q} (h : Ctx m q) : V h s469 := cc h o469 (a1 (i466 h) (a1 (i467 h) (a0 h)))
private def s470 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5223,(S 5278),[2,7],N⟩
private def c470 : Cert := (.k 3 (.k 5 (.b 5252 .z (.k 3 (.k 5 (.k 7 (.k 3 (.b 5270 .z (.k 3 (.q 5273 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5273 (.d 5273 2 293) (.x 5273 (.d 5273 3 7) (.x 5273 (.u 5273) (.k 5 (.k 3 (.x 269 .t .l)))))))))))))))) (.k 5 (.g 3))))))))))))
private theorem o470 : G s470 c470 [s469,s468] := by decide +kernel
private theorem i470 {m q} (h : Ctx m q) : V h s470 := cc h o470 (a1 (i469 h) (a1 (i468 h) (a0 h)))
private def s471 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],5165,(S 5278),[2,7],N⟩
private def c471 : Cert := (.k 5 (.b 5222 (.b 5194 (.b 5180 (.b 5174 .z (.k 3 (.k 31 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5179 (.u 5179) (.x 5179 (.d 5179 3 19) (.x 5179 (.u 5179) (.k 3 (.k 71 (.k 5 (.k 3 (.x 269 .t .l)))))))))))))))))))))) .z) .z) .z))
private theorem o471 : G s471 c471 [s462,s463,s465,s470] := by decide +kernel
private theorem i471 {m q} (h : Ctx m q) : V h s471 := cc h o471 (a1 (i462 h) (a1 (i463 h) (a1 (i465 h) (a1 (i470 h) (a0 h)))))
private def s472 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4831,(S 5050),[2,7],N⟩
private def c472 : Cert := (.b 4940 .z (.k 3 (.b 4996 .z (.k 19 (.b 5024 (.b 5012 .z (.k 3 (.k 5 (.k 29 (.k 3 (.q 5021 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5021 (.d 5021 2 31) (.x 5021 (.d 5021 3 7) (.x 5021 (.u 5021) (.x 269 .t .l)))))))))))))) .z)))))) .z)))))
private theorem o472 : G s472 c472 [s451,s450,s448,s447,s449] := by decide +kernel
private theorem i472 {m q} (h : Ctx m q) : V h s472 := cc h o472 (a1 (i451 h) (a1 (i450 h) (a1 (i448 h) (a1 (i447 h) (a1 (i449 h) (a0 h))))))
private def s473 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],4397,(S 4818),[2,7],N⟩
private def c473 : Cert := (.b 4602 (.b 4498 .a (.k 11 (.k 7 (.k 3 (.k 5 (.b 4554 .a (.k 5 (.k 3 (.k 47 (.b 4582 .a (.b 4592 .a (.k 3 (.k 5 (.q 4597 .l (.k 3 (.g 43)))))))))))))))) (.b 4710 (.b 4656 (.b 4630 (.b 4616 (.b 4610 (.b 4606 (.q 4603 (.x 3 (.d 3 13 797161) .l) (.g 3)) (.k 17 (.g 11))) (.k 3 (.k 7 (.g 5)))) (.k 3 (.k 31 (.b 4626 (.q 4621 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))) (.k 7 (.g 3)))))) .z) .z) .z))
private theorem o473 : G s473 c473 [s427,s429,s434] := by decide +kernel
private theorem i473 {m q} (h : Ctx m q) : V h s473 := cc h o473 (a1 (i427 h) (a1 (i429 h) (a1 (i434 h) (a0 h))))
private def s474 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨269,1,F⟩],3649,(S 5278),[2,7],N⟩
private def c474 : Cert := (.k 41 (.k 3 (.k 13 (.k 5 (.k 3 (.b 4394 .a (.k 3 (.b 4818 .z (.k 61 (.k 3 (.k 7 (.k 5 (.k 3 (.k 11 (.b 5050 .z (.b 5164 (.b 5108 (.b 5080 .z (.b 5094 .z (.k 5 (.k 3 (.b 5104 .z (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 5107 (.u 5107) (.x 5107 (.d 5107 3 7) (.x 5107 (.u 5107) (.k 3 (.k 19 (.x 269 .t .l))))))))))))))))))))))) .z) .z))))))))))))))))
private theorem o474 : G s474 c474 [s473,s472,s457,s456,s455,s461,s471] := by decide +kernel
private theorem i474 {m q} (h : Ctx m q) : V h s474 := cc h o474 (a1 (i473 h) (a1 (i472 h) (a1 (i457 h) (a1 (i456 h) (a1 (i455 h) (a1 (i461 h) (a1 (i471 h) (a0 h))))))))
private def s475 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨271,2,F⟩],4337,(S 4358),[2,7,269],N⟩
private def c475 : Cert := (.b 4348 (.b 4342 (.q 4337 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 4339 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 43 (.k 5 (.g 3)))) (.b 4354 (.q 4349 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 19 (.g 3))) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))
private theorem o475 : G s475 c475 [] := by decide +kernel
private theorem i475 {m q} (h : Ctx m q) : V h s475 := cc h o475 (a0 h)
private def s476 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨271,2,F⟩],4379,(S 4420),[2,7,269],N⟩
private def c476 : Cert := (.k 29 (.k 13 (.k 3 (.k 5 (.k 41 (.k 3 (.b 4406 (.b 4398 (.b 4394 (.q 4391 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 23)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 53 (.k 3 (.k 7 (.g 5))))) (.k 3 (.b 4414 (.q 4409 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 11 (.g 3))) (.k 5 (.k 7 (.g 3))))))))))))
private theorem o476 : G s476 c476 [] := by decide +kernel
private theorem i476 {m q} (h : Ctx m q) : V h s476 := cc h o476 (a0 h)
private def s477 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨271,2,F⟩],4445,(S 4468),[2,7,269],N⟩
private def c477 : Cert := (.k 5 (.b 4458 (.b 4452 (.q 4447 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 61 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))) (.k 7 (.k 3 (.q 4463 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3)))))))
private theorem o477 : G s477 c477 [] := by decide +kernel
private theorem i477 {m q} (h : Ctx m q) : V h s477 := cc h o477 (a0 h)
private def s478 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨271,2,F⟩],4481,(S 4498),[2,7,269],N⟩
private def c478 : Cert := (.b 4490 (.b 4486 (.q 4481 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 4483 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 7 (.g 67))) (.k 3 (.q 4493 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3)))))
private theorem o478 : G s478 c478 [] := by decide +kernel
private theorem i478 {m q} (h : Ctx m q) : V h s478 := cc h o478 (a0 h)
private def s479 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨271,2,F⟩],4421,(S 4468),[2,7,269],N⟩
private def c479 : Cert := (.b 4444 (.b 4432 (.b 4426 (.q 4421 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 4423 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 19 (.k 43 (.g 3)))) (.k 11 (.k 5 (.k 3 (.k 23 (.q 4441 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))))))) .z)
private theorem o479 : G s479 c479 [s477] := by decide +kernel
private theorem i479 {m q} (h : Ctx m q) : V h s479 := cc h o479 (a1 (i477 h) (a0 h))
private def s480 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨271,2,F⟩],4541,(S 4562),[2,7,269],N⟩
private def c480 : Cert := (.k 19 (.k 7 (.k 3 (.b 4554 (.b 4550 (.q 4547 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))))) (.k 3 (.g 29))) (.k 5 (.k 3 (.k 47 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l))))))))))))))
private theorem o480 : G s480 c480 [] := by decide +kernel
private theorem i480 {m q} (h : Ctx m q) : V h s480 := cc h o480 (a0 h)
private def s481 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨271,2,F⟩],4591,(S 4600),[2,7,269],N⟩
private def c481 : Cert := (.b 4596 (.q 4591 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) .l))))))))) (.k 3 (.g 5))) (.q 4597 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) .l))))))))) (.g 3)))
private theorem o481 : G s481 c481 [] := by decide +kernel
private theorem i481 {m q} (h : Ctx m q) : V h s481 := cc h o481 (a0 h)
private def s482 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨271,2,F⟩],4567,(S 4588),[2,7,269],N⟩
private def c482 : Cert := (.b 4578 (.b 4572 (.q 4567 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 3 (.g 7))) (.k 17 (.k 3 (.g 23)))) (.k 19 (.k 3 (.q 4583 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.k 5 (.g 3))))))
private theorem o482 : G s482 c482 [] := by decide +kernel
private theorem i482 {m q} (h : Ctx m q) : V h s482 := cc h o482 (a0 h)
private def s483 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨271,2,F⟩],4517,(S 4562),[2,7,269],N⟩
private def c483 : Cert := (.b 4540 (.b 4528 (.b 4522 (.q 4517 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 4519 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.q 4523 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3)))) (.k 7 (.k 23 (.k 3 (.k 5 (.k 13 (.g 3))))))) .z)
private theorem o483 : G s483 c483 [s480] := by decide +kernel
private theorem i483 {m q} (h : Ctx m q) : V h s483 := cc h o483 (a1 (i480 h) (a0 h))
private def s484 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨271,2,F⟩],4421,(S 4514),[2,7,269],N⟩
private def c484 : Cert := (.b 4468 .z (.k 41 (.k 17 (.k 3 (.k 5 (.k 11 (.k 3 (.b 4498 .z (.k 11 (.k 7 (.k 3 (.k 5 (.b 4510 (.q 4507 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 13 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))))))))))
private theorem o484 : G s484 c484 [s479,s478] := by decide +kernel
private theorem i484 {m q} (h : Ctx m q) : V h s484 := cc h o484 (a1 (i479 h) (a1 (i478 h) (a0 h)))
private def s485 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨271,2,F⟩],4241,(S 4420),[2,7,269],N⟩
private def c485 : Cert := (.b 4330 (.b 4286 .a (.k 3 (.b 4310 .a (.k 3 (.k 19 (.k 5 (.k 3 (.k 7 (.k 29 (.k 3 (.k 5 (.q 4327 (.x 3 (.d 3 13 797161) .l) (.g 3))))))))))))) (.k 61 (.k 7 (.k 3 (.b 4378 (.b 4358 .z (.k 3 (.k 7 (.b 4370 (.b 4366 (.q 4363 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 11 (.g 17))) (.k 3 (.q 4373 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3)))))))) .z)))))
private theorem o485 : G s485 c485 [s475,s476] := by decide +kernel
private theorem i485 {m q} (h : Ctx m q) : V h s485 := cc h o485 (a1 (i475 h) (a1 (i476 h) (a0 h)))
private def s486 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨271,2,F⟩],1139,(S 4608),[2,7,269],N⟩
private def c486 : Cert := (.k 17 (.k 7 (.k 3 (.k 5 (.k 31 (.k 3 (.b 2302 .a (.k 7 (.k 5 (.k 3 (.b 3262 .a (.k 13 (.k 5 (.k 3 (.k 7 (.b 3882 .a (.k 11 (.k 3 (.k 13 (.b 4234 .a (.k 5 (.k 19 (.k 3 (.b 4420 .z (.b 4514 .z (.k 3 (.b 4562 .z (.k 3 (.k 5 (.b 4588 .z (.k 13 (.b 4600 .z (.k 43 (.q 4603 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) .l))))))))) (.k 3 (.g 17))))))))))))))))))))))))))))))))))))
private theorem o486 : G s486 c486 [s485,s484,s483,s482,s481] := by decide +kernel
private theorem i486 {m q} (h : Ctx m q) : V h s486 := cc h o486 (a1 (i485 h) (a1 (i484 h) (a1 (i483 h) (a1 (i482 h) (a1 (i481 h) (a0 h))))))
private def s487 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,2,F⟩],271,(S 272),[2,7,269],N⟩
private def c487 : Cert := (.n (.x 271 (.u 271) (.k 3 (.k 5 (.b 4608 (.b 1130 (.b 560 .a (.x 17 (.d 17 3 307) .a)) (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 17 (.d 17 3 307) (.x 17 (.u 17) (.k 3 (.k 11 (.k 5 (.k 3 .z))))))))))))) .t)))))
private theorem o487 : G s487 c487 [s486] := by decide +kernel
private theorem i487 {m q} (h : Ctx m q) : V h s487 := cc h o487 (a1 (i486 h) (a0 h))
private def s488 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨277,4,F⟩],3251,(S 3266),[2,7],N⟩
private def c488 : Cert := (.b 3258 (.b 3254 (.q 3251 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.b 3262 (.q 3259 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 13 (.g 5))))
private theorem o488 : G s488 c488 [] := by decide +kernel
private theorem i488 {m q} (h : Ctx m q) : V h s488 := cc h o488 (a0 h)
private def s489 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨277,4,F⟩],3281,(S 3308),[2,7],N⟩
private def c489 : Cert := (.k 17 (.k 7 (.k 3 (.k 19 (.k 11 (.k 3 (.k 37 (.k 5 (.k 3 (.b 3304 (.q 3299 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 3301 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))))))))))
private theorem o489 : G s489 c489 [] := by decide +kernel
private theorem i489 {m q} (h : Ctx m q) : V h s489 := cc h o489 (a0 h)
private def s490 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨277,4,F⟩],3313,(S 3326),[2,7],N⟩
private def c490 : Cert := (.b 3320 (.b 3316 (.q 3313 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 31 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.q 3323 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5))))
private theorem o490 : G s490 c490 [] := by decide +kernel
private theorem i490 {m q} (h : Ctx m q) : V h s490 := cc h o490 (a0 h)
private def s491 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨277,4,F⟩],3355,(S 3364),[2,7],N⟩
private def c491 : Cert := (.k 5 (.k 3 (.q 3359 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) .l))))))))) (.q 3361 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) .l))))))))) (.g 3)))))
private theorem o491 : G s491 c491 [] := by decide +kernel
private theorem i491 {m q} (h : Ctx m q) : V h s491 := cc h o491 (a0 h)
private def s492 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨277,4,F⟩],3339,(S 3364),[2,7],N⟩
private def c492 : Cert := (.k 3 (.k 13 (.b 3354 (.b 3348 (.q 3343 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l))))))))) (.k 17 (.k 3 (.g 7)))) .z)))
private theorem o492 : G s492 c492 [s491] := by decide +kernel
private theorem i492 {m q} (h : Ctx m q) : V h s492 := cc h o492 (a1 (i491 h) (a0 h))
private def s493 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨277,4,F⟩],3249,(S 3364),[2,7],N⟩
private def c493 : Cert := (.k 3 (.b 3308 (.b 3280 (.b 3266 .z (.k 3 (.k 7 (.b 3276 (.q 3271 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 5))) (.k 29 (.g 3)))))) .z) (.k 3 (.k 7 (.b 3338 (.b 3326 .z (.k 3 (.b 3334 (.q 3329 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.q 3331 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3))) (.k 5 (.g 47))))) .z)))))
private theorem o493 : G s493 c493 [s488,s489,s490,s492] := by decide +kernel
private theorem i493 {m q} (h : Ctx m q) : V h s493 := cc h o493 (a1 (i488 h) (a1 (i489 h) (a1 (i490 h) (a1 (i492 h) (a0 h)))))
private def s494 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨277,4,F⟩],2477,(S 3364),[2,7],N⟩
private def c494 : Cert := (.b 2886 .a (.b 3116 .a (.k 3 (.b 3240 (.b 3178 .a (.k 11 (.b 3210 .a (.k 13 (.k 3 (.k 5 (.b 3228 (.b 3222 (.q 3217 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 11 (.k 3 (.g 7)))) (.b 3234 (.q 3229 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 53))) (.k 5 (.k 3 (.g 41))))))))))) (.k 7 (.k 3 (.k 5 (.k 17 .z))))))))
private theorem o494 : G s494 c494 [s493] := by decide +kernel
private theorem i494 {m q} (h : Ctx m q) : V h s494 := cc h o494 (a1 (i493 h) (a0 h))
private def s495 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨281,10,F⟩],2777,(S 2800),[2,7],N⟩
private def c495 : Cert := (.b 2788 (.b 2782 (.q 2777 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 7 (.g 3))) (.k 11 (.k 5 (.g 3)))) (.b 2794 (.q 2789 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 2791 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 5 (.q 2797 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)))))
private theorem o495 : G s495 c495 [] := by decide +kernel
private theorem i495 {m q} (h : Ctx m q) : V h s495 := cc h o495 (a0 h)
private def s496 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨281,10,F⟩],2851,(S 2868),[2,7],N⟩
private def c496 : Cert := (.b 2860 (.b 2856 (.q 2851 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 3 (.g 5))) (.q 2857 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) .l))))))) (.g 3))) (.b 2864 (.q 2861 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) .l))))))))) (.g 7)) (.k 3 (.g 47))))
private theorem o496 : G s496 c496 [] := by decide +kernel
private theorem i496 {m q} (h : Ctx m q) : V h s496 := cc h o496 (a0 h)
private def s497 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨281,10,F⟩],2823,(S 2868),[2,7],N⟩
private def c497 : Cert := (.k 3 (.k 5 (.k 11 (.k 3 (.k 19 (.b 2850 (.b 2842 (.b 2838 (.q 2833 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 17 (.g 3))) (.b 2846 (.q 2843 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 5)) (.k 3 (.g 7)))) .z))))))
private theorem o497 : G s497 c497 [s496] := by decide +kernel
private theorem i497 {m q} (h : Ctx m q) : V h s497 := cc h o497 (a1 (i496 h) (a0 h))
private def s498 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨281,10,F⟩],2775,(S 2868),[2,7],N⟩
private def c498 : Cert := (.k 3 (.b 2822 (.b 2800 .z (.b 2812 (.b 2806 (.q 2801 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 2803 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 7 (.k 53 (.g 3)))) (.k 29 (.k 5 (.k 3 (.q 2819 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 7))))))) .z))
private theorem o498 : G s498 c498 [s495,s497] := by decide +kernel
private theorem i498 {m q} (h : Ctx m q) : V h s498 := cc h o498 (a1 (i495 h) (a1 (i497 h) (a0 h)))
private def s499 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨281,10,F⟩],907,(S 2868),[2,7],N⟩
private def c499 : Cert := (.x 3 (.r 3 1093 F .l) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 1612 .a (.b 2150 .a (.k 3 (.b 2484 .a (.k 5 (.k 3 (.k 19 (.k 47 (.k 3 (.k 5 (.k 11 (.k 3 (.k 41 (.b 2680 .a (.k 7 (.b 2774 (.b 2728 .a (.b 2752 .a (.b 2764 (.b 2758 (.q 2753 .l (.k 5 (.g 3))) (.k 31 (.k 11 (.g 3)))) (.k 5 (.b 2770 (.q 2767 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 17 (.g 47))))))) .z))))))))))))))))))))))
private theorem o499 : G s499 c499 [s498] := by decide +kernel
private theorem i499 {m q} (h : Ctx m q) : V h s499 := cc h o499 (a1 (i498 h) (a0 h))
private def s500 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨283,10,F⟩],2591,(S 2612),[2,7,281],N⟩
private def c500 : Cert := (.b 2602 (.b 2596 (.q 2591 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 2593 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.k 7 (.k 23 (.g 3)))) (.k 19 (.k 5 (.k 3 (.q 2609 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 7))))))
private theorem o500 : G s500 c500 [] := by decide +kernel
private theorem i500 {m q} (h : Ctx m q) : V h s500 := cc h o500 (a0 h)
private def s501 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨283,10,F⟩],2657,(S 2666),[2,7,281],N⟩
private def c501 : Cert := (.b 2662 (.q 2657 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.q 2659 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3))) (.q 2663 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 5)))
private theorem o501 : G s501 c501 [] := by decide +kernel
private theorem i501 {m q} (h : Ctx m q) : V h s501 := cc h o501 (a0 h)
private def s502 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨283,10,F⟩],2633,(S 2674),[2,7,281],N⟩
private def c502 : Cert := (.b 2654 (.b 2644 (.b 2638 (.q 2633 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.k 7 (.k 19 (.g 3)))) (.k 5 (.b 2650 (.q 2647 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.k 11 (.g 7))))) (.k 3 (.b 2666 .z (.k 3 (.k 17 (.q 2671 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) .l))))))))) (.g 3)))))))
private theorem o502 : G s502 c502 [s501] := by decide +kernel
private theorem i502 {m q} (h : Ctx m q) : V h s502 := cc h o502 (a1 (i501 h) (a0 h))
private def s503 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨283,10,F⟩],2339,(S 2674),[2,7,281],N⟩
private def c503 : Cert := (.b 2500 .a (.k 41 (.b 2588 (.b 2546 .a (.k 3 (.b 2568 .a (.k 7 (.k 3 (.k 31 (.k 5 (.k 3 (.b 2584 (.q 2579 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 29 (.g 3))) (.k 5 (.g 13))))))))))) (.k 3 (.b 2632 (.b 2612 .z (.k 3 (.k 5 (.b 2624 (.b 2620 (.q 2617 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.q 2621 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 43))) (.k 3 (.k 37 (.k 11 (.g 3)))))))) .z)))))
private theorem o503 : G s503 c503 [s500,s502] := by decide +kernel
private theorem i503 {m q} (h : Ctx m q) : V h s503 := cc h o503 (a1 (i500 h) (a1 (i502 h) (a0 h)))
private def s504 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,2,F⟩],283,(S 284),[2,7,281],N⟩
private def c504 : Cert := (.n (.x 283 (.u 283) (.x 283 (.d 283 3 73) (.x 283 (.u 283) (.x 283 (.d 283 5 31) (.x 283 (.u 283) (.x 283 (.d 283 7 239) (.x 283 (.u 283) (.x 283 (.d 283 3 73) (.x 283 (.u 283) (.k 3 (.k 7 (.k 17 (.k 3 (.b 2674 (.b 886 .a (.x 17 (.d 17 3 307) (.x 17 (.u 17) (.x 3 (.r 3 1093 F .l) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 1540 .a (.k 23 (.b 2032 .a (.k 19 (.k 5 (.k 3 (.b 2336 .a (.k 3 .z))))))))))))))))) .t)))))))))))))))
private theorem o504 : G s504 c504 [s503] := by decide +kernel
private theorem i504 {m q} (h : Ctx m q) : V h s504 := cc h o504 (a1 (i503 h) (a0 h))
private def s505 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,2,F⟩],277,(S 280),[2,7],N⟩
private def c505 : Cert := (.q 277 (.x 277 (.d 277 2 139) (.x 277 (.d 277 3 7) (.x 277 (.u 277) (.k 3 (.b 3364 (.b 972 .a (.x 17 (.d 17 3 307) (.x 17 (.u 17) (.k 7 (.k 3 (.x 3 (.r 3 1093 F .l) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 1812 .a (.k 7 (.k 3 (.k 23 (.k 17 (.k 3 (.b 2476 .a .z)))))))))))))))))) .t))))) (.g 3))
private theorem o505 : G s505 c505 [s494] := by decide +kernel
private theorem i505 {m q} (h : Ctx m q) : V h s505 := cc h o505 (a1 (i494 h) (a0 h))
private def s506 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,2,F⟩],269,(S 276),[2,7],N⟩
private def c506 : Cert := (.b 272 (.q 269 (.b 5278 (.b 1196 (.b 570 .a (.x 17 (.d 17 3 307) .a)) (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 17 (.d 17 3 307) (.x 17 (.u 17) (.k 3 (.k 11 (.b 2518 .a (.k 11 (.b 3648 .a .z)))))))))))))) .t) .z) (.k 3 (.g 5)))
private theorem o506 : G s506 c506 [s474,s487] := by decide +kernel
private theorem i506 {m q} (h : Ctx m q) : V h s506 := cc h o506 (a1 (i474 h) (a1 (i487 h) (a0 h)))
private def s507 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨293,2,F⟩],1997,(S 2008),[2,7],N⟩
private def c507 : Cert := (.b 2002 (.q 1997 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 1999 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))) (.q 2003 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))))
private theorem o507 : G s507 c507 [] := by decide +kernel
private theorem i507 {m q} (h : Ctx m q) : V h s507 := cc h o507 (a0 h)
private def s508 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨293,2,F⟩],1973,(S 1996),[2,7],N⟩
private def c508 : Cert := (.b 1984 (.b 1978 (.q 1973 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.q 1979 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 7 (.g 3)))) (.k 5 (.b 1992 (.q 1987 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 11))) (.q 1993 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)))))
private theorem o508 : G s508 c508 [] := by decide +kernel
private theorem i508 {m q} (h : Ctx m q) : V h s508 := cc h o508 (a0 h)
private def s509 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨293,2,F⟩],1805,(S 2020),[2,7],N⟩
private def c509 : Cert := (.k 5 (.k 13 (.k 3 (.b 1912 .a (.b 1966 (.b 1940 .a (.k 3 (.k 29 (.k 5 (.k 3 (.b 1958 .a (.k 3 (.k 37 (.k 13 (.g 3)))))))))) (.k 7 (.k 11 (.k 3 (.b 1996 .z (.b 2008 .z (.k 7 (.b 2016 (.q 2011 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 3 (.g 5))) (.q 2017 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) .l))))))))) (.g 3))))))))))))))
private theorem o509 : G s509 c509 [s508,s507] := by decide +kernel
private theorem i509 {m q} (h : Ctx m q) : V h s509 := cc h o509 (a1 (i508 h) (a1 (i507 h) (a0 h)))
private def s510 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,2,F⟩],285,(S 298),[2,7],N⟩
private def c510 : Cert := (.k 3 (.k 7 (.k 17 (.k 3 (.q 293 (.x 293 (.d 293 2 7) (.k 5 (.k 3 (.k 13 (.k 7 (.k 3 (.k 5 (.b 2020 (.b 788 .a (.x 17 (.d 17 3 307) (.x 17 (.u 17) (.k 3 (.k 7 (.k 13 (.k 3 (.x 3 (.r 3 1093 F .t) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 1268 .a (.k 3 (.k 31 (.k 19 (.k 3 (.b 1606 .a (.b 1802 .a (.k 3 .z))))))))))))))))))))) .t)))))))) (.k 5 (.g 3)))))))
private theorem o510 : G s510 c510 [s509] := by decide +kernel
private theorem i510 {m q} (h : Ctx m q) : V h s510 := cc h o510 (a1 (i509 h) (a0 h))
private def s511 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,2,F⟩,⟨307,10,F⟩],1165,(S 1178),[2,7],N⟩
private def c511 : Cert := (.k 5 (.k 3 (.k 7 (.b 1174 (.q 1171 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 1171 (.u 1171) (.x 1171 (.d 1171 3 7) (.x 1171 (.u 1171) (.x 1171 (.d 1171 5 11) (.x 1171 (.u 1171) (.k 3 (.k 5 (.k 11 (.k 3 (.x 17 .t .l)))))))))))))))))) (.g 3)) (.k 5 (.g 11))))))
private theorem o511 : G s511 c511 [] := by decide +kernel
private theorem i511 {m q} (h : Ctx m q) : V h s511 := cc h o511 (a0 h)
private def s512 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,2,F⟩,⟨307,10,F⟩],1181,(S 1188),[2,7],N⟩
private def c512 : Cert := (.b 1184 (.q 1181 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 1181 (.d 1181 2 197) (.k 7 (.k 3 (.x 17 .t .l)))))))))))) (.g 7)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 1187 (.u 1187) (.x 1187 (.d 1187 3 7) (.x 1187 (.u 1187) (.k 29 (.k 3 (.x 17 .t .l)))))))))))))))))
private theorem o512 : G s512 c512 [] := by decide +kernel
private theorem i512 {m q} (h : Ctx m q) : V h s512 := cc h o512 (a0 h)
private def s513 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,2,F⟩,⟨307,10,F⟩],1195,(S 1206),[2,7],N⟩
private def c513 : Cert := (.k 5 (.k 3 (.k 11 (.q 1201 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 1201 (.d 1201 2 601) (.x 1201 (.d 1201 3 7) (.x 1201 (.u 1201) (.k 3 (.k 5 (.k 17 (.k 3 (.k 7 (.x 17 .t .l))))))))))))))))) (.k 3 (.g 5))))))
private theorem o513 : G s513 c513 [] := by decide +kernel
private theorem i513 {m q} (h : Ctx m q) : V h s513 := cc h o513 (a0 h)
private def s514 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,2,F⟩,⟨307,10,F⟩],1151,(S 1178),[2,7],N⟩
private def c514 : Cert := (.b 1164 (.b 1158 (.b 1154 (.q 1151 .l (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.g 13))) (.k 19 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))) .z)
private theorem o514 : G s514 c514 [s511] := by decide +kernel
private theorem i514 {m q} (h : Ctx m q) : V h s514 := cc h o514 (a1 (i511 h) (a0 h))
private def s515 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,2,F⟩,⟨307,10,F⟩],1213,(S 1220),[2,7],N⟩
private def c515 : Cert := (.b 1216 (.q 1213 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 1213 (.d 1213 2 607) (.x 1213 (.d 1213 3 7) (.x 1213 (.u 1213) (.x 1213 (.d 1213 5 11) (.x 1213 (.d 1213 2 607) (.k 3 (.x 17 .t .l))))))))))))))) (.g 3)) (.q 1217 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 1217 (.d 1217 2 7) (.k 23 (.k 3 (.x 17 .t .l)))))))))))) (.g 23)))
private theorem o515 : G s515 c515 [] := by decide +kernel
private theorem i515 {m q} (h : Ctx m q) : V h s515 := cc h o515 (a0 h)
private def s516 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,2,F⟩,⟨307,10,F⟩],1227,(S 1238),[2,7],N⟩
private def c516 : Cert := (.k 3 (.b 1234 (.x 17 .t .a) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 1237 (.d 1237 2 619) (.x 1237 (.d 1237 3 457) (.x 1237 (.u 1237) (.x 1237 (.d 1237 5 11) (.x 1237 (.d 1237 2 619) (.k 3 (.k 17 (.k 11 (.k 3 (.k 29 (.x 17 .t .l)))))))))))))))))))))))
private theorem o516 : G s516 c516 [] := by decide +kernel
private theorem i516 {m q} (h : Ctx m q) : V h s516 := cc h o516 (a0 h)
private def s517 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,2,F⟩,⟨307,10,F⟩],1207,(S 1264),[2,7],N⟩
private def c517 : Cert := (.k 17 (.k 3 (.k 7 (.b 1238 (.b 1226 (.b 1220 .z (.k 3 (.q 1223 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 1223 (.u 1223) (.x 1223 (.d 1223 3 19) (.x 1223 (.u 1223) (.x 1223 (.d 1223 5 251) (.x 1223 (.u 1223) (.k 5 (.k 3 (.x 17 .t .l)))))))))))))))) (.g 5)))) .z) (.k 3 (.k 17 (.k 11 (.k 3 (.k 29 (.b 1256 (.b 1252 (.x 17 .t .a) (.k 7 (.g 5))) (.k 3 (.x 17 .t .a))))))))))))
private theorem o517 : G s517 c517 [s515,s516] := by decide +kernel
private theorem i517 {m q} (h : Ctx m q) : V h s517 := cc h o517 (a1 (i515 h) (a1 (i516 h) (a0 h)))
private def s518 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,2,F⟩,⟨307,10,F⟩],1309,(S 1338),[2,7],N⟩
private def c518 : Cert := (.k 7 (.k 3 (.k 13 (.k 5 (.k 3 (.b 1328 (.b 1324 (.x 17 .t .a) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 1327 (.u 1327) (.x 1327 (.d 1327 3 7) (.x 1327 (.u 1327) (.k 3 (.k 11 (.k 31 (.k 3 (.k 7 (.k 13 (.k 3 (.k 17 (.k 5 (.k 3 (.k 19 (.k 7 (.k 3 (.k 5 (.k 23 (.k 3 (.x 17 .t .l))))))))))))))))))))))))))))))) (.k 3 (.k 11 (.k 31 (.k 3 (.g 7)))))))))))
private theorem o518 : G s518 c518 [] := by decide +kernel
private theorem i518 {m q} (h : Ctx m q) : V h s518 := cc h o518 (a0 h)
private def s519 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,2,F⟩,⟨307,10,F⟩],1355,(S 1400),[2,7],N⟩
private def c519 : Cert := (.k 5 (.k 23 (.k 3 (.b 1380 (.b 1370 (.b 1366 (.x 17 .t .a) (.x 17 .t .a)) (.k 3 (.b 1376 (.x 17 .t .a) (.k 3 (.g 7))))) (.b 1390 (.b 1386 (.x 17 .t .a) (.k 19 (.g 3))) (.k 13 (.k 7 (.k 3 (.k 11 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 1399 (.u 1399) (.x 1399 (.d 1399 3 181) (.x 1399 (.u 1399) (.x 1399 (.d 1399 5 31) (.x 1399 (.u 1399) (.k 3 (.k 23 (.k 5 (.k 3 (.x 17 .t .l))))))))))))))))))))))))))))
private theorem o519 : G s519 c519 [] := by decide +kernel
private theorem i519 {m q} (h : Ctx m q) : V h s519 := cc h o519 (a0 h)
private def s520 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,2,F⟩,⟨307,10,F⟩],1277,(S 1338),[2,7],N⟩
private def c520 : Cert := (.b 1308 (.b 1292 (.b 1284 (.b 1280 (.x 17 .t .a) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 1283 (.u 1283) (.x 1283 (.d 1283 3 7) (.x 1283 (.u 1283) (.x 1283 (.d 1283 5 71) (.x 1283 (.u 1283) (.k 5 (.k 3 (.x 17 .t .l))))))))))))))))))) (.k 5 (.k 3 (.x 17 .t .a)))) (.k 3 (.k 5 (.b 1302 (.x 17 .t .a) (.x 17 .t .a))))) .z)
private theorem o520 : G s520 c520 [s518] := by decide +kernel
private theorem i520 {m q} (h : Ctx m q) : V h s520 := cc h o520 (a1 (i518 h) (a0 h))
private def s521 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,2,F⟩,⟨307,10,F⟩],1427,(S 1434),[2,7],N⟩
private def c521 : Cert := (.b 1430 (.x 17 .t .a) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 1433 (.d 1433 2 239) (.x 1433 (.d 1433 3 13) (.x 1433 (.u 1433) (.x 1433 (.d 1433 5 11) (.x 1433 (.d 1433 2 239) (.k 5 (.k 3 (.x 17 .t .l)))))))))))))))))))
private theorem o521 : G s521 c521 [] := by decide +kernel
private theorem i521 {m q} (h : Ctx m q) : V h s521 := cc h o521 (a0 h)
private def s522 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,2,F⟩,⟨307,10,F⟩],1409,(S 1424),[2,7],N⟩
private def c522 : Cert := (.b 1416 (.b 1412 (.x 17 .t .a) (.k 3 (.g 5))) (.k 13 (.k 3 (.k 7 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 1423 (.u 1423) (.x 1423 (.d 1423 3 7) (.x 1423 (.u 1423) (.x 1423 (.d 1423 5 11) (.x 1423 (.u 1423) (.k 3 (.x 17 .t .l))))))))))))))))))))
private theorem o522 : G s522 c522 [] := by decide +kernel
private theorem i522 {m q} (h : Ctx m q) : V h s522 := cc h o522 (a0 h)
private def s523 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,2,F⟩,⟨307,10,F⟩],1447,(S 1460),[2,7],N⟩
private def c523 : Cert := (.b 1454 (.b 1450 (.x 17 .t .a) (.x 17 .t .a)) (.k 3 (.k 31 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 1459 (.u 1459) (.x 1459 (.d 1459 3 13) (.x 1459 (.u 1459) (.x 1459 (.d 1459 5 31) (.x 1459 (.u 1459) (.k 3 (.k 7 (.k 5 (.k 3 (.k 13 (.x 17 .t .l)))))))))))))))))))))))
private theorem o523 : G s523 c523 [] := by decide +kernel
private theorem i523 {m q} (h : Ctx m q) : V h s523 := cc h o523 (a0 h)
private def s524 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,2,F⟩,⟨307,10,F⟩],1441,(S 1472),[2,7],N⟩
private def c524 : Cert := (.k 11 (.k 3 (.k 5 (.b 1460 .z (.k 3 (.k 7 (.k 5 (.k 3 (.k 13 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 1471 (.u 1471) (.x 1471 (.d 1471 3 823) (.x 1471 (.u 1471) (.x 1471 (.d 1471 5 461) (.x 1471 (.u 1471) (.k 3 (.k 5 (.k 7 (.k 3 (.x 17 .t .l))))))))))))))))))))))))))))
private theorem o524 : G s524 c524 [s523] := by decide +kernel
private theorem i524 {m q} (h : Ctx m q) : V h s524 := cc h o524 (a1 (i523 h) (a0 h))
private def s525 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,2,F⟩,⟨307,10,F⟩],1511,(S 1524),[2,7],N⟩
private def c525 : Cert := (.b 1518 (.b 1514 (.x 17 .t (.x 17 (.u 17) (.q 1511 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 17)))) (.k 3 (.g 37))) (.k 7 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 1523 (.u 1523) (.x 1523 (.d 1523 3 7) (.x 1523 (.u 1523) (.x 1523 (.d 1523 5 11) (.x 1523 (.u 1523) (.k 5 (.k 3 (.k 11 (.x 17 .t (.x 17 (.u 17) .l))))))))))))))))))))))
private theorem o525 : G s525 c525 [] := by decide +kernel
private theorem i525 {m q} (h : Ctx m q) : V h s525 := cc h o525 (a0 h)
private def s526 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,2,F⟩,⟨307,10,F⟩],1481,(S 1508),[2,7],N⟩
private def c526 : Cert := (.b 1494 (.b 1488 (.b 1484 (.x 17 .t (.x 17 (.u 17) .a)) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 1487 (.u 1487) (.x 17 .t .l))))))))))))) (.x 17 .t (.x 17 (.u 17) .a))) (.k 5 (.k 3 (.b 1504 (.x 17 .t (.x 17 (.u 17) (.q 1499 .l (.k 19 (.g 3))))) (.k 5 (.g 11))))))
private theorem o526 : G s526 c526 [] := by decide +kernel
private theorem i526 {m q} (h : Ctx m q) : V h s526 := cc h o526 (a0 h)
private def s527 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,2,F⟩,⟨307,10,F⟩],1409,(S 1472),[2,7],N⟩
private def c527 : Cert := (.b 1440 (.b 1424 .z (.k 3 (.b 1434 .z (.k 5 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 1439 (.u 1439) (.x 1439 (.d 1439 3 7) (.x 1439 (.u 1439) (.x 1439 (.d 1439 5 11) (.x 1439 (.u 1439) (.k 11 (.k 3 (.k 5 (.x 17 .t .l))))))))))))))))))))))) .z)
private theorem o527 : G s527 c527 [s522,s521,s524] := by decide +kernel
private theorem i527 {m q} (h : Ctx m q) : V h s527 := cc h o527 (a1 (i522 h) (a1 (i521 h) (a1 (i524 h) (a0 h))))
private def s528 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,2,F⟩,⟨307,6,F⟩],1265,(S 1536),[2,7],N⟩
private def c528 : Cert := (.x 307 (.d 307 7 659) (.x 307 (.u 307) (.x 307 (.d 307 3 43) (.x 307 (.u 307) (.k 5 (.k 7 (.k 3 (.k 31 (.k 19 (.k 3 (.b 1400 (.b 1338 .z (.k 13 (.k 3 (.k 17 (.k 5 (.k 3 (.k 19 (.k 7 (.k 3 .z))))))))) (.k 3 (.k 23 (.k 5 (.k 3 (.b 1472 .z (.k 3 (.k 5 (.k 7 (.k 3 (.b 1508 .z (.k 3 (.b 1524 .z (.k 5 (.k 3 (.k 11 (.x 17 .t (.x 17 (.u 17) (.q 1531 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.k 3 (.g 5)))))))))))))))))))))))))))))))
private theorem o528 : G s528 c528 [s520,s519,s527,s526,s525] := by decide +kernel
private theorem i528 {m q} (h : Ctx m q) : V h s528 := cc h o528 (a1 (i520 h) (a1 (i519 h) (a1 (i527 h) (a1 (i526 h) (a1 (i525 h) (a0 h))))))
private def s529 : State := ⟨[⟨3,9,F⟩,⟨5,6,F⟩,⟨17,2,F⟩,⟨307,4,F⟩],1039,(S 1536),[2,7],N⟩
private def c529 : Cert := (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 1264 (.b 1146 .a (.x 307 (.d 307 5 1051) (.x 307 (.u 307) (.x 307 (.d 307 7 659) (.x 307 (.u 307) (.x 307 (.d 307 3 43) (.x 307 (.u 307) (.k 31 (.k 3 (.b 1206 (.b 1178 .z (.k 3 (.b 1194 (.b 1188 .z (.k 29 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 1193 (.d 1193 2 199) (.k 5 (.k 3 (.k 11 (.x 17 .t .l))))))))))))))))) .z))) .z)))))))))) (.x 307 (.d 307 5 1051) (.x 307 (.u 307) .z))))))
private theorem o529 : G s529 c529 [s514,s512,s513,s517,s528] := by decide +kernel
private theorem i529 {m q} (h : Ctx m q) : V h s529 := cc h o529 (a1 (i514 h) (a1 (i512 h) (a1 (i513 h) (a1 (i517 h) (a1 (i528 h) (a0 h))))))
private def s530 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨311,10,F⟩],1423,(S 1432),[2,7,307],N⟩
private def c530 : Cert := (.b 1428 (.q 1423 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.q 1429 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)))
private theorem o530 : G s530 c530 [] := by decide +kernel
private theorem i530 {m q} (h : Ctx m q) : V h s530 := cc h o530 (a0 h)
private def s531 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨311,10,F⟩],987,(S 1442),[2,7,307],N⟩
private def c531 : Cert := (.k 3 (.k 23 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 1196 .a (.k 3 (.k 11 (.b 1316 .a (.k 3 (.b 1380 .a (.b 1412 .a (.k 3 (.k 5 (.k 13 (.k 3 (.k 7 (.b 1432 .z (.b 1438 (.q 1433 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))) (.q 1439 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 11))))))))))))))))))))))))
private theorem o531 : G s531 c531 [s530] := by decide +kernel
private theorem i531 {m q} (h : Ctx m q) : V h s531 := cc h o531 (a1 (i530 h) (a0 h))
private def s532 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,2,F⟩,⟨307,1,F⟩],309,N,[2,7],N⟩
private def c532 : Cert := (.x 307 (.u 307) (.x 307 (.d 307 3 43) (.x 307 (.u 307) (.k 3 (.b 1536 (.b 692 .a (.k 3 (.k 5 (.k 17 (.k 3 (.b 1038 (.b 854 (.b 774 (.b 736 .a (.k 11 (.x 3 (.r 3 1093 F .t) .a))) (.k 5 (.k 3 (.k 19 (.k 11 (.k 3 (.k 5 (.x 3 (.r 3 1093 F .t) .a)))))))) (.k 3 (.x 3 (.r 3 1093 F .t) (.x 3 (.u 3) .a)))) (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .z))))))))) .t)))))
private theorem o532 : G s532 c532 [s529] := by decide +kernel
private theorem i532 {m q} (h : Ctx m q) : V h s532 := cc h o532 (a1 (i529 h) (a0 h))
private def s533 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨313,10,F⟩],1171,(S 1402),[2,7],N⟩
private def c533 : Cert := (.b 1282 .a (.b 1342 .a (.k 17 (.k 5 (.k 3 (.k 19 (.k 7 (.k 3 (.k 5 (.k 23 (.k 3 (.b 1382 (.b 1372 .a (.b 1378 (.q 1373 .l (.k 5 (.g 3))) (.k 7 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))) (.k 3 (.k 5 (.k 19 (.k 3 (.k 13 (.k 7 (.k 3 (.k 11 (.q 1399 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) .l))))))))) (.g 3))))))))))))))))))))))
private theorem o533 : G s533 c533 [] := by decide +kernel
private theorem i533 {m q} (h : Ctx m q) : V h s533 := cc h o533 (a0 h)
private def s534 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨317,10,F⟩],1303,(S 1326),[2,7,313],N⟩
private def c534 : Cert := (.b 1314 (.b 1308 (.q 1303 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 7 (.k 3 (.g 13)))) (.k 5 (.k 3 (.b 1322 (.q 1319 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))))) (.k 3 (.g 5))))))
private theorem o534 : G s534 c534 [] := by decide +kernel
private theorem i534 {m q} (h : Ctx m q) : V h s534 := cc h o534 (a0 h)
private def s535 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨317,9,F⟩],319,N,[2,7,313],N⟩
private def c535 : Cert := (.x 317 (.d 317 2 53) (.k 11 (.k 3 (.k 17 (.k 5 (.k 3 (.k 7 (.b 1326 (.b 662 .a (.k 3 (.k 5 (.k 23 (.k 3 (.k 11 (.b 944 (.b 798 .a (.k 17 (.k 3 (.k 11 (.k 5 (.k 3 (.x 3 (.r 3 1093 F .t) .a))))))) (.k 3 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 1120 .a (.k 19 (.b 1220 .a (.k 3 (.b 1274 .a (.k 3 (.b 1302 (.b 1290 .a (.b 1296 .a (.q 1297 .l (.k 3 (.n (.x 3 (.d 3 13 797161) .l)))))) .z))))))))))))))))))))) .t))))))))
private theorem o535 : G s535 c535 [s534] := by decide +kernel
private theorem i535 {m q} (h : Ctx m q) : V h s535 := cc h o535 (a1 (i534 h) (a0 h))
private def s536 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨313,1,F⟩],315,N,[2,7],N⟩
private def c536 : Cert := (.x 313 (.d 313 2 157) (.x 313 (.d 313 3 181) (.x 313 (.u 313) (.x 313 (.d 313 5 11) (.x 313 (.d 313 2 157) (.x 313 (.d 313 7 29) (.x 313 (.u 313) (.x 313 (.d 313 3 181) (.x 313 (.d 313 2 157) (.k 3 (.b 1402 (.b 666 .a (.k 23 (.k 3 (.k 11 (.b 972 (.b 808 .a (.x 3 (.r 3 1093 F .t) .a)) (.k 7 (.k 3 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 1170 .a .z)))))))))))))) .t)))))))))))
private theorem o536 : G s536 c536 [s533] := by decide +kernel
private theorem i536 {m q} (h : Ctx m q) : V h s536 := cc h o536 (a1 (i533 h) (a0 h))
private def s537 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,2,F⟩],307,(S 312),[2,7],N⟩
private def c537 : Cert := (.q 307 .z (.x 17 (.d 17 3 307) (.x 17 (.u 17) (.k 3 (.n (.x 311 (.u 311) (.x 311 (.d 311 3 19) (.x 311 (.u 311) (.x 311 (.d 311 5 11) (.x 311 (.u 311) (.x 311 (.d 311 7 197) (.x 311 (.u 311) (.x 311 (.d 311 3 19) (.x 311 (.u 311) (.b 1442 (.b 672 .a (.b 986 (.b 814 .a (.k 5 (.k 19 (.k 3 (.x 3 (.r 3 1093 F .t) .a))))) .z)) .t)))))))))))))))
private theorem o537 : G s537 c537 [s532,s531] := by decide +kernel
private theorem i537 {m q} (h : Ctx m q) : V h s537 := cc h o537 (a1 (i532 h) (a1 (i531 h) (a0 h)))
private def s538 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,2,F⟩],299,(S 328),[2,7],N⟩
private def c538 : Cert := (.k 13 (.k 7 (.k 3 (.k 5 (.b 318 (.b 312 .z (.x 17 (.d 17 3 307) (.x 17 (.u 17) (.q 313 .z (.k 3 (.n (.x 317 (.d 317 2 53) (.x 317 (.d 317 3 7) (.x 317 (.u 317) (.x 317 (.d 317 5 11) (.x 317 (.d 317 2 53) (.x 317 (.d 317 7 43) (.x 317 (.u 317) (.x 317 (.d 317 3 7) .z)))))))))))))) (.x 17 (.d 17 3 307) (.x 17 (.u 17) (.k 11 (.k 3 (.k 17 (.k 5 (.g 3))))))))))))
private theorem o538 : G s538 c538 [s537,s536,s535] := by decide +kernel
private theorem i538 {m q} (h : Ctx m q) : V h s538 := cc h o538 (a1 (i537 h) (a1 (i536 h) (a1 (i535 h) (a0 h))))
private def s539 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,2,F⟩],211,(S 264),[2,7],N⟩
private def c539 : Cert := (.b 236 (.b 224 (.b 218 (.b 214 .a (.k 5 (.g 7))) (.k 3 (.k 13 (.n (.x 223 (.u 223) (.k 3 (.x 3 (.r 3 1093 F .l) .l))))))) .z) (.k 3 (.b 252 .z (.k 11 (.k 3 (.b 260 .z (.k 3 (.n (.x 263 (.u 263) (.x 263 (.d 263 3 7) (.x 263 (.u 263) (.k 5 (.k 3 (.b 9582 (.b 1606 (.b 658 .a (.x 17 (.d 17 3 307) .a)) (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) .z))))))) .t))))))))))))))
private theorem o539 : G s539 c539 [s221,s425,s424,s423] := by decide +kernel
private theorem i539 {m q} (h : Ctx m q) : V h s539 := cc h o539 (a1 (i221 h) (a1 (i425 h) (a1 (i424 h) (a1 (i423 h) (a0 h)))))
private def s540 : State := ⟨[⟨3,9,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨331,4,F⟩],839,(S 1126),[2,7],N⟩
private def c540 : Cert := (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 972 .a (.k 7 (.k 3 (.b 1048 .a (.b 1086 .a (.b 1106 .a (.k 3 (.b 1118 (.b 1114 (.q 1109 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 11 (.g 3))) (.k 5 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.k 19 (.q 1123 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)))))))))))))))
private theorem o540 : G s540 c540 [] := by decide +kernel
private theorem i540 {m q} (h : Ctx m q) : V h s540 := cc h o540 (a0 h)
private def s541 : State := ⟨[⟨3,12,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨337,4,F⟩],1029,(S 1062),[2,7],N⟩
private def c541 : Cert := (.k 3 (.b 1046 (.b 1038 .a (.b 1042 .a (.k 7 (.g 5)))) (.k 3 (.b 1056 (.b 1052 (.q 1049 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))) (.k 3 (.g 5))) (.k 7 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 1061 (.d 1061 2 59) .l))))))))))))))))))
private theorem o541 : G s541 c541 [] := by decide +kernel
private theorem i541 {m q} (h : Ctx m q) : V h s541 := cc h o541 (a0 h)
private def s542 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨337,4,F⟩],339,N,[2,7],N⟩
private def c542 : Cert := (.k 3 (.k 11 (.k 7 (.k 3 (.b 1062 (.b 608 .a (.k 3 (.k 13 (.b 806 (.b 702 .a (.k 19 (.k 3 (.k 7 (.b 756 (.b 732 (.b 720 (.b 714 (.x 3 (.r 3 1093 F .t) .a) (.k 5 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 7 (.k 3 (.k 5 (.x 3 .t .a))))) (.x 3 .t .a)) (.x 3 .t .a)))))) (.k 3 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 926 .a (.k 3 (.b 994 .a (.k 5 (.b 1028 .a .z)))))))))))))))) .t)))))
private theorem o542 : G s542 c542 [s541] := by decide +kernel
private theorem i542 {m q} (h : Ctx m q) : V h s542 := cc h o542 (a1 (i541 h) (a0 h))
private def s543 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨347,6,F⟩],587,(S 756),[2,7],N⟩
private def c543 : Cert := (.b 666 .a (.k 23 (.k 3 (.k 11 (.b 714 (.b 694 (.b 684 (.b 678 (.x 3 (.r 3 1093 F .t) .a) (.k 7 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 5 (.k 3 (.k 13 (.x 3 .t .a))))) (.k 5 (.k 17 (.k 3 (.b 708 (.b 704 (.x 3 .t .a) (.k 3 (.g 7))) (.x 3 .t .a)))))) (.k 5 (.k 3 (.b 738 (.b 728 (.b 724 (.x 3 .t .a) (.k 5 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.k 17 (.x 3 .t .a)))) (.x 3 .t .a)))))))))
private theorem o543 : G s543 c543 [] := by decide +kernel
private theorem i543 {m q} (h : Ctx m q) : V h s543 := cc h o543 (a0 h)
private def s544 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨347,6,F⟩],349,(S 974),[2,7],N⟩
private def c544 : Cert := (.b 584 .a (.k 3 (.b 756 .z (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 858 .a (.b 914 .a (.k 3 (.k 7 (.b 946 .a (.b 960 (.b 954 .a (.k 5 (.k 3 (.g 7)))) (.k 31 (.k 3 (.k 5 (.b 970 (.q 967 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.q 971 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 7)))))))))))))))))))))
private theorem o544 : G s544 c544 [s543] := by decide +kernel
private theorem i544 {m q} (h : Ctx m q) : V h s544 := cc h o544 (a1 (i543 h) (a0 h))
private def s545 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨349,6,F⟩],665,(S 750),[2,7,347],N⟩
private def c545 : Cert := (.k 5 (.k 23 (.k 3 (.k 11 (.b 710 (.b 692 (.b 682 (.b 678 (.x 3 .t .a) (.k 7 (.g 3))) (.b 688 (.x 3 .t .a) (.k 13 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 3 (.k 5 (.k 17 (.k 3 (.b 706 (.x 3 .t .a) (.k 7 (.n (.x 3 (.d 3 7 1093) .l))))))))) (.k 3 (.k 23 (.k 5 (.k 3 (.b 734 (.b 726 (.b 722 (.x 3 .t .a) (.k 3 (.g 5))) (.b 730 (.x 3 .t .a) (.k 17 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 3 (.k 11 (.x 3 .t .a)))))))))))))
private theorem o545 : G s545 c545 [] := by decide +kernel
private theorem i545 {m q} (h : Ctx m q) : V h s545 := cc h o545 (a0 h)
private def s546 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨349,6,F⟩],751,(S 958),[2,7,347],N⟩
private def c546 : Cert := (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 848 .a (.k 3 (.k 23 (.b 904 .a (.k 5 (.b 932 .a (.k 3 (.k 5 (.b 948 (.b 942 .a (.k 23 (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))) (.k 13 (.k 3 (.q 953 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 5 (.g 3))))))))))))))))))))
private theorem o546 : G s546 c546 [] := by decide +kernel
private theorem i546 {m q} (h : Ctx m q) : V h s546 := cc h o546 (a0 h)
private def s547 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩],331,(S 340),[2,7],N⟩
private def c547 : Cert := (.b 336 (.q 331 (.x 331 (.u 331) (.x 331 (.d 331 3 7) (.x 331 (.u 331) (.k 3 (.k 5 (.b 1126 (.b 616 .a (.b 834 (.b 718 .a (.b 774 (.b 746 (.b 732 .a (.x 3 (.r 3 1093 F .t) .a)) (.k 3 (.k 7 (.x 3 .t .a)))) (.k 5 (.k 3 (.k 19 (.k 11 (.k 3 (.k 5 (.x 3 .t .a))))))))) (.k 5 (.k 3 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .z))))))) .t)))))) (.k 3 (.g 5))) (.q 337 (.x 337 (.d 337 2 13) (.x 337 (.d 337 3 43) (.x 337 (.u 337) .z))) (.g 3)))
private theorem o547 : G s547 c547 [s540,s542] := by decide +kernel
private theorem i547 {m q} (h : Ctx m q) : V h s547 := cc h o547 (a1 (i540 h) (a1 (i542 h) (a0 h)))
private def s548 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨353,4,F⟩],659,(S 738),[2,7],N⟩
private def c548 : Cert := (.b 698 (.b 678 (.b 668 (.b 664 (.x 3 .t .a) (.k 5 (.g 23))) (.k 3 (.k 11 (.x 3 .t .a)))) (.k 7 (.k 3 (.b 690 (.b 686 (.x 3 .t .a) (.k 3 (.g 13))) (.b 694 (.x 3 .t .a) (.k 5 (.g 17))))))) (.k 3 (.b 720 (.b 710 (.b 706 (.x 3 .t .a) (.k 7 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.k 23 (.k 5 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))))) (.k 7 (.k 3 (.k 5 (.b 732 (.x 3 .t .a) (.x 3 .t .a))))))))
private theorem o548 : G s548 c548 [] := by decide +kernel
private theorem i548 {m q} (h : Ctx m q) : V h s548 := cc h o548 (a0 h)
private def s549 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨353,4,F⟩],585,(S 928),[2,7],N⟩
private def c549 : Cert := (.k 3 (.b 738 (.b 658 (.b 622 .a (.k 7 (.k 5 (.k 3 (.k 17 (.b 644 .a (.k 3 (.b 652 (.x 3 (.r 3 1093 F .t) .a) (.x 3 .t .a))))))))) .z) (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 828 .a (.b 878 .a (.k 3 (.b 904 .a (.k 5 (.b 918 (.b 912 .a (.k 11 (.k 3 (.g 7)))) (.b 924 (.q 919 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 13))) (.k 5 (.g 3)))))))))))))))))
private theorem o549 : G s549 c549 [s548] := by decide +kernel
private theorem i549 {m q} (h : Ctx m q) : V h s549 := cc h o549 (a1 (i548 h) (a0 h))
private def s550 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨359,4,F⟩],643,(S 716),[2,7],N⟩
private def c550 : Cert := (.b 678 (.b 660 (.b 652 (.b 648 (.x 3 .t .a) (.k 11 (.g 3))) (.b 656 (.x 3 .t .a) (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))) (.b 670 (.b 666 (.x 3 .t .a) (.k 23 (.g 3))) (.k 11 (.x 3 .t .a)))) (.k 7 (.k 3 (.b 700 (.b 692 (.b 688 (.x 3 .t .a) (.k 13 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.k 5 (.k 17 (.g 3))))) (.b 708 (.b 704 (.x 3 .t .a) (.k 3 (.g 7))) (.b 712 (.x 3 .t .a) (.k 23 (.g 5))))))))
private theorem o550 : G s550 c550 [] := by decide +kernel
private theorem i550 {m q} (h : Ctx m q) : V h s550 := cc h o550 (a0 h)
private def s551 : State := ⟨[⟨3,7,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨359,4,F⟩],809,(S 890),[2,7],N⟩
private def c551 : Cert := (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 848 .a (.k 3 (.k 23 (.b 872 .a (.k 3 (.k 5 (.b 884 (.b 880 (.q 877 .l (.g 3)) (.q 881 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))) (.k 3 (.q 887 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 7)))))))))))))))
private theorem o551 : G s551 c551 [] := by decide +kernel
private theorem i551 {m q} (h : Ctx m q) : V h s551 := cc h o551 (a0 h)
private def s552 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨359,4,F⟩],573,(S 890),[2,7],N⟩
private def c552 : Cert := (.k 3 (.k 5 (.b 716 (.b 642 (.b 608 .a (.k 3 (.k 13 (.b 628 (.b 620 .a (.k 3 (.k 7 (.k 5 (.g 3))))) (.k 17 (.b 636 (.x 3 (.r 3 1093 F .t) .a) (.k 7 (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))))))))) .z) (.k 3 (.b 800 (.b 758 (.b 738 (.b 728 (.b 724 (.x 3 .t .a) (.k 5 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.k 17 (.x 3 .t .a)))) (.x 3 .t .a)) (.k 3 (.x 3 .t (.x 3 (.u 3) .a)))) (.k 3 (.k 11 (.k 5 (.k 3 (.x 3 .t .z))))))))))
private theorem o552 : G s552 c552 [s550,s551] := by decide +kernel
private theorem i552 {m q} (h : Ctx m q) : V h s552 := cc h o552 (a1 (i550 h) (a1 (i551 h) (a0 h)))
private def s553 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨367,10,F⟩],625,(S 690),[2,7],N⟩
private def c553 : Cert := (.k 5 (.k 3 (.k 17 (.b 660 (.b 646 (.b 638 (.b 634 (.x 3 .t .a) (.k 5 (.g 7))) (.k 3 (.x 3 .t .a))) (.b 654 (.b 650 (.x 3 .t .a) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 5 (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))))) (.b 676 (.b 668 (.b 664 (.x 3 .t .a) (.k 5 (.g 23))) (.k 3 (.k 11 (.x 3 .t .a)))) (.b 684 (.b 680 (.x 3 .t .a) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 5 (.k 3 (.g 13)))))))))
private theorem o553 : G s553 c553 [] := by decide +kernel
private theorem i553 {m q} (h : Ctx m q) : V h s553 := cc h o553 (a0 h)
private def s554 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨367,10,F⟩],691,(S 764),[2,7],N⟩
private def c554 : Cert := (.b 726 (.b 708 (.b 700 (.b 696 (.x 3 .t .a) (.k 17 (.g 3))) (.b 704 (.x 3 .t .a) (.k 3 (.g 7)))) (.b 718 (.b 714 (.x 3 .t .a) (.k 5 (.g 3))) (.b 722 (.x 3 .t .a) (.k 3 (.g 5))))) (.b 746 (.b 736 (.b 732 (.x 3 .t .a) (.x 3 .t .a)) (.k 11 (.x 3 .t (.x 3 (.u 3) .a)))) (.k 3 (.k 7 (.x 3 .t (.x 3 (.u 3) .a))))))
private theorem o554 : G s554 c554 [] := by decide +kernel
private theorem i554 {m q} (h : Ctx m q) : V h s554 := cc h o554 (a0 h)
private def s555 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨367,10,F⟩],691,(S 844),[2,7],N⟩
private def c555 : Cert := (.b 764 .z (.k 3 (.k 13 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 806 .a (.k 3 (.b 826 .a (.b 836 (.b 832 .a (.k 7 (.g 5))) (.k 3 (.q 839 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 29 (.g 3)))))))))))))))))
private theorem o555 : G s555 c555 [s554] := by decide +kernel
private theorem i555 {m q} (h : Ctx m q) : V h s555 := cc h o555 (a1 (i554 h) (a0 h))
private def s556 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩],361,(S 368),[2,7],N⟩
private def c556 : Cert := (.k 19 (.k 3 (.k 5 (.n (.x 367 (.u 367) (.x 367 (.d 367 3 13) (.x 367 (.u 367) (.x 367 (.d 367 5 11) (.x 367 (.u 367) (.x 367 (.d 367 7 113) (.x 367 (.u 367) (.x 367 (.d 367 3 13) (.x 367 (.u 367) (.k 3 (.k 7 (.b 844 (.b 562 .a (.b 690 (.b 624 (.b 592 .a (.b 608 (.b 600 .a (.b 604 (.x 3 (.r 3 1093 F .t) .a) (.k 5 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 3 (.k 13 (.b 618 (.x 3 .t .a) (.x 3 .t .a)))))) .z) .z)) .t))))))))))))))))
private theorem o556 : G s556 c556 [s553,s555] := by decide +kernel
private theorem i556 {m q} (h : Ctx m q) : V h s556 := cc h o556 (a1 (i553 h) (a1 (i555 h) (a0 h)))
private def s557 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩],331,(S 350),[2,7],N⟩
private def c557 : Cert := (.b 340 .z (.k 11 (.k 7 (.k 3 (.q 347 (.x 347 (.u 347) (.x 347 (.d 347 3 7) (.x 347 (.u 347) (.x 347 (.d 347 5 311) (.x 347 (.u 347) (.b 974 .z .t)))))) (.n (.x 349 (.d 349 2 7) (.x 349 (.d 349 3 19) (.x 349 (.u 349) (.x 349 (.d 349 5 31) (.x 349 (.d 349 2 7) (.k 3 (.b 958 (.b 582 .a (.k 11 (.k 3 (.b 750 (.b 664 (.b 624 .a (.k 5 (.k 3 (.k 17 (.b 648 .a (.k 11 (.k 3 (.b 658 .a (.x 3 (.r 3 1093 F .t) .a))))))))) .z) .z)))) .t)))))))))))))
private theorem o557 : G s557 c557 [s547,s544,s545,s546] := by decide +kernel
private theorem i557 {m q} (h : Ctx m q) : V h s557 := cc h o557 (a1 (i547 h) (a1 (i544 h) (a1 (i545 h) (a1 (i546 h) (a0 h)))))
private def s558 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨373,4,F⟩],613,(S 674),[2,7],N⟩
private def c558 : Cert := (.b 642 (.b 628 (.b 620 (.b 616 (.x 3 .t .a) (.x 3 .t .a)) (.k 3 (.k 7 (.k 5 (.g 3))))) (.k 17 (.b 636 (.x 3 .t .a) (.k 7 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))))) (.b 658 (.b 650 (.b 646 (.x 3 .t .a) (.x 3 .t .a)) (.k 3 (.x 3 .t .a))) (.b 666 (.b 662 (.x 3 .t .a) (.k 3 (.g 5))) (.k 23 (.k 3 (.k 11 (.n (.x 3 (.d 3 7 1093) .l))))))))
private theorem o558 : G s558 c558 [] := by decide +kernel
private theorem i558 {m q} (h : Ctx m q) : V h s558 := cc h o558 (a0 h)
private def s559 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨373,4,F⟩],709,(S 742),[2,7],N⟩
private def c559 : Cert := (.b 726 (.b 718 (.b 714 (.x 3 .t .a) (.k 5 (.g 3))) (.b 722 (.x 3 .t (.x 3 (.u 3) .a)) (.k 3 (.g 5)))) (.b 734 (.b 730 (.x 3 .t (.x 3 (.u 3) .a)) (.k 17 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) (.k 3 (.k 11 (.x 3 .t (.x 3 (.u 3) .a))))))
private theorem o559 : G s559 c559 [] := by decide +kernel
private theorem i559 {m q} (h : Ctx m q) : V h s559 := cc h o559 (a0 h)
private def s560 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨373,4,F⟩],743,(S 814),[2,7],N⟩
private def c560 : Cert := (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 778 .a (.k 19 (.k 11 (.k 3 (.k 5 (.b 800 .a (.k 3 (.k 11 (.k 5 (.k 3 (.q 809 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.q 811 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))) (.g 3)))))))))))))))))))
private theorem o560 : G s560 c560 [] := by decide +kernel
private theorem i560 {m q} (h : Ctx m q) : V h s560 := cc h o560 (a0 h)
private def s561 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨373,4,F⟩],557,(S 814),[2,7],N⟩
private def c561 : Cert := (.b 674 (.b 612 (.b 584 .a (.k 3 (.b 600 (.b 594 (.b 590 (.x 3 (.r 3 1093 F .t) .a) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 5 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))) (.b 606 (.x 3 .t .a) (.x 3 .t .a))))) .z) (.k 3 (.b 742 (.b 708 (.b 692 (.b 684 (.b 680 (.x 3 .t .a) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 5 (.k 3 (.k 13 (.n (.x 3 (.d 3 7 1093) .l)))))) (.k 3 (.k 5 (.k 17 (.k 3 (.b 704 (.x 3 .t .a) (.k 3 (.g 7)))))))) .z) .z)))
private theorem o561 : G s561 c561 [s558,s559,s560] := by decide +kernel
private theorem i561 {m q} (h : Ctx m q) : V h s561 := cc h o561 (a1 (i558 h) (a1 (i559 h) (a1 (i560 h) (a0 h))))
private def s562 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨379,6,F⟩],609,(S 662),[2,7],N⟩
private def c562 : Cert := (.k 3 (.k 13 (.b 638 (.b 626 (.b 620 (.b 616 (.x 3 .t .a) (.x 3 .t .a)) (.k 3 (.k 7 (.g 5)))) (.k 3 (.k 17 (.b 634 (.x 3 .t .a) (.k 5 (.g 7)))))) (.k 3 (.b 652 (.b 646 (.x 3 .t .a) (.x 3 .t .a)) (.b 658 (.x 3 .t .a) (.x 3 .t .a)))))))
private theorem o562 : G s562 c562 [] := by decide +kernel
private theorem i562 {m q} (h : Ctx m q) : V h s562 := cc h o562 (a0 h)
private def s563 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨379,6,F⟩],673,(S 728),[2,7],N⟩
private def c563 : Cert := (.b 700 (.b 686 (.b 680 (.b 676 (.x 3 .t .a) (.x 3 .t .a)) (.k 3 (.x 3 .t .a))) (.k 3 (.k 13 (.b 696 (.x 3 .t (.x 3 (.u 3) .a)) (.k 17 (.g 3)))))) (.b 714 (.b 708 (.b 704 (.x 3 .t (.x 3 (.u 3) .a)) (.k 3 (.g 7))) (.x 3 .t (.x 3 (.u 3) .a))) (.k 5 (.k 3 (.b 724 (.x 3 .t (.x 3 (.u 3) .a)) (.k 5 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)))))))))
private theorem o563 : G s563 c563 [] := by decide +kernel
private theorem i563 {m q} (h : Ctx m q) : V h s563 := cc h o563 (a0 h)
private def s564 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨379,6,F⟩],557,(S 662),[2,7],N⟩
private def c564 : Cert := (.b 608 (.b 582 (.b 570 .a (.b 576 (.x 3 (.r 3 1093 F .t) .a) (.x 3 (.r 3 1093 F .t) .a))) (.k 11 (.k 3 (.b 598 (.b 592 (.x 3 .t .a) (.x 3 .t .a)) (.b 604 (.x 3 .t .a) (.k 5 (.n (.x 3 (.d 3 7 1093) .l)))))))) .z)
private theorem o564 : G s564 c564 [s562] := by decide +kernel
private theorem i564 {m q} (h : Ctx m q) : V h s564 := cc h o564 (a1 (i562 h) (a0 h))
private def s565 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩],379,(S 382),[2,7],N⟩
private def c565 : Cert := (.q 379 (.x 379 (.u 379) (.x 379 (.d 379 3 61) (.x 379 (.u 379) (.x 379 (.d 379 5 11) (.x 379 (.u 379) (.k 3 (.b 786 (.b 548 .a (.k 3 (.k 19 (.k 7 (.k 3 (.b 662 .z (.k 3 (.k 5 (.k 23 (.k 3 (.k 11 (.b 728 .z (.k 3 (.k 17 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 760 .a (.b 774 .a (.k 5 (.k 3 (.k 19 (.k 11 (.k 3 (.g 5)))))))))))))))))))))))))))) .t))))))) (.g 3))
private theorem o565 : G s565 c565 [s564,s563] := by decide +kernel
private theorem i565 {m q} (h : Ctx m q) : V h s565 := cc h o565 (a1 (i564 h) (a1 (i563 h) (a0 h)))
private def s566 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨383,2,F⟩],605,(S 654),[2,7],N⟩
private def c566 : Cert := (.k 5 (.b 630 (.b 618 (.b 612 (.x 3 .t .a) (.x 3 .t .a)) (.b 624 (.x 3 .t .a) (.k 5 (.k 3 (.g 17))))) (.b 642 (.b 636 (.x 3 .t .a) (.k 7 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))) (.b 648 (.x 3 .t .a) (.k 11 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))))))
private theorem o566 : G s566 c566 [] := by decide +kernel
private theorem i566 {m q} (h : Ctx m q) : V h s566 := cc h o566 (a0 h)
private def s567 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨383,2,F⟩],745,(S 770),[2,7],N⟩
private def c567 : Cert := (.k 5 (.k 3 (.k 7 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 760 .a (.b 766 (.q 761 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.k 7 (.g 3))) (.k 13 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 383 (.d 383 3 147073) (.x 383 (.u 383) (.x 383 (.d 383 5 11) (.x 383 (.u 383) (.x 769 (.d 769 2 7) .l))))))))))))))))))))))))))))
private theorem o567 : G s567 c567 [] := by decide +kernel
private theorem i567 {m q} (h : Ctx m q) : V h s567 := cc h o567 (a0 h)
private def s568 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨383,2,F⟩],659,(S 712),[2,7],N⟩
private def c568 : Cert := (.b 684 (.b 672 (.b 666 (.b 662 (.x 3 .t .a) (.k 3 (.g 5))) (.k 23 (.k 3 (.g 11)))) (.b 678 (.x 3 .t .a) (.k 7 (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))))) (.k 5 (.k 3 (.k 13 (.b 702 (.b 696 (.x 3 .t (.x 3 (.u 3) .a)) (.k 17 (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)))))) (.k 19 (.k 3 (.k 7 (.x 3 .t (.x 3 (.u 3) .a))))))))))
private theorem o568 : G s568 c568 [] := by decide +kernel
private theorem i568 {m q} (h : Ctx m q) : V h s568 := cc h o568 (a0 h)
private def s569 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨383,2,F⟩],557,(S 654),[2,7],N⟩
private def c569 : Cert := (.b 604 (.b 580 (.b 568 (.b 562 .a (.x 3 (.r 3 1093 F .t) .a)) (.b 574 (.x 3 (.r 3 1093 F .t) .a) (.k 5 (.x 3 .t .a)))) (.k 7 (.k 11 (.k 3 (.b 596 (.b 592 (.x 3 .t .a) (.x 3 .t .a)) (.k 3 (.x 3 .t .a))))))) .z)
private theorem o569 : G s569 c569 [s566] := by decide +kernel
private theorem i569 {m q} (h : Ctx m q) : V h s569 := cc h o569 (a1 (i566 h) (a0 h))
private def s570 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨389,6,F⟩],547,(S 590),[2,7],N⟩
private def c570 : Cert := (.b 568 (.b 558 (.b 552 (.x 3 (.r 3 1093 F .t) .a) (.k 7 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 13 (.k 3 (.x 3 .t .a)))) (.b 580 (.b 574 (.x 3 .t .a) (.k 5 (.x 3 .t .a))) (.k 7 (.k 11 (.k 3 (.x 3 .t .a))))))
private theorem o570 : G s570 c570 [] := by decide +kernel
private theorem i570 {m q} (h : Ctx m q) : V h s570 := cc h o570 (a0 h)
private def s571 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨389,6,F⟩],725,(S 746),[2,7],N⟩
private def c571 : Cert := (.k 5 (.b 736 (.b 732 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .a)))) (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) .a)))))) (.k 11 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.b 742 (.q 739 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3)) (.q 743 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5))))))))))))
private theorem o571 : G s571 c571 [] := by decide +kernel
private theorem i571 {m q} (h : Ctx m q) : V h s571 := cc h o571 (a0 h)
private def s572 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨389,6,F⟩],641,(S 692),[2,7],N⟩
private def c572 : Cert := (.b 666 (.b 654 (.b 648 (.b 644 (.x 3 .t .a) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 11 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 5 (.k 3 (.b 662 (.x 3 .t .a) (.k 3 (.g 5)))))) (.k 23 (.k 3 (.k 11 (.b 682 (.b 678 (.x 3 .t (.x 3 (.u 3) .a)) (.k 7 (.g 3))) (.b 688 (.x 3 .t (.x 3 (.u 3) .a)) (.k 13 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))))))))
private theorem o572 : G s572 c572 [] := by decide +kernel
private theorem i572 {m q} (h : Ctx m q) : V h s572 := cc h o572 (a0 h)
private def s573 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨389,6,F⟩],547,(S 638),[2,7],N⟩
private def c573 : Cert := (.b 590 .z (.k 3 (.b 616 (.b 604 (.b 598 (.x 3 .t .a) (.x 3 .t .a)) (.k 5 (.b 612 (.x 3 .t .a) (.x 3 .t .a)))) (.b 628 (.b 622 (.x 3 .t .a) (.k 7 (.k 5 (.g 3)))) (.k 17 (.b 634 (.x 3 .t .a) (.k 5 (.g 7))))))))
private theorem o573 : G s573 c573 [s570] := by decide +kernel
private theorem i573 {m q} (h : Ctx m q) : V h s573 := cc h o573 (a1 (i570 h) (a0 h))
private def s574 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩],389,(S 392),[2,7],N⟩
private def c574 : Cert := (.q 389 (.x 389 (.d 389 2 13) (.x 389 (.d 389 3 7) (.x 389 (.u 389) (.x 389 (.d 389 5 11) (.x 389 (.d 389 2 13) (.k 17 (.k 3 (.k 5 (.b 746 (.b 544 .a (.k 5 (.b 638 .z (.k 3 (.b 692 .z (.k 3 (.k 5 (.k 17 (.k 3 (.b 724 (.b 712 (.b 706 (.x 3 .t (.x 3 (.u 3) .a)) (.k 7 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))))) (.k 23 (.k 5 (.k 3 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))))))) .z)))))))))) .t))))))))) (.g 17))
private theorem o574 : G s574 c574 [s573,s572,s571] := by decide +kernel
private theorem i574 {m q} (h : Ctx m q) : V h s574 := cc h o574 (a1 (i573 h) (a1 (i572 h) (a1 (i571 h) (a0 h))))
private def s575 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩],383,(S 392),[2,7],N⟩
private def c575 : Cert := (.b 388 (.q 383 (.x 383 (.u 383) (.k 5 (.k 3 (.b 770 (.b 548 .a (.k 3 (.k 19 (.k 7 (.k 3 (.b 654 .z (.k 5 (.k 3 (.b 712 .z (.k 23 (.k 5 (.k 3 (.b 744 (.b 732 (.b 726 (.b 722 (.x 3 .t (.x 3 (.u 3) .a)) (.k 3 (.g 5))) (.x 3 .t (.x 3 (.u 3) .a))) (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a)))) .z))))))))))))) .t)))) (.k 5 (.g 3))) .z)
private theorem o575 : G s575 c575 [s569,s568,s567,s574] := by decide +kernel
private theorem i575 {m q} (h : Ctx m q) : V h s575 := cc h o575 (a1 (i569 h) (a1 (i568 h) (a1 (i567 h) (a1 (i574 h) (a0 h)))))
private def s576 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨397,4,F⟩],675,(S 718),[2,7],N⟩
private def c576 : Cert := (.k 3 (.b 698 (.b 688 (.b 682 (.x 3 .t (.x 3 (.u 3) .a)) (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a)))) (.k 13 (.b 694 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))) (.k 5 (.g 17))))) (.k 3 (.b 710 (.b 706 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .a)))) (.k 7 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) .l)))))))) (.k 3 (.k 23 (.k 5 (.g 3))))))))
private theorem o576 : G s576 c576 [] := by decide +kernel
private theorem i576 {m q} (h : Ctx m q) : V h s576 := cc h o576 (a0 h)
private def s577 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨397,4,F⟩],541,(S 624),[2,7],N⟩
private def c577 : Cert := (.b 582 (.b 562 (.b 552 (.b 546 (.q 541 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 5))) (.x 3 .t .a)) (.k 7 (.k 3 (.x 3 .t .a)))) (.b 572 (.b 568 (.x 3 .t .a) (.x 3 .t .a)) (.k 3 (.k 5 (.x 3 .t .a))))) (.k 11 (.k 3 (.b 606 (.b 596 (.b 592 (.x 3 .t .a) (.x 3 .t .a)) (.k 3 (.b 602 (.x 3 .t .a) (.k 3 (.g 5))))) (.b 616 (.b 612 (.x 3 .t .a) (.x 3 .t .a)) (.b 620 (.x 3 .t .a) (.k 3 (.g 7))))))))
private theorem o577 : G s577 c577 [] := by decide +kernel
private theorem i577 {m q} (h : Ctx m q) : V h s577 := cc h o577 (a0 h)
private def s578 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨401,6,F⟩],541,(S 578),[2,7],N⟩
private def c578 : Cert := (.b 560 (.b 550 (.b 546 (.q 541 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 5))) (.x 3 .t .a)) (.k 19 (.k 7 (.k 3 (.x 3 .t .a))))) (.k 3 (.b 570 (.b 566 (.x 3 .t .a) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.b 574 (.x 3 .t .a) (.k 5 (.n (.x 3 (.d 3 7 1093) .l)))))))
private theorem o578 : G s578 c578 [] := by decide +kernel
private theorem i578 {m q} (h : Ctx m q) : V h s578 := cc h o578 (a0 h)
private def s579 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨401,6,F⟩],669,(S 706),[2,7],N⟩
private def c579 : Cert := (.k 3 (.k 11 (.b 690 (.b 682 (.b 678 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))) (.k 7 (.g 3))) (.b 686 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))) (.k 3 (.g 13)))) (.b 698 (.b 694 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .a)))) (.k 5 (.g 17))) (.k 3 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 701 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 19 (.g 3))))))))))))))
private theorem o579 : G s579 c579 [] := by decide +kernel
private theorem i579 {m q} (h : Ctx m q) : V h s579 := cc h o579 (a0 h)
private def s580 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨401,6,F⟩],619,(S 706),[2,7],N⟩
private def c580 : Cert := (.b 662 (.b 640 (.b 630 (.b 624 (.x 3 .t .a) (.k 5 (.k 3 (.g 17)))) (.b 636 (.x 3 .t (.x 3 (.u 3) .a)) (.k 7 (.g 3)))) (.b 652 (.b 646 (.x 3 .t (.x 3 (.u 3) .a)) (.x 3 .t (.x 3 (.u 3) .a))) (.b 658 (.x 3 .t (.x 3 (.u 3) .a)) (.x 3 .t (.x 3 (.u 3) .a))))) (.k 3 (.k 5 (.k 23 .z))))
private theorem o580 : G s580 c580 [s579] := by decide +kernel
private theorem i580 {m q} (h : Ctx m q) : V h s580 := cc h o580 (a1 (i579 h) (a0 h))
private def s581 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨401,3,F⟩],403,N,[2,7],N⟩
private def c581 : Cert := (.x 401 (.u 401) (.x 401 (.d 401 5 11) (.x 401 (.d 401 2 67) (.k 13 (.k 3 (.k 11 (.b 706 (.b 538 (.b 470 .a (.k 3 (.k 11 (.k 5 (.k 3 (.b 508 .a (.b 524 .a (.k 3 (.k 17 (.k 23 (.k 3 (.k 13 (.k 5 (.g 3)))))))))))))) (.k 7 (.b 618 (.b 578 .z (.k 3 (.k 7 (.k 11 (.k 3 (.b 602 (.b 594 (.b 590 (.x 3 .t .a) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 5 (.k 3 (.x 3 .t .a)))) (.k 3 (.k 5 (.b 612 (.x 3 .t .a) (.x 3 .t .a)))))))))) .z))) .t)))))))
private theorem o581 : G s581 c581 [s578,s580] := by decide +kernel
private theorem i581 {m q} (h : Ctx m q) : V h s581 := cc h o581 (a1 (i578 h) (a1 (i580 h) (a0 h)))
private def s582 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩],397,(S 400),[2,7],N⟩
private def c582 : Cert := (.q 397 (.x 397 (.d 397 2 199) (.x 397 (.d 397 3 31) (.x 397 (.u 397) (.k 3 (.b 718 (.b 536 .a (.k 3 (.k 7 (.b 624 .z (.k 5 (.k 3 (.k 17 (.b 674 (.b 652 (.b 642 (.b 636 (.x 3 .t .a) (.k 7 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))) (.b 648 (.x 3 .t (.x 3 (.u 3) .a)) (.k 11 (.g 3)))) (.b 664 (.b 658 (.x 3 .t (.x 3 (.u 3) .a)) (.x 3 .t (.x 3 (.u 3) .a))) (.k 5 (.k 23 (.k 3 (.k 11 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))))))) .z)))))))) .t))))) (.g 3))
private theorem o582 : G s582 c582 [s577,s576] := by decide +kernel
private theorem i582 {m q} (h : Ctx m q) : V h s582 := cc h o582 (a1 (i577 h) (a1 (i576 h) (a0 h)))
private def s583 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨409,2,F⟩],647,(S 682),[2,7],N⟩
private def c583 : Cert := (.b 664 (.b 656 (.b 652 (.x 3 .t (.x 3 (.u 3) .a)) (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a)))) (.k 3 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))))) (.k 5 (.k 23 (.k 3 (.k 11 (.b 678 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 673 .l (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))))))) (.k 7 (.g 3))))))))
private theorem o583 : G s583 c583 [] := by decide +kernel
private theorem i583 {m q} (h : Ctx m q) : V h s583 := cc h o583 (a0 h)
private def s584 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨409,2,F⟩],541,(S 608),[2,7],N⟩
private def c584 : Cert := (.b 574 (.b 558 (.b 550 (.b 546 (.q 541 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 5))) (.x 3 .t .a)) (.k 19 (.k 7 (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))))) (.k 13 (.k 3 (.b 568 (.x 3 .t .a) (.x 3 .t .a))))) (.k 5 (.b 592 (.b 584 (.b 580 (.x 3 .t .a) (.k 7 (.g 11))) (.k 3 (.x 3 .t .a))) (.b 600 (.b 596 (.x 3 .t .a) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.b 604 (.x 3 .t .a) (.k 5 (.n (.x 3 (.d 3 7 1093) .l))))))))
private theorem o584 : G s584 c584 [] := by decide +kernel
private theorem i584 {m q} (h : Ctx m q) : V h s584 := cc h o584 (a0 h)
private def s585 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨409,2,F⟩],535,(S 682),[2,7],N⟩
private def c585 : Cert := (.k 5 (.k 3 (.k 7 (.b 608 .z (.k 3 (.k 13 (.b 646 (.b 630 (.b 622 (.b 618 (.x 3 .t (.x 3 (.u 3) .a)) (.x 3 .t (.x 3 (.u 3) .a))) (.k 7 (.k 5 (.k 3 (.g 17))))) (.b 638 (.b 634 (.x 3 .t (.x 3 (.u 3) .a)) (.k 5 (.g 7))) (.k 3 (.x 3 .t (.x 3 (.u 3) .a))))) .z)))))))
private theorem o585 : G s585 c585 [s584,s583] := by decide +kernel
private theorem i585 {m q} (h : Ctx m q) : V h s585 := cc h o585 (a1 (i584 h) (a1 (i583 h) (a0 h)))
private def s586 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩],393,(S 410),[2,7],N⟩
private def c586 : Cert := (.k 3 (.k 5 (.b 404 (.b 400 .z (.q 401 (.x 401 (.d 401 2 67) (.x 401 (.d 401 3 7) .z)) (.g 13))) (.k 3 (.k 11 (.n (.x 409 (.d 409 2 41) (.k 3 (.k 7 (.k 5 (.k 3 (.b 682 (.b 534 (.b 474 .a (.k 5 (.k 3 (.b 506 .a (.k 3 (.b 522 (.b 516 (.b 512 .a (.k 3 (.g 5))) (.k 11 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))) (.b 528 (.q 523 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 17))) (.k 23 (.k 3 (.g 13)))))))))) .z) .t))))))))))))
private theorem o586 : G s586 c586 [s582,s581,s585] := by decide +kernel
private theorem i586 {m q} (h : Ctx m q) : V h s586 := cc h o586 (a1 (i582 h) (a1 (i581 h) (a1 (i585 h) (a0 h))))
private def s587 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩],331,(S 368),[2,7],N⟩
private def c587 : Cert := (.b 350 .z (.k 3 (.b 360 (.b 356 (.q 353 (.x 353 (.d 353 2 59) (.x 353 (.d 353 3 19) (.x 353 (.u 353) (.k 5 (.k 3 (.b 928 (.b 578 .a (.k 3 (.k 7 (.k 11 .z)))) .t)))))) (.g 5)) (.k 3 (.n (.x 359 (.u 359) (.x 359 (.d 359 3 7) (.x 359 (.u 359) (.k 19 (.k 3 (.k 5 (.b 890 (.b 572 .a .z) .t)))))))))) .z)))
private theorem o587 : G s587 c587 [s557,s549,s552,s556] := by decide +kernel
private theorem i587 {m q} (h : Ctx m q) : V h s587 := cc h o587 (a1 (i557 h) (a1 (i549 h) (a1 (i552 h) (a1 (i556 h) (a0 h)))))
private def s588 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨419,6,F⟩],645,(S 656),[2,7],N⟩
private def c588 : Cert := (.k 3 (.b 652 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 647 .l (.k 11 (.g 3))))))))) (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 653 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5))))))))))
private theorem o588 : G s588 c588 [] := by decide +kernel
private theorem i588 {m q} (h : Ctx m q) : V h s588 := cc h o588 (a0 h)
private def s589 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨419,6,F⟩],597,(S 656),[2,7],N⟩
private def c589 : Cert := (.k 3 (.b 626 (.b 612 (.b 606 (.b 602 (.x 3 .t (.x 3 (.u 3) .a)) (.k 3 (.g 5))) (.x 3 .t (.x 3 (.u 3) .a))) (.b 620 (.b 616 (.x 3 .t (.x 3 (.u 3) .a)) (.x 3 .t (.x 3 (.u 3) .a))) (.k 3 (.k 7 (.g 5))))) (.k 3 (.k 17 (.b 644 (.b 638 (.b 634 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))) (.k 5 (.g 7))) (.k 3 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .a)))))) .z)))))
private theorem o589 : G s589 c589 [s588] := by decide +kernel
private theorem i589 {m q} (h : Ctx m q) : V h s589 := cc h o589 (a1 (i588 h) (a0 h))
private def s590 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨419,6,F⟩],527,(S 656),[2,7],N⟩
private def c590 : Cert := (.k 17 (.k 23 (.k 3 (.k 13 (.k 5 (.k 3 (.k 7 (.b 596 (.b 568 (.b 554 (.b 548 (.b 544 (.q 541 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.k 5 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.k 19 (.g 7)))) (.k 3 (.b 562 (.x 3 .t .a) (.x 3 .t .a)))) (.b 582 (.b 576 (.b 572 (.x 3 .t .a) (.k 3 (.g 5))) (.x 3 .t .a)) (.k 11 (.k 3 (.b 592 (.x 3 .t (.x 3 (.u 3) .a)) (.x 3 .t (.x 3 (.u 3) .a))))))) .z))))))))
private theorem o590 : G s590 c590 [s589] := by decide +kernel
private theorem i590 {m q} (h : Ctx m q) : V h s590 := cc h o590 (a1 (i589 h) (a0 h))
private def s591 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨421,2,F⟩],625,(S 652),[2,7,419],N⟩
private def c591 : Cert := (.k 5 (.k 3 (.k 17 (.b 642 (.b 636 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))) (.k 7 (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .l)))))))) (.b 648 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 643 .l (.k 3 (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l)))))))))))))) (.k 11 (.g 3)))))))
private theorem o591 : G s591 c591 [] := by decide +kernel
private theorem i591 {m q} (h : Ctx m q) : V h s591 := cc h o591 (a0 h)
private def s592 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨421,2,F⟩],541,(S 594),[2,7,419],N⟩
private def c592 : Cert := (.b 566 (.b 554 (.b 548 (.b 544 (.q 541 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.k 5 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.k 19 (.g 7)))) (.k 3 (.b 562 (.x 3 .t .a) (.x 3 .t .a)))) (.k 3 (.b 582 (.b 576 (.b 572 (.x 3 .t .a) (.k 3 (.g 5))) (.x 3 .t .a)) (.k 11 (.k 3 (.b 590 (.x 3 .t (.x 3 (.u 3) .a)) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))))))))
private theorem o592 : G s592 c592 [] := by decide +kernel
private theorem i592 {m q} (h : Ctx m q) : V h s592 := cc h o592 (a0 h)
private def s593 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨421,2,F⟩],431,(S 530),[2,7,419],N⟩
private def c593 : Cert := (.b 478 .a (.b 504 (.b 492 .a (.k 17 (.k 3 (.k 7 (.q 499 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))))))) (.k 5 (.k 3 (.b 520 (.b 514 (.q 509 (.x 3 (.d 3 7 1093) .l) (.k 7 (.g 3))) (.k 5 (.k 11 (.g 3)))) (.b 526 (.q 521 (.x 3 (.d 3 7 1093) .l) (.q 523 (.x 3 (.d 3 7 1093) .l) (.g 3))) (.k 17 (.g 23))))))))
private theorem o593 : G s593 c593 [] := by decide +kernel
private theorem i593 {m q} (h : Ctx m q) : V h s593 := cc h o593 (a0 h)
private def s594 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨419,1,F⟩],421,N,[2,7],N⟩
private def c594 : Cert := (.x 419 (.u 419) (.x 419 (.d 419 3 13) (.x 419 (.u 419) (.x 419 (.d 419 5 31) (.x 419 (.u 419) (.b 656 (.b 526 (.b 470 .a (.k 3 (.k 11 (.k 5 (.k 3 (.b 502 (.b 490 .a (.b 496 .a (.k 7 (.q 499 .l (.g 3))))) (.b 514 (.b 508 (.q 503 (.x 3 (.d 3 7 1093) .l) (.k 5 (.g 3))) (.q 509 (.x 3 (.d 3 7 1093) .l) (.k 7 (.g 3)))) (.k 5 (.k 11 (.k 3 (.q 521 (.x 3 (.d 3 7 1093) .l) (.q 523 (.x 3 (.d 3 7 1093) .l) (.g 3))))))))))))) .z) .t))))))
private theorem o594 : G s594 c594 [s590] := by decide +kernel
private theorem i594 {m q} (h : Ctx m q) : V h s594 := cc h o594 (a1 (i590 h) (a0 h))
private def s595 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨431,6,F⟩],603,(S 630),[2,7],N⟩
private def c595 : Cert := (.k 3 (.k 5 (.b 618 (.b 612 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))) (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .a))))) (.b 624 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 619 .l (.k 3 (.g 7))))))))) (.k 5 (.k 3 (.g 17)))))))
private theorem o595 : G s595 c595 [] := by decide +kernel
private theorem i595 {m q} (h : Ctx m q) : V h s595 := cc h o595 (a0 h)
private def s596 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨431,6,F⟩],523,(S 574),[2,7],N⟩
private def c596 : Cert := (.b 548 (.b 536 (.b 530 (.b 526 (.q 523 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.k 17 (.g 23))) (.k 3 (.k 13 (.g 5)))) (.k 3 (.k 7 (.b 544 (.q 541 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.k 5 (.n (.x 3 (.d 3 7 1093) .l))))))) (.k 3 (.k 19 (.k 7 (.k 3 (.b 566 (.b 562 (.x 3 .t .a) (.x 3 .t .a)) (.k 3 (.x 3 .t (.x 3 (.u 3) .a)))))))))
private theorem o596 : G s596 c596 [] := by decide +kernel
private theorem i596 {m q} (h : Ctx m q) : V h s596 := cc h o596 (a0 h)
private def s597 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨431,6,F⟩],433,(S 522),[2,7],N⟩
private def c597 : Cert := (.b 476 .a (.k 3 (.b 500 (.b 490 (.b 484 .a (.k 5 (.q 487 (.x 3 (.d 3 7 1093) .l) (.g 3)))) (.b 496 (.q 491 (.x 3 (.d 3 7 1093) .l) (.k 17 (.g 3))) (.k 7 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 3 (.b 512 (.b 508 (.q 503 (.x 3 (.d 3 7 1093) .l) (.k 5 (.g 3))) (.q 509 (.x 3 (.d 3 7 1093) .l) (.g 7))) (.k 3 (.k 5 (.k 11 (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))))))))))
private theorem o597 : G s597 c597 [] := by decide +kernel
private theorem i597 {m q} (h : Ctx m q) : V h s597 := cc h o597 (a0 h)
private def s598 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨433,6,F⟩],607,(S 624),[2,7,431],N⟩
private def c598 : Cert := (.b 616 (.b 612 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))) (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .a))))) (.b 620 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 617 .l (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))) (.k 3 (.g 7))))
private theorem o598 : G s598 c598 [] := by decide +kernel
private theorem i598 {m q} (h : Ctx m q) : V h s598 := cc h o598 (a0 h)
private def s599 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨433,6,F⟩],541,(S 624),[2,7,431],N⟩
private def c599 : Cert := (.b 582 (.b 562 (.b 552 (.b 546 (.q 541 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 5))) (.x 3 .t .a)) (.k 7 (.k 3 (.x 3 .t .a)))) (.b 572 (.b 568 (.x 3 .t (.x 3 (.u 3) .a)) (.x 3 .t (.x 3 (.u 3) .a))) (.k 3 (.k 5 (.x 3 .t (.x 3 (.u 3) .a)))))) (.k 11 (.k 3 (.b 606 (.b 596 (.b 592 (.x 3 .t (.x 3 (.u 3) .a)) (.x 3 .t (.x 3 (.u 3) .a))) (.k 3 (.b 602 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))) (.k 3 (.g 5))))) .z))))
private theorem o599 : G s599 c599 [s598] := by decide +kernel
private theorem i599 {m q} (h : Ctx m q) : V h s599 := cc h o599 (a1 (i598 h) (a0 h))
private def s600 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨433,6,F⟩],437,N,[2,7,431],N⟩
private def c600 : Cert := (.k 19 (.b 624 (.b 524 (.b 480 .a (.k 13 (.k 3 (.k 5 (.b 506 (.b 496 (.b 492 (.q 487 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 17 (.g 3))) (.k 7 (.b 502 (.q 499 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.q 503 (.x 3 (.d 3 7 1093) .l) (.g 5))))) (.k 3 (.b 516 (.b 512 (.q 509 (.x 3 (.d 3 7 1093) .l) (.g 7)) (.k 3 (.g 5))) (.k 11 (.k 3 (.q 521 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l)))))))))))) (.k 3 (.k 17 (.k 23 (.k 3 (.k 13 (.k 5 (.k 3 (.k 7 .z))))))))) .t))
private theorem o600 : G s600 c600 [s599] := by decide +kernel
private theorem i600 {m q} (h : Ctx m q) : V h s600 := cc h o600 (a1 (i599 h) (a0 h))
private def s601 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨439,4,F⟩],591,(S 612),[2,7],N⟩
private def c601 : Cert := (.k 3 (.b 602 (.b 598 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))) (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .a))))) (.k 3 (.k 5 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 607 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.k 3 (.g 13)))))))))))))
private theorem o601 : G s601 c601 [] := by decide +kernel
private theorem i601 {m q} (h : Ctx m q) : V h s601 := cc h o601 (a0 h)
private def s602 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨439,4,F⟩],521,(S 564),[2,7],N⟩
private def c602 : Cert := (.b 542 (.b 532 (.b 526 (.q 521 (.x 3 (.d 3 7 1093) .l) (.q 523 (.x 3 (.d 3 7 1093) .l) (.g 3))) (.k 17 (.k 23 (.g 3)))) (.k 13 (.k 5 (.k 3 (.k 7 (.n (.x 3 (.d 3 7 1093) .l))))))) (.k 3 (.k 5 (.b 556 (.b 552 (.x 3 .t .a) (.k 7 (.g 3))) (.b 560 (.x 3 .t (.x 3 (.u 3) .a)) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)))))))))
private theorem o602 : G s602 c602 [] := by decide +kernel
private theorem i602 {m q} (h : Ctx m q) : V h s602 := cc h o602 (a0 h)
private def s603 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨439,4,F⟩],443,(S 520),[2,7],N⟩
private def c603 : Cert := (.b 480 (.b 462 .a (.b 472 .a (.k 11 (.k 5 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))))) (.k 13 (.k 3 (.k 5 (.b 504 (.b 496 (.b 492 (.q 487 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 17 (.g 3))) (.k 7 (.q 499 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))))) (.k 5 (.k 3 (.b 514 (.q 509 (.x 3 (.d 3 7 1093) .l) (.k 7 (.g 3))) (.k 5 (.k 11 (.g 3)))))))))))
private theorem o603 : G s603 c603 [] := by decide +kernel
private theorem i603 {m q} (h : Ctx m q) : V h s603 := cc h o603 (a0 h)
private def s604 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩],431,(S 436),[2,7],N⟩
private def c604 : Cert := (.q 431 (.x 431 (.u 431) (.x 431 (.d 431 3 7) (.x 431 (.u 431) (.x 431 (.d 431 5 71) (.x 431 (.u 431) (.b 630 (.b 522 .z (.b 574 .z (.k 5 (.b 602 (.b 590 (.b 584 (.b 580 (.x 3 .t (.x 3 (.u 3) .a)) (.k 7 (.g 11))) (.k 3 (.x 3 .t (.x 3 (.u 3) .a)))) (.k 3 (.b 598 (.x 3 .t (.x 3 (.u 3) .a)) (.x 3 .t (.x 3 (.u 3) .a))))) .z)))) .t)))))) (.q 433 (.x 433 (.d 433 2 7) (.x 433 (.d 433 3 37) (.x 433 (.u 433) (.x 433 (.d 433 5 11) (.x 433 (.d 433 2 7) (.k 3 .z)))))) (.g 3)))
private theorem o604 : G s604 c604 [s597,s596,s595,s600] := by decide +kernel
private theorem i604 {m q} (h : Ctx m q) : V h s604 := cc h o604 (a1 (i597 h) (a1 (i596 h) (a1 (i595 h) (a1 (i600 h) (a0 h)))))
private def s605 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩],419,(S 430),[2,7],N⟩
private def c605 : Cert := (.b 424 (.q 419 .z (.q 421 (.x 421 (.d 421 2 211) (.k 3 (.k 5 (.k 7 (.k 3 (.b 652 (.b 530 .z (.k 3 (.k 13 (.k 5 (.k 3 (.k 7 (.b 594 .z (.k 5 (.k 3 (.b 624 (.b 612 (.b 606 (.b 602 (.x 3 .t (.x 3 (.u 3) .a)) (.k 3 (.g 5))) (.x 3 .t (.x 3 (.u 3) .a))) (.b 618 (.x 3 .t (.x 3 (.u 3) .a)) (.x 3 .t (.x 3 (.u 3) .a)))) .z)))))))))) .t)))))) (.g 3))) (.k 5 (.k 7 (.g 3))))
private theorem o605 : G s605 c605 [s594,s593,s592,s591] := by decide +kernel
private theorem i605 {m q} (h : Ctx m q) : V h s605 := cc h o605 (a1 (i594 h) (a1 (i593 h) (a1 (i592 h) (a1 (i591 h) (a0 h)))))
private def s606 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨443,6,F⟩],585,(S 606),[2,7],N⟩
private def c606 : Cert := (.k 3 (.b 596 (.b 592 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))) (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .a))))) (.k 3 (.b 602 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 599 (.x 3 (.d 3 13 797161) .l) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))))) (.k 3 (.g 5))))))
private theorem o606 : G s606 c606 [] := by decide +kernel
private theorem i606 {m q} (h : Ctx m q) : V h s606 := cc h o606 (a0 h)
private def s607 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨443,6,F⟩],449,(S 522),[2,7],N⟩
private def c607 : Cert := (.b 484 (.b 466 .a (.b 476 (.b 472 (.q 467 .l (.k 7 (.g 3))) (.k 11 (.g 5))) (.k 3 (.q 479 (.x 3 (.d 3 7 1093) .l) (.k 13 (.g 3)))))) (.k 5 (.b 504 (.b 496 (.b 492 (.q 487 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 17 (.g 3))) (.k 7 (.q 499 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))))) (.k 5 (.k 3 (.b 516 (.b 512 (.q 509 (.x 3 (.d 3 7 1093) .l) (.g 7)) (.k 3 (.g 5))) (.k 11 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))))))))
private theorem o607 : G s607 c607 [] := by decide +kernel
private theorem i607 {m q} (h : Ctx m q) : V h s607 := cc h o607 (a0 h)
private def s608 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨443,6,F⟩],449,N,[2,7],N⟩
private def c608 : Cert := (.b 606 (.b 522 .z (.b 562 (.b 542 (.b 532 (.b 528 (.q 523 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 17))) (.k 23 (.g 3))) (.k 13 (.k 5 (.k 3 (.k 7 (.n (.x 3 (.d 3 7 1093) .l))))))) (.k 3 (.k 5 (.b 554 (.b 550 (.x 3 .t (.x 3 (.u 3) .a)) (.k 19 (.g 7))) (.k 3 (.x 3 .t (.x 3 (.u 3) .a))))))) (.b 584 (.b 574 (.b 568 (.x 3 .t (.x 3 (.u 3) .a)) (.x 3 .t (.x 3 (.u 3) .a))) (.k 5 (.b 580 (.x 3 .t (.x 3 (.u 3) .a)) (.k 7 (.g 11))))) .z))) .t)
private theorem o608 : G s608 c608 [s607,s606] := by decide +kernel
private theorem i608 {m q} (h : Ctx m q) : V h s608 := cc h o608 (a1 (i607 h) (a1 (i606 h) (a0 h)))
private def s609 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨449,1,F⟩],489,(S 522),[2,7],N⟩
private def c609 : Cert := (.k 3 (.b 506 (.b 498 (.b 494 (.q 491 (.x 3 (.d 3 7 1093) .l) (.g 17)) (.k 3 (.g 7))) (.b 502 (.q 499 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.q 503 (.x 3 (.d 3 7 1093) .l) (.g 5)))) (.k 3 (.b 516 (.b 512 (.q 509 (.x 3 (.d 3 7 1093) .l) (.g 7)) (.k 3 (.g 5))) (.k 11 (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))))))
private theorem o609 : G s609 c609 [] := by decide +kernel
private theorem i609 {m q} (h : Ctx m q) : V h s609 := cc h o609 (a0 h)
private def s610 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨449,1,F⟩],591,(S 594),[2,7],N⟩
private def c610 : Cert := (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 593 (.d 593 2 11) (.x 593 (.d 593 3 163) (.x 593 (.u 593) (.x 593 (.d 593 5 31) (.x 593 (.d 593 2 11) (.k 5 (.k 3 (.x 449 .t .l))))))))))))))))))))))))))
private theorem o610 : G s610 c610 [] := by decide +kernel
private theorem i610 {m q} (h : Ctx m q) : V h s610 := cc h o610 (a0 h)
private def s611 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨449,1,F⟩],561,(S 594),[2,7],N⟩
private def c611 : Cert := (.k 3 (.b 578 (.b 570 (.b 566 (.x 3 .t (.x 3 (.u 3) .a)) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) (.b 574 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))) (.k 5 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))))))) (.k 3 (.k 7 (.k 11 (.k 3 (.b 590 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 587 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 19)))))))) .z)))))))
private theorem o611 : G s611 c611 [s610] := by decide +kernel
private theorem i611 {m q} (h : Ctx m q) : V h s611 := cc h o611 (a1 (i610 h) (a0 h))
private def s612 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨449,1,F⟩],523,(S 594),[2,7],N⟩
private def c612 : Cert := (.b 558 (.b 540 (.b 532 (.b 528 (.q 523 (.x 3 (.d 3 7 1093) .l) (.k 3 (.g 17))) (.k 23 (.g 3))) (.k 13 (.k 5 (.k 3 (.g 7))))) (.b 550 (.b 546 (.q 541 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 3 (.g 5))) (.x 3 .t (.x 3 (.u 3) .a))) (.k 19 (.k 7 (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)))))))) (.k 13 .z))
private theorem o612 : G s612 c612 [s611] := by decide +kernel
private theorem i612 {m q} (h : Ctx m q) : V h s612 := cc h o612 (a1 (i611 h) (a0 h))
private def s613 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨457,4,F⟩],461,(S 488),[2,7],N⟩
private def c613 : Cert := (.b 474 (.b 468 (.b 464 (.q 461 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l))) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 7 (.k 3 (.g 11)))) (.k 5 (.k 3 (.b 484 (.q 479 (.x 3 (.d 3 7 1093) .l) (.k 13 (.g 3))) (.k 5 (.n (.x 3 (.d 3 7 1093) .l)))))))
private theorem o613 : G s613 c613 [] := by decide +kernel
private theorem i613 {m q} (h : Ctx m q) : V h s613 := cc h o613 (a0 h)
private def s614 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨457,4,F⟩],551,(S 580),[2,7],N⟩
private def c614 : Cert := (.k 19 (.k 7 (.k 3 (.b 568 (.b 562 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))) (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a)))) (.b 574 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) .a))))) (.k 5 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 577 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))))))))))))))
private theorem o614 : G s614 c614 [] := by decide +kernel
private theorem i614 {m q} (h : Ctx m q) : V h s614 := cc h o614 (a0 h)
private def s615 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨457,4,F⟩],519,(S 580),[2,7],N⟩
private def c615 : Cert := (.k 3 (.b 550 (.b 536 (.b 528 (.b 524 (.q 521 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l))) (.k 3 (.g 17))) (.k 23 (.k 3 (.k 13 (.g 5))))) (.k 3 (.k 7 (.b 546 (.q 541 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 3 (.g 5))) (.x 3 .t (.x 3 (.u 3) .a)))))) .z))
private theorem o615 : G s615 c615 [s614] := by decide +kernel
private theorem i615 {m q} (h : Ctx m q) : V h s615 := cc h o615 (a1 (i614 h) (a0 h))
private def s616 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨461,6,F⟩],547,(S 574),[2,7,457],N⟩
private def c616 : Cert := (.b 560 (.b 554 (.b 550 (.x 3 .t (.x 3 (.u 3) .a)) (.k 19 (.g 7))) (.k 3 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))))) (.k 3 (.b 568 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) .a))))) (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 569 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) .l)) (.q 571 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 3))))))))))))
private theorem o616 : G s616 c616 [] := by decide +kernel
private theorem i616 {m q} (h : Ctx m q) : V h s616 := cc h o616 (a0 h)
private def s617 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨461,6,F⟩],463,(S 516),[2,7,457],N⟩
private def c617 : Cert := (.b 488 (.b 476 (.b 470 (.b 466 (.q 463 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.q 467 (.x 3 (.d 3 7 1093) .l) (.g 7))) (.k 3 (.k 11 (.g 5)))) (.k 3 (.b 484 (.q 479 (.x 3 (.d 3 7 1093) .l) (.k 13 (.g 3))) (.k 5 (.n (.x 3 (.d 3 7 1093) .l)))))) (.k 3 (.b 504 (.b 498 (.b 494 (.q 491 (.x 3 (.d 3 7 1093) .l) (.g 17)) (.k 3 (.g 7))) (.q 499 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 5 (.k 3 (.b 512 (.q 509 (.x 3 (.d 3 7 1093) .l) (.g 7)) (.k 3 (.g 5))))))))
private theorem o617 : G s617 c617 [] := by decide +kernel
private theorem i617 {m q} (h : Ctx m q) : V h s617 := cc h o617 (a0 h)
private def s618 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩],459,(S 462),[2,7,457],N⟩
private def c618 : Cert := (.k 3 (.n (.x 461 (.d 461 2 7) (.x 461 (.d 461 3 373) (.x 461 (.u 461) (.x 461 (.d 461 5 41) (.x 461 (.d 461 2 7) (.b 574 (.b 516 .z (.k 11 (.k 3 (.b 546 (.b 534 (.b 528 (.b 524 (.q 521 (.x 3 (.d 3 7 1093) .l) (.n (.x 3 (.d 3 7 1093) .l))) (.k 3 (.g 17))) (.k 23 (.k 3 (.g 13)))) (.k 5 (.k 3 (.k 7 (.q 541 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 3 (.g 5))))))) .z)))) .t))))))))
private theorem o618 : G s618 c618 [s617,s616] := by decide +kernel
private theorem i618 {m q} (h : Ctx m q) : V h s618 := cc h o618 (a1 (i617 h) (a1 (i616 h) (a0 h)))
private def s619 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩],443,(S 452),[2,7],N⟩
private def c619 : Cert := (.b 448 (.q 443 (.x 443 (.u 443) (.x 443 (.d 443 3 7) (.x 443 (.u 443) (.x 443 (.d 443 5 11) (.x 443 (.u 443) (.k 5 (.k 3 .z))))))) (.k 5 (.g 3))) (.q 449 (.k 11 (.k 3 (.k 5 (.b 594 (.b 522 (.b 488 (.b 472 (.b 464 (.b 460 .a (.q 461 .l (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.q 467 (.x 3 (.d 3 7 1093) .l) (.k 7 (.g 3))))) (.k 11 (.k 5 (.k 3 (.b 484 (.q 479 (.x 3 (.d 3 7 1093) .l) (.k 13 (.g 3))) (.k 5 (.n (.x 3 (.d 3 7 1093) .l)))))))) .z) .z) .t)))) (.g 11)))
private theorem o619 : G s619 c619 [s608,s609,s612] := by decide +kernel
private theorem i619 {m q} (h : Ctx m q) : V h s619 := cc h o619 (a1 (i608 h) (a1 (i609 h) (a1 (i612 h) (a0 h))))
private def s620 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩],441,(S 462),[2,7],N⟩
private def c620 : Cert := (.k 3 (.b 452 .z (.k 3 (.k 5 (.q 457 (.x 457 (.d 457 2 229) (.x 457 (.d 457 3 7) (.x 457 (.u 457) (.k 3 (.b 580 (.b 518 (.b 488 .z (.k 3 (.b 504 (.b 498 (.b 494 (.q 491 (.x 3 (.d 3 7 1093) .l) (.g 17)) (.k 3 (.g 7))) (.q 499 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 5 (.k 3 (.b 514 (.q 509 (.x 3 (.d 3 7 1093) .l) (.k 7 (.g 3))) (.k 5 (.g 11)))))))) .z) .t))))) .z)))))
private theorem o620 : G s620 c620 [s619,s613,s615,s618] := by decide +kernel
private theorem i620 {m q} (h : Ctx m q) : V h s620 := cc h o620 (a1 (i619 h) (a1 (i613 h) (a1 (i615 h) (a1 (i618 h) (a0 h)))))
private def s621 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨463,4,F⟩],569,(S 572),[2,7],N⟩
private def c621 : Cert := (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 569 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.n (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) (.x 5 (.d 5 3 31) (.x 5 (.d 5 5 11) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 463 (.d 463 5 881) (.x 463 (.u 463) (.x 571 (.u 571) .l)))))))))))))))))))))
private theorem o621 : G s621 c621 [] := by decide +kernel
private theorem i621 {m q} (h : Ctx m q) : V h s621 := cc h o621 (a0 h)
private def s622 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨463,4,F⟩],547,(S 572),[2,7],N⟩
private def c622 : Cert := (.b 560 (.b 554 (.b 550 (.x 3 .t (.x 3 (.u 3) .a)) (.k 19 (.g 7))) (.k 3 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))))) (.k 3 (.b 568 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 563 .l (.k 5 (.g 3))))))))) .z)))
private theorem o622 : G s622 c622 [s621] := by decide +kernel
private theorem i622 {m q} (h : Ctx m q) : V h s622 := cc h o622 (a1 (i621 h) (a0 h))
private def s623 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨463,4,F⟩],467,(S 516),[2,7],N⟩
private def c623 : Cert := (.b 490 (.b 478 (.b 472 (.q 467 (.x 3 (.d 3 7 1093) .l) (.k 7 (.g 3))) (.k 11 (.k 5 (.g 3)))) (.b 484 (.q 479 (.x 3 (.d 3 7 1093) .l) (.k 13 (.g 3))) (.k 5 (.q 487 (.x 3 (.d 3 7 1093) .l) (.g 3))))) (.b 504 (.b 498 (.b 494 (.q 491 (.x 3 (.d 3 7 1093) .l) (.g 17)) (.k 3 (.g 7))) (.q 499 (.x 3 (.d 3 7 1093) .l) (.k 3 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 5 (.k 3 (.b 512 (.q 509 (.x 3 (.d 3 7 1093) .l) (.g 7)) (.k 3 (.g 5)))))))
private theorem o623 : G s623 c623 [] := by decide +kernel
private theorem i623 {m q} (h : Ctx m q) : V h s623 := cc h o623 (a0 h)
private def s624 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨467,6,F⟩],545,(S 566),[2,7,463],N⟩
private def c624 : Cert := (.k 5 (.b 556 (.b 552 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))) (.k 7 (.g 3))) (.b 562 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 557 .l (.k 13 (.g 3))))))))) (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.q 563 (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))) (.g 5)))))))))))
private theorem o624 : G s624 c624 [] := by decide +kernel
private theorem i624 {m q} (h : Ctx m q) : V h s624 := cc h o624 (a0 h)
private def s625 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨467,6,F⟩],479,(S 520),[2,7,463],N⟩
private def c625 : Cert := (.b 500 (.b 490 (.b 484 (.q 479 (.x 3 (.d 3 7 1093) .l) (.k 13 (.g 3))) (.k 5 (.q 487 (.x 3 (.d 3 7 1093) .l) (.g 3)))) (.b 496 (.q 491 (.x 3 (.d 3 7 1093) .l) (.k 17 (.g 3))) (.k 7 (.n (.x 3 (.d 3 7 1093) .l))))) (.k 3 (.b 512 (.b 508 (.q 503 (.x 3 (.d 3 7 1093) .l) (.k 5 (.g 3))) (.q 509 (.x 3 (.d 3 7 1093) .l) (.g 7))) (.k 3 (.k 5 (.k 11 (.g 3)))))))
private theorem o625 : G s625 c625 [] := by decide +kernel
private theorem i625 {m q} (h : Ctx m q) : V h s625 := cc h o625 (a0 h)
private def s626 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩],465,(S 468),[2,7,463],N⟩
private def c626 : Cert := (.k 3 (.n (.x 467 (.u 467) (.x 467 (.d 467 3 19) (.x 467 (.u 467) (.x 467 (.d 467 5 11) (.x 467 (.u 467) (.k 7 (.k 3 (.k 11 (.k 5 (.k 3 (.b 566 (.b 520 .z (.b 544 (.b 532 (.b 526 (.q 521 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.q 523 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3))) (.k 17 (.k 23 (.g 3)))) (.k 13 (.k 5 (.k 3 (.k 7 (.q 541 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3))))))) .z)) .t)))))))))))))
private theorem o626 : G s626 c626 [s625,s624] := by decide +kernel
private theorem i626 {m q} (h : Ctx m q) : V h s626 := cc h o626 (a1 (i625 h) (a1 (i624 h) (a0 h)))
private def s627 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨479,4,F⟩],517,(S 548),[2,7],N⟩
private def c627 : Cert := (.k 11 (.k 3 (.b 534 (.b 528 (.b 524 (.q 521 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)))) (.k 3 (.g 17))) (.k 23 (.k 3 (.g 13)))) (.k 5 (.k 3 (.k 7 (.b 544 (.q 541 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .l)))) (.g 3)) (.k 5 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))))))))))))))))))
private theorem o627 : G s627 c627 [] := by decide +kernel
private theorem i627 {m q} (h : Ctx m q) : V h s627 := cc h o627 (a0 h)
private def s628 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩],475,(S 486),[2,7],N⟩
private def c628 : Cert := (.k 5 (.k 3 (.b 482 (.q 479 (.x 479 (.u 479) (.x 479 (.d 479 3 43) (.x 479 (.u 479) (.k 13 (.k 3 (.k 5 (.b 548 (.b 516 (.b 502 (.b 494 (.b 490 (.q 487 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.q 491 (.x 3 (.d 3 7 1093) .l) (.g 17))) (.k 3 (.k 7 (.q 499 (.x 3 (.d 3 7 1093) .l) (.g 3))))) (.b 510 (.b 506 (.q 503 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 5)) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) (.k 7 (.k 3 (.g 5))))) .z) .t))))))) (.g 13)) (.k 3 (.g 5)))))
private theorem o628 : G s628 c628 [s627] := by decide +kernel
private theorem i628 {m q} (h : Ctx m q) : V h s628 := cc h o628 (a1 (i627 h) (a0 h))
private def s629 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨487,6,F⟩],491,N,[2,7],N⟩
private def c629 : Cert := (.b 538 (.b 514 (.b 502 (.b 496 (.q 491 (.x 3 (.d 3 7 1093) .l) (.k 17 (.g 3))) (.k 7 (.q 499 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3)))) (.b 508 (.q 503 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 5 (.g 3))) (.q 509 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 7 (.g 3))))) (.k 5 (.k 11 (.k 3 (.b 530 (.b 526 (.q 521 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.q 523 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.g 3))) (.k 17 (.g 23))) (.k 3 (.k 13 (.k 5 (.g 3))))))))) .t)
private theorem o629 : G s629 c629 [] := by decide +kernel
private theorem i629 {m q} (h : Ctx m q) : V h s629 := cc h o629 (a0 h)
private def s630 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨491,3,F⟩],493,N,[2,7,487],N⟩
private def c630 : Cert := (.x 491 (.u 491) (.x 491 (.d 491 5 101) (.x 491 (.u 491) (.k 17 (.k 3 (.k 7 (.b 534 (.b 516 (.b 508 (.b 504 (.q 499 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l))))) (.k 5 (.g 3))) (.b 512 (.q 509 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 7)) (.k 3 (.g 5)))) (.k 11 (.k 3 (.b 528 (.b 524 (.q 521 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))))) (.k 3 (.g 17))) (.k 23 (.k 3 (.g 13))))))) .t)))))))
private theorem o630 : G s630 c630 [] := by decide +kernel
private theorem i630 {m q} (h : Ctx m q) : V h s630 := cc h o630 (a0 h)
private def s631 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩,⟨499,6,F⟩],515,(S 524),[2,7],N⟩
private def c631 : Cert := (.k 5 (.k 11 (.k 3 (.q 521 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) .l))))))))))) (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 5 (.d 5 7 19531) (.x 5 (.u 5) .l)))))))))))))))))
private theorem o631 : G s631 c631 [] := by decide +kernel
private theorem i631 {m q} (h : Ctx m q) : V h s631 := cc h o631 (a0 h)
private def s632 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩],499,(S 504),[2,7],N⟩
private def c632 : Cert := (.q 499 (.x 499 (.u 499) (.x 499 (.d 499 3 7) (.x 499 (.u 499) (.x 499 (.d 499 5 11) (.x 499 (.u 499) (.k 3 (.b 524 (.b 514 (.b 508 (.q 503 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 5 (.g 3))) (.q 509 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.k 7 (.g 3)))) .z) .t))))))) (.k 3 (.n (.x 503 (.u 503) (.x 503 (.d 503 3 13) (.x 503 (.u 503) (.k 5 (.k 3 (.b 520 (.b 514 (.q 509 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.k 7 (.g 3))) (.k 5 (.k 11 (.g 3)))) .t)))))))))
private theorem o632 : G s632 c632 [s631] := by decide +kernel
private theorem i632 {m q} (h : Ctx m q) : V h s632 := cc h o632 (a1 (i631 h) (a0 h))
private def s633 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩],463,(S 486),[2,7],N⟩
private def c633 : Cert := (.b 474 (.b 468 (.q 463 (.x 463 (.u 463) (.x 463 (.d 463 3 19) (.x 463 (.u 463) (.k 3 (.b 572 (.b 516 .z (.k 11 (.k 3 (.b 546 (.b 534 (.b 528 (.b 524 (.q 521 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)))) (.k 3 (.g 17))) (.k 23 (.k 3 (.g 13)))) (.k 5 (.k 3 (.k 7 (.q 541 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.k 3 (.g 5))))))) .z)))) .t))))) .z) (.k 7 (.k 3 (.g 11)))) .z)
private theorem o633 : G s633 c633 [s623,s622,s626,s628] := by decide +kernel
private theorem i633 {m q} (h : Ctx m q) : V h s633 := cc h o633 (a1 (i623 h) (a1 (i622 h) (a1 (i626 h) (a1 (i628 h) (a0 h)))))
private def s634 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩],419,(S 462),[2,7],N⟩
private def c634 : Cert := (.b 440 (.b 430 .z (.b 436 .z (.k 19 (.n (.x 439 (.u 439) (.x 439 (.d 439 3 31) (.x 439 (.u 439) (.k 3 (.b 612 (.b 520 .z (.b 564 .z (.k 5 (.k 3 (.b 590 (.b 580 (.b 574 (.x 3 .t (.x 3 (.u 3) .a)) (.k 5 (.x 3 .t (.x 3 (.u 3) .a)))) (.k 7 (.k 11 (.k 3 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 3 13) .a))))))) .z))))) .t))))))))) .z)
private theorem o634 : G s634 c634 [s605,s604,s603,s602,s601,s620] := by decide +kernel
private theorem i634 {m q} (h : Ctx m q) : V h s634 := cc h o634 (a1 (i605 h) (a1 (i604 h) (a1 (i603 h) (a1 (i602 h) (a1 (i601 h) (a1 (i620 h) (a0 h)))))))
private def s635 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,4,F⟩],411,(S 510),[2,7],N⟩
private def c635 : Cert := (.k 3 (.k 7 (.k 5 (.k 3 (.b 462 .z (.b 486 .z (.b 498 (.b 492 (.q 487 (.x 487 (.u 487) (.x 487 (.d 487 3 7) (.x 487 (.u 487) (.x 487 (.d 487 5 11) (.x 487 (.u 487) (.k 3 .z)))))) (.k 3 (.n (.x 491 (.u 491) (.x 491 (.d 491 3 37) .z))))) (.k 17 (.k 3 (.g 7)))) (.b 504 .z (.k 5 (.k 3 (.n (.k 7 (.k 3 .t)))))))))))))
private theorem o635 : G s635 c635 [s634,s633,s629,s630,s632] := by decide +kernel
private theorem i635 {m q} (h : Ctx m q) : V h s635 := cc h o635 (a1 (i634 h) (a1 (i633 h) (a1 (i629 h) (a1 (i630 h) (a1 (i632 h) (a0 h))))))
private def s636 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,2,F⟩],211,(S 328),[2,7],N⟩
private def c636 : Cert := (.b 264 .z (.k 5 (.k 3 (.b 298 (.b 284 (.b 276 .z (.b 280 .z (.q 281 (.x 281 (.d 281 2 47) (.x 281 (.d 281 3 109) (.x 281 (.u 281) (.x 281 (.d 281 5 31) (.x 281 (.d 281 2 47) (.x 281 (.d 281 7 7) (.x 281 (.u 281) (.x 281 (.d 281 3 109) (.x 281 (.d 281 2 47) (.b 2868 (.b 900 .a (.x 17 (.d 17 3 307) (.x 17 (.u 17) (.k 17 (.k 3 (.k 5 .z)))))) .t)))))))))) .z))) .z) .z))))
private theorem o636 : G s636 c636 [s539,s506,s505,s499,s504,s510,s538] := by decide +kernel
private theorem i636 {m q} (h : Ctx m q) : V h s636 := cc h o636 (a1 (i539 h) (a1 (i506 h) (a1 (i505 h) (a1 (i499 h) (a1 (i504 h) (a1 (i510 h) (a1 (i538 h) (a0 h))))))))
private def s637 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,T⟩],211,(S 510),[2,7],N⟩
private def c637 : Cert := (.s 17 (.b 328 (.b 264 .z (.k 5 (.k 3 (.b 298 (.b 284 (.b 276 (.b 272 (.q 269 (.x 269 (.u 269) (.x 269 (.d 269 3 13) (.x 269 (.u 269) (.x 269 (.d 269 5 11) (.x 269 (.u 269) (.x 269 (.d 269 7 43) (.x 269 (.u 269) (.x 269 (.d 269 3 13) (.x 269 (.u 269) (.b 274 (.q 271 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .l)))) (.g 3)) .t)))))))))) .t) .t) .t) .t) .t)))) .t))
private theorem o637 : G s637 c637 [s220] := by decide +kernel
private theorem i637 {m q} (h : Ctx m q) : V h s637 := cc h o637 (a1 (i220 h) (a0 h))
private def s638 : State := ⟨[⟨3,6,F⟩,⟨5,6,F⟩,⟨17,1,F⟩],201,(S 510),[2,7],N⟩
private def c638 : Cert := (.k 3 (.k 7 (.k 5 (.k 3 (.k 11 (.x 17 .z (.b 328 .z (.x 17 (.d 17 3 307) (.x 17 (.u 17) (.k 7 (.b 410 (.b 368 .z (.k 3 (.k 7 (.b 392 (.b 382 (.b 378 (.q 373 (.x 373 (.d 373 2 11) (.x 373 (.d 373 3 7) (.x 373 (.u 373) (.k 3 (.k 13 (.b 814 (.b 556 .a .z) .t)))))) (.k 3 (.g 13))) .z) .z) .z)))) .z)))))))))))
private theorem o638 : G s638 c638 [s637,s636,s587,s561,s565,s575,s586,s635] := by decide +kernel
private theorem i638 {m q} (h : Ctx m q) : V h s638 := cc h o638 (a1 (i637 h) (a1 (i636 h) (a1 (i587 h) (a1 (i561 h) (a1 (i565 h) (a1 (i575 h) (a1 (i586 h) (a1 (i635 h) (a0 h)))))))))
private def s639 : State := ⟨[⟨3,4,F⟩,⟨5,2,F⟩,⟨17,1,F⟩],11,(S 510),[2,7],N⟩
private def c639 : Cert := (.b 74 (.b 28 .a (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.b 46 .a (.x 5 (.d 5 3 31) .a))))) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.x 5 (.d 5 3 31) (.x 5 (.u 5) (.x 5 (.d 5 5 11) (.x 5 (.d 5 3 31) (.k 3 (.k 7 (.b 200 (.b 126 .a (.x 17 (.s 17 (.b 160 (.b 142 .z (.k 11 (.k 5 (.k 3 (.b 154 .z (.k 5 (.q 157 (.x 157 (.u 157) (.k 3 (.k 7 (.b 1010 (.b 406 .a (.k 11 (.b 642 .a (.b 806 .z (.k 3 (.x 3 .t (.x 3 (.u 3) .z))))))) .t)))) (.g 3)))))))) .z)) .a)) .z))))))))))
private theorem o639 : G s639 c639 [s176,s175,s174,s173,s205,s638] := by decide +kernel
private theorem i639 {m q} (h : Ctx m q) : V h s639 := cc h o639 (a1 (i176 h) (a1 (i175 h) (a1 (i174 h) (a1 (i173 h) (a1 (i205 h) (a1 (i638 h) (a0 h)))))))
private def s640 : State := ⟨[⟨3,1,F⟩,⟨5,1,F⟩,⟨17,1,F⟩],11,N,[2,7],N⟩
private def c640 : Cert := (.x 3 (.u 3) (.b 510 (.x 5 (.s 5 (.x 17 (.u 17) (.x 3 (.r 3 13 F (.x 13 (.u 13) (.b 412 (.b 68 .a (.x 13 (.d 13 3 61) (.x 13 (.u 13) (.k 3 (.b 172 .a (.b 266 .a (.k 3 (.b 332 .a (.x 17 (.d 17 3 307) (.x 17 (.u 17) (.k 3 (.k 5 (.b 372 .a (.b 392 .a (.k 3 (.k 5 (.b 404 .a (.k 3 (.k 11 (.q 409 .l (.g 3))))))))))))))))))))) .t))) (.x 3 (.u 3) (.b 74 .z .t))))) (.x 3 (.r 3 13 F .l) (.x 3 (.u 3) .z))) .t))
private theorem o640 : G s640 c640 [s6,s639] := by decide +kernel
private theorem i640 {m q} (h : Ctx m q) : V h s640 := cc h o640 (a1 (i6 h) (a1 (i639 h) (a0 h)))

private lemma p17_prime : Nat.Prime 17 := (isOddPrimeBool_sound (by decide +kernel)).1
private lemma not_p9 : ¬ Nat.Prime 9 := by decide +kernel

set_option maxHeartbeats 800000 in
private theorem prove_target : OMA.R_mo_516513_R2_H1_R3_H1_R1.H3 := by
  intro m hodd h3 h5 hno7 h17 hcard hperf
  obtain ⟨q_sp, ctx⟩ := exists_ctx m hodd hperf hcard
  apply i640 ctx
  refine
    { nodup := by decide +kernel
      entries_ok := by
        intro x hx
        simp only [s640, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨Nat.prime_three, rfl, le_rfl, by simpa using h3, fun h => by simp [F] at h⟩
        · exact ⟨Nat.prime_five, rfl, le_rfl, by simpa using h5, fun h => by simp [F] at h⟩
        · exact ⟨p17_prime, rfl, le_rfl, by simpa using h17, fun h => by simp [F] at h⟩
      lower_L := by
        refine ⟨rfl, by decide +kernel, fun q hq => ?_⟩
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqd := Nat.dvd_of_mem_primeFactors hq
        have hqo := ctx_prime_odd ctx hq
        have hq2 := hqp.two_le
        have hne7 : q ≠ 7 := fun heq => hno7 (heq ▸ hqd)
        have hne9 : q ≠ 9 := fun heq => not_p9 (heq ▸ hqp)
        simp only [s640, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        omega
      upper_R := trivial
      forb_ok := by
        intro r hr
        simp only [s640, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hodd.not_two_dvd_nat
        · exact hno7
      sp_ok := trivial }

end OMA.P_mo_516513_R2_H1_R3_H1_R1_H3

theorem OMA.solution : OMA.R_mo_516513_R2_H1_R3_H1_R1.H3 :=
  OMA.P_mo_516513_R2_H1_R3_H1_R1_H3.prove_target
