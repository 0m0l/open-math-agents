import OMAReductions.R_mo_516513_R2_H1_R3_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_516513_R2_H1_R3_H1_R1_H1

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

private def s0 : State := ⟨[⟨3,2,T⟩,⟨13,1,F⟩,⟨7,2,F⟩,⟨11,2,F⟩],13,N,[2,5],N⟩
private def c0 : Cert := (.k 0 (.k 3 (.x 13 (.s 13 (.b 540 (.b 96 .a (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.x 11 (.d 11 3 19) (.x 11 (.u 11) (.x 11 (.d 11 5 5) (.x 11 (.u 11) (.x 11 (.d 11 7 43) (.x 11 (.u 11) (.x 11 (.d 11 3 19) (.x 11 (.u 11) (.b 228 .a (.b 352 .a (.b 436 .a (.k 19 (.b 486 .a (.b 512 .a (.k 3 (.k 5 (.k 11 (.k 3 (.b 530 (.b 526 (.q 521 .l (.q 523 (.x 7 (.d 7 5 2801) .l) (.g 3))) (.k 17 (.g 23))) (.k 3 (.k 13 (.k 5 (.k 3 (.g 7))))))))))))))))))))))))))) .t)) (.x 7 (.r 7 19 F .l) .l))))
private theorem o0 : G s0 c0 [] := by decide +kernel
private theorem i0 {m q} (h : Ctx m q) : V h s0 := cc h o0 (a0 h)
private def s1 : State := ⟨[⟨3,2,T⟩,⟨13,2,F⟩,⟨7,4,F⟩,⟨17,1,F⟩],31,(S 34),[2,5,29],N⟩
private def c1 : Cert := (.q 31 (.x 13 (.d 13 3 61) (.x 13 (.u 13) (.x 13 (.d 13 5 30941) (.x 13 (.d 13 3 61) (.x 7 (.d 7 5 2801) (.x 7 (.u 7) (.x 7 (.d 7 7 29) (.x 7 (.u 7) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.x 7 (.d 7 11 1123) (.x 7 (.u 7) (.x 31 (.u 31) (.x 31 (.d 31 3 331) (.x 31 (.u 31) (.x 31 (.d 31 5 5) (.x 31 (.u 31) (.k 3 (.k 5 (.x 17 .t .l)))))))))))))))))))) (.g 3))
private theorem o1 : G s1 c1 [] := by decide +kernel
private theorem i1 {m q} (h : Ctx m q) : V h s1 := cc h o1 (a0 h)
private def s2 : State := ⟨[⟨3,2,T⟩,⟨13,1,F⟩,⟨7,2,F⟩],19,(S 22),[2,5,17],N⟩
private def c2 : Cert := (.q 19 (.x 19 (.u 19) (.k 3 (.b 28 (.q 23 (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 19 (.d 19 5 151) (.x 19 (.u 19) (.x 19 (.d 19 7 701) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 23 (.u 23) (.x 23 (.d 23 3 79) (.x 23 (.u 23) (.x 23 (.d 23 5 292561) (.x 23 (.u 23) (.x 23 (.d 23 7 29) (.x 23 (.u 23) (.x 23 (.d 23 3 79) (.x 23 (.u 23) (.x 23 (.d 23 11 11) (.x 23 (.u 23) (.k 5 (.k 3 (.x 13 (.s 13 (.x 7 .t .l)) .l)))))))))))))))))))))) (.k 5 (.g 3))) .t))) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.g 3))))
private theorem o2 : G s2 c2 [] := by decide +kernel
private theorem i2 {m q} (h : Ctx m q) : V h s2 := cc h o2 (a0 h)
private def s3 : State := ⟨[⟨3,2,T⟩,⟨13,1,F⟩,⟨7,2,F⟩],11,(S 22),[2,5],N⟩
private def c3 : Cert := (.b 16 (.q 11 (.x 11 (.u 11) .z) (.k 0 (.g 3))) (.q 17 (.b 34 (.x 13 (.s 13 (.x 17 (.u 17) (.b 26 (.b 22 .a (.x 7 (.d 7 3 19) .a)) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.k 3 .t)))))) (.b 26 .a (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.k 3 (.q 29 (.x 13 (.d 13 3 61) (.x 13 (.u 13) (.x 13 (.d 13 5 30941) (.x 13 (.d 13 3 61) (.x 7 (.d 7 5 2801) (.x 7 (.u 7) (.x 7 (.d 7 7 4733) (.x 7 (.u 7) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.x 7 (.d 7 11 1123) (.x 7 (.u 7) (.x 29 (.d 29 2 5) .l))))))))))))) .z)))))) .t) .z))
private theorem o3 : G s3 c3 [s0,s1,s2] := by decide +kernel
private theorem i3 {m q} (h : Ctx m q) : V h s3 := cc h o3 (a1 (i0 h) (a1 (i1 h) (a1 (i2 h) (a0 h))))
private def s4 : State := ⟨[⟨3,6,F⟩,⟨7,4,F⟩,⟨11,10,F⟩,⟨29,4,F⟩],301,(S 320),[2,5],N⟩
private def c4 : Cert := (.k 7 (.k 3 (.k 5 (.b 314 (.b 310 (.q 307 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3)) (.q 311 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .l))) (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) .l)))))))))) (.k 3 (.q 317 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 7 (.d 7 5 2801) .l))))))))))) (.g 11)))))))
private theorem o4 : G s4 c4 [] := by decide +kernel
private theorem i4 {m q} (h : Ctx m q) : V h s4 := cc h o4 (a0 h)
private def s5 : State := ⟨[⟨3,4,F⟩,⟨7,4,F⟩,⟨11,10,F⟩,⟨29,4,F⟩],101,(S 320),[2,5],N⟩
private def c5 : Cert := (.x 3 (.b 180 (.b 134 .a (.k 3 (.b 158 (.b 148 (.b 142 (.q 137 (.x 7 (.d 7 5 2801) .l) .t) .t) .t) .t))) .t) (.x 3 (.u 3) (.b 180 .a (.b 240 .a (.b 278 (.b 258 .a (.k 7 (.k 3 (.b 270 .a (.b 274 (.q 271 .l (.g 3)) (.k 5 (.n (.x 3 (.d 3 7 1093) .l)))))))) (.k 3 (.b 300 (.b 290 (.b 286 (.q 281 (.x 3 (.d 3 7 1093) .l) (.q 283 (.x 3 (.d 3 7 1093) .l) (.g 3))) (.k 7 (.g 17))) (.k 3 (.b 296 (.q 293 (.x 3 (.d 3 7 1093) .l) (.g 5)) (.k 3 (.g 13))))) .z)))))))
private theorem o5 : G s5 c5 [s4] := by decide +kernel
private theorem i5 {m q} (h : Ctx m q) : V h s5 := cc h o5 (a1 (i4 h) (a0 h))
private def s6 : State := ⟨[⟨3,4,F⟩,⟨7,4,F⟩,⟨11,10,F⟩,⟨31,2,F⟩],83,(S 184),[2,5,29],N⟩
private def c6 : Cert := (.x 3 (.b 124 (.b 102 .a (.b 114 (.b 108 (.q 103 .m (.k 3 .t)) .t) .t)) .t) (.x 3 (.u 3) (.b 124 .a (.k 5 (.b 152 .a (.k 3 (.k 5 (.b 170 (.b 164 .a (.k 3 (.q 167 .m (.g 13)))) (.k 3 (.b 178 (.q 173 (.x 3 (.d 3 7 1093) .l) (.k 5 (.g 3))) (.q 179 .m (.q 181 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 7 (.d 7 5 2801) .l))))))))))) (.g 3)))))))))))))
private theorem o6 : G s6 c6 [] := by decide +kernel
private theorem i6 {m q} (h : Ctx m q) : V h s6 := cc h o6 (a0 h)
private def s7 : State := ⟨[⟨3,4,F⟩,⟨7,4,F⟩,⟨11,10,F⟩,⟨37,2,F⟩],67,(S 78),[2,5],N⟩
private def c7 : Cert := (.b 72 (.x 3 (.q 67 (.x 7 (.d 7 5 2801) (.x 7 (.u 7) (.x 7 (.d 7 7 29) (.x 7 (.u 7) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.x 7 (.d 7 11 1123) (.x 7 (.u 7) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 19) (.x 11 (.u 11) (.x 67 (.u 67) .l))))))))))))))) .t) .a) (.x 37 (.d 37 3 67) (.x 37 (.u 37) (.x 37 (.d 37 5 41) (.x 37 (.d 37 2 19) (.x 37 (.d 37 7 71) (.x 37 (.u 37) (.x 37 (.d 37 3 67) (.x 37 (.d 37 2 19) (.x 3 .t .a))))))))))
private theorem o7 : G s7 c7 [] := by decide +kernel
private theorem i7 {m q} (h : Ctx m q) : V h s7 := cc h o7 (a0 h)
private def s8 : State := ⟨[⟨3,4,F⟩,⟨7,4,F⟩,⟨11,6,F⟩],35,(S 38),[2,5],N⟩
private def c8 : Cert := (.k 5 (.n (.x 37 (.d 37 2 19) (.k 3 (.b 92 (.b 62 .a (.x 11 (.d 11 7 43) (.x 11 (.u 11) (.x 11 (.d 11 3 19) (.x 11 (.u 11) (.k 3 (.k 5 (.b 78 .z (.x 37 (.d 37 3 67) (.x 37 (.u 37) (.x 37 (.d 37 5 41) (.x 37 (.d 37 2 19) (.x 37 (.d 37 7 71) (.x 37 (.u 37) (.x 37 (.d 37 3 67) (.x 37 (.d 37 2 19) (.b 86 (.b 82 (.x 3 .t (.x 3 (.u 3) .a)) (.x 3 .t (.x 3 (.u 3) .a))) (.k 3 (.x 3 .t (.x 3 (.u 3) (.q 89 (.x 3 (.d 3 7 1093) .l) (.g 7)))))))))))))))))))))) .t)))))
private theorem o8 : G s8 c8 [s7] := by decide +kernel
private theorem i8 {m q} (h : Ctx m q) : V h s8 := cc h o8 (a1 (i7 h) (a0 h))
private def s9 : State := ⟨[⟨3,4,F⟩,⟨7,4,F⟩,⟨11,10,F⟩,⟨41,1,F⟩,⟨59,1,F⟩],61,N,[2,5],N⟩
private def c9 : Cert := (.x 7 (.d 7 5 2801) (.x 7 (.u 7) (.x 7 (.d 7 7 29) (.x 7 (.u 7) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.x 7 (.d 7 11 1123) (.x 7 (.u 7) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 19) (.x 11 (.u 11) (.x 59 (.u 59) (.x 59 (.d 59 3 3541) (.x 59 (.u 59) (.x 59 (.d 59 5 151) (.x 59 (.u 59) (.x 59 (.d 59 7 43) (.x 59 (.u 59) (.x 59 (.d 59 3 3541) (.x 59 (.u 59) (.x 3 .t .l))))))))))))))))))))))))
private theorem o9 : G s9 c9 [] := by decide +kernel
private theorem i9 {m q} (h : Ctx m q) : V h s9 := cc h o9 (a0 h)
private def s10 : State := ⟨[⟨3,6,F⟩,⟨7,4,F⟩,⟨11,10,F⟩,⟨41,1,F⟩],73,(S 74),[2,5,71],N⟩
private def c10 : Cert := (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 7 (.d 7 5 2801) (.x 7 (.u 7) (.x 7 (.d 7 7 29) (.x 7 (.u 7) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.x 7 (.d 7 11 1123) (.x 7 (.u 7) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 19) (.x 11 (.u 11) (.x 73 (.d 73 2 37) (.x 73 (.d 73 3 1801) (.x 73 (.u 73) (.k 3 (.k 7 (.x 41 .t .l)))))))))))))))))))))))))))))))
private theorem o10 : G s10 c10 [] := by decide +kernel
private theorem i10 {m q} (h : Ctx m q) : V h s10 := cc h o10 (a0 h)
private def s11 : State := ⟨[⟨3,4,F⟩,⟨7,4,F⟩,⟨11,10,F⟩,⟨41,1,F⟩],71,(S 74),[2,5],N⟩
private def c11 : Cert := (.x 3 .t (.x 3 (.u 3) (.q 71 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 7 (.d 7 5 2801) (.x 7 (.u 7) (.x 7 (.d 7 7 29) (.x 7 (.u 7) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.x 7 (.d 7 11 1123) (.x 7 (.u 7) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 19) (.x 11 (.u 11) (.x 71 (.u 71) .l))))))))))))))))))))))))) .z)))
private theorem o11 : G s11 c11 [s10] := by decide +kernel
private theorem i11 {m q} (h : Ctx m q) : V h s11 := cc h o11 (a1 (i10 h) (a0 h))
private def s12 : State := ⟨[⟨3,4,F⟩,⟨7,4,F⟩,⟨11,8,F⟩,⟨41,1,F⟩],57,(S 74),[2,5],N⟩
private def c12 : Cert := (.x 11 (.d 11 3 19) (.x 11 (.u 11) (.k 3 (.b 66 (.b 62 (.q 59 .z (.n (.x 7 (.d 7 5 2801) (.x 7 (.u 7) (.x 7 (.d 7 7 29) (.x 7 (.u 7) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.x 7 (.d 7 11 1123) (.x 7 (.u 7) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 19) (.x 11 (.u 11) (.x 61 (.d 61 2 31) (.x 61 (.d 61 3 13) (.x 61 (.u 61) (.x 61 (.d 61 5 5) (.x 61 (.d 61 2 31) (.k 3 (.k 5 (.x 3 .t .l)))))))))))))))))))))))) (.k 3 (.g 5))) (.b 70 (.x 3 .t (.x 3 (.u 3) (.q 67 .l (.g 3)))) .z)))))
private theorem o12 : G s12 c12 [s9,s11] := by decide +kernel
private theorem i12 {m q} (h : Ctx m q) : V h s12 := cc h o12 (a1 (i9 h) (a1 (i11 h) (a0 h)))
private def s13 : State := ⟨[⟨3,4,F⟩,⟨7,4,F⟩,⟨11,6,F⟩,⟨43,2,F⟩],47,(S 68),[2,5,41],N⟩
private def c13 : Cert := (.b 56 (.b 52 .a (.q 53 (.x 7 (.d 7 5 2801) (.x 7 (.u 7) (.x 7 (.d 7 7 29) (.x 7 (.u 7) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.x 7 (.d 7 11 1123) (.x 7 (.u 7) (.x 11 (.d 11 7 45319) (.x 11 (.u 11) (.x 11 (.d 11 3 19) (.x 11 (.u 11) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 19) (.x 11 (.u 11) (.x 43 (.d 43 3 631) (.x 43 (.u 43) (.k 5 (.k 3 (.x 3 (.x 53 .t .l) .l))))))))))))))))))))))) (.g 5))) (.k 3 (.b 64 (.q 59 .m (.x 3 .t (.x 3 (.u 3) .a))) (.k 5 (.n .m)))))
private theorem o13 : G s13 c13 [] := by decide +kernel
private theorem i13 {m q} (h : Ctx m q) : V h s13 := cc h o13 (a0 h)
private def s14 : State := ⟨[⟨3,4,F⟩,⟨7,4,F⟩,⟨11,10,F⟩],47,(S 52),[2,5],N⟩
private def c14 : Cert := (.q 47 (.x 47 (.u 47) (.x 47 (.d 47 3 37) (.x 47 (.u 47) (.x 47 (.d 47 5 31) (.x 47 (.u 47) (.x 47 (.d 47 7 43) (.x 47 (.u 47) (.x 47 (.d 47 3 37) (.x 47 (.u 47) (.k 7 (.k 3 (.b 60 (.b 56 (.q 53 (.x 7 (.d 7 5 2801) (.x 7 (.u 7) (.x 7 (.d 7 7 29) (.x 7 (.u 7) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.x 7 (.d 7 11 1123) (.x 7 (.u 7) (.x 11 (.d 11 11 15797) (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 19) (.x 11 (.u 11) (.k 5 (.k 3 (.x 3 .t .l))))))))))))))))) (.g 5)) (.k 3 (.n .m))) .t)))))))))))) (.k 7 (.g 3)))
private theorem o14 : G s14 c14 [] := by decide +kernel
private theorem i14 {m q} (h : Ctx m q) : V h s14 := cc h o14 (a0 h)
private def s15 : State := ⟨[⟨3,4,F⟩,⟨7,4,F⟩,⟨11,6,F⟩],39,(S 52),[2,5],N⟩
private def c15 : Cert := (.k 3 (.b 46 (.q 41 (.b 74 (.b 56 (.b 50 .a (.x 11 (.d 11 7 43) (.x 11 (.u 11) (.x 11 (.d 11 3 19) (.x 11 (.u 11) (.k 3 (.q 53 .l (.g 5)))))))) (.x 11 (.d 11 7 43) (.x 11 (.u 11) .z))) .t) (.q 43 (.x 43 (.u 43) (.k 3 (.b 68 .z .t))) (.x 11 (.d 11 7 43) (.x 11 (.u 11) (.x 11 (.d 11 3 19) (.x 11 (.u 11) (.g 3))))))) (.x 11 (.d 11 7 43) (.x 11 (.u 11) (.x 11 (.d 11 3 19) (.x 11 (.u 11) .z))))))
private theorem o15 : G s15 c15 [s12,s13,s14] := by decide +kernel
private theorem i15 {m q} (h : Ctx m q) : V h s15 := cc h o15 (a1 (i12 h) (a1 (i13 h) (a1 (i14 h) (a0 h))))
private def s16 : State := ⟨[⟨3,4,F⟩,⟨7,2,F⟩,⟨11,2,F⟩],27,(S 52),[2,5],N⟩
private def c16 : Cert := (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.x 11 (.d 11 3 19) (.x 11 (.u 11) (.x 11 (.d 11 5 5) (.x 11 (.u 11) (.k 3 (.b 38 (.b 34 (.q 29 (.x 29 (.d 29 2 5) (.x 29 (.d 29 3 13) (.x 29 (.u 29) (.b 320 (.b 100 .a (.x 11 (.d 11 7 43) (.x 11 (.u 11) (.x 11 (.d 11 3 19) (.x 11 (.u 11) .z))))) .t)))) (.q 31 (.x 31 (.u 31) (.k 3 (.k 5 (.b 184 (.b 82 .a (.x 11 (.d 11 7 43) (.x 11 (.u 11) (.x 11 (.d 11 3 19) (.x 11 (.u 11) .z))))) .t)))) (.g 3))) .z) .z))))))))
private theorem o16 : G s16 c16 [s5,s6,s8,s15] := by decide +kernel
private theorem i16 {m q} (h : Ctx m q) : V h s16 := cc h o16 (a1 (i5 h) (a1 (i6 h) (a1 (i8 h) (a1 (i15 h) (a0 h)))))
private def s17 : State := ⟨[⟨3,6,F⟩,⟨7,2,F⟩,⟨13,1,T⟩,⟨19,2,F⟩],113,(S 146),[2,5,11,17],(S 13)⟩
private def c17 : Cert := (.b 128 (.b 120 (.b 116 (.x 7 (.q 113 (.x 3 (.d 3 7 1093) .l) (.g 5)) .a) (.k 3 (.g 7))) (.k 11 (.k 3 (.k 5 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 9 757) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.x 127 (.u 127) (.x 127 (.d 127 3 5419) (.x 127 (.u 127) (.k 3 (.x 7 .t .l)))))))))))))))))))) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.k 3 (.x 7 .t .a)))))
private theorem o17 : G s17 c17 [] := by decide +kernel
private theorem i17 {m q} (h : Ctx m q) : V h s17 := cc h o17 (a0 h)
private def s18 : State := ⟨[⟨3,6,F⟩,⟨7,2,T⟩,⟨13,4,F⟩,⟨19,6,F⟩],397,(S 428),[2,5,11,17],N⟩
private def c18 : Cert := (.b 412 (.b 404 (.b 400 (.q 397 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.q 401 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 13))) (.k 3 (.k 11 (.q 409 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3))))) (.k 7 (.k 5 (.k 3 (.b 424 (.q 419 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 9 757) .l))) (.q 421 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 9 757) .l))) (.g 3))) (.k 5 (.g 7)))))))
private theorem o18 : G s18 c18 [] := by decide +kernel
private theorem i18 {m q} (h : Ctx m q) : V h s18 := cc h o18 (a0 h)
private def s19 : State := ⟨[⟨3,6,F⟩,⟨7,2,T⟩,⟨13,4,F⟩,⟨19,5,F⟩],209,(S 428),[2,5,11,17],N⟩
private def c19 : Cert := (.x 19 (.u 19) (.k 11 (.b 300 .a (.k 7 (.k 3 (.k 5 (.b 362 (.b 334 .a (.k 5 (.b 350 .a (.k 3 (.b 358 (.q 353 .l (.k 5 (.g 3))) (.q 359 (.x 3 (.d 3 7 1093) .l) (.g 19))))))) (.k 3 (.k 5 (.b 396 (.b 382 (.b 374 (.b 370 (.q 367 (.x 3 (.d 3 7 1093) .l) (.g 3)) (.k 7 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 3 (.k 13 (.q 379 (.x 3 (.d 3 7 1093) .l) (.g 3))))) (.b 390 (.b 386 (.q 383 (.x 3 (.d 3 7 1093) .l) (.g 5)) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.k 17 (.k 3 (.g 5))))) .z))))))))))
private theorem o19 : G s19 c19 [s18] := by decide +kernel
private theorem i19 {m q} (h : Ctx m q) : V h s19 := cc h o19 (a1 (i18 h) (a0 h))
private def s20 : State := ⟨[⟨3,6,F⟩,⟨7,2,F⟩,⟨13,1,T⟩,⟨19,2,F⟩],23,N,[2,5,11,17],N⟩
private def c20 : Cert := (.s 13 (.b 188 (.b 66 .a (.b 112 .a (.b 146 .z (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.k 3 (.x 7 .t (.x 7 (.u 7) (.b 168 .a (.x 19 (.d 19 5 151) (.x 19 (.u 19) (.k 13 (.k 3 (.b 180 (.b 176 (.q 173 (.x 3 (.d 3 7 1093) .l) (.g 5)) (.k 3 (.n (.x 3 (.d 3 7 1093) .l)))) (.b 184 (.q 181 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .l)) (.g 3)) (.k 5 (.g 11))))))))))))))))) .t))
private theorem o20 : G s20 c20 [s17] := by decide +kernel
private theorem i20 {m q} (h : Ctx m q) : V h s20 := cc h o20 (a1 (i17 h) (a0 h))
private def s21 : State := ⟨[⟨3,6,F⟩,⟨7,4,F⟩,⟨13,1,T⟩,⟨23,2,F⟩],65,(S 70),[2,5,11],(S 13)⟩
private def c21 : Cert := (.k 5 (.q 67 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 9 757) (.x 3 (.u 3) (.x 3 (.d 3 11 3851) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.x 7 (.d 7 5 2801) (.x 7 (.u 7) (.x 7 (.d 7 7 29) (.x 7 (.u 7) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.x 7 (.d 7 11 1123) (.x 7 (.u 7) (.x 23 (.d 23 3 79) (.x 23 (.u 23) (.x 23 (.d 23 5 292561) (.x 23 (.u 23) (.x 23 (.d 23 7 29) (.x 23 (.u 23) (.x 23 (.d 23 3 79) (.x 23 (.u 23) (.x 23 (.d 23 11 11) (.x 23 (.u 23) (.x 67 (.u 67) .l))))))))))))))))))))))))))))) .t))
private theorem o21 : G s21 c21 [] := by decide +kernel
private theorem i21 {m q} (h : Ctx m q) : V h s21 := cc h o21 (a0 h)
private def s22 : State := ⟨[⟨3,6,F⟩,⟨7,2,F⟩,⟨13,1,F⟩],21,(S 24),[2,5,11],N⟩
private def c22 : Cert := (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.k 3 (.n (.x 23 (.u 23) (.k 5 (.k 3 (.b 112 (.b 56 .a (.k 3 (.x 13 (.s 13 (.b 82 (.b 70 (.b 64 (.q 59 .l (.q 61 .l (.g 3))) .z) .t) .t)) (.b 82 .a (.x 13 (.d 13 3 61) (.x 13 (.u 13) (.x 23 (.d 23 3 79) (.x 23 (.u 23) (.b 96 .a (.b 104 .a (.k 3 (.q 107 (.x 3 (.d 3 7 1093) .l) (.q 109 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 9 757) .l))) (.g 3)))))))))))))) .t))))))))
private theorem o22 : G s22 c22 [s21] := by decide +kernel
private theorem i22 {m q} (h : Ctx m q) : V h s22 := cc h o22 (a1 (i21 h) (a0 h))
private def s23 : State := ⟨[⟨3,6,F⟩,⟨7,4,F⟩,⟨13,1,F⟩,⟨29,2,F⟩],43,(S 44),[2,5,11,41],N⟩
private def c23 : Cert := (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 9 757) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.x 7 (.d 7 5 2801) (.x 7 (.u 7) (.x 7 (.d 7 7 4733) (.x 7 (.u 7) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.x 7 (.d 7 11 1123) (.x 7 (.u 7) (.x 29 (.d 29 3 67) (.x 29 (.u 29) (.x 29 (.d 29 5 732541) (.x 29 (.d 29 2 5) (.x 43 (.u 43) (.x 43 (.d 43 3 631) (.x 43 (.u 43) (.k 3 (.x 13 .t .l))))))))))))))))))))))))))))
private theorem o23 : G s23 c23 [] := by decide +kernel
private theorem i23 {m q} (h : Ctx m q) : V h s23 := cc h o23 (a0 h)
private def s24 : State := ⟨[⟨3,8,F⟩,⟨7,4,F⟩,⟨13,1,F⟩,⟨29,2,F⟩,⟨47,1,F⟩],49,N,[2,5,11],N⟩
private def c24 : Cert := (.x 3 (.d 3 9 757) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.x 7 (.d 7 5 2801) (.x 7 (.u 7) (.x 7 (.d 7 7 4733) (.x 7 (.u 7) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.x 7 (.d 7 11 1123) (.x 7 (.u 7) (.x 29 (.d 29 3 67) (.x 29 (.u 29) (.x 29 (.d 29 5 732541) (.x 29 (.d 29 2 5) (.x 47 (.u 47) (.x 47 (.d 47 3 37) (.x 47 (.u 47) (.x 47 (.d 47 5 11) (.x 47 (.u 47) (.x 47 (.d 47 7 43) (.x 47 (.u 47) (.x 47 (.d 47 3 37) (.x 47 (.u 47) (.k 7 (.k 3 (.x 13 .t .l))))))))))))))))))))))))))))))))
private theorem o24 : G s24 c24 [] := by decide +kernel
private theorem i24 {m q} (h : Ctx m q) : V h s24 := cc h o24 (a0 h)
private def s25 : State := ⟨[⟨3,6,F⟩,⟨7,4,F⟩,⟨13,1,F⟩,⟨29,2,F⟩],41,(S 48),[2,5,11],N⟩
private def c25 : Cert := (.b 44 (.q 41 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 9 757) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.x 7 (.d 7 5 2801) (.x 7 (.u 7) (.x 7 (.d 7 7 4733) (.x 7 (.u 7) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.x 7 (.d 7 11 1123) (.x 7 (.u 7) (.x 29 (.d 29 3 67) (.x 29 (.u 29) (.x 29 (.d 29 5 732541) (.x 29 (.d 29 2 5) (.x 13 (.s 13 (.x 41 (.u 41) .l)) .l))))))))))))))))))))))) .z) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) .z)))))
private theorem o25 : G s25 c25 [s23,s24] := by decide +kernel
private theorem i25 {m q} (h : Ctx m q) : V h s25 := cc h o25 (a1 (i23 h) (a1 (i24 h) (a0 h)))
private def s26 : State := ⟨[⟨3,6,F⟩,⟨7,4,F⟩,⟨13,1,F⟩,⟨29,2,F⟩],31,N,[2,5,11],N⟩
private def c26 : Cert := (.b 54 (.b 40 (.b 36 .a (.q 37 .l (.g 3))) (.b 48 .z (.k 7 (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 9 757) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.x 7 (.d 7 5 2801) (.x 7 (.u 7) (.x 7 (.d 7 7 4733) (.x 7 (.u 7) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.x 7 (.d 7 11 1123) (.x 7 (.u 7) (.x 29 (.d 29 3 67) (.x 29 (.u 29) (.x 29 (.d 29 5 732541) (.x 29 (.d 29 2 5) (.k 5 (.k 3 (.x 13 .t (.x 13 (.d 13 3 61) .l))))))))))))))))))))))))))))))) .t)
private theorem o26 : G s26 c26 [s25] := by decide +kernel
private theorem i26 {m q} (h : Ctx m q) : V h s26 := cc h o26 (a1 (i25 h) (a0 h))
private def s27 : State := ⟨[⟨3,6,F⟩,⟨7,4,F⟩,⟨13,1,F⟩,⟨31,2,F⟩],39,(S 42),[2,5,11,29,37],N⟩
private def c27 : Cert := (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 9 757) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.x 7 (.d 7 5 2801) (.x 7 (.u 7) (.x 7 (.d 7 7 29) (.x 7 (.u 7) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.x 7 (.d 7 11 1123) (.x 7 (.u 7) (.x 31 (.d 31 3 331) (.x 31 (.u 31) (.x 31 (.d 31 5 5) (.x 31 (.u 31) (.x 13 .t .l)))))))))))))))))))))))))
private theorem o27 : G s27 c27 [] := by decide +kernel
private theorem i27 {m q} (h : Ctx m q) : V h s27 := cc h o27 (a0 h)
private def s28 : State := ⟨[⟨3,6,F⟩,⟨7,4,F⟩,⟨13,1,F⟩,⟨31,2,F⟩],43,(S 48),[2,5,11,29],N⟩
private def c28 : Cert := (.x 13 .t (.q 43 .l (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 9 757) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.x 7 (.d 7 5 2801) (.x 7 (.u 7) (.x 7 (.d 7 7 29) (.x 7 (.u 7) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.x 7 (.d 7 11 1123) (.x 7 (.u 7) (.x 13 (.d 13 3 61) .l)))))))))))))))))))))))
private theorem o28 : G s28 c28 [] := by decide +kernel
private theorem i28 {m q} (h : Ctx m q) : V h s28 := cc h o28 (a0 h)
private def s29 : State := ⟨[⟨3,6,F⟩,⟨7,2,F⟩,⟨13,1,F⟩],17,(S 24),[2,5,11],N⟩
private def c29 : Cert := (.b 20 (.q 17 (.x 13 (.s 13 (.x 17 (.u 17) (.x 7 (.r 7 19 F .l) .l))) (.x 17 (.s 17 (.x 7 (.r 7 19 F .l) .l)) .l)) (.n (.x 19 (.u 19) (.k 3 (.x 13 .z (.x 7 (.b 428 (.b 100 .a (.x 13 (.d 13 3 61) (.x 13 (.u 13) (.b 208 .a (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 19 (.d 19 5 151) .z))))))) .t) (.x 7 (.u 7) (.x 3 (.r 3 1093 F .l) (.x 3 (.u 3) (.x 13 (.r 13 61 F .l) .l)))))))))) .z)
private theorem o29 : G s29 c29 [s20,s19,s22] := by decide +kernel
private theorem i29 {m q} (h : Ctx m q) : V h s29 := cc h o29 (a1 (i20 h) (a1 (i19 h) (a1 (i22 h) (a0 h))))
private def s30 : State := ⟨[⟨3,4,F⟩,⟨7,2,F⟩],13,(S 16),[2,5,11],N⟩
private def c30 : Cert := (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.q 13 (.k 3 (.b 36 (.b 24 .z (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.k 5 (.k 3 (.b 32 (.q 29 (.x 29 (.d 29 2 5) .z) (.n (.x 31 (.u 31) (.k 3 (.k 5 (.b 48 (.b 42 (.q 37 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 9 757) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.x 7 (.d 7 5 2801) (.x 7 (.u 7) (.x 7 (.d 7 7 29) .l))))))))))))) .z) .z) .t)))))) (.k 3 (.g 5)))))))) .t)) (.g 3))))
private theorem o30 : G s30 c30 [s29,s26,s27,s28] := by decide +kernel
private theorem i30 {m q} (h : Ctx m q) : V h s30 := cc h o30 (a1 (i29 h) (a1 (i26 h) (a1 (i27 h) (a1 (i28 h) (a0 h)))))
private def s31 : State := ⟨[⟨3,6,F⟩,⟨7,2,F⟩,⟨17,1,F⟩,⟨19,2,F⟩,⟨41,1,F⟩],43,N,[2,5],N⟩
private def c31 : Cert := (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 19 (.d 19 5 151) (.x 19 (.u 19) (.x 19 (.d 19 7 701) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 17 (.s 17 (.x 41 (.u 41) (.x 41 (.d 41 3 1723) (.x 41 (.u 41) (.x 41 (.d 41 5 5) (.x 41 (.u 41) (.x 41 (.d 41 7 43) (.x 41 (.u 41) (.x 41 (.d 41 3 1723) (.x 41 (.u 41) (.x 41 (.d 41 11 23) (.x 41 (.u 41) (.x 7 .t .l))))))))))))) .l)))))))))))))))))))
private theorem o31 : G s31 c31 [] := by decide +kernel
private theorem i31 {m q} (h : Ctx m q) : V h s31 := cc h o31 (a0 h)
private def s32 : State := ⟨[⟨3,9,F⟩,⟨7,2,F⟩,⟨17,1,F⟩,⟨19,2,F⟩,⟨47,1,F⟩],49,N,[2,5],N⟩
private def c32 : Cert := (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 19 (.d 19 5 151) (.x 19 (.u 19) (.x 19 (.d 19 7 701) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 47 (.u 47) (.x 47 (.d 47 3 37) (.x 47 (.u 47) (.x 47 (.d 47 5 11) (.x 47 (.u 47) (.x 47 (.d 47 7 43) (.x 47 (.u 47) (.x 47 (.d 47 3 37) (.x 47 (.u 47) (.k 7 (.k 3 (.x 17 .t (.x 17 (.d 17 3 307) (.x 17 (.u 17) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 7 .t .l))))))))))))))))))))))))))))))))
private theorem o32 : G s32 c32 [] := by decide +kernel
private theorem i32 {m q} (h : Ctx m q) : V h s32 := cc h o32 (a0 h)
private def s33 : State := ⟨[⟨3,10,F⟩,⟨7,2,F⟩,⟨17,1,F⟩,⟨19,2,F⟩,⟨53,1,F⟩],55,N,[2,5],N⟩
private def c33 : Cert := (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 19 (.d 19 5 151) (.x 19 (.u 19) (.x 19 (.d 19 7 701) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.k 5 (.k 3 (.x 17 .t (.x 17 (.d 17 3 307) (.x 17 (.u 17) (.x 17 (.d 17 5 88741) (.x 17 (.d 17 3 307) (.x 7 .t (.x 7 (.u 7) (.x 7 (.d 7 5 2801) (.x 7 (.u 7) (.x 7 (.d 7 7 29) (.x 7 (.u 7) (.x 7 (.d 7 9 37) (.x 7 (.u 7) (.x 7 (.d 7 11 1123) (.x 7 (.u 7) (.x 53 .t .l))))))))))))))))))))))))))))))))
private theorem o33 : G s33 c33 [] := by decide +kernel
private theorem i33 {m q} (h : Ctx m q) : V h s33 := cc h o33 (a0 h)
private def s34 : State := ⟨[⟨3,6,F⟩,⟨7,2,F⟩,⟨17,1,F⟩,⟨19,2,F⟩],37,(S 44),[2,5],N⟩
private def c34 : Cert := (.b 40 (.q 37 .l (.g 3)) (.q 41 .z (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 19 (.d 19 5 151) (.x 19 (.u 19) (.x 19 (.d 19 7 701) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 43 (.u 43) (.x 43 (.d 43 3 631) (.x 43 (.u 43) (.k 3 (.x 17 (.s 17 (.x 7 .t .l)) .l))))))))))))))))))))))))))
private theorem o34 : G s34 c34 [s31] := by decide +kernel
private theorem i34 {m q} (h : Ctx m q) : V h s34 := cc h o34 (a1 (i31 h) (a0 h))
private def s35 : State := ⟨[⟨3,6,F⟩,⟨7,4,F⟩,⟨17,1,F⟩,⟨23,2,F⟩],29,(S 32),[2,5],N⟩
private def c35 : Cert := (.q 29 .l (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 3851) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 7 (.d 7 5 2801) (.x 7 (.u 7) (.x 7 (.d 7 7 29) (.x 7 (.u 7) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.x 7 (.d 7 11 1123) (.x 7 (.u 7) (.x 23 (.d 23 3 79) (.x 23 (.u 23) (.x 23 (.d 23 5 292561) (.x 23 (.u 23) (.x 23 (.d 23 7 29) (.x 23 (.u 23) (.x 23 (.d 23 3 79) (.x 23 (.u 23) (.x 23 (.d 23 11 11) (.x 23 (.u 23) (.x 31 (.u 31) .l)))))))))))))))))))))))))))))))
private theorem o35 : G s35 c35 [] := by decide +kernel
private theorem i35 {m q} (h : Ctx m q) : V h s35 := cc h o35 (a0 h)
private def s36 : State := ⟨[⟨3,6,F⟩,⟨7,2,F⟩,⟨19,2,F⟩,⟨23,2,F⟩],25,N,[2,5,17],N⟩
private def c36 : Cert := (.k 5 (.k 3 (.b 30 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 3 (.d 3 11 3851) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 19 (.d 19 5 151) (.x 19 (.u 19) (.x 19 (.d 19 7 701) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 23 (.d 23 3 79) (.x 23 (.u 23) (.x 23 (.d 23 5 292561) (.x 23 (.u 23) (.x 29 (.d 29 2 5) (.x 29 (.d 29 3 13) (.x 29 (.u 29) (.x 29 (.d 29 5 732541) (.x 29 (.d 29 2 5) (.x 7 .t (.x 7 (.u 7) .l)))))))))))))))))))))))))))))) .t)))
private theorem o36 : G s36 c36 [] := by decide +kernel
private theorem i36 {m q} (h : Ctx m q) : V h s36 := cc h o36 (a0 h)
private def s37 : State := ⟨[⟨3,6,F⟩,⟨7,2,F⟩,⟨17,1,F⟩],19,N,[2,5],N⟩
private def c37 : Cert := (.b 26 (.b 22 (.q 19 (.x 19 (.u 19) (.k 3 (.b 54 (.b 36 .a (.b 44 .z (.k 3 (.b 50 (.q 47 (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) .z))) (.g 7)) (.k 3 (.n (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 3 13) (.x 3 (.u 3) .z)))))))))) .t))) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.g 3)))) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.q 23 (.x 23 (.u 23) (.k 5 (.k 3 (.b 36 (.b 32 .z (.k 3 (.g 5))) .t)))) (.g 5))))) .t)
private theorem o37 : G s37 c37 [s34,s32,s33,s35] := by decide +kernel
private theorem i37 {m q} (h : Ctx m q) : V h s37 := cc h o37 (a1 (i34 h) (a1 (i32 h) (a1 (i33 h) (a1 (i35 h) (a0 h)))))
private def s38 : State := ⟨[⟨3,4,F⟩,⟨11,11,F⟩,⟨13,2,F⟩,⟨17,1,F⟩,⟨19,1,F⟩],21,N,[2,5,7],N⟩
private def c38 : Cert := (.x 11 (.u 11) (.x 11 (.d 11 13 1093) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 13 (.d 13 3 61) (.x 13 (.u 13) (.x 13 (.d 13 5 30941) (.x 13 (.d 13 2 7) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.x 19 (.d 19 5 151) (.x 19 (.u 19) (.x 19 (.d 19 7 701) (.x 19 (.u 19) (.x 19 (.d 19 3 127) (.x 19 (.u 19) (.k 3 (.x 3 .t (.x 3 (.u 3) (.x 3 (.d 3 7 1093) (.x 3 (.u 3) (.x 3 (.d 3 9 757) (.x 3 (.u 3) (.x 3 (.d 3 11 23) (.x 3 (.u 3) (.x 3 (.d 3 13 797161) (.x 3 (.u 3) (.x 3 (.d 3 15 4561) (.x 3 (.u 3) (.x 17 .t .l))))))))))))))))))))))))))))))))
private theorem o38 : G s38 c38 [] := by decide +kernel
private theorem i38 {m q} (h : Ctx m q) : V h s38 := cc h o38 (a0 h)
private def s39 : State := ⟨[⟨3,4,F⟩,⟨7,1,F⟩],9,N,[2,5],N⟩
private def c39 : Cert := (.x 7 (.u 7) (.k 3 (.b 22 (.b 16 (.q 11 (.x 11 (.u 11) (.b 52 (.b 26 (.b 18 .a (.b 22 (.q 19 .l (.x 7 (.d 7 3 19) .a)) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.x 11 (.d 11 3 19) (.x 11 (.u 11) (.x 11 (.d 11 5 5) (.x 11 (.u 11) (.q 23 .l (.g 5)))))))))) .z) .t)) .z) (.x 3 (.d 3 5 11) (.x 3 (.u 3) (.q 17 .z (.q 19 (.x 19 (.u 19) (.k 3 (.b 24 (.n (.x 23 (.u 23) .z)) .t))) (.x 7 (.d 7 3 19) (.x 7 (.u 7) (.g 3)))))))) .t)))
private theorem o39 : G s39 c39 [s16,s30,s37,s36] := by decide +kernel
private theorem i39 {m q} (h : Ctx m q) : V h s39 := cc h o39 (a1 (i16 h) (a1 (i30 h) (a1 (i37 h) (a1 (i36 h) (a0 h)))))
private def s40 : State := ⟨[⟨3,1,F⟩],7,N,[2,5],N⟩
private def c40 : Cert := (.x 3 (.u 3) (.b 12 (.x 3 (.r 3 13 F (.b 10 (.q 7 (.x 7 (.u 7) (.k 3 (.b 22 .z .t))) (.x 13 (.d 13 2 7) (.g 3))) .t)) (.x 3 (.u 3) (.q 7 .z (.k 3 (.n (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 11 (.d 11 5 5) (.x 11 (.u 11) (.b 14 (.n (.x 13 (.d 13 2 7) (.k 3 (.b 18 (.n (.b 20 (.n (.x 11 (.d 11 7 43) (.x 11 (.u 11) (.x 11 (.d 11 3 7) (.x 11 (.u 11) (.x 11 (.d 11 11 15797) .z)))))) .t)) .t)))) .t))))))))))) .t))
private theorem o40 : G s40 c40 [s3,s39,s38] := by decide +kernel
private theorem i40 {m q} (h : Ctx m q) : V h s40 := cc h o40 (a1 (i3 h) (a1 (i39 h) (a1 (i38 h) (a0 h))))

private theorem prove_target : OMA.R_mo_516513_R2_H1_R3_H1_R1.H1 := by
  intro m hodd h3 hno5 hcard hperf
  obtain ⟨q_sp, ctx⟩ := exists_ctx m hodd hperf hcard
  apply i40 ctx
  refine
    { nodup := by decide +kernel
      entries_ok := by
        intro x hx
        simp only [s40, List.mem_singleton] at hx
        subst hx
        exact ⟨by norm_num, rfl, le_rfl, by simpa using h3, fun h => by simp at h⟩
      lower_L := by
        refine ⟨rfl, by decide +kernel, fun q hq => ?_⟩
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqd := Nat.dvd_of_mem_primeFactors hq
        have hqo := ctx_prime_odd ctx hq
        have hq2 := hqp.two_le
        have hne5 : q ≠ 5 := fun heq => hno5 (heq ▸ hqd)
        simp only [s40, List.map_cons, List.map_nil, List.mem_singleton]
        omega
      upper_R := trivial
      forb_ok := by
        intro r hr
        simp only [s40, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · intro h2; obtain ⟨a, ha⟩ := hodd; obtain ⟨b, hb⟩ := h2; omega
        · exact hno5
      sp_ok := trivial }

end OMA.P_mo_516513_R2_H1_R3_H1_R1_H1

theorem OMA.solution : OMA.R_mo_516513_R2_H1_R3_H1_R1.H1 :=
  OMA.P_mo_516513_R2_H1_R3_H1_R1_H1.prove_target
