import OMAReductions.R_oeis_a095849_R1

-- Step oeis-a095849.R1.H1: hypothesis H1 of reduction oeis-a095849.R1
-- Credit: @minimumnz

namespace W96A095849

def MyListed : List ℕ := [
  1,2,4,6,
  12,24,48,60,
  120,240,360,840,
  1680,2520,5040,10080,
  15120,25200,27720,55440,
  110880,166320,277200,720720,
  1441440,2162160,3603600,7207200,
  10810800,36756720,61261200,122522400,
  183783600,698377680,2327925600,3491888400,
  80313433200,160626866400,321253732800,642507465600,
  963761198400,1124388064800,2248776129600,9316358251200,
  18632716502400,27949074753600,32607253879200,65214507758400,
  288807105787200,577614211574400,866421317361600,1010824870255200,
  2021649740510400,4043299481020800,74801040398884800,149602080797769600,
  3066842656354276800,6133685312708553600,9200527969062830400,131874234223233902400,
  263748468446467804800,395622702669701707200,18594267025475980238400,37188534050951960476800,
  74377068101903920953600,92971335127379901192000,985496152350226952635200,1970992304700453905270400,
  3941984609400907810540800,4927480761751134763176000,290721364943316951027384000,581442729886633902054768000,
  17734003261542334012670424000,35468006523084668025340848000
]

def P37 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

lemma mem_P37_prime {p : ℕ} (hp : p ∈ P37) : p.Prime := by
  simp only [P37, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def isPrime1024 (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 31).all fun i =>
    let d := i + 2
    decide (p < d * d) || decide (p % d ≠ 0)

lemma isPrime1024_sound {p : ℕ} (hp : p < 1024) (h : isPrime1024 p = true) : p.Prime := by
  unfold isPrime1024 at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨hp2, hall⟩
  by_contra hnp
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hdvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hge2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hlt33 : p.minFac < 33 := by
    by_contra hge
    have : 33 * 33 ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
    rw [sq] at hsq
    omega
  have hmem : p.minFac - 2 ∈ List.range 31 := List.mem_range.mpr (by omega)
  have hchk := hall (p.minFac - 2) hmem
  simp only [show p.minFac - 2 + 2 = p.minFac by omega, Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with hlt | hmod
  · rw [sq] at hsq; omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

def valFuel (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, x => if x % p == 0 then 1 + valFuel p fuel (x / p) else 0

lemma valFuel_eq_of_lt_pow {p : ℕ} (hp : p.Prime) :
    ∀ (fuel x : ℕ), 0 < x → x < p ^ (fuel + 1) → valFuel p fuel x = x.factorization p
  | 0, x, hx0, hlt => by
    simp only [zero_add, pow_one] at hlt
    have hnd : ¬ p ∣ x := fun hd => absurd (Nat.le_of_dvd hx0 hd) (by omega)
    exact (Nat.factorization_eq_zero_of_not_dvd hnd).symm
  | fuel + 1, x, hx0, hlt => by
    unfold valFuel
    by_cases hmod : (x % p == 0) = true
    · rw [if_pos hmod]
      have hdvd : p ∣ x := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      have hdiv_pos : 0 < x / p := Nat.div_pos (Nat.le_of_dvd hx0 hdvd) hp.pos
      have hdiv_lt : x / p < p ^ (fuel + 1) := by
        apply Nat.div_lt_of_lt_mul
        simpa [pow_succ'] using hlt
      rw [valFuel_eq_of_lt_pow hp fuel (x / p) hdiv_pos hdiv_lt]
      have hx_eq : x = p * (x / p) := (Nat.mul_div_cancel' hdvd).symm
      conv_rhs => rw [hx_eq]
      rw [Nat.factorization_mul hp.ne_zero hdiv_pos.ne', Finsupp.add_apply,
        hp.factorization_self]
    · rw [if_neg hmod]
      have hnd : ¬ p ∣ x := fun hd => hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
      exact (Nat.factorization_eq_zero_of_not_dvd hnd).symm

lemma pow_eleven_gt_1024 {p : ℕ} (hp : 2 ≤ p) : 1024 < p ^ 11 :=
  lt_of_lt_of_le (by decide : 1024 < 2 ^ 11) (Nat.pow_le_pow_left hp 11)

lemma valFuel_eq {p x : ℕ} (hp : p.Prime) (hx0 : 0 < x) (hx : x < 1024) :
    valFuel p 10 x = x.factorization p :=
  valFuel_eq_of_lt_pow hp 10 x hx0 (lt_trans hx (pow_eleven_gt_1024 hp.two_le))

def logFuel (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, x => if p ≤ x then 1 + logFuel p fuel (x / p) else 0

lemma logFuel_eq_of_lt_pow {p : ℕ} (hp : 2 ≤ p) :
    ∀ (fuel x : ℕ), x < p ^ (fuel + 1) → logFuel p fuel x = Nat.log p x
  | 0, x, hlt => by
    simp only [zero_add, pow_one] at hlt
    exact (Nat.log_of_lt hlt).symm
  | fuel + 1, x, hlt => by
    unfold logFuel
    by_cases hle : p ≤ x
    · rw [if_pos hle]
      have hdiv_lt : x / p < p ^ (fuel + 1) := by
        apply Nat.div_lt_of_lt_mul
        simpa [pow_succ'] using hlt
      rw [logFuel_eq_of_lt_pow hp fuel (x / p) hdiv_lt,
        Nat.log_of_one_lt_of_le (by omega) hle]
      omega
    · rw [if_neg hle]
      exact (Nat.log_of_lt (by omega)).symm

lemma logFuel_eq {p x : ℕ} (hp : 2 ≤ p) (hx : x < 1024) :
    logFuel p 10 x = Nat.log p x :=
  logFuel_eq_of_lt_pow hp 10 x (lt_trans hx (pow_eleven_gt_1024 hp))

def stripOne (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x => if x % p == 0 then stripOne p fuel (x / p) else x

lemma stripOne_prop {p : ℕ} (hp : 2 ≤ p) :
    ∀ (fuel x : ℕ), 0 < x → x < p ^ (fuel + 1) →
      stripOne p fuel x ∣ x ∧ 0 < stripOne p fuel x ∧ ¬ p ∣ stripOne p fuel x
  | 0, x, hx0, hlt => by
    simp only [zero_add, pow_one] at hlt
    refine ⟨dvd_rfl, hx0, fun hd => absurd (Nat.le_of_dvd hx0 hd) (by omega)⟩
  | fuel + 1, x, hx0, hlt => by
    unfold stripOne
    by_cases hmod : (x % p == 0) = true
    · rw [if_pos hmod]
      have hdvd : p ∣ x := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      have hdiv_pos : 0 < x / p := Nat.div_pos (Nat.le_of_dvd hx0 hdvd) (by omega)
      have hdiv_lt : x / p < p ^ (fuel + 1) := by
        apply Nat.div_lt_of_lt_mul
        simpa [pow_succ'] using hlt
      obtain ⟨hd1, hp1, hnd1⟩ := stripOne_prop hp fuel (x / p) hdiv_pos hdiv_lt
      exact ⟨dvd_trans hd1 (Nat.div_dvd_of_dvd hdvd), hp1, hnd1⟩
    · rw [if_neg hmod]
      have hnd : ¬ p ∣ x := fun hd => hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
      exact ⟨dvd_rfl, hx0, hnd⟩

lemma stripOne_prime_dvd_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∀ (fuel x : ℕ), 0 < x → (q ∣ stripOne p fuel x ↔ q ∣ x)
  | 0, _, _ => Iff.rfl
  | fuel + 1, x, hx0 => by
    unfold stripOne
    by_cases hmod : (x % p == 0) = true
    · rw [if_pos hmod]
      have hdvd : p ∣ x := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      have hdiv_pos : 0 < x / p := Nat.div_pos (Nat.le_of_dvd hx0 hdvd) hp.pos
      rw [stripOne_prime_dvd_iff hp hq hpq fuel (x / p) hdiv_pos]
      constructor
      · intro hqd
        exact dvd_trans hqd (Nat.div_dvd_of_dvd hdvd)
      · intro hqx
        have hx_eq : p * (x / p) = x := Nat.mul_div_cancel' hdvd
        rw [← hx_eq] at hqx
        exact ((Nat.coprime_primes hq hp).mpr hpq.symm).dvd_of_dvd_mul_left hqx
    · rw [if_neg hmod]

def stripList : List ℕ → ℕ → ℕ
  | [], x => x
  | p :: ps, x => stripList ps (stripOne p 10 x)

def strip37 (x : ℕ) : ℕ := stripList P37 x

lemma stripList_spec (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime) :
    ∀ (x : ℕ), 0 < x → x < 1024 →
      stripList ps x ∣ x ∧ 0 < stripList ps x ∧
      (∀ p ∈ ps, ¬ p ∣ stripList ps x) ∧
      (∀ r : ℕ, r.Prime → r ∉ ps → (r ∣ stripList ps x ↔ r ∣ x)) := by
  induction ps with
  | nil =>
    intro x hx0 _
    exact ⟨dvd_rfl, hx0, fun _ h => False.elim (List.not_mem_nil h), fun _ _ _ => Iff.rfl⟩
  | cons p ps ih =>
    intro x hx0 hxlt
    have hp : p.Prime := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (List.mem_cons_of_mem p hq)
    obtain ⟨hd1, hp1, hnd1⟩ :=
      stripOne_prop hp.two_le 10 x hx0 (lt_trans hxlt (pow_eleven_gt_1024 hp.two_le))
    have hlt1 : stripOne p 10 x < 1024 := lt_of_le_of_lt (Nat.le_of_dvd hx0 hd1) hxlt
    obtain ⟨hd2, hp2, hnd2, hiff2⟩ := ih hps' (stripOne p 10 x) hp1 hlt1
    unfold stripList
    refine ⟨dvd_trans hd2 hd1, hp2, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact fun hpd => hnd1 (dvd_trans hpd hd2)
      · exact hnd2 q hq'
    · intro r hr hrnot
      have hrp : p ≠ r := fun heq => hrnot (List.mem_cons.mpr (Or.inl heq.symm))
      have hrps : r ∉ ps := fun hm => hrnot (List.mem_cons_of_mem p hm)
      rw [hiff2 r hr hrps]
      exact stripOne_prime_dvd_iff hp hr hrp 10 x hx0

lemma strip37_ne_one_has_prime_ge_41 {s : ℕ} (hs0 : 0 < s) (hslt : s < 1024)
    (hne : strip37 s ≠ 1) : ∃ r : ℕ, r.Prime ∧ 41 ≤ r ∧ r ∣ s := by
  obtain ⟨hd, _, hno, _⟩ :=
    stripList_spec P37 (fun _ => mem_P37_prime) s hs0 hslt
  change strip37 s ∣ s at hd
  let r := (strip37 s).minFac
  have hr : r.Prime := Nat.minFac_prime hne
  have hrd : r ∣ strip37 s := Nat.minFac_dvd (strip37 s)
  have hrs : r ∣ s := dvd_trans hrd hd
  have hge41 : 41 ≤ r := by
    by_contra hlt41
    have hr2 : 2 ≤ r := hr.two_le
    have hmem : r ∈ P37 := by
      interval_cases r <;> first | (exfalso; revert hr; decide) | decide
    exact hno r hmem hrd
  exact ⟨r, hr, hge41, hrs⟩

lemma strip37_eq_one_prime_mem_P37 {s r : ℕ} (hs0 : 0 < s) (hslt : s < 1024)
    (heq : strip37 s = 1) (hr : r.Prime) (hrs : r ∣ s) : r ∈ P37 := by
  by_contra hrnot
  obtain ⟨_, _, _, hiff⟩ :=
    stripList_spec P37 (fun _ => mem_P37_prime) s hs0 hslt
  have hrd : r ∣ strip37 s := (hiff r hr hrnot).mpr hrs
  rw [heq] at hrd
  exact hr.not_dvd_one hrd

/-! Deep-order comparison helper for `m = lcmUpto j * t` vs `n = lcmUpto j * s` -/

lemma deep_win_of_prime_witness {j s t q0 : ℕ}
    (hs0 : 0 < s) (ht0 : 0 < t) (hts : t < s) (hq0 : q0.Prime)
    (hvq : s.factorization q0 < t.factorization q0)
    (hall : ∀ r : ℕ, r.Prime → r ∣ s → t.factorization r < s.factorization r →
      q0 ^ (Nat.log q0 j + s.factorization q0 + 1) <
        r ^ (Nat.log r j + t.factorization r + 1)) :
    let n := Nat.lcmUpto j * s
    ∃ m : ℕ, 0 < m ∧ m < n ∧
      ∃ d ∈ m.divisors \ n.divisors, ∀ c ∈ n.divisors \ m.divisors, d < c := by
  dsimp only
  let L := Nat.lcmUpto j
  have hLpos : 0 < L := Nat.lcmUpto_pos j
  let m := L * t
  let n := L * s
  have hmpos : 0 < m := Nat.mul_pos hLpos ht0
  have hmn : m < n := Nat.mul_lt_mul_of_pos_left hts hLpos
  let d := q0 ^ (Nat.log q0 j + s.factorization q0 + 1)
  have hvn : ∀ p : ℕ, p.Prime → n.factorization p = Nat.log p j + s.factorization p := by
    intro p hp
    rw [Nat.factorization_mul hLpos.ne' hs0.ne', Finsupp.add_apply,
      Nat.factorization_lcmUpto j hp]
  have hvm : ∀ p : ℕ, p.Prime → m.factorization p = Nat.log p j + t.factorization p := by
    intro p hp
    rw [Nat.factorization_mul hLpos.ne' ht0.ne', Finsupp.add_apply,
      Nat.factorization_lcmUpto j hp]
  have hdm : d ∣ m := by
    change q0 ^ (Nat.log q0 j + s.factorization q0 + 1) ∣ m
    rw [hq0.pow_dvd_iff_le_factorization hmpos.ne', hvm q0 hq0]
    omega
  have hdn : ¬ d ∣ n := by
    change ¬ q0 ^ (Nat.log q0 j + s.factorization q0 + 1) ∣ n
    rw [hq0.pow_dvd_iff_le_factorization (Nat.mul_pos hLpos hs0).ne', hvn q0 hq0]
    omega
  have hd_mem : d ∈ m.divisors \ n.divisors := by
    rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
    exact ⟨⟨hdm, hmpos.ne'⟩, fun h => hdn h.1⟩
  refine ⟨m, hmpos, hmn, d, hd_mem, ?_⟩
  intro c hc
  rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors] at hc
  rcases hc with ⟨⟨hcn, hn0⟩, hncm⟩
  have hc0 : c ≠ 0 := fun h0 => hn0 (by rw [h0] at hcn; exact zero_dvd_iff.mp hcn)
  have hnot_le : ¬ c.factorization ≤ m.factorization := by
    intro hle
    exact hncm ⟨(Nat.factorization_le_iff_dvd hc0 hmpos.ne').mp hle, hmpos.ne'⟩
  rw [Finsupp.le_def] at hnot_le
  push Not at hnot_le
  obtain ⟨r, hgt⟩ := hnot_le
  have hr_prime : r.Prime := by
    by_contra hrnp
    rw [Nat.factorization_eq_zero_of_not_prime c hrnp] at hgt
    omega
  have hcn_le : c.factorization r ≤ n.factorization r :=
    (Nat.factorization_le_iff_dvd hc0 hn0).mpr hcn r
  have hvt_lt_vs : t.factorization r < s.factorization r := by
    have h1 := hvm r hr_prime
    have h2 := hvn r hr_prime
    omega
  have hrs : r ∣ s := by
    by_contra hrns
    rw [Nat.factorization_eq_zero_of_not_dvd hrns] at hvt_lt_vs
    omega
  have hpow_dvd_c : r ^ (Nat.log r j + t.factorization r + 1) ∣ c := by
    rw [hr_prime.pow_dvd_iff_le_factorization hc0]
    have h1 := hvm r hr_prime
    omega
  have hpow_le_c : r ^ (Nat.log r j + t.factorization r + 1) ≤ c :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hpow_dvd_c
  exact lt_of_lt_of_le (hall r hr_prime hrs hvt_lt_vs) hpow_le_c

theorem win_of_prime_ge_41 {j s r : ℕ}
    (hj : j < 1021) (hs0 : 0 < s) (hsj : s ≤ j)
    (hr : r.Prime) (hr41 : 41 ≤ r) (hrs : r ∣ s) :
    let n := Nat.lcmUpto j * s
    ∃ m : ℕ, 0 < m ∧ m < n ∧
      (n.divisors.card ≤ m.divisors.card ∨
        ∃ d ∈ m.divisors \ n.divisors, ∀ c ∈ n.divisors \ m.divisors, d < c) := by
  dsimp only
  have hp37 : Nat.Prime 37 := by decide
  have h37_ndvd_s : ¬ 37 ∣ s := by
    intro h37s
    have hne : (37 : ℕ) ≠ r := by omega
    have hmul : 37 * r ∣ s :=
      ((Nat.coprime_primes hp37 hr).mpr hne).mul_dvd_of_dvd_of_dvd h37s hrs
    have hle : 37 * r ≤ s := Nat.le_of_dvd hs0 hmul
    omega
  let u := s / r
  have hs_eq : s = r * u := (Nat.mul_div_cancel' hrs).symm
  have hu0 : 0 < u := Nat.div_pos (Nat.le_of_dvd hs0 hrs) hr.pos
  let t := 37 * u
  have ht0 : 0 < t := Nat.mul_pos (by decide) hu0
  have hts : t < s := by
    rw [hs_eq]
    exact Nat.mul_lt_mul_of_pos_right (by omega : 37 < r) hu0
  have hv37_s : s.factorization 37 = 0 := Nat.factorization_eq_zero_of_not_dvd h37_ndvd_s
  have hv37_t : 0 < t.factorization 37 :=
    hp37.factorization_pos_of_dvd ht0.ne' (dvd_mul_right 37 u)
  obtain ⟨m, hm0, hmn, hd⟩ :=
    deep_win_of_prime_witness (j := j) hs0 ht0 hts hp37 (by omega) (by
      intro q hq _ hqt
      have hq_eq_r : q = r := by
        by_contra hqr
        have hqu : u.factorization q = s.factorization q := by
          have : s.factorization q = (r * u).factorization q := by rw [← hs_eq]
          rw [this, Nat.factorization_mul hr.ne_zero hu0.ne', Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd
              (fun hd => hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd)), zero_add]
        have hqt_ge : s.factorization q ≤ t.factorization q := by
          dsimp only [t]
          rw [Nat.factorization_mul (by decide) hu0.ne', Finsupp.add_apply, hqu]
          omega
        omega
      subst q
      have hlog37 : Nat.log 37 j ≤ 1 := by
        have hlt : j < 37 ^ 2 := by omega
        exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt)
      have h37_pow : 37 ^ (Nat.log 37 j + s.factorization 37 + 1) ≤ 37 ^ 2 := by
        rw [hv37_s]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hr_le_j : r ≤ j := le_trans (Nat.le_of_dvd hs0 hrs) hsj
      have hlogr : 1 ≤ Nat.log r j := Nat.log_pos hr.one_lt hr_le_j
      have hr_pow : 41 ^ 2 ≤ r ^ (Nat.log r j + t.factorization r + 1) :=
        le_trans (Nat.pow_le_pow_left hr41 2)
          (Nat.pow_le_pow_right hr.pos (by omega))
      calc 37 ^ (Nat.log 37 j + s.factorization 37 + 1)
        _ ≤ 37 ^ 2 := h37_pow
        _ < 41 ^ 2 := by decide
        _ ≤ r ^ (Nat.log r j + t.factorization r + 1) := hr_pow)
  exact ⟨m, hm0, hmn, Or.inr hd⟩

/-! `checkDeepSpan` and `checkDropSpan` soundness -/

def checkDeepSpan (j_lo j_hi s t q0 : ℕ) : Bool :=
  decide (1 ≤ t) && decide (t < s) && decide (j_lo ≤ j_hi) && decide (j_hi < 1024) &&
  decide (s < 1024) && decide (q0 < 1024) && isPrime1024 q0 &&
  decide (valFuel q0 10 s < valFuel q0 10 t) &&
  let d_hi := q0 ^ (logFuel q0 10 j_hi + valFuel q0 10 s + 1)
  P37.all fun r =>
    let vt := valFuel r 10 t
    let vs := valFuel r 10 s
    decide (vs ≤ vt) || decide (d_hi < r ^ (logFuel r 10 j_lo + vt + 1))

theorem checkDeepSpan_sound {j_lo j_hi j s t q0 : ℕ}
    (hj_lo : j_lo ≤ j) (hj_hi : j ≤ j_hi) (hs_smooth : strip37 s = 1)
    (hok : checkDeepSpan j_lo j_hi s t q0 = true) :
    let n := Nat.lcmUpto j * s
    ∃ m : ℕ, 0 < m ∧ m < n ∧
      (n.divisors.card ≤ m.divisors.card ∨
        ∃ d ∈ m.divisors \ n.divisors, ∀ c ∈ n.divisors \ m.divisors, d < c) := by
  dsimp only
  unfold checkDeepSpan at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨ht1, hts⟩, _⟩, hjhi_lt⟩, hs_lt⟩, hq0_lt⟩, hq0_p⟩, hvq_lt⟩, hall⟩
  have hq0 : q0.Prime := isPrime1024_sound hq0_lt hq0_p
  have hs0 : 0 < s := by omega
  have ht0 : 0 < t := by omega
  have ht_lt : t < 1024 := by omega
  rw [valFuel_eq hq0 hs0 hs_lt, valFuel_eq hq0 ht0 ht_lt] at hvq_lt
  obtain ⟨m, hm0, hmn, hd⟩ :=
    deep_win_of_prime_witness (j := j) hs0 ht0 hts hq0 hvq_lt (by
      intro r hr hrs hvt_vs
      have hrmem : r ∈ P37 := strip37_eq_one_prime_mem_P37 hs0 hs_lt hs_smooth hr hrs
      have hchk := hall r hrmem
      rw [valFuel_eq hr ht0 ht_lt, valFuel_eq hr hs0 hs_lt,
        valFuel_eq hq0 hs0 hs_lt, logFuel_eq hq0.two_le hjhi_lt,
        logFuel_eq hr.two_le (by omega)] at hchk
      rcases hchk with hle | hlt_pow
      · omega
      · have hlog_q : Nat.log q0 j ≤ Nat.log q0 j_hi := Nat.log_mono_right hj_hi
        have hlog_r : Nat.log r j_lo ≤ Nat.log r j := Nat.log_mono_right hj_lo
        calc q0 ^ (Nat.log q0 j + s.factorization q0 + 1)
          _ ≤ q0 ^ (Nat.log q0 j_hi + s.factorization q0 + 1) :=
              Nat.pow_le_pow_right hq0.pos (by omega)
          _ < r ^ (Nat.log r j_lo + t.factorization r + 1) := hlt_pow
          _ ≤ r ^ (Nat.log r j + t.factorization r + 1) :=
              Nat.pow_le_pow_right hr.pos (by omega))
  exact ⟨m, hm0, hmn, Or.inr hd⟩

/-! Single-prime-drop divisor-count soundness -/

lemma card_divisors_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (Nat.divisors (p ^ e)).card = e + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

lemma prime_part_split {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    m = p ^ (m.factorization p) * (m / p ^ (m.factorization p)) ∧
    p.Coprime (m / p ^ (m.factorization p)) ∧
    1 ≤ m / p ^ (m.factorization p) ∧
    (Nat.divisors m).card =
      (m.factorization p + 1) * (Nat.divisors (m / p ^ (m.factorization p))).card := by
  have hdvd : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
  have hmeq : m = p ^ (m.factorization p) * (m / p ^ (m.factorization p)) :=
    (Nat.mul_div_cancel' hdvd).symm
  have hndvd : ¬ p ∣ (m / p ^ (m.factorization p)) := Nat.not_dvd_ordCompl hp hm
  have hcop : p.Coprime (m / p ^ (m.factorization p)) := hp.coprime_iff_not_dvd.mpr hndvd
  have hu1 : 1 ≤ m / p ^ (m.factorization p) := by
    refine Nat.pos_of_ne_zero fun hu0 => hm ?_
    rw [hmeq, hu0, mul_zero]
  have hcard :
      (Nat.divisors m).card =
        (m.factorization p + 1) * (Nat.divisors (m / p ^ (m.factorization p))).card := by
    conv_lhs => rw [hmeq]
    rw [(hcop.pow_left (m.factorization p)).card_divisors_mul, card_divisors_prime_pow hp]
  exact ⟨hmeq, hcop, hu1, hcard⟩

lemma divisors_mul_prime_pow {x p : ℕ} (hx : x ≠ 0) (hp : p.Prime) (e : ℕ) :
    (x.factorization p + 1) * (Nat.divisors (x * p ^ e)).card =
      (x.factorization p + e + 1) * (Nat.divisors x).card := by
  obtain ⟨hxeq, hcop, _, hxcard⟩ := prime_part_split hx hp
  let a := x.factorization p
  let w := x / p ^ a
  change x = p ^ a * w at hxeq
  change p.Coprime w at hcop
  change (Nat.divisors x).card = (a + 1) * (Nat.divisors w).card at hxcard
  have hmul_eq : x * p ^ e = p ^ (a + e) * w := by
    rw [hxeq, pow_add]
    ring
  have hcard2 : (Nat.divisors (x * p ^ e)).card = (a + e + 1) * (Nat.divisors w).card := by
    rw [hmul_eq, (hcop.pow_left (a + e)).card_divisors_mul, card_divisors_prime_pow hp]
  change (a + 1) * (Nat.divisors (x * p ^ e)).card = (a + e + 1) * (Nat.divisors x).card
  rw [hxcard, hcard2]
  ring

def evalFl : List (ℕ × ℕ) → ℕ
  | [] => 1
  | pe :: rest => pe.1 ^ pe.2 * evalFl rest

def validFlAux : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | lb, pe :: rest =>
    decide (lb < pe.1) && decide (pe.1 ∈ P37) && decide (1 ≤ pe.2) && validFlAux pe.1 rest

lemma validFlAux_mono {lb1 lb2 : ℕ} (hle : lb1 ≤ lb2) :
    ∀ (fl : List (ℕ × ℕ)), validFlAux lb2 fl = true → validFlAux lb1 fl = true
  | [], _ => rfl
  | pe :: rest, h => by
    unfold validFlAux at h ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨⟨lt_of_le_of_lt hle h.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩

lemma evalFl_pos : ∀ (lb : ℕ) (fl : List (ℕ × ℕ)), validFlAux lb fl = true → 0 < evalFl fl
  | _, [], _ => Nat.one_pos
  | lb, pe :: rest, h => by
    unfold validFlAux at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact Nat.mul_pos (pow_pos (mem_P37_prime h.1.1.2).pos pe.2) (evalFl_pos pe.1 rest h.2)

lemma validFlAux_mem_spec :
    ∀ (lb : ℕ) (fl : List (ℕ × ℕ)), validFlAux lb fl = true →
      ∀ pe ∈ fl, lb < pe.1 ∧ pe.1.Prime ∧ pe.1 ≤ evalFl fl
  | _, [], _, _, hmem => False.elim (List.not_mem_nil hmem)
  | lb, hd :: tl, h, pe, hmem => by
    unfold validFlAux at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hhd_p : hd.1.Prime := mem_P37_prime h.1.1.2
    rcases List.mem_cons.mp hmem with hpe | htl
    · rw [hpe]
      refine ⟨h.1.1.1, hhd_p, ?_⟩
      change hd.1 ≤ hd.1 ^ hd.2 * evalFl tl
      calc hd.1 = hd.1 ^ 1 := (pow_one _).symm
        _ ≤ hd.1 ^ hd.2 := Nat.pow_le_pow_right hhd_p.pos h.1.2
        _ ≤ hd.1 ^ hd.2 * evalFl tl := Nat.le_mul_of_pos_right _ (evalFl_pos hd.1 tl h.2)
    · obtain ⟨hlt, hp, hle⟩ := validFlAux_mem_spec hd.1 tl h.2 pe htl
      refine ⟨lt_trans h.1.1.1 hlt, hp, ?_⟩
      change pe.1 ≤ hd.1 ^ hd.2 * evalFl tl
      exact le_trans hle (Nat.le_mul_of_pos_left _ (pow_pos hhd_p.pos hd.2))

def prodDen (j s : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | pe :: rest => (logFuel pe.1 10 j + valFuel pe.1 10 s + 1) * prodDen j s rest

def prodNum (j s : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | pe :: rest => (logFuel pe.1 10 j + valFuel pe.1 10 s + pe.2 + 1) * prodNum j s rest

lemma prodDen_pos (j s : ℕ) : ∀ (fl : List (ℕ × ℕ)), 0 < prodDen j s fl
  | [] => Nat.one_pos
  | _ :: rest => Nat.mul_pos (Nat.succ_pos _) (prodDen_pos j s rest)

lemma evalFl_divisors_eq {j s : ℕ} (hj : j < 1024) (hs0 : 0 < s) (hs : s < 1024) :
    ∀ (lb : ℕ) (fl : List (ℕ × ℕ)), validFlAux lb fl = true →
      ∀ (u : ℕ), u ≠ 0 →
      (∀ (pe : ℕ × ℕ), pe ∈ fl → u.factorization pe.1 = Nat.log pe.1 j + s.factorization pe.1) →
      prodDen j s fl * (Nat.divisors (u * evalFl fl)).card =
        prodNum j s fl * (Nat.divisors u).card
  | _, [], _, u, _, _ => by simp [prodDen, prodNum, evalFl]
  | lb, hd :: rest, hval, u, hu0, hufac => by
    unfold validFlAux at hval
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
    rcases hval with ⟨⟨⟨_, hpP⟩, _⟩, hrest⟩
    have hp : hd.1.Prime := mem_P37_prime hpP
    have hpe0 : hd.1 ^ hd.2 ≠ 0 := (pow_pos hp.pos hd.2).ne'
    have hupe0 : u * hd.1 ^ hd.2 ≠ 0 := mul_ne_zero hu0 hpe0
    have hup : u.factorization hd.1 = Nat.log hd.1 j + s.factorization hd.1 :=
      hufac hd List.mem_cons_self
    have hstep := divisors_mul_prime_pow hu0 hp hd.2
    have hrest_fac : ∀ pe ∈ rest,
        (u * hd.1 ^ hd.2).factorization pe.1 = Nat.log pe.1 j + s.factorization pe.1 := by
      intro pe hmem
      obtain ⟨hgt, hpe_p, _⟩ := validFlAux_mem_spec hd.1 rest hrest pe hmem
      rw [Nat.factorization_mul hu0 hpe0, Finsupp.add_apply]
      have hnd : ¬ pe.1 ∣ hd.1 ^ hd.2 := fun hdv => by
        have := (Nat.prime_dvd_prime_iff_eq hpe_p hp).mp (hpe_p.dvd_of_dvd_pow hdv)
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
      exact hufac pe (List.mem_cons_of_mem hd hmem)
    have hih := evalFl_divisors_eq hj hs0 hs hd.1 rest hrest (u * hd.1 ^ hd.2) hupe0 hrest_fac
    have heq_mul : u * evalFl (hd :: rest) = (u * hd.1 ^ hd.2) * evalFl rest := by
      change u * (hd.1 ^ hd.2 * evalFl rest) = (u * hd.1 ^ hd.2) * evalFl rest
      ring
    unfold prodDen prodNum
    rw [heq_mul, logFuel_eq hp.two_le hj, valFuel_eq hp hs0 hs, ← hup]
    calc ((u.factorization hd.1 + 1) * prodDen j s rest) *
          (Nat.divisors (u * hd.1 ^ hd.2 * evalFl rest)).card
      _ = (u.factorization hd.1 + 1) *
          (prodDen j s rest * (Nat.divisors (u * hd.1 ^ hd.2 * evalFl rest)).card) := by ring
      _ = (u.factorization hd.1 + 1) *
          (prodNum j s rest * (Nat.divisors (u * hd.1 ^ hd.2)).card) := by rw [hih]
      _ = prodNum j s rest *
          ((u.factorization hd.1 + 1) * (Nat.divisors (u * hd.1 ^ hd.2)).card) := by ring
      _ = prodNum j s rest *
          ((u.factorization hd.1 + hd.2 + 1) * (Nat.divisors u).card) := by rw [hstep]
      _ = ((u.factorization hd.1 + hd.2 + 1) * prodNum j s rest) *
          (Nat.divisors u).card := by ring

lemma prodDen_num_congr_log {j_lo j_hi j s : ℕ}
    (hj_lo : j_lo ≤ j) (hj_hi : j ≤ j_hi) (hjhi_lt : j_hi < 1024) :
    ∀ (lb : ℕ) (fl : List (ℕ × ℕ)), validFlAux lb fl = true →
      (∀ pe ∈ fl, logFuel pe.1 10 j_lo = logFuel pe.1 10 j_hi) →
      prodDen j s fl = prodDen j_lo s fl ∧ prodNum j s fl = prodNum j_lo s fl
  | _, [], _, _ => ⟨rfl, rfl⟩
  | lb, hd :: tl, hval, hlogs => by
    unfold validFlAux at hval
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
    have hhd_p : hd.1.Prime := mem_P37_prime hval.1.1.2
    have hhd_eq := hlogs hd List.mem_cons_self
    have hlog_j : logFuel hd.1 10 j = logFuel hd.1 10 j_lo := by
      rw [logFuel_eq hhd_p.two_le (by omega), logFuel_eq hhd_p.two_le (by omega)]
      rw [logFuel_eq hhd_p.two_le (by omega), logFuel_eq hhd_p.two_le hjhi_lt] at hhd_eq
      exact le_antisymm
        (hhd_eq ▸ Nat.log_mono_right hj_hi)
        (Nat.log_mono_right hj_lo)
    obtain ⟨hden, hnum⟩ :=
      prodDen_num_congr_log hj_lo hj_hi hjhi_lt hd.1 tl hval.2
        (fun pe hm => hlogs pe (List.mem_cons_of_mem hd hm))
    unfold prodDen prodNum
    rw [hlog_j, hden, hnum]
    exact ⟨rfl, rfl⟩

def checkDropSpan (j_lo j_hi s q : ℕ) (fl : List (ℕ × ℕ)) : Bool :=
  decide (1 ≤ s) && decide (s < 1024) && decide (j_lo ≤ j_hi) && decide (j_hi < 1024) &&
  decide (q < 1024) && isPrime1024 q && decide (q ≤ j_lo) && decide (j_hi < q * q) &&
  decide (s % q ≠ 0) && validFlAux 1 fl && decide (evalFl fl < q) &&
  (fl.all fun pe => decide (logFuel pe.1 10 j_lo = logFuel pe.1 10 j_hi)) &&
  decide (2 * prodDen j_lo s fl ≤ prodNum j_lo s fl)

theorem checkDropSpan_sound {j_lo j_hi j s q : ℕ} {fl : List (ℕ × ℕ)}
    (hj_lo : j_lo ≤ j) (hj_hi : j ≤ j_hi)
    (hok : checkDropSpan j_lo j_hi s q fl = true) :
    let n := Nat.lcmUpto j * s
    ∃ m : ℕ, 0 < m ∧ m < n ∧
      (n.divisors.card ≤ m.divisors.card ∨
        ∃ d ∈ m.divisors \ n.divisors, ∀ c ∈ n.divisors \ m.divisors, d < c) := by
  dsimp only
  unfold checkDropSpan at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1, hs_lt⟩, _⟩, hjhi_lt⟩, hq_lt⟩, hq_p⟩, hq_jlo⟩, hjhi_q2⟩, hsq_mod⟩,
      hval⟩, hfl_lt_q⟩, hlogs⟩, hratio⟩
  have hq : q.Prime := isPrime1024_sound hq_lt hq_p
  have hs0 : 0 < s := by omega
  have hj_lt : j < 1024 := by omega
  let n := Nat.lcmUpto j * s
  have hn0 : 0 < n := Nat.mul_pos (Nat.lcmUpto_pos j) hs0
  have hq_ndvd_s : ¬ q ∣ s := fun hd => hsq_mod (Nat.mod_eq_zero_of_dvd hd)
  have hvn_q : n.factorization q = 1 := by
    rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero j) hs0.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq_ndvd_s, add_zero,
      Nat.factorization_lcmUpto j hq]
    refine (Nat.log_eq_iff (Or.inl (by decide : 1 ≠ 0))).mpr ⟨?_, ?_⟩
    · simpa using le_trans hq_jlo hj_lo
    · simpa [sq] using lt_of_le_of_lt hj_hi hjhi_q2
  obtain ⟨hneq, _, hu1, hncard⟩ := prime_part_split hn0.ne' hq
  rw [hvn_q, pow_one] at hneq hu1 hncard
  let u := n / q
  change n = q * u at hneq
  change 1 ≤ u at hu1
  change (Nat.divisors n).card = 2 * (Nat.divisors u).card at hncard
  have hu0 : u ≠ 0 := by omega
  let M := evalFl fl
  have hM0 : 0 < M := evalFl_pos 1 fl hval
  let m := u * M
  have hm0 : 0 < m := Nat.mul_pos (by omega) hM0
  have hmn : m < n := by
    rw [hneq, mul_comm q u]
    exact Nat.mul_lt_mul_of_pos_left hfl_lt_q (by omega)
  have hufac : ∀ pe ∈ fl, u.factorization pe.1 = Nat.log pe.1 j + s.factorization pe.1 := by
    intro pe hmem
    obtain ⟨_, hpe_p, hpe_le_M⟩ := validFlAux_mem_spec 1 fl hval pe hmem
    have hpe_lt_q : pe.1 < q := lt_of_le_of_lt hpe_le_M hfl_lt_q
    have hpe_ne_q : pe.1 ≠ q := by omega
    have hn_fac : n.factorization pe.1 = u.factorization pe.1 := by
      conv_lhs => rw [hneq]
      rw [Nat.factorization_mul hq.ne_zero hu0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd
          (fun hd => hpe_ne_q ((Nat.prime_dvd_prime_iff_eq hpe_p hq).mp hd)), zero_add]
    rw [← hn_fac, Nat.factorization_mul (Nat.lcmUpto_ne_zero j) hs0.ne', Finsupp.add_apply,
      Nat.factorization_lcmUpto j hpe_p]
  have hdiv_eq := evalFl_divisors_eq hj_lt hs0 hs_lt 1 fl hval u hu0 hufac
  obtain ⟨hden_eq, hnum_eq⟩ := prodDen_num_congr_log hj_lo hj_hi hjhi_lt 1 fl hval hlogs
  rw [hden_eq, hnum_eq] at hdiv_eq
  have hcard_le : n.divisors.card ≤ m.divisors.card := by
    rw [hncard]
    have hpos_den : 0 < prodDen j_lo s fl := prodDen_pos j_lo s fl
    apply Nat.le_of_mul_le_mul_left _ hpos_den
    calc prodDen j_lo s fl * (2 * u.divisors.card)
      _ = (2 * prodDen j_lo s fl) * u.divisors.card := by ring
      _ ≤ prodNum j_lo s fl * u.divisors.card := Nat.mul_le_mul_right _ hratio
      _ = prodDen j_lo s fl * m.divisors.card := hdiv_eq.symm
  exact ⟨m, hm0, hmn, Or.inl hcard_le⟩

/-! Fast `lcmUpto` and step-ratio bound for `j ≤ 66` -/

def lcmUptoFast : ℕ → ℕ
  | 0 => 1
  | j + 1 => Nat.lcm (lcmUptoFast j) (j + 1)

lemma lcmUptoFast_eq : ∀ j : ℕ, lcmUptoFast j = Nat.lcmUpto j
  | 0 => by simp [lcmUptoFast, Nat.lcmUpto]
  | j + 1 => by
    rw [lcmUptoFast, lcmUptoFast_eq j]
    unfold Nat.lcmUpto
    have hsplit : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.lcm_insert, Nat.lcm_comm]
    rfl

def firstDiv37 : List ℕ → ℕ → ℕ
  | [], n => n
  | p :: ps, n => if n % p == 0 then p else firstDiv37 ps n

def stepRatioUpper (j : ℕ) : ℕ :=
  if j == 0 then 1
  else
    let j1 := j + 1
    let p := firstDiv37 P37 j1
    let e := valFuel p 10 j1
    if p ^ e == j1 then p else 1

lemma firstDiv37_spec {n : ℕ} (hn2 : 2 ≤ n) (hn : n < 1024) :
    (firstDiv37 P37 n).Prime ∧ firstDiv37 P37 n ∣ n := by
  have hmin_p : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_d : n.minFac ∣ n := Nat.minFac_dvd n
  suffices h : ∀ (ps : List ℕ), (∀ q ∈ ps, q.Prime) →
      (n.minFac ∈ ps ∨ n.Prime) →
      (firstDiv37 ps n).Prime ∧ firstDiv37 ps n ∣ n by
    apply h P37 (fun _ => mem_P37_prime)
    by_cases hnp : n.Prime
    · exact Or.inr hnp
    · left
      have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hge2 : 2 ≤ n.minFac := hmin_p.two_le
      have hlt33 : n.minFac < 33 := by
        by_contra hge
        have : 33 * 33 ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
        rw [sq] at hsq
        omega
      interval_cases n.minFac <;> first | (exfalso; revert hmin_p; decide) | decide
  intro ps
  induction ps with
  | nil =>
    intro _ hor
    rcases hor with hmem | hnp
    · cases hmem
    · exact ⟨hnp, dvd_rfl⟩
  | cons p ps ih =>
    intro hps hor
    unfold firstDiv37
    by_cases hmod : (n % p == 0) = true
    · rw [if_pos hmod]
      exact ⟨hps p List.mem_cons_self, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)⟩
    · rw [if_neg hmod]
      have hnd : ¬ p ∣ n := fun hd => hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
      apply ih (fun q hq => hps q (List.mem_cons_of_mem p hq))
      rcases hor with hmem | hnp
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · exact False.elim (hnd hmin_d)
        · exact Or.inl hrest
      · exact Or.inr hnp

lemma lcmUpto_succ_dvd_mul {j c : ℕ} (hc : j + 1 ∣ Nat.lcmUpto j * c) :
    Nat.lcmUpto (j + 1) ∣ Nat.lcmUpto j * c := by
  unfold Nat.lcmUpto at hc ⊢
  apply Finset.lcm_dvd
  intro x hx
  obtain ⟨hx1, hxj1⟩ := Finset.mem_Icc.mp hx
  rcases eq_or_lt_of_le hxj1 with rfl | hlt
  · exact hc
  · exact dvd_mul_of_dvd_left
      (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hx1, by omega⟩)) c

theorem s_lt_stepRatioUpper {j s : ℕ} (hj1 : 1 ≤ j) (hj : j < 1021)
    (hs0 : 0 < s) (hlt : Nat.lcmUpto j * s < Nat.lcmUpto (j + 1)) :
    s < stepRatioUpper j := by
  unfold stepRatioUpper
  have hj0 : (j == 0) = false := beq_false_of_ne (by omega)
  rw [if_neg (by simp [hj0])]
  let j1 := j + 1
  have hj1_def : j1 = j + 1 := rfl
  have hj1_2 : 2 ≤ j1 := by omega
  have hj1_lt : j1 < 1024 := by omega
  obtain ⟨hp, hpdvd⟩ := firstDiv37_spec hj1_2 hj1_lt
  set p := firstDiv37 P37 j1
  set e := valFuel p 10 j1
  have he_eq : e = j1.factorization p := valFuel_eq hp (by omega) hj1_lt
  obtain ⟨hj1_eq, hcop, hu1, _⟩ := prime_part_split (m := j1) (p := p) (by omega) hp
  rw [← he_eq] at hj1_eq hcop hu1
  set u := j1 / p ^ e
  have he1 : 1 ≤ e := by
    rw [he_eq]
    exact hp.factorization_pos_of_dvd (by omega) hpdvd
  by_cases hpow : (p ^ e == j1) = true
  · rw [if_pos hpow]
    have hpe_eq : p ^ e = j1 := beq_iff_eq.mp hpow
    have hprev_le : p ^ (e - 1) ≤ j := by
      have hmul : p ^ (e - 1) * p = j + 1 := by
        rw [← pow_succ, show e - 1 + 1 = e by omega, hpe_eq]
      have hp2 : 2 ≤ p := hp.two_le
      have hpos : 0 < p ^ (e - 1) := pow_pos hp.pos _
      nlinarith
    have hprev_dvd : p ^ (e - 1) ∣ Nat.lcmUpto j :=
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨pow_pos hp.pos _, hprev_le⟩)
    have hj1_dvd : j + 1 ∣ Nat.lcmUpto j * p := by
      have hmul : j + 1 = p ^ (e - 1) * p := by
        calc j + 1 = j1 := rfl
          _ = p ^ e := hpe_eq.symm
          _ = p ^ (e - 1) * p := by rw [← pow_succ, show e - 1 + 1 = e by omega]
      rw [hmul]
      exact Nat.mul_dvd_mul_right hprev_dvd p
    have hlcm_le : Nat.lcmUpto (j + 1) ≤ Nat.lcmUpto j * p :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos j) hp.pos) (lcmUpto_succ_dvd_mul hj1_dvd)
    exact (Nat.mul_lt_mul_left (Nat.lcmUpto_pos j)).mp (lt_of_lt_of_le hlt hlcm_le)
  · rw [if_neg hpow]
    exfalso
    have hpe_ne : p ^ e ≠ j1 := fun h => hpow (beq_iff_eq.mpr h)
    have hu2 : 2 ≤ u := by
      by_contra hlt2
      have hu_eq : u = 1 := by omega
      rw [hu_eq, mul_one] at hj1_eq
      exact hpe_ne hj1_eq.symm
    have hpe2 : 2 ≤ p ^ e := by
      calc 2 ≤ p ^ 1 := by simpa using hp.two_le
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he1
    have hmul_eq : j + 1 = p ^ e * u := hj1_eq
    have hpe_le_j : p ^ e ≤ j := by nlinarith
    have hu_le_j : u ≤ j := by nlinarith
    have hd1 : p ^ e ∣ Nat.lcmUpto j :=
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, hpe_le_j⟩)
    have hd2 : u ∣ Nat.lcmUpto j :=
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, hu_le_j⟩)
    have hj1_dvd : j + 1 ∣ Nat.lcmUpto j := by
      rw [hmul_eq]
      exact (hcop.pow_left e).mul_dvd_of_dvd_of_dvd hd1 hd2
    have hlcm_dvd : Nat.lcmUpto (j + 1) ∣ Nat.lcmUpto j := by
      have hd_mul : Nat.lcmUpto (j + 1) ∣ Nat.lcmUpto j * 1 :=
        lcmUpto_succ_dvd_mul (c := 1) (by simpa using hj1_dvd)
      simpa using hd_mul
    have hlcm_le : Nat.lcmUpto (j + 1) ≤ Nat.lcmUpto j :=
      Nat.le_of_dvd (Nat.lcmUpto_pos j) hlcm_dvd
    have hge : Nat.lcmUpto j ≤ Nat.lcmUpto j * s := Nat.le_mul_of_pos_right _ hs0
    exact absurd (lt_of_lt_of_le hlt hlcm_le) (not_lt.mpr hge)



def getSmoothFl : ℕ → List (ℕ × ℕ)
  | 0 => [(2, 1), (3, 1)]
  | 1 => [(2, 2), (3, 1)]
  | 2 => [(3, 1), (5, 1)]
  | 3 => [(2, 1), (3, 2)]
  | 4 => [(2, 2), (5, 1)]
  | 5 => [(3, 1), (7, 1)]
  | 6 => [(2, 3), (3, 1)]
  | 7 => [(2, 2), (7, 1)]
  | 8 => [(5, 1), (7, 1)]
  | 9 => [(2, 2), (3, 2)]
  | 10 => [(3, 2), (5, 1)]
  | 11 => [(5, 1), (11, 1)]
  | 12 => [(2, 2), (3, 1), (5, 1)]
  | 13 => [(2, 1), (3, 1), (11, 1)]
  | 14 => [(5, 1), (13, 1)]
  | 15 => [(2, 3), (3, 2)]
  | 16 => [(2, 1), (3, 1), (13, 1)]
  | 17 => [(7, 1), (13, 1)]
  | 18 => [(2, 2), (3, 1), (7, 1)]
  | 19 => [(2, 1), (3, 1), (17, 1)]
  | 20 => [(2, 4), (7, 1)]
  | 21 => [(7, 1), (17, 1)]
  | 22 => [(2, 3), (17, 1)]
  | 23 => [(3, 2), (17, 1)]
  | 24 => [(7, 1), (19, 1)]
  | 25 => [(2, 3), (19, 1)]
  | 26 => [(3, 2), (19, 1)]
  | 27 => [(2, 1), (5, 1), (19, 1)]
  | 28 => [(2, 2), (3, 2), (5, 1)]
  | 29 => [(3, 2), (23, 1)]
  | 30 => [(2, 2), (5, 1), (11, 1)]
  | 31 => [(11, 1), (23, 1)]
  | 32 => [(3, 2), (5, 2)]
  | 33 => [(2, 2), (3, 2), (7, 1)]
  | 34 => [(3, 2), (29, 1)]
  | 35 => [(2, 2), (7, 1), (11, 1)]
  | 36 => [(11, 1), (29, 1)]
  | 37 => [(2, 2), (3, 1), (29, 1)]
  | 38 => [(11, 1), (31, 1)]
  | 39 => [(2, 2), (3, 1), (31, 1)]
  | 40 => [(5, 1), (7, 1), (11, 1)]
  | 41 => [(2, 2), (3, 1), (5, 1), (7, 1)]
  | 42 => [(5, 1), (7, 1), (13, 1)]
  | 43 => [(13, 1), (37, 1)]
  | _ => []


def verifyWitness (j_lo j_hi s knd a b : ℕ) : Bool :=
  if knd == 1 then checkDeepSpan j_lo j_hi s a b
  else if knd == 2 then checkDropSpan j_lo j_hi s a (getSmoothFl b)
  else false

theorem verifyWitness_sound {j_lo j_hi j s knd a b : ℕ}
    (hj_lo : j_lo ≤ j) (hj_hi : j ≤ j_hi) (hs_smooth : strip37 s = 1)
    (hok : verifyWitness j_lo j_hi s knd a b = true) :
    let n := Nat.lcmUpto j * s
    ∃ m : ℕ, 0 < m ∧ m < n ∧
      (n.divisors.card ≤ m.divisors.card ∨
        ∃ d ∈ m.divisors \ n.divisors, ∀ c ∈ n.divisors \ m.divisors, d < c) := by
  unfold verifyWitness at hok
  by_cases h1 : (knd == 1) = true
  · rw [if_pos h1] at hok
    exact checkDeepSpan_sound hj_lo hj_hi hs_smooth hok
  · rw [if_neg h1] at hok
    by_cases h2 : (knd == 2) = true
    · rw [if_pos h2] at hok
      exact checkDropSpan_sound hj_lo hj_hi hok
    · rw [if_neg h2] at hok
      cases hok

def verifySpansFrom (cur_lo s : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => decide (1021 ≤ cur_lo)
  | (j_hi, knd, a, b) :: rest =>
    decide (cur_lo ≤ j_hi) && verifyWitness cur_lo j_hi s knd a b &&
    verifySpansFrom (j_hi + 1) s rest

theorem verifySpansFrom_sound {s j : ℕ} (hs_smooth : strip37 s = 1) (hj_max : j < 1021) :
    ∀ (cur_lo : ℕ) (spans : List (ℕ × ℕ × ℕ × ℕ)),
      cur_lo ≤ j → verifySpansFrom cur_lo s spans = true →
      let n := Nat.lcmUpto j * s
      ∃ m : ℕ, 0 < m ∧ m < n ∧
        (n.divisors.card ≤ m.divisors.card ∨
          ∃ d ∈ m.divisors \ n.divisors, ∀ c ∈ n.divisors \ m.divisors, d < c)
  | cur_lo, [], hcur, hok => by
    unfold verifySpansFrom at hok
    rw [decide_eq_true_eq] at hok
    omega
  | cur_lo, (j_hi, knd, a, b) :: rest, hcur, hok => by
    unfold verifySpansFrom at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨_, hw⟩, hrest⟩
    by_cases hj_le : j ≤ j_hi
    · exact verifyWitness_sound hcur hj_le hs_smooth hw
    · exact verifySpansFrom_sound hs_smooth hj_max (j_hi + 1) rest (by omega) hrest

def verifyLargeEntry (e : ℕ × List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  verifySpansFrom (max e.1 67) e.1 e.2

def verifyLargeSlice (lo len : ℕ) (blk : List (ℕ × List (ℕ × ℕ × ℕ × ℕ))) : Bool :=
  blk.all verifyLargeEntry &&
  (List.range len).all fun d =>
    let s := lo + d
    decide (strip37 s ≠ 1) || blk.any fun e => decide (e.1 = s)

theorem verifyLargeSlice_sound {lo len j s : ℕ} {blk : List (ℕ × List (ℕ × ℕ × ℕ × ℕ))}
    (hok : verifyLargeSlice lo len blk = true)
    (hs_lo : lo ≤ s) (hs_hi : s < lo + len)
    (hs_smooth : strip37 s = 1) (hj67 : 67 ≤ j) (hsj : s ≤ j) (hj1021 : j < 1021) :
    let n := Nat.lcmUpto j * s
    ∃ m : ℕ, 0 < m ∧ m < n ∧
      (n.divisors.card ≤ m.divisors.card ∨
        ∃ d ∈ m.divisors \ n.divisors, ∀ c ∈ n.divisors \ m.divisors, d < c) := by
  unfold verifyLargeSlice at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hok
  rcases hok with ⟨hall, hcov⟩
  have hmem_r : s - lo ∈ List.range len := List.mem_range.mpr (by omega)
  have hcov_s := hcov (s - lo) hmem_r
  rw [show lo + (s - lo) = s by omega] at hcov_s
  rcases hcov_s with hne | ⟨e, he_mem, he_eq⟩
  · exact False.elim (hne hs_smooth)
  · have hent := hall e he_mem
    unfold verifyLargeEntry at hent
    rw [he_eq] at hent
    exact verifySpansFrom_sound hs_smooth hj1021 (max s 67) e.2 (max_le hsj hj67) hent

def largeBlk0 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (1, [(80, 2, 67, 10), (120, 2, 79, 11), (124, 2, 113, 12), (127, 2, 113, 15), (168, 2, 127, 16), (242, 2, 167, 18), (255, 2, 241, 20), (288, 2, 251, 21), (342, 2, 283, 24), (360, 2, 337, 25), (511, 2, 359, 28), (624, 2, 509, 28), (728, 2, 619, 33), (1020, 2, 727, 35)]),
  (2, [(80, 2, 67, 10), (120, 2, 79, 11), (124, 2, 113, 12), (127, 2, 113, 16), (168, 2, 127, 16), (242, 2, 167, 19), (288, 2, 241, 21), (342, 2, 283, 24), (360, 2, 337, 26), (511, 2, 359, 28), (528, 2, 509, 29), (624, 2, 523, 32), (728, 2, 619, 34), (840, 2, 727, 36), (960, 2, 839, 38), (1020, 2, 953, 40)]),
  (3, [(120, 2, 67, 11), (127, 1, 2, 2), (168, 2, 127, 17), (255, 2, 167, 20), (511, 1, 2, 2), (624, 2, 509, 30), (1020, 2, 619, 35)]),
  (4, [(80, 1, 3, 3), (120, 2, 79, 11), (124, 2, 113, 14), (127, 2, 113, 16), (242, 1, 3, 3), (288, 2, 241, 21), (342, 2, 283, 24), (360, 2, 337, 26), (528, 2, 359, 29), (728, 1, 3, 3), (840, 2, 727, 36), (960, 2, 839, 38), (1020, 2, 953, 40)]),
  (5, [(80, 1, 3, 3), (120, 2, 79, 13), (127, 2, 113, 15), (511, 1, 2, 2), (528, 2, 509, 29), (728, 2, 523, 33), (1020, 1, 2, 2)]),
  (6, [(120, 2, 67, 11), (124, 1, 5, 5), (168, 2, 113, 17), (288, 2, 167, 21), (342, 2, 283, 24), (360, 2, 337, 27), (511, 2, 359, 30), (624, 1, 5, 5), (840, 2, 619, 36), (1020, 1, 4, 2)]),
  (7, [(255, 1, 2, 2), (288, 2, 251, 22), (360, 2, 283, 25), (1020, 1, 2, 2)]),
  (8, [(80, 1, 3, 3), (242, 1, 6, 3), (288, 2, 241, 21), (728, 1, 6, 3), (840, 2, 727, 36), (960, 2, 839, 38), (1020, 2, 953, 40)]),
  (9, [(127, 1, 6, 2), (511, 1, 6, 2), (1020, 1, 6, 2)]),
  (10, [(80, 1, 3, 3), (120, 2, 79, 13), (127, 2, 113, 16), (255, 1, 4, 2), (342, 1, 7, 7), (360, 2, 337, 26), (528, 2, 359, 29), (728, 2, 523, 34), (1020, 1, 4, 2)]),
  (11, [(80, 1, 3, 3), (124, 2, 79, 12), (1020, 1, 2, 2)]),
  (12, [(120, 2, 67, 11), (124, 1, 5, 5), (168, 2, 113, 17), (288, 2, 167, 21), (624, 1, 10, 5), (840, 2, 619, 36), (960, 2, 839, 38), (1020, 2, 953, 40)]),
  (13, [(127, 1, 2, 2), (242, 2, 127, 18), (1020, 1, 2, 2)]),
  (14, [(127, 1, 4, 2), (242, 1, 3, 3), (255, 2, 241, 22), (288, 2, 251, 23), (360, 2, 283, 26), (1020, 1, 4, 2)]),
  (15, [(80, 2, 67, 13), (127, 1, 10, 2), (511, 1, 6, 2), (528, 2, 509, 31), (1020, 2, 523, 35)]),
  (16, [(80, 1, 3, 3), (242, 1, 6, 3), (728, 1, 12, 3), (1020, 1, 12, 3)]),
  (17, [(255, 1, 2, 2), (342, 2, 251, 24), (1020, 1, 2, 2)]),
  (18, [(124, 1, 15, 5), (255, 1, 12, 2), (1020, 1, 12, 2)]),
  (19, [(255, 1, 2, 2), (342, 1, 7, 7), (511, 2, 337, 28), (1020, 1, 2, 2)]),
  (20, [(80, 1, 3, 3), (120, 1, 11, 11), (127, 2, 113, 16), (242, 1, 3, 3), (342, 1, 14, 7), (360, 1, 19, 19), (528, 2, 359, 29), (728, 1, 15, 3), (1020, 1, 12, 3)]),
  (21, [(255, 1, 6, 2), (511, 1, 14, 2), (1020, 1, 6, 2)]),
  (22, [(80, 1, 3, 3), (124, 2, 79, 12), (511, 1, 4, 2), (728, 1, 3, 3), (840, 2, 727, 37), (960, 2, 839, 39), (1020, 2, 953, 41)]),
  (23, [(511, 1, 2, 2), (624, 2, 509, 28), (1020, 1, 2, 2)]),
  (24, [(80, 1, 18, 3), (124, 1, 5, 5), (168, 2, 113, 17), (288, 2, 167, 21), (624, 1, 10, 5), (840, 2, 619, 36), (1020, 1, 22, 11)]),
  (25, [(511, 1, 10, 2), (1020, 1, 10, 2)]),
  (26, [(80, 1, 3, 3), (124, 1, 5, 5), (127, 2, 113, 18), (242, 2, 127, 19), (1020, 1, 4, 2)]),
  (27, [(127, 1, 6, 2), (511, 1, 6, 2), (1020, 1, 6, 2)]),
  (28, [(80, 1, 3, 3), (242, 1, 6, 3), (288, 2, 241, 23), (360, 2, 283, 26), (511, 1, 8, 2), (728, 1, 3, 3), (1020, 1, 12, 3)]),
  (29, [(511, 1, 2, 2), (728, 1, 3, 3), (1020, 2, 727, 35)]),
  (30, [(80, 2, 67, 13), (120, 1, 11, 11), (168, 2, 113, 17), (255, 1, 12, 2), (342, 1, 7, 7), (360, 1, 19, 19), (528, 2, 359, 31), (840, 2, 523, 36), (1020, 1, 4, 2)])
]

theorem largeBlk0_ok : verifyLargeSlice 1 30 largeBlk0 = true := by decide

def largeBlk1 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (31, [(511, 1, 2, 2), (728, 1, 3, 3), (840, 1, 29, 29), (1020, 2, 839, 35)]),
  (32, [(80, 1, 3, 3), (242, 1, 6, 3), (728, 1, 12, 3), (1020, 1, 12, 3)]),
  (33, [(80, 2, 67, 12), (127, 1, 22, 2), (1020, 1, 6, 2)]),
  (34, [(127, 1, 4, 2), (242, 1, 3, 3), (342, 2, 241, 24), (1020, 1, 4, 2)]),
  (35, [(255, 1, 10, 2), (511, 1, 14, 2), (1020, 1, 10, 2)]),
  (36, [(124, 1, 15, 5), (127, 1, 24, 2), (168, 1, 13, 13), (288, 2, 167, 21), (511, 1, 24, 2), (624, 1, 5, 5), (840, 2, 619, 36), (1020, 1, 24, 2)]),
  (37, [(1020, 1, 2, 2)]),
  (38, [(127, 1, 4, 2), (242, 1, 3, 3), (342, 1, 14, 7), (511, 2, 337, 28), (1020, 1, 4, 2)]),
  (39, [(127, 1, 6, 2), (255, 2, 127, 20), (511, 1, 2, 2), (1020, 1, 6, 2)]),
  (40, [(80, 1, 3, 3), (242, 1, 30, 3), (342, 1, 14, 7), (728, 1, 30, 3), (1020, 1, 12, 3)]),
  (42, [(127, 1, 12, 2), (168, 1, 13, 13), (255, 2, 167, 22), (288, 1, 17, 17), (360, 2, 283, 27), (1020, 1, 12, 2)]),
  (44, [(80, 1, 3, 3), (124, 2, 79, 14), (255, 1, 8, 2), (728, 1, 6, 3), (840, 1, 29, 29), (960, 1, 31, 31), (1020, 2, 953, 41)]),
  (45, [(127, 1, 30, 2), (511, 1, 6, 2), (1020, 1, 30, 2)]),
  (46, [(255, 1, 4, 2), (342, 1, 7, 7), (360, 1, 19, 19), (511, 2, 359, 28), (624, 2, 509, 32), (1020, 1, 4, 2)]),
  (48, [(80, 1, 18, 3), (124, 1, 5, 5), (168, 1, 26, 13), (242, 1, 36, 3), (624, 1, 20, 5), (728, 1, 36, 3), (1020, 1, 22, 11)]),
  (49, [(255, 1, 2, 2), (1020, 1, 14, 2)]),
  (50, [(255, 1, 20, 2), (1020, 1, 20, 2)]),
  (51, [(255, 1, 6, 2), (511, 1, 34, 2), (1020, 1, 6, 2)]),
  (52, [(80, 1, 3, 3), (124, 1, 5, 5), (127, 2, 113, 19), (242, 1, 39, 3), (511, 1, 8, 2), (728, 1, 3, 3), (1020, 1, 12, 3)]),
  (54, [(255, 1, 36, 2), (1020, 1, 12, 2)]),
  (55, [(80, 1, 3, 3), (127, 2, 79, 15), (511, 1, 2, 2), (1020, 1, 10, 2)]),
  (56, [(80, 1, 3, 3), (242, 1, 6, 3), (288, 1, 34, 17), (728, 1, 42, 3), (1020, 1, 12, 3)]),
  (57, [(255, 1, 6, 2), (511, 1, 38, 2), (1020, 1, 6, 2)]),
  (58, [(255, 1, 4, 2), (728, 1, 6, 3), (960, 2, 727, 38), (1020, 1, 4, 2)]),
  (60, [(120, 1, 33, 11), (168, 2, 113, 17), (342, 1, 42, 7), (360, 1, 19, 19), (528, 1, 46, 23), (840, 2, 523, 36), (1020, 1, 22, 11)])
]

theorem largeBlk1_ok : verifyLargeSlice 31 30 largeBlk1 = true := by decide

def largeBlk2 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (62, [(255, 1, 4, 2), (728, 1, 6, 3), (840, 1, 29, 29), (1020, 2, 839, 40)]),
  (63, [(127, 1, 6, 2), (255, 1, 6, 2), (511, 1, 14, 2), (1020, 1, 6, 2)]),
  (64, [(80, 1, 3, 3), (242, 1, 6, 3), (728, 1, 12, 3), (1020, 1, 12, 3)]),
  (65, [(127, 1, 10, 2), (511, 1, 26, 2), (1020, 1, 10, 2)]),
  (66, [(80, 2, 67, 12), (124, 1, 55, 5), (511, 1, 12, 2), (624, 1, 5, 5), (728, 2, 619, 37), (1020, 1, 44, 2)]),
  (68, [(80, 1, 3, 3), (242, 1, 6, 3), (342, 2, 241, 24), (1020, 1, 8, 2)]),
  (69, [(511, 1, 6, 2), (624, 2, 509, 30), (1020, 1, 6, 2)]),
  (70, [(127, 1, 20, 2), (255, 1, 28, 2), (288, 1, 17, 17), (360, 2, 283, 26), (1020, 1, 20, 2)]),
  (72, [(124, 1, 15, 5), (168, 1, 26, 13), (624, 1, 60, 5), (1020, 1, 66, 11)]),
  (74, [(511, 1, 4, 2), (728, 1, 3, 3), (1020, 1, 22, 11)]),
  (75, [(511, 1, 30, 2), (1020, 1, 30, 2)]),
  (76, [(80, 1, 3, 3), (242, 1, 6, 3), (342, 1, 14, 7), (528, 2, 337, 29), (1020, 1, 8, 2)]),
  (77, [(255, 1, 22, 2), (1020, 1, 14, 2)]),
  (78, [(124, 1, 15, 5), (127, 2, 113, 20), (288, 2, 127, 21), (1020, 1, 12, 2)]),
  (80, [(80, 1, 3, 3), (242, 1, 30, 3), (728, 1, 60, 3), (1020, 1, 12, 3)]),
  (81, [(127, 1, 2, 2), (511, 1, 6, 2), (1020, 1, 6, 2)]),
  (84, [(124, 1, 5, 5), (168, 1, 26, 13), (242, 2, 167, 23), (288, 1, 34, 17), (624, 1, 70, 5), (728, 1, 36, 3), (1020, 1, 22, 11)]),
  (85, [(255, 1, 10, 2), (511, 1, 34, 2), (1020, 1, 10, 2)]),
  (87, [(127, 1, 2, 2), (511, 1, 6, 2), (624, 1, 5, 5), (1020, 2, 619, 35)]),
  (88, [(242, 1, 66, 3), (728, 1, 12, 3), (840, 1, 29, 29), (960, 1, 31, 31), (1020, 2, 953, 42)]),
  (90, [(255, 1, 60, 2), (1020, 1, 60, 2)])
]

theorem largeBlk2_ok : verifyLargeSlice 61 30 largeBlk2 = true := by decide

def largeBlk3 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (91, [(127, 1, 2, 2), (255, 1, 26, 2), (1020, 1, 14, 2)]),
  (92, [(127, 1, 8, 2), (242, 1, 3, 3), (342, 1, 14, 7), (360, 1, 19, 19), (624, 2, 359, 32), (1020, 1, 8, 2)]),
  (93, [(127, 1, 2, 2), (511, 1, 6, 2), (624, 1, 5, 5), (840, 1, 87, 29), (1020, 1, 62, 2)]),
  (95, [(255, 1, 10, 2), (511, 1, 38, 2), (1020, 1, 10, 2)]),
  (96, [(242, 1, 72, 3), (624, 1, 20, 5), (728, 1, 36, 3), (1020, 1, 72, 3)]),
  (98, [(127, 1, 4, 2), (1020, 1, 28, 2)]),
  (99, [(127, 1, 22, 2), (511, 1, 6, 2), (1020, 1, 6, 2)]),
  (100, [(127, 1, 40, 2), (511, 1, 40, 2), (728, 1, 15, 3), (1020, 1, 40, 2)]),
  (102, [(127, 1, 12, 2), (168, 1, 13, 13), (342, 2, 167, 24), (1020, 1, 12, 2)]),
  (104, [(242, 1, 78, 3), (255, 1, 16, 2), (728, 1, 6, 3), (1020, 1, 12, 3)]),
  (105, [(127, 1, 10, 2), (255, 1, 6, 2), (511, 1, 14, 2), (1020, 1, 30, 2)]),
  (108, [(127, 1, 24, 2), (511, 1, 72, 2), (1020, 1, 72, 2)]),
  (110, [(127, 2, 109, 16), (255, 1, 4, 2), (511, 1, 20, 2), (728, 1, 15, 3), (1020, 1, 44, 2)]),
  (111, [(127, 1, 2, 2), (1020, 1, 6, 2)]),
  (112, [(242, 1, 6, 3), (728, 1, 84, 3), (1020, 1, 12, 3)]),
  (114, [(127, 1, 12, 2), (342, 1, 42, 7), (511, 2, 337, 30), (1020, 1, 12, 2)]),
  (115, [(511, 1, 10, 2), (728, 2, 509, 33), (1020, 1, 2, 2)]),
  (116, [(127, 1, 8, 2), (242, 1, 3, 3), (728, 1, 12, 3), (960, 2, 727, 38), (1020, 1, 8, 2)]),
  (117, [(127, 1, 2, 2), (511, 1, 78, 2), (1020, 1, 6, 2)]),
  (119, [(255, 1, 2, 2), (360, 2, 251, 25), (1020, 1, 2, 2)]),
  (120, [(120, 1, 11, 11), (168, 2, 113, 17), (342, 1, 42, 7), (360, 1, 19, 19), (528, 1, 46, 23), (840, 2, 523, 36), (1020, 1, 84, 7)])
]

theorem largeBlk3_ok : verifyLargeSlice 91 30 largeBlk3 = true := by decide

def largeBlk4 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (121, [(1020, 1, 2, 2)]),
  (124, [(127, 1, 8, 2), (242, 1, 3, 3), (728, 1, 12, 3), (840, 1, 29, 29), (1020, 2, 839, 40)]),
  (125, [(511, 1, 2, 2), (1020, 1, 10, 2)]),
  (126, [(127, 1, 12, 2), (255, 1, 84, 2), (1020, 1, 84, 2)]),
  (128, [(242, 1, 3, 3), (728, 1, 12, 3), (1020, 1, 12, 3)]),
  (130, [(255, 1, 52, 2), (1020, 1, 20, 2)]),
  (132, [(255, 1, 24, 2), (624, 1, 10, 5), (840, 1, 87, 29), (960, 1, 31, 31), (1020, 2, 953, 42)]),
  (133, [(255, 1, 2, 2), (288, 1, 17, 17), (511, 2, 283, 28), (1020, 1, 2, 2)]),
  (135, [(511, 1, 6, 2), (1020, 1, 30, 2)]),
  (136, [(242, 1, 3, 3), (342, 2, 241, 24), (511, 1, 16, 2), (728, 1, 3, 3), (1020, 1, 12, 3)]),
  (138, [(255, 1, 12, 2), (342, 1, 7, 7), (360, 1, 19, 19), (511, 2, 359, 30), (624, 1, 115, 5), (1020, 1, 12, 2)]),
  (140, [(242, 1, 3, 3), (288, 1, 34, 17), (360, 1, 133, 19), (511, 1, 40, 2), (728, 1, 15, 3), (1020, 1, 12, 3)]),
  (143, [(1020, 1, 26, 2)]),
  (144, [(624, 1, 60, 5), (1020, 1, 66, 11)]),
  (145, [(511, 1, 2, 2), (728, 1, 15, 3), (1020, 1, 58, 2)]),
  (147, [(255, 1, 6, 2), (511, 1, 14, 2), (1020, 1, 6, 2)]),
  (148, [(255, 1, 8, 2), (728, 1, 6, 3), (1020, 1, 22, 11)]),
  (150, [(255, 1, 12, 2), (1020, 1, 60, 2)])
]

theorem largeBlk4_ok : verifyLargeSlice 121 30 largeBlk4 = true := by decide

def largeBlk5 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (152, [(242, 1, 3, 3), (342, 1, 14, 7), (728, 1, 114, 3), (1020, 1, 12, 3)]),
  (153, [(255, 1, 6, 2), (511, 1, 34, 2), (1020, 1, 6, 2)]),
  (154, [(511, 1, 28, 2), (1020, 1, 44, 2)]),
  (155, [(511, 1, 2, 2), (728, 1, 15, 3), (1020, 1, 62, 2)]),
  (156, [(288, 2, 151, 21), (511, 1, 24, 2), (728, 1, 36, 3), (1020, 1, 22, 11)]),
  (160, [(242, 1, 3, 3), (728, 1, 60, 3), (1020, 1, 12, 3)]),
  (161, [(255, 1, 2, 2), (511, 1, 14, 2), (1020, 1, 46, 2)]),
  (162, [(255, 1, 12, 2), (1020, 1, 12, 2)]),
  (165, [(511, 1, 6, 2), (1020, 1, 30, 2)]),
  (168, [(168, 1, 13, 13), (288, 1, 102, 17), (624, 1, 70, 5), (728, 1, 36, 3), (1020, 1, 22, 11)]),
  (169, [(1020, 1, 2, 2)]),
  (170, [(255, 1, 68, 2), (342, 1, 119, 7), (1020, 1, 20, 2)]),
  (171, [(255, 1, 6, 2), (511, 1, 38, 2), (1020, 1, 6, 2)]),
  (174, [(255, 1, 12, 2), (624, 1, 10, 5), (960, 2, 619, 38), (1020, 1, 4, 2)]),
  (175, [(255, 1, 2, 2), (511, 1, 14, 2), (1020, 1, 10, 2)]),
  (176, [(242, 1, 3, 3), (728, 1, 12, 3), (1020, 1, 132, 3)]),
  (180, [(342, 1, 42, 7), (511, 1, 120, 2), (528, 1, 23, 23), (840, 2, 523, 36), (1020, 1, 120, 2)])
]

theorem largeBlk5_ok : verifyLargeSlice 151 30 largeBlk5 = true := by decide

def largeBlk6 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (182, [(1020, 1, 28, 2)]),
  (184, [(242, 1, 3, 3), (342, 1, 14, 7), (728, 1, 138, 3), (1020, 1, 16, 2)]),
  (185, [(511, 1, 2, 2), (1020, 1, 10, 2)]),
  (186, [(255, 1, 12, 2), (624, 1, 10, 5), (840, 1, 87, 29), (1020, 1, 124, 2)]),
  (187, [(255, 1, 2, 2), (1020, 1, 34, 2)]),
  (189, [(255, 1, 6, 2), (511, 1, 14, 2), (1020, 1, 6, 2)]),
  (190, [(255, 1, 76, 2), (342, 1, 7, 7), (528, 2, 337, 29), (1020, 1, 20, 2)]),
  (192, [(242, 1, 36, 3), (728, 1, 144, 3), (1020, 1, 72, 3)]),
  (195, [(511, 1, 6, 2), (1020, 1, 30, 2)]),
  (196, [(511, 1, 56, 2), (1020, 1, 56, 2)]),
  (198, [(255, 1, 12, 2), (511, 1, 12, 2), (1020, 1, 132, 2)]),
  (200, [(255, 1, 80, 2), (728, 1, 30, 3), (1020, 1, 80, 2)]),
  (203, [(255, 1, 2, 2), (511, 1, 14, 2), (1020, 1, 58, 2)]),
  (204, [(342, 2, 199, 24), (1020, 1, 24, 2)]),
  (207, [(511, 1, 6, 2), (1020, 1, 138, 2)]),
  (208, [(242, 1, 3, 3), (728, 1, 12, 3), (1020, 1, 12, 3)]),
  (209, [(255, 1, 2, 2), (1020, 1, 38, 2)]),
  (210, [(255, 1, 84, 2), (288, 1, 17, 17), (360, 1, 133, 19), (1020, 1, 60, 2)])
]

theorem largeBlk6_ok : verifyLargeSlice 181 30 largeBlk6 = true := by decide

def largeBlk7 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (216, [(255, 1, 144, 2), (511, 1, 144, 2), (624, 1, 5, 5), (1020, 1, 180, 5)]),
  (217, [(255, 1, 2, 2), (511, 1, 14, 2), (1020, 1, 62, 2)]),
  (220, [(255, 1, 40, 2), (728, 1, 30, 3), (1020, 1, 132, 3)]),
  (221, [(255, 1, 2, 2), (1020, 1, 34, 2)]),
  (222, [(511, 1, 12, 2), (624, 1, 5, 5), (1020, 1, 66, 11)]),
  (224, [(242, 1, 3, 3), (728, 1, 84, 3), (1020, 1, 12, 3)]),
  (225, [(511, 1, 6, 2), (1020, 1, 30, 2)]),
  (228, [(342, 1, 42, 7), (624, 1, 190, 5), (1020, 1, 24, 2)]),
  (230, [(255, 1, 4, 2), (342, 1, 7, 7), (360, 1, 19, 19), (511, 2, 359, 33), (728, 2, 509, 34), (1020, 1, 4, 2)]),
  (231, [(255, 1, 6, 2), (511, 1, 14, 2), (1020, 1, 6, 2)]),
  (232, [(242, 1, 3, 3), (728, 1, 12, 3), (960, 2, 727, 38), (1020, 1, 16, 2)]),
  (234, [(255, 1, 12, 2), (1020, 1, 12, 2)]),
  (238, [(242, 1, 3, 3), (255, 2, 241, 25), (360, 2, 251, 26), (1020, 1, 4, 2)]),
  (240, [(242, 1, 180, 3), (342, 1, 14, 7), (360, 1, 19, 19), (528, 1, 46, 23), (728, 1, 180, 3), (1020, 1, 84, 7)])
]

theorem largeBlk7_ok : verifyLargeSlice 211 30 largeBlk7 = true := by decide

def largeBlk8 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (242, [(511, 1, 4, 2), (1020, 1, 44, 2)]),
  (243, [(511, 1, 2, 2), (1020, 1, 6, 2)]),
  (245, [(255, 1, 2, 2), (511, 1, 14, 2), (1020, 1, 10, 2)]),
  (247, [(255, 1, 2, 2), (1020, 1, 38, 2)]),
  (248, [(728, 1, 12, 3), (840, 1, 29, 29), (1020, 2, 839, 40)]),
  (250, [(255, 1, 4, 2), (1020, 1, 20, 2)]),
  (252, [(511, 1, 168, 2), (624, 1, 5, 5), (1020, 1, 66, 11)]),
  (253, [(511, 1, 2, 2), (1020, 1, 46, 2)]),
  (255, [(255, 1, 2, 2), (511, 1, 34, 2), (1020, 1, 30, 2)]),
  (256, [(728, 1, 6, 3), (1020, 1, 12, 3)]),
  (259, [(1020, 1, 14, 2)]),
  (260, [(511, 1, 40, 2), (728, 1, 15, 3), (1020, 1, 12, 3)]),
  (261, [(511, 1, 2, 2), (1020, 1, 174, 2)]),
  (264, [(624, 1, 10, 5), (840, 1, 87, 29), (960, 1, 31, 31), (1020, 2, 953, 42)]),
  (266, [(288, 1, 17, 17), (511, 2, 283, 28), (1020, 1, 4, 2)]),
  (270, [(1020, 1, 60, 2)])
]

theorem largeBlk8_ok : verifyLargeSlice 241 30 largeBlk8 = true := by decide

def largeBlk9 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (272, [(728, 1, 102, 3), (1020, 1, 12, 3)]),
  (273, [(511, 1, 14, 2), (1020, 1, 6, 2)]),
  (275, [(511, 1, 2, 2), (1020, 1, 10, 2)]),
  (276, [(624, 1, 230, 5), (1020, 1, 24, 2)]),
  (279, [(511, 1, 2, 2), (1020, 1, 186, 2)]),
  (280, [(728, 1, 210, 3), (1020, 1, 12, 3)]),
  (285, [(511, 1, 38, 2), (1020, 1, 30, 2)]),
  (286, [(511, 1, 4, 2), (1020, 1, 44, 2)]),
  (288, [(624, 1, 10, 5), (728, 1, 216, 3), (1020, 1, 60, 5)]),
  (289, [(1020, 1, 2, 2)]),
  (290, [(728, 1, 30, 3), (1020, 1, 116, 2)]),
  (294, [(1020, 1, 84, 2)]),
  (296, [(728, 1, 6, 3), (1020, 1, 22, 11)]),
  (297, [(511, 1, 2, 2), (1020, 1, 6, 2)]),
  (299, [(511, 1, 2, 2), (1020, 1, 46, 2)]),
  (300, [(511, 1, 120, 2), (728, 1, 180, 3), (1020, 1, 120, 2)])
]

theorem largeBlk9_ok : verifyLargeSlice 271 30 largeBlk9 = true := by decide

def largeBlk10 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (304, [(728, 1, 114, 3), (1020, 1, 12, 3)]),
  (306, [(1020, 1, 12, 2)]),
  (308, [(728, 1, 42, 3), (1020, 1, 132, 3)]),
  (310, [(728, 1, 30, 3), (1020, 1, 124, 2)]),
  (312, [(728, 1, 72, 3), (1020, 1, 22, 11)]),
  (315, [(511, 1, 14, 2), (1020, 1, 30, 2)]),
  (319, [(511, 1, 2, 2), (1020, 1, 58, 2)]),
  (320, [(728, 1, 30, 3), (1020, 1, 12, 3)]),
  (322, [(360, 1, 133, 19), (1020, 1, 92, 2)]),
  (323, [(1020, 1, 38, 2)]),
  (324, [(511, 1, 24, 2), (1020, 1, 72, 2)]),
  (325, [(511, 1, 2, 2), (1020, 1, 10, 2)]),
  (330, [(511, 1, 60, 2), (528, 1, 23, 23), (728, 2, 523, 37), (1020, 1, 44, 2)])
]

theorem largeBlk10_ok : verifyLargeSlice 301 30 largeBlk10 = true := by decide

def largeBlk11 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (333, [(511, 1, 2, 2), (1020, 1, 6, 2)]),
  (336, [(624, 1, 70, 5), (728, 1, 36, 3), (1020, 1, 22, 11)]),
  (338, [(1020, 1, 4, 2)]),
  (340, [(1020, 1, 40, 2)]),
  (341, [(511, 1, 2, 2), (1020, 1, 62, 2)]),
  (342, [(1020, 1, 228, 2)]),
  (343, [(1020, 1, 2, 2)]),
  (345, [(511, 1, 2, 2), (1020, 2, 509, 35)]),
  (348, [(624, 1, 10, 5), (960, 2, 619, 38), (1020, 1, 24, 2)]),
  (350, [(1020, 1, 20, 2)]),
  (351, [(511, 1, 2, 2), (1020, 1, 6, 2)]),
  (352, [(728, 1, 6, 3), (1020, 1, 132, 3)]),
  (357, [(511, 1, 2, 2), (1020, 1, 6, 2)]),
  (360, [(360, 1, 19, 19), (528, 1, 46, 23), (1020, 1, 330, 11)])
]

theorem largeBlk11_ok : verifyLargeSlice 331 30 largeBlk11 = true := by decide

def largeBlk12 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (361, [(1020, 1, 2, 2)]),
  (363, [(511, 1, 2, 2), (1020, 1, 6, 2)]),
  (364, [(511, 1, 8, 2), (728, 1, 3, 3), (1020, 1, 12, 3)]),
  (368, [(728, 1, 138, 3), (1020, 1, 12, 3)]),
  (370, [(511, 1, 20, 2), (728, 1, 15, 3), (1020, 1, 148, 2)]),
  (372, [(624, 1, 10, 5), (840, 1, 87, 29), (1020, 2, 839, 40)]),
  (374, [(511, 1, 4, 2), (1020, 1, 44, 2)]),
  (375, [(511, 1, 2, 2), (1020, 1, 30, 2)]),
  (377, [(511, 1, 2, 2), (1020, 1, 58, 2)]),
  (378, [(1020, 1, 12, 2)]),
  (380, [(1020, 1, 40, 2)]),
  (384, [(728, 1, 72, 3), (1020, 1, 72, 3)]),
  (385, [(511, 1, 2, 2), (1020, 1, 10, 2)]),
  (390, [(1020, 1, 60, 2)])
]

theorem largeBlk12_ok : verifyLargeSlice 361 30 largeBlk12 = true := by decide

def largeBlk13 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (391, [(511, 1, 2, 2), (1020, 1, 46, 2)]),
  (392, [(1020, 1, 112, 2)]),
  (396, [(511, 1, 264, 2), (624, 1, 5, 5), (840, 1, 87, 29), (1020, 1, 264, 2)]),
  (399, [(511, 1, 2, 2), (1020, 1, 6, 2)]),
  (400, [(728, 1, 30, 3), (1020, 1, 12, 3)]),
  (403, [(511, 1, 2, 2), (1020, 1, 62, 2)]),
  (405, [(511, 1, 2, 2), (1020, 1, 30, 2)]),
  (406, [(1020, 1, 116, 2)]),
  (407, [(1020, 1, 2, 2)]),
  (408, [(511, 1, 48, 2), (728, 1, 36, 3), (1020, 1, 60, 5)]),
  (414, [(1020, 1, 276, 2)]),
  (416, [(728, 1, 6, 3), (1020, 1, 12, 3)]),
  (418, [(511, 1, 4, 2), (1020, 1, 44, 2)]),
  (420, [(511, 1, 120, 2), (728, 1, 180, 3), (1020, 1, 22, 11)])
]

theorem largeBlk13_ok : verifyLargeSlice 391 30 largeBlk13 = true := by decide

def largeBlk14 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (425, [(511, 1, 2, 2), (1020, 1, 10, 2)]),
  (429, [(511, 1, 2, 2), (1020, 1, 6, 2)]),
  (432, [(624, 1, 10, 5), (1020, 1, 180, 5)]),
  (434, [(1020, 1, 124, 2)]),
  (435, [(511, 1, 2, 2), (528, 1, 23, 23), (1020, 2, 523, 35)]),
  (437, [(511, 1, 2, 2), (1020, 1, 46, 2)]),
  (440, [(728, 1, 30, 3), (1020, 1, 132, 3)]),
  (441, [(511, 1, 2, 2), (1020, 1, 6, 2)]),
  (442, [(1020, 1, 4, 2)]),
  (444, [(624, 1, 10, 5), (1020, 1, 66, 11)]),
  (448, [(728, 1, 6, 3), (1020, 1, 12, 3)]),
  (450, [(1020, 1, 60, 2)])
]

theorem largeBlk14_ok : verifyLargeSlice 421 30 largeBlk14 = true := by decide

def largeBlk15 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (455, [(511, 1, 2, 2), (1020, 1, 10, 2)]),
  (456, [(511, 1, 48, 2), (728, 1, 36, 3), (1020, 1, 72, 3)]),
  (459, [(511, 1, 2, 2), (1020, 1, 6, 2)]),
  (460, [(728, 2, 457, 34), (1020, 1, 40, 2)]),
  (462, [(511, 1, 12, 2), (1020, 1, 132, 2)]),
  (464, [(728, 1, 6, 3), (1020, 1, 348, 3)]),
  (465, [(511, 1, 2, 2), (528, 1, 23, 23), (840, 1, 435, 29), (1020, 1, 62, 2)]),
  (468, [(511, 1, 24, 2), (624, 1, 5, 5), (1020, 1, 66, 11)]),
  (475, [(511, 1, 2, 2), (1020, 1, 10, 2)]),
  (476, [(511, 1, 8, 2), (1020, 1, 56, 2)]),
  (480, [(728, 1, 360, 3), (1020, 1, 360, 3)])
]

theorem largeBlk15_ok : verifyLargeSlice 451 30 largeBlk15 = true := by decide

def largeBlk16 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (481, [(1020, 1, 2, 2)]),
  (483, [(511, 1, 2, 2), (1020, 1, 138, 2)]),
  (484, [(1020, 1, 88, 2)]),
  (486, [(1020, 1, 12, 2)]),
  (490, [(1020, 1, 20, 2)]),
  (493, [(511, 1, 2, 2), (1020, 1, 58, 2)]),
  (494, [(1020, 1, 4, 2)]),
  (495, [(511, 1, 2, 2), (1020, 1, 30, 2)]),
  (496, [(728, 1, 6, 3), (1020, 1, 372, 3)]),
  (500, [(511, 1, 40, 2), (1020, 1, 200, 2)]),
  (504, [(624, 1, 10, 5), (1020, 1, 66, 11)]),
  (506, [(511, 1, 92, 2), (728, 1, 69, 3), (1020, 1, 44, 2)]),
  (507, [(511, 1, 2, 2), (1020, 1, 6, 2)]),
  (510, [(1020, 1, 60, 2)])
]

theorem largeBlk16_ok : verifyLargeSlice 481 30 largeBlk16 = true := by decide

def largeBlk17 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (512, [(728, 1, 3, 3), (1020, 1, 12, 3)]),
  (513, [(1020, 1, 6, 2)]),
  (518, [(1020, 1, 148, 2)]),
  (520, [(728, 1, 15, 3), (1020, 1, 12, 3)]),
  (522, [(1020, 1, 348, 2)]),
  (525, [(1020, 1, 30, 2)]),
  (527, [(1020, 1, 62, 2)]),
  (528, [(728, 1, 396, 3), (840, 1, 29, 29), (960, 1, 31, 31), (1020, 2, 953, 42)]),
  (529, [(1020, 1, 2, 2)]),
  (532, [(1020, 1, 56, 2)]),
  (539, [(1020, 1, 2, 2)]),
  (540, [(1020, 1, 360, 2)])
]

theorem largeBlk17_ok : verifyLargeSlice 511 30 largeBlk17 = true := by decide

def largeBlk18 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (544, [(728, 1, 3, 3), (1020, 1, 12, 3)]),
  (546, [(1020, 1, 12, 2)]),
  (550, [(1020, 1, 220, 2)]),
  (551, [(1020, 1, 58, 2)]),
  (552, [(1020, 1, 48, 2)]),
  (555, [(1020, 1, 30, 2)]),
  (558, [(1020, 1, 372, 2)]),
  (560, [(728, 1, 15, 3), (1020, 1, 12, 3)]),
  (561, [(1020, 1, 6, 2)]),
  (567, [(1020, 1, 6, 2)]),
  (570, [(1020, 1, 60, 2)])
]

theorem largeBlk18_ok : verifyLargeSlice 541 30 largeBlk18 = true := by decide

def largeBlk19 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (572, [(728, 1, 3, 3), (1020, 1, 132, 3)]),
  (575, [(1020, 1, 10, 2)]),
  (576, [(728, 1, 216, 3), (1020, 1, 60, 5)]),
  (578, [(1020, 1, 4, 2)]),
  (580, [(728, 1, 15, 3), (1020, 1, 348, 3)]),
  (585, [(1020, 1, 30, 2)]),
  (588, [(1020, 1, 168, 2)]),
  (589, [(1020, 1, 62, 2)]),
  (592, [(728, 1, 3, 3), (1020, 1, 444, 3)]),
  (594, [(1020, 1, 132, 2)]),
  (595, [(1020, 1, 10, 2)]),
  (598, [(1020, 1, 4, 2)]),
  (600, [(728, 1, 180, 3), (1020, 1, 240, 2)])
]

theorem largeBlk19_ok : verifyLargeSlice 571 30 largeBlk19 = true := by decide

def largeBlk20 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (605, [(1020, 1, 10, 2)]),
  (608, [(728, 1, 3, 3), (1020, 1, 12, 3)]),
  (609, [(1020, 1, 174, 2)]),
  (612, [(1020, 1, 72, 2)]),
  (616, [(728, 1, 3, 3), (1020, 1, 132, 3)]),
  (620, [(728, 1, 15, 3), (1020, 1, 372, 3)]),
  (621, [(1020, 1, 6, 2)]),
  (624, [(728, 1, 36, 3), (1020, 1, 22, 11)]),
  (625, [(1020, 1, 2, 2)]),
  (627, [(1020, 1, 6, 2)]),
  (629, [(1020, 1, 2, 2)]),
  (630, [(1020, 1, 12, 2)])
]

theorem largeBlk20_ok : verifyLargeSlice 601 30 largeBlk20 = true := by decide

def largeBlk21 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (637, [(1020, 1, 2, 2)]),
  (638, [(728, 1, 3, 3), (960, 2, 727, 39), (1020, 1, 44, 2)]),
  (640, [(728, 1, 3, 3), (1020, 1, 12, 3)]),
  (644, [(1020, 1, 56, 2)]),
  (646, [(1020, 1, 4, 2)]),
  (648, [(1020, 1, 432, 2)]),
  (650, [(1020, 1, 4, 2)]),
  (651, [(1020, 1, 186, 2)]),
  (660, [(728, 1, 396, 3), (840, 1, 29, 29), (960, 1, 31, 31), (1020, 2, 953, 43)])
]

theorem largeBlk21_ok : verifyLargeSlice 631 30 largeBlk21 = true := by decide

def largeBlk22 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (663, [(1020, 1, 6, 2)]),
  (665, [(1020, 1, 2, 2)]),
  (666, [(1020, 1, 444, 2)]),
  (667, [(1020, 1, 58, 2)]),
  (672, [(728, 1, 36, 3), (1020, 1, 504, 3)]),
  (675, [(1020, 1, 6, 2)]),
  (676, [(1020, 1, 104, 2)]),
  (680, [(728, 1, 3, 3), (1020, 1, 12, 3)]),
  (682, [(728, 1, 3, 3), (840, 1, 29, 29), (1020, 2, 839, 41)]),
  (684, [(1020, 1, 72, 2)]),
  (686, [(1020, 1, 4, 2)]),
  (690, [(1020, 1, 12, 2)])
]

theorem largeBlk22_ok : verifyLargeSlice 661 30 largeBlk22 = true := by decide

def largeBlk23 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (693, [(1020, 1, 6, 2)]),
  (696, [(960, 2, 691, 38), (1020, 1, 48, 2)]),
  (700, [(1020, 1, 280, 2)]),
  (702, [(1020, 1, 12, 2)]),
  (703, [(1020, 1, 2, 2)]),
  (704, [(728, 1, 3, 3), (1020, 1, 132, 3)]),
  (713, [(1020, 1, 62, 2)]),
  (714, [(1020, 1, 12, 2)]),
  (715, [(1020, 1, 2, 2)]),
  (720, [(1020, 1, 252, 7)])
]

theorem largeBlk23_ok : verifyLargeSlice 691 30 largeBlk23 = true := by decide

def largeBlk24 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (722, [(1020, 1, 4, 2)]),
  (725, [(1020, 1, 58, 2)]),
  (726, [(1020, 1, 132, 2)]),
  (728, [(728, 1, 3, 3), (1020, 1, 12, 3)]),
  (729, [(1020, 1, 2, 2)]),
  (735, [(1020, 1, 2, 2)]),
  (736, [(1020, 1, 12, 3)]),
  (740, [(1020, 1, 444, 3)]),
  (741, [(1020, 1, 2, 2)]),
  (744, [(1020, 1, 682, 11)]),
  (748, [(1020, 1, 88, 2)]),
  (750, [(1020, 1, 4, 2)])
]

theorem largeBlk24_ok : verifyLargeSlice 721 30 largeBlk24 = true := by decide

def largeBlk25 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (754, [(1020, 1, 116, 2)]),
  (756, [(1020, 1, 168, 2)]),
  (759, [(1020, 1, 2, 2)]),
  (760, [(1020, 1, 12, 3)]),
  (765, [(1020, 1, 2, 2)]),
  (768, [(1020, 1, 72, 3)]),
  (770, [(1020, 1, 44, 2)]),
  (775, [(1020, 1, 62, 2)]),
  (777, [(1020, 1, 2, 2)]),
  (780, [(1020, 1, 22, 11)])
]

theorem largeBlk25_ok : verifyLargeSlice 751 30 largeBlk25 = true := by decide

def largeBlk26 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (782, [(1020, 1, 4, 2)]),
  (783, [(1020, 1, 58, 2)]),
  (784, [(1020, 1, 224, 2)]),
  (792, [(1020, 1, 660, 5)]),
  (798, [(1020, 1, 4, 2)]),
  (800, [(1020, 1, 12, 3)]),
  (805, [(1020, 1, 2, 2)]),
  (806, [(1020, 1, 124, 2)]),
  (810, [(1020, 1, 4, 2)])
]

theorem largeBlk26_ok : verifyLargeSlice 781 30 largeBlk26 = true := by decide

def largeBlk27 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (812, [(1020, 1, 348, 3)]),
  (814, [(840, 1, 29, 29), (960, 1, 31, 31), (1020, 2, 953, 41)]),
  (816, [(1020, 1, 60, 5)]),
  (819, [(1020, 1, 2, 2)]),
  (825, [(1020, 1, 2, 2)]),
  (828, [(1020, 1, 24, 2)]),
  (832, [(1020, 1, 12, 3)]),
  (833, [(1020, 1, 2, 2)]),
  (836, [(1020, 1, 88, 2)]),
  (837, [(1020, 1, 62, 2)]),
  (840, [(1020, 1, 22, 11)])
]

theorem largeBlk27_ok : verifyLargeSlice 811 30 largeBlk27 = true := by decide

def largeBlk28 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (841, [(1020, 1, 2, 2)]),
  (845, [(1020, 1, 2, 2)]),
  (847, [(1020, 1, 2, 2)]),
  (850, [(1020, 1, 4, 2)]),
  (851, [(1020, 1, 2, 2)]),
  (855, [(1020, 1, 2, 2)]),
  (858, [(1020, 1, 44, 2)]),
  (864, [(1020, 1, 60, 5)]),
  (867, [(1020, 1, 2, 2)]),
  (868, [(1020, 1, 372, 3)]),
  (870, [(1020, 1, 4, 2)])
]

theorem largeBlk28_ok : verifyLargeSlice 841 30 largeBlk28 = true := by decide

def largeBlk29 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (874, [(1020, 1, 4, 2)]),
  (875, [(1020, 1, 2, 2)]),
  (880, [(1020, 1, 132, 3)]),
  (882, [(1020, 1, 4, 2)]),
  (884, [(1020, 1, 104, 2)]),
  (888, [(1020, 1, 22, 11)]),
  (891, [(1020, 1, 2, 2)]),
  (896, [(1020, 1, 12, 3)]),
  (897, [(1020, 1, 2, 2)]),
  (899, [(1020, 1, 62, 2)]),
  (900, [(1020, 1, 120, 2)])
]

theorem largeBlk29_ok : verifyLargeSlice 871 30 largeBlk29 = true := by decide

def largeBlk30 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (910, [(1020, 1, 4, 2)]),
  (912, [(1020, 1, 72, 3)]),
  (918, [(1020, 1, 4, 2)]),
  (920, [(1020, 1, 80, 2)]),
  (924, [(960, 1, 31, 31), (1020, 1, 814, 37)]),
  (925, [(1020, 1, 2, 2)]),
  (928, [(1020, 1, 12, 3)]),
  (930, [(1020, 1, 124, 2)])
]

theorem largeBlk30_ok : verifyLargeSlice 901 30 largeBlk30 = true := by decide

def largeBlk31 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (931, [(1020, 1, 2, 2)]),
  (935, [(1020, 1, 2, 2)]),
  (936, [(1020, 1, 780, 5)]),
  (945, [(1020, 1, 2, 2)]),
  (950, [(1020, 1, 4, 2)]),
  (952, [(1020, 1, 12, 3)]),
  (957, [(1020, 1, 2, 2)]),
  (960, [(1020, 1, 360, 3)])
]

theorem largeBlk31_ok : verifyLargeSlice 931 30 largeBlk31 = true := by decide

def largeBlk32 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (961, [(1020, 1, 2, 2)]),
  (962, [(1020, 1, 148, 2)]),
  (966, [(1020, 1, 4, 2)]),
  (968, [(1020, 1, 176, 2)]),
  (969, [(1020, 1, 2, 2)]),
  (972, [(1020, 1, 24, 2)]),
  (975, [(1020, 1, 2, 2)]),
  (980, [(1020, 1, 280, 2)]),
  (986, [(1020, 1, 4, 2)]),
  (988, [(1020, 1, 104, 2)]),
  (990, [(1020, 1, 44, 2)])
]

theorem largeBlk32_ok : verifyLargeSlice 961 30 largeBlk32 = true := by decide

def largeBlk33 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (992, [(1020, 1, 12, 3)]),
  (999, [(1020, 1, 2, 2)]),
  (1000, [(1020, 1, 80, 2)]),
  (1001, [(1020, 1, 2, 2)]),
  (1008, [(1020, 1, 420, 5)]),
  (1012, [(1020, 1, 88, 2)]),
  (1014, [(1020, 1, 4, 2)]),
  (1015, [(1020, 1, 2, 2)]),
  (1020, [(1020, 1, 120, 2)])
]

theorem largeBlk33_ok : verifyLargeSlice 991 30 largeBlk33 = true := by decide


def verifySmallRec (j : ℕ) (r : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let s := r.1
  let knd := r.2.1
  let a := r.2.2.1
  let b := r.2.2.2
  if knd == 0 then decide (lcmUptoFast j * s ∈ MyListed)
  else verifyWitness j j s knd a b

def verifySmallJ (entry : ℕ × List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let j := entry.1
  let recs := entry.2
  let lim := min j (stepRatioUpper j - 1)
  recs.all (verifySmallRec j) &&
  (List.range lim).all fun d =>
    let s := d + 1
    decide (strip37 s ≠ 1) || recs.any fun r => decide (r.1 = s)

def verifySmallSlice (lo len : ℕ) (tbl : List (ℕ × List (ℕ × ℕ × ℕ × ℕ))) : Bool :=
  tbl.all verifySmallJ &&
  (List.range len).all fun d =>
    let j := lo + d
    decide (stepRatioUpper j ≤ 1) || tbl.any fun entry => decide (entry.1 = j)

theorem verifySmallSlice_sound {lo len j s : ℕ} {tbl : List (ℕ × List (ℕ × ℕ × ℕ × ℕ))}
    (hok : verifySmallSlice lo len tbl = true)
    (hj_lo : lo ≤ j) (hj_hi : j < lo + len) (hj1021 : j < 1021)
    (hs0 : 0 < s) (hsj : s ≤ j) (hs_smooth : strip37 s = 1)
    (hlt : Nat.lcmUpto j * s < Nat.lcmUpto (j + 1))
    (hnot_listed : Nat.lcmUpto j * s ∉ MyListed) :
    let n := Nat.lcmUpto j * s
    ∃ m : ℕ, 0 < m ∧ m < n ∧
      (n.divisors.card ≤ m.divisors.card ∨
        ∃ d ∈ m.divisors \ n.divisors, ∀ c ∈ n.divisors \ m.divisors, d < c) := by
  have hs_ru : s < stepRatioUpper j := s_lt_stepRatioUpper (by omega) hj1021 hs0 hlt
  unfold verifySmallSlice at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hok
  rcases hok with ⟨hall, hcov⟩
  have hcov_j := hcov (j - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (j - lo) = j by omega] at hcov_j
  rcases hcov_j with hru1 | ⟨entry, he_mem, he_eq⟩
  · omega
  · have hent := hall entry he_mem
    unfold verifySmallJ at hent
    rw [he_eq] at hent
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hent
    rcases hent with ⟨hrecs_ok, hscov⟩
    have hs_lim : s - 1 < min j (stepRatioUpper j - 1) := lt_min (by omega) (by omega)
    have hcov_s := hscov (s - 1) (List.mem_range.mpr hs_lim)
    have hs_sub_add : s - 1 + 1 = s := Nat.sub_add_cancel hs0
    rw [hs_sub_add] at hcov_s
    rcases hcov_s with hne | ⟨r, hr_mem, hr_eq⟩
    · exact False.elim (hne hs_smooth)
    · have hrok := hrecs_ok r hr_mem
      unfold verifySmallRec at hrok
      rw [hr_eq] at hrok
      by_cases hk0 : (r.2.1 == 0) = true
      · rw [if_pos hk0, decide_eq_true_eq, lcmUptoFast_eq] at hrok
        exact False.elim (hnot_listed hrok)
      · rw [if_neg hk0] at hrok
        exact verifyWitness_sound le_rfl le_rfl hs_smooth hrok

def smallTbl0 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (1, [(1, 0, 0, 0)]),
  (2, [(1, 0, 0, 0), (2, 0, 0, 0)]),
  (3, [(1, 0, 0, 0)]),
  (4, [(1, 0, 0, 0), (2, 0, 0, 0), (3, 1, 2, 2), (4, 0, 0, 0)]),
  (6, [(1, 0, 0, 0), (2, 0, 0, 0), (3, 1, 2, 2), (4, 0, 0, 0), (5, 1, 2, 2), (6, 0, 0, 0)]),
  (7, [(1, 2, 7, 0)]),
  (8, [(1, 0, 0, 0), (2, 0, 0, 0)]),
  (10, [(1, 0, 0, 0), (2, 0, 0, 0), (3, 1, 2, 2), (4, 0, 0, 0), (5, 1, 2, 2), (6, 0, 0, 0), (7, 1, 2, 2), (8, 1, 6, 3), (9, 1, 2, 2), (10, 0, 0, 0)]),
  (12, [(1, 0, 0, 0), (2, 0, 0, 0), (3, 1, 2, 2), (4, 0, 0, 0), (5, 1, 2, 2), (6, 0, 0, 0), (7, 1, 2, 2), (8, 1, 6, 3), (9, 1, 2, 2), (10, 0, 0, 0), (11, 1, 2, 2), (12, 1, 10, 5)]),
  (15, [(1, 2, 13, 1)]),
  (16, [(1, 0, 0, 0), (2, 0, 0, 0), (3, 0, 0, 0), (4, 1, 3, 3), (5, 0, 0, 0), (6, 1, 5, 5), (7, 1, 2, 2), (8, 1, 3, 3), (9, 1, 6, 2), (10, 0, 0, 0), (11, 1, 2, 2), (12, 1, 5, 5), (13, 1, 2, 2), (14, 1, 3, 3), (15, 0, 0, 0), (16, 1, 3, 3)]),
  (18, [(1, 2, 17, 2), (2, 2, 17, 2), (3, 0, 0, 0), (4, 1, 3, 3), (5, 0, 0, 0), (6, 1, 5, 5), (7, 1, 2, 2), (8, 1, 3, 3), (9, 1, 6, 2), (10, 0, 0, 0), (11, 1, 2, 2), (12, 1, 5, 5), (13, 1, 2, 2), (14, 1, 3, 3), (15, 0, 0, 0), (16, 1, 3, 3), (17, 1, 2, 2), (18, 1, 12, 2)]),
  (22, [(1, 2, 19, 2), (2, 2, 19, 2), (3, 0, 0, 0), (4, 1, 3, 3), (5, 2, 19, 3), (6, 1, 5, 5), (7, 1, 2, 2), (8, 1, 3, 3), (9, 1, 6, 2), (10, 0, 0, 0), (11, 1, 2, 2), (12, 1, 5, 5), (13, 1, 2, 2), (14, 1, 3, 3), (15, 0, 0, 0), (16, 1, 3, 3), (17, 1, 2, 2), (18, 1, 12, 2), (19, 1, 2, 2), (20, 1, 15, 3), (21, 1, 6, 2), (22, 1, 4, 2)])
]

theorem smallTbl0_ok : verifySmallSlice 1 22 smallTbl0 = true := by decide

def smallTbl1 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (24, [(1, 2, 23, 2), (2, 2, 23, 2), (3, 2, 23, 4), (4, 1, 3, 3)]),
  (26, [(1, 2, 23, 3), (2, 2, 23, 5)]),
  (28, [(1, 0, 0, 0), (2, 0, 0, 0), (3, 1, 2, 2), (4, 0, 0, 0), (5, 1, 2, 2), (6, 1, 4, 2), (7, 1, 2, 2), (8, 0, 0, 0), (9, 1, 2, 2), (10, 1, 4, 2), (11, 1, 2, 2), (12, 0, 0, 0), (13, 1, 2, 2), (14, 0, 0, 0), (15, 1, 2, 2), (16, 1, 12, 3), (17, 1, 2, 2), (18, 1, 4, 2), (19, 1, 2, 2), (20, 1, 12, 3), (21, 1, 2, 2), (22, 1, 4, 2), (23, 1, 2, 2), (24, 1, 14, 7), (25, 1, 2, 2), (26, 1, 4, 2), (27, 1, 2, 2), (28, 0, 0, 0)]),
  (30, [(1, 2, 29, 6), (2, 2, 29, 7), (3, 1, 2, 2), (4, 0, 0, 0), (5, 1, 2, 2), (6, 1, 4, 2), (7, 1, 2, 2), (8, 0, 0, 0), (9, 1, 2, 2), (10, 1, 4, 2), (11, 1, 2, 2), (12, 0, 0, 0), (13, 1, 2, 2), (14, 0, 0, 0), (15, 1, 2, 2), (16, 1, 12, 3), (17, 1, 2, 2), (18, 1, 4, 2), (19, 1, 2, 2), (20, 1, 12, 3), (21, 1, 2, 2), (22, 1, 4, 2), (23, 1, 2, 2), (24, 1, 14, 7), (25, 1, 2, 2), (26, 1, 4, 2), (27, 1, 2, 2), (28, 0, 0, 0), (29, 1, 2, 2), (30, 1, 4, 2)]),
  (31, [(1, 2, 31, 6)]),
  (36, [(1, 2, 31, 7), (2, 0, 0, 0), (3, 1, 2, 2), (4, 0, 0, 0), (5, 1, 2, 2), (6, 0, 0, 0), (7, 0, 0, 0), (8, 1, 6, 3), (9, 1, 2, 2), (10, 1, 6, 3), (11, 1, 2, 2), (12, 1, 7, 7), (13, 1, 2, 2), (14, 0, 0, 0), (15, 1, 2, 2), (16, 1, 6, 3), (17, 1, 2, 2), (18, 1, 12, 2), (19, 1, 2, 2), (20, 1, 6, 3), (21, 1, 14, 2), (22, 1, 6, 3), (23, 1, 2, 2), (24, 1, 7, 7), (25, 1, 2, 2), (26, 1, 4, 2), (27, 1, 2, 2), (28, 0, 0, 0), (29, 1, 2, 2), (30, 1, 7, 7), (31, 1, 2, 2), (32, 1, 6, 3), (33, 1, 2, 2), (34, 1, 4, 2), (35, 1, 14, 2), (36, 1, 30, 5)]),
  (40, [(1, 2, 37, 7), (2, 2, 37, 8), (3, 1, 2, 2), (4, 2, 37, 8), (5, 1, 2, 2), (6, 2, 37, 8), (7, 2, 37, 9), (8, 1, 6, 3), (9, 1, 2, 2), (10, 1, 6, 3), (11, 1, 2, 2), (12, 1, 7, 7), (13, 1, 2, 2), (14, 0, 0, 0), (15, 1, 2, 2), (16, 1, 6, 3), (17, 1, 2, 2), (18, 1, 12, 2), (19, 1, 2, 2), (20, 1, 6, 3), (21, 1, 14, 2), (22, 1, 6, 3), (23, 1, 2, 2), (24, 1, 7, 7), (25, 1, 2, 2), (26, 1, 4, 2), (27, 1, 2, 2), (28, 0, 0, 0), (29, 1, 2, 2), (30, 1, 7, 7), (31, 1, 2, 2), (32, 1, 6, 3), (33, 1, 2, 2), (34, 1, 4, 2), (35, 1, 14, 2), (36, 1, 30, 5), (37, 1, 2, 2), (38, 1, 4, 2), (39, 1, 2, 2), (40, 1, 6, 3)]),
  (42, [(1, 2, 41, 7), (2, 2, 41, 8), (3, 1, 2, 2), (4, 2, 41, 8), (5, 1, 2, 2), (6, 2, 41, 8), (7, 2, 41, 9), (8, 1, 6, 3), (9, 1, 2, 2), (10, 1, 6, 3), (11, 1, 2, 2), (12, 1, 7, 7), (13, 1, 2, 2), (14, 0, 0, 0), (15, 1, 2, 2), (16, 1, 6, 3), (17, 1, 2, 2), (18, 1, 12, 2), (19, 1, 2, 2), (20, 1, 6, 3), (21, 1, 14, 2), (22, 1, 6, 3), (23, 1, 2, 2), (24, 1, 7, 7), (25, 1, 2, 2), (26, 1, 4, 2), (27, 1, 2, 2), (28, 0, 0, 0), (29, 1, 2, 2), (30, 1, 7, 7), (31, 1, 2, 2), (32, 1, 6, 3), (33, 1, 2, 2), (34, 1, 4, 2), (35, 1, 14, 2), (36, 1, 30, 5), (37, 1, 2, 2), (38, 1, 4, 2), (39, 1, 2, 2), (40, 1, 6, 3), (42, 0, 0, 0)])
]

theorem smallTbl1_ok : verifySmallSlice 23 22 smallTbl1 = true := by decide

def smallTbl2 : List (ℕ × List (ℕ × ℕ × ℕ × ℕ)) := [
  (46, [(1, 2, 43, 7), (2, 2, 43, 8), (3, 1, 2, 2), (4, 2, 43, 8), (5, 1, 2, 2), (6, 2, 43, 8), (7, 2, 43, 9), (8, 1, 6, 3), (9, 1, 2, 2), (10, 1, 6, 3), (11, 1, 2, 2), (12, 1, 7, 7), (13, 1, 2, 2), (14, 0, 0, 0), (15, 1, 2, 2), (16, 1, 6, 3), (17, 1, 2, 2), (18, 1, 12, 2), (19, 1, 2, 2), (20, 1, 6, 3), (21, 1, 14, 2), (22, 1, 6, 3), (23, 1, 2, 2), (24, 1, 7, 7), (25, 1, 2, 2), (26, 1, 4, 2), (27, 1, 2, 2), (28, 0, 0, 0), (29, 1, 2, 2), (30, 1, 7, 7), (31, 1, 2, 2), (32, 1, 6, 3), (33, 1, 2, 2), (34, 1, 4, 2), (35, 1, 14, 2), (36, 1, 30, 5), (37, 1, 2, 2), (38, 1, 4, 2), (39, 1, 2, 2), (40, 1, 6, 3), (42, 0, 0, 0), (44, 1, 6, 3), (45, 1, 2, 2), (46, 1, 4, 2)]),
  (48, [(1, 2, 47, 7), (2, 2, 47, 8), (3, 1, 2, 2), (4, 2, 47, 8), (5, 1, 2, 2), (6, 2, 47, 8)]),
  (52, [(1, 2, 47, 9), (2, 2, 47, 10), (3, 1, 2, 2), (4, 2, 47, 10), (5, 1, 2, 2), (6, 0, 0, 0), (7, 1, 2, 2), (8, 1, 6, 3), (9, 1, 2, 2), (10, 1, 6, 3), (11, 1, 2, 2), (12, 0, 0, 0), (13, 1, 2, 2), (14, 1, 4, 2), (15, 1, 2, 2), (16, 1, 6, 3), (17, 1, 2, 2), (18, 1, 12, 2), (19, 1, 2, 2), (20, 1, 6, 3), (21, 1, 2, 2), (22, 1, 6, 3), (23, 1, 2, 2), (24, 0, 0, 0), (25, 1, 2, 2), (26, 1, 4, 2), (27, 1, 2, 2), (28, 1, 8, 2), (29, 1, 2, 2), (30, 0, 0, 0), (31, 1, 2, 2), (32, 1, 6, 3), (33, 1, 2, 2), (34, 1, 4, 2), (35, 1, 2, 2), (36, 1, 30, 5), (37, 1, 2, 2), (38, 1, 4, 2), (39, 1, 2, 2), (40, 1, 6, 3), (42, 1, 12, 2), (44, 1, 6, 3), (45, 1, 2, 2), (46, 1, 4, 2), (48, 1, 36, 3), (49, 1, 2, 2), (50, 1, 20, 2), (51, 1, 2, 2), (52, 1, 6, 3)]),
  (58, [(1, 2, 53, 9), (2, 2, 53, 10), (3, 1, 2, 2), (4, 2, 53, 10), (5, 1, 2, 2), (6, 0, 0, 0), (7, 1, 2, 2), (8, 1, 6, 3), (9, 1, 2, 2), (10, 1, 6, 3), (11, 1, 2, 2), (12, 0, 0, 0), (13, 1, 2, 2), (14, 1, 4, 2), (15, 1, 2, 2), (16, 1, 6, 3), (17, 1, 2, 2), (18, 1, 12, 2), (19, 1, 2, 2), (20, 1, 6, 3), (21, 1, 2, 2), (22, 1, 6, 3), (23, 1, 2, 2), (24, 0, 0, 0), (25, 1, 2, 2), (26, 1, 4, 2), (27, 1, 2, 2), (28, 1, 8, 2), (29, 1, 2, 2), (30, 0, 0, 0), (31, 1, 2, 2), (32, 1, 6, 3), (33, 1, 2, 2), (34, 1, 4, 2), (35, 1, 2, 2), (36, 1, 30, 5), (37, 1, 2, 2), (38, 1, 4, 2), (39, 1, 2, 2), (40, 1, 6, 3), (42, 1, 12, 2), (44, 1, 6, 3), (45, 1, 2, 2), (46, 1, 4, 2), (48, 1, 36, 3), (49, 1, 2, 2), (50, 1, 20, 2), (51, 1, 2, 2), (52, 1, 6, 3), (54, 1, 12, 2), (55, 1, 2, 2), (56, 1, 6, 3), (57, 1, 2, 2), (58, 1, 4, 2)]),
  (60, [(1, 2, 59, 9), (2, 2, 59, 10), (3, 1, 2, 2), (4, 2, 59, 10), (5, 1, 2, 2), (6, 2, 59, 11), (7, 1, 2, 2), (8, 1, 6, 3), (9, 1, 2, 2), (10, 1, 6, 3), (11, 1, 2, 2), (12, 2, 59, 11), (13, 1, 2, 2), (14, 1, 4, 2), (15, 1, 2, 2), (16, 1, 6, 3), (17, 1, 2, 2), (18, 1, 12, 2), (19, 1, 2, 2), (20, 1, 6, 3), (21, 1, 2, 2), (22, 1, 6, 3), (23, 1, 2, 2), (24, 2, 59, 11), (25, 1, 2, 2), (26, 1, 4, 2), (27, 1, 2, 2), (28, 1, 8, 2), (29, 1, 2, 2), (30, 0, 0, 0), (31, 1, 2, 2), (32, 1, 6, 3), (33, 1, 2, 2), (34, 1, 4, 2), (35, 1, 2, 2), (36, 1, 30, 5), (37, 1, 2, 2), (38, 1, 4, 2), (39, 1, 2, 2), (40, 1, 6, 3), (42, 1, 12, 2), (44, 1, 6, 3), (45, 1, 2, 2), (46, 1, 4, 2), (48, 1, 36, 3), (49, 1, 2, 2), (50, 1, 20, 2), (51, 1, 2, 2), (52, 1, 6, 3), (54, 1, 12, 2), (55, 1, 2, 2), (56, 1, 6, 3), (57, 1, 2, 2), (58, 1, 4, 2), (60, 0, 0, 0)]),
  (63, [(1, 2, 61, 9)]),
  (66, [(1, 2, 61, 10), (2, 2, 61, 10), (3, 2, 61, 11), (4, 1, 3, 3), (5, 1, 3, 3), (6, 2, 61, 11), (7, 1, 2, 2), (8, 1, 3, 3), (9, 1, 6, 2), (10, 1, 3, 3), (11, 1, 3, 3), (12, 2, 61, 11), (13, 1, 2, 2), (14, 1, 4, 2), (15, 0, 0, 0), (16, 1, 3, 3), (17, 1, 2, 2), (18, 1, 15, 5), (19, 1, 2, 2), (20, 1, 3, 3), (21, 1, 6, 2), (22, 1, 3, 3), (23, 1, 2, 2), (24, 1, 18, 3), (25, 1, 10, 2), (26, 1, 3, 3), (27, 1, 6, 2), (28, 1, 3, 3), (29, 1, 2, 2), (30, 0, 0, 0), (31, 1, 2, 2), (32, 1, 3, 3), (33, 2, 61, 12), (34, 1, 4, 2), (35, 1, 10, 2), (36, 1, 15, 5), (37, 1, 2, 2), (38, 1, 4, 2), (39, 1, 6, 2), (40, 1, 3, 3), (42, 1, 12, 2), (44, 1, 3, 3), (45, 1, 30, 2), (46, 1, 4, 2), (48, 1, 18, 3), (49, 1, 2, 2), (50, 1, 20, 2), (51, 1, 6, 2), (52, 1, 3, 3), (54, 1, 36, 2), (55, 1, 3, 3), (56, 1, 3, 3), (57, 1, 6, 2), (58, 1, 4, 2), (60, 1, 33, 11), (62, 1, 4, 2), (63, 1, 6, 2), (64, 1, 3, 3), (65, 1, 10, 2), (66, 2, 61, 12)])
]

theorem smallTbl2_ok : verifySmallSlice 45 22 smallTbl2 = true := by decide


theorem solve_H1 :
    ∀ j s : ℕ, j < 1021 → 0 < s → s ≤ j →
      let n := Nat.lcmUpto j * s
      n < Nat.lcmUpto (j + 1) → n ∉ MyListed →
        ∃ m : ℕ, 0 < m ∧ m < n ∧
          (n.divisors.card ≤ m.divisors.card ∨
            ∃ d ∈ m.divisors \ n.divisors, ∀ c ∈ n.divisors \ m.divisors, d < c) := by
  intro j s hj hs0 hsj
  dsimp only
  intro hlt hnot_listed
  have hslt : s < 1024 := by omega
  by_cases hsmooth : strip37 s = 1
  · by_cases hj66 : j ≤ 66
    · by_cases hs1 : j < 23
      · exact verifySmallSlice_sound smallTbl0_ok (by omega) (by omega) hj hs0 hsj hsmooth hlt hnot_listed
      · by_cases hs2 : j < 45
        · exact verifySmallSlice_sound smallTbl1_ok (by omega) (by omega) hj hs0 hsj hsmooth hlt hnot_listed
        · exact verifySmallSlice_sound smallTbl2_ok (by omega) (by omega) hj hs0 hsj hsmooth hlt hnot_listed
    · have hj67 : 67 ≤ j := by omega

      by_cases hblk0 : s < 31

      · exact verifyLargeSlice_sound largeBlk0_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk1 : s < 61

      · exact verifyLargeSlice_sound largeBlk1_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk2 : s < 91

      · exact verifyLargeSlice_sound largeBlk2_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk3 : s < 121

      · exact verifyLargeSlice_sound largeBlk3_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk4 : s < 151

      · exact verifyLargeSlice_sound largeBlk4_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk5 : s < 181

      · exact verifyLargeSlice_sound largeBlk5_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk6 : s < 211

      · exact verifyLargeSlice_sound largeBlk6_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk7 : s < 241

      · exact verifyLargeSlice_sound largeBlk7_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk8 : s < 271

      · exact verifyLargeSlice_sound largeBlk8_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk9 : s < 301

      · exact verifyLargeSlice_sound largeBlk9_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk10 : s < 331

      · exact verifyLargeSlice_sound largeBlk10_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk11 : s < 361

      · exact verifyLargeSlice_sound largeBlk11_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk12 : s < 391

      · exact verifyLargeSlice_sound largeBlk12_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk13 : s < 421

      · exact verifyLargeSlice_sound largeBlk13_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk14 : s < 451

      · exact verifyLargeSlice_sound largeBlk14_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk15 : s < 481

      · exact verifyLargeSlice_sound largeBlk15_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk16 : s < 511

      · exact verifyLargeSlice_sound largeBlk16_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk17 : s < 541

      · exact verifyLargeSlice_sound largeBlk17_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk18 : s < 571

      · exact verifyLargeSlice_sound largeBlk18_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk19 : s < 601

      · exact verifyLargeSlice_sound largeBlk19_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk20 : s < 631

      · exact verifyLargeSlice_sound largeBlk20_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk21 : s < 661

      · exact verifyLargeSlice_sound largeBlk21_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk22 : s < 691

      · exact verifyLargeSlice_sound largeBlk22_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk23 : s < 721

      · exact verifyLargeSlice_sound largeBlk23_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk24 : s < 751

      · exact verifyLargeSlice_sound largeBlk24_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk25 : s < 781

      · exact verifyLargeSlice_sound largeBlk25_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk26 : s < 811

      · exact verifyLargeSlice_sound largeBlk26_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk27 : s < 841

      · exact verifyLargeSlice_sound largeBlk27_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk28 : s < 871

      · exact verifyLargeSlice_sound largeBlk28_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk29 : s < 901

      · exact verifyLargeSlice_sound largeBlk29_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk30 : s < 931

      · exact verifyLargeSlice_sound largeBlk30_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk31 : s < 961

      · exact verifyLargeSlice_sound largeBlk31_ok (by omega) (by omega) hsmooth hj67 hsj hj

      by_cases hblk32 : s < 991

      · exact verifyLargeSlice_sound largeBlk32_ok (by omega) (by omega) hsmooth hj67 hsj hj

      exact verifyLargeSlice_sound largeBlk33_ok (by omega) (by omega) hsmooth hj67 hsj hj

  · obtain ⟨r, hr, hr41, hrs⟩ := strip37_ne_one_has_prime_ge_41 hs0 hslt hsmooth
    exact win_of_prime_ge_41 hj hs0 hsj hr hr41 hrs

end W96A095849

theorem OMA.solution : OMA.R_oeis_a095849_R1.H1 := W96A095849.solve_H1
