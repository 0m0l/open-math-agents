import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1
-- Credit: @survexman

/-!
Squarefree case: `172032·∏(qᵢ+1) = 176111·∏qᵢ + 1` has no solution in primes
`99 ≤ q₁ < ⋯ < q₆` with `2641665·∏qᵢ < 10²¹`.

Branch and bound on the sorted primes, state `A = ∏(q+1)`, `Q = ∏q` of the chosen prefix:
(c) with a prime left, `172032·A ≤ 176111·Q`; (b) if the `m` remaining primes are `≥ t`,
`172032·A·(t+1)^m > 176111·Q·t^m`; (a) `2641665·Q·t^m < 10²¹`.  For the last two primes
`(d·q₅ - a)(d·q₆ - a) = d(a-1) + a²` with `a = 172032·A`, `d = 176111·Q - a`, so only a divisor
test per odd `q₅` remains.  The kernel walk is proved sound (`walk_ok`); the top two levels are
split into small `decide +kernel` segments (`cert_step`, `cert_seg`) to bound kernel memory.
-/

namespace E470H1

/-! ### Kernel walker -/

def MASK : ℕ := 28182220701789888395583957103943461995072211371276093773394817721037389106417790289438866172148017890126699187951566217096374886743849126609848603256611393349762448412894354026274823266364850803975048664927981519480733916067958742502208862794925131816984549797804572040263242686508704517650617466264343281664

/-- `skip q = true` only for composite `q` below 1024 (prime bitmask). -/
def skip (q : ℕ) : Bool := Nat.blt q 1024 && Nat.beq ((MASK >>> q) % 2) 0

def stopQ (m A Q q : ℕ) : Bool :=
  Nat.ble (10^21) (2641665*Q*q^m) || Nat.ble (172032*A*(q+1)^m) (176111*Q*q^m)

def scanOddTo (stop accept : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, i => stop i || (accept i && scanOddTo stop accept fuel (i+2))

def start (A Q lo : ℕ) : ℕ :=
  let x := (172032*A) / (176111*Q - 172032*A)
  let s := cond (Nat.ble lo x) x lo
  s + 1 - s % 2

def ok (a d N q : ℕ) : Bool := Nat.blt 0 (N % (d*q - a))

def blockOK (a d N q : ℕ) : Bool :=
    ok a d N (q+0) && ok a d N (q+2) && ok a d N (q+4) && ok a d N (q+6) &&
    ok a d N (q+8) && ok a d N (q+10) && ok a d N (q+12) && ok a d N (q+14) &&
    ok a d N (q+16) && ok a d N (q+18) && ok a d N (q+20) && ok a d N (q+22) &&
    ok a d N (q+24) && ok a d N (q+26) && ok a d N (q+28)

def fin (a d N B : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, q =>
      Nat.ble N ((d*q - a)*(d*q - a)) || Nat.ble (10^21) (B*q*q) ||
        (blockOK a d N q && fin a d N B fuel (q+30))

def walk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, _, _, _ => false
  | 2, A, Q, lo => Nat.blt (176111*Q) (172032*A) || Nat.beq (176111*Q - 172032*A) 0 ||
      fin (172032*A) (176111*Q - 172032*A)
        ((176111*Q - 172032*A)*(172032*A-1) + (172032*A)*(172032*A)) (2641665*Q)
        10000 (start A Q lo)
  | m+3, A, Q, lo => Nat.blt (176111*Q) (172032*A) ||
      scanOddTo (stopQ (m+3) A Q)
        (fun q => skip q || walk (m+2) (A*(q+1)) (Q*q) (q+2)) 400 (start A Q lo)

/-! ### Bool helpers -/

lemma ble_false {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hb) (by omega)

lemma ble_true {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

lemma blt_false {a b : ℕ} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hb) (by omega)

lemma beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

/-! ### Products -/

def prodS (rs : List ℕ) : ℕ := (rs.map (· + 1)).prod

lemma prodS_cons (x : ℕ) (rs : List ℕ) : prodS (x :: rs) = (x+1) * prodS rs := by
  simp [prodS]

lemma prod_pos_of (rs : List ℕ) (h : ∀ r ∈ rs, 0 < r) : 0 < rs.prod := by
  induction rs with
  | nil => simp
  | cons x rs ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h x (by simp)) (ih fun r hr => h r (by simp [hr]))

lemma prod_le_prodS (rs : List ℕ) : rs.prod ≤ prodS rs := by
  induction rs with
  | nil => simp [prodS]
  | cons x rs ih =>
    rw [List.prod_cons, prodS_cons]
    exact Nat.mul_le_mul (Nat.le_succ x) ih

lemma prod_lt_prodS (rs : List ℕ) (hne : rs ≠ []) (h : ∀ r ∈ rs, 0 < r) :
    rs.prod < prodS rs := by
  cases rs with
  | nil => exact absurd rfl hne
  | cons x rs =>
    rw [List.prod_cons, prodS_cons]
    have h1 := prod_le_prodS rs
    have h2 := prod_pos_of rs (fun r hr => h r (by simp [hr]))
    nlinarith

lemma pow_le_prod {t : ℕ} (rs : List ℕ) (h : ∀ r ∈ rs, t ≤ r) : t ^ rs.length ≤ rs.prod := by
  induction rs with
  | nil => simp
  | cons x rs ih =>
    rw [List.prod_cons, List.length_cons, pow_succ, mul_comm]
    exact Nat.mul_le_mul (h x (by simp)) (ih fun r hr => h r (by simp [hr]))

lemma ratio_le {t : ℕ} (rs : List ℕ) (h : ∀ r ∈ rs, t ≤ r) :
    prodS rs * t ^ rs.length ≤ rs.prod * (t+1) ^ rs.length := by
  induction rs with
  | nil => simp [prodS]
  | cons x rs ih =>
    rw [prodS_cons, List.prod_cons, List.length_cons, pow_succ, pow_succ]
    have hx : t ≤ x := h x (by simp)
    have ih' := ih fun r hr => h r (by simp [hr])
    have h1 : (x+1) * t ≤ x * (t+1) := by nlinarith
    calc (x + 1) * prodS rs * (t ^ rs.length * t)
        = ((x+1) * t) * (prodS rs * t ^ rs.length) := by ring
      _ ≤ (x * (t+1)) * (rs.prod * (t+1) ^ rs.length) := Nat.mul_le_mul h1 ih'
      _ = x * rs.prod * ((t + 1) ^ rs.length * (t + 1)) := by ring

/-! ### Pruning facts -/

/-- (c): with at least one prime left, the prefix ratio cannot exceed the target. -/
lemma c_le {A Q : ℕ} (rs : List ℕ) (hne : rs ≠ []) (hpos : ∀ r ∈ rs, 0 < r)
    (heq : 172032*A*prodS rs = 176111*Q*rs.prod + 1) : 172032*A ≤ 176111*Q := by
  by_contra hc
  push Not at hc
  have h1 := prod_lt_prodS rs hne hpos
  have h2 := prod_pos_of rs hpos
  have h3 : (176111*Q + 1) * (rs.prod + 1) ≤ 172032*A*prodS rs :=
    Nat.mul_le_mul hc h1
  nlinarith

/-- (b): the remaining primes are at least `t`. -/
lemma b_lt {A Q t : ℕ} (rs : List ℕ) (ht0 : 0 < t) (hpos : ∀ r ∈ rs, 0 < r)
    (ht : ∀ r ∈ rs, t ≤ r)
    (heq : 172032*A*prodS rs = 176111*Q*rs.prod + 1) :
    176111*Q*t^rs.length < 172032*A*(t+1)^rs.length := by
  have hP := prod_pos_of rs hpos
  have hr := ratio_le rs ht
  have h1 : 176111*Q*rs.prod < 172032*A*prodS rs := by omega
  have htp : 0 < t^rs.length := pow_pos ht0 _
  have h2 : 176111*Q*rs.prod * t^rs.length < 172032*A*prodS rs * t^rs.length :=
    Nat.mul_lt_mul_of_pos_right h1 htp
  have h3 : 172032*A*prodS rs * t^rs.length ≤ 172032*A*(rs.prod * (t+1)^rs.length) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ hr
  have h4 : rs.prod * (176111*Q*t^rs.length) < rs.prod * (172032*A*(t+1)^rs.length) := by
    calc rs.prod * (176111*Q*t^rs.length) = 176111*Q*rs.prod * t^rs.length := by ring
      _ < _ := h2.trans_le h3
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left h4

/-- (a): size bound. -/
lemma a_lt {Q t : ℕ} (rs : List ℕ) (ht : ∀ r ∈ rs, t ≤ r)
    (hlt : 2641665*Q*rs.prod < 10^21) : 2641665*Q*t^rs.length < 10^21 :=
  (Nat.mul_le_mul_left _ (pow_le_prod rs ht)).trans_lt hlt

lemma stopQ_false {A Q t : ℕ} (rs : List ℕ) (ht0 : 0 < t) (hpos : ∀ r ∈ rs, 0 < r)
    (ht : ∀ r ∈ rs, t ≤ r) (hlt : 2641665*Q*rs.prod < 10^21)
    (heq : 172032*A*prodS rs = 176111*Q*rs.prod + 1) :
    stopQ rs.length A Q t = false := by
  have ha := a_lt rs ht hlt
  have hb := b_lt rs ht0 hpos ht heq
  simp only [stopQ, ble_false ha, ble_false hb, Bool.or_false]

/-! ### Scans -/

theorem scanOddTo_hit {stop accept : ℕ → Bool} {fuel lo x : ℕ}
    (ok : scanOddTo stop accept fuel lo = true) (hx : lo ≤ x)
    (hlo : Odd lo) (hxo : Odd x)
    (hn : ∀ i, lo ≤ i → i ≤ x → stop i = false) : accept x = true := by
  induction fuel generalizing lo with
  | zero => simp [scanOddTo] at ok
  | succ fuel ih =>
    simp only [scanOddTo, hn lo le_rfl hx, Bool.false_or, Bool.and_eq_true] at ok
    rcases hx.eq_or_lt with rfl | hx
    · exact ok.1
    · have hx2 : lo + 2 ≤ x := by
        rcases hlo with ⟨a, ha⟩
        rcases hxo with ⟨b, hb⟩
        omega
      have hlo2 : Odd (lo + 2) := by
        rcases hlo with ⟨a, ha⟩
        exact ⟨a + 1, by omega⟩
      exact ih ok.2 hx2 hlo2 (fun i hi => hn i (by omega))

theorem fin_hit {a d N B fuel q x : ℕ} (h : fin a d N B fuel q = true) (hqx : q ≤ x)
    (hq : Odd q) (hx : Odd x)
    (hstop : ∀ i, q ≤ i → i ≤ x →
      (Nat.ble N ((d*i - a)*(d*i - a)) || Nat.ble (10^21) (B*i*i)) = false) :
    ok a d N x = true := by
  induction fuel generalizing q with
  | zero => simp [fin] at h
  | succ fuel ih =>
    have hs := hstop q le_rfl hqx
    rw [Bool.or_eq_false_iff] at hs
    rw [fin, hs.1, hs.2, Bool.false_or, Bool.false_or, Bool.and_eq_true] at h
    obtain ⟨hb, hf⟩ := h
    by_cases hlt : x < q + 30
    · have hx' : x = q + 0 ∨ x = q + 2 ∨ x = q + 4 ∨ x = q + 6 ∨ x = q + 8 ∨ x = q + 10 ∨
          x = q + 12 ∨ x = q + 14 ∨ x = q + 16 ∨ x = q + 18 ∨ x = q + 20 ∨ x = q + 22 ∨
          x = q + 24 ∨ x = q + 26 ∨ x = q + 28 := by
        rcases hq with ⟨u, hu⟩
        rcases hx with ⟨v, hv⟩
        omega
      simp only [blockOK, Bool.and_eq_true] at hb
      rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> simp_all
    · have hq30 : Odd (q + 30) := by
        rcases hq with ⟨u, hu⟩
        exact ⟨u + 15, by omega⟩
      exact ih hf (by omega) hq30 (fun i hi hix => hstop i (by omega) hix)

lemma start_ge (A Q lo : ℕ) : lo ≤ start A Q lo := by
  unfold start
  dsimp only
  generalize 172032*A / (176111*Q - 172032*A) = xx
  cases h : Nat.ble lo xx
  · simp only [cond_false]; omega
  · have := ble_true h
    simp only [cond_true]; omega

lemma start_odd (A Q lo : ℕ) : Odd (start A Q lo) := by
  unfold start
  dsimp only
  generalize cond _ _ _ = s
  rw [Nat.odd_iff]
  omega

lemma start_le {A Q lo x : ℕ} (hlo : lo ≤ x) (hx : Odd x)
    (hc : 172032*A*(x+1) ≤ 176111*Q*x) : start A Q lo ≤ x := by
  have hdiv : (172032*A) / (176111*Q - 172032*A) ≤ x := by
    apply Nat.div_le_of_le_mul
    have e1 : 172032*A*(x+1) = 172032*A*x + 172032*A := by ring
    have e2 : (176111*Q - 172032*A) * x = 176111*Q*x - 172032*A*x := Nat.sub_mul _ _ _
    rw [e2]
    omega
  rw [Nat.odd_iff] at hx
  unfold start
  dsimp only
  generalize 172032*A / (176111*Q - 172032*A) = xx at hdiv
  cases h : Nat.ble lo xx
  · simp only [cond_false]; omega
  · simp only [cond_true]; omega

lemma odd_of_prime99 {x : ℕ} (hx : x.Prime) (h : 99 ≤ x) : Odd x :=
  hx.odd_of_ne_two (by omega)

/-- Two primes left. -/
lemma two_ok {A Q lo x y : ℕ} (hx : x.Prime) (hlo : lo ≤ x) (h99 : 99 ≤ lo) (hxy : x < y)
    (hlt : 2641665*Q*(x*y) < 10^21) (hw : walk 2 A Q lo = true) :
    172032*A*((x+1)*(y+1)) ≠ 176111*Q*(x*y) + 1 := by
  intro heq
  have hA : 0 < A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · subst h; simp at heq
    · exact h
  -- (c) for the state and for the child
  have hc : 172032*A ≤ 176111*Q := by
    by_contra hc
    push Not at hc
    have h1 : (176111*Q + 1) * ((x+1)*(y+1)) ≤ 172032*A*((x+1)*(y+1)) :=
      Nat.mul_le_mul_right _ hc
    nlinarith
  have hc1 : 172032*A*(x+1) ≤ 176111*Q*x := by
    by_contra hc
    push Not at hc
    have h1 : (176111*Q*x + 1) * (y+1) ≤ 172032*A*(x+1)*(y+1) :=
      Nat.mul_le_mul_right _ hc
    nlinarith
  have hd0 : 176111*Q - 172032*A ≠ 0 := by
    intro h0
    have hab : 176111*Q = 172032*A := by omega
    rw [hab] at heq
    nlinarith
  rw [walk, blt_false hc, beq_false hd0, Bool.false_or, Bool.false_or] at hw
  have hs := start_le hlo (odd_of_prime99 hx (by omega)) hc1
  generalize hd : 176111*Q - 172032*A = d at hw hd0
  generalize ha : 172032*A = a at hw heq hc hc1 hd hs
  generalize hb : 176111*Q = b at heq hc hc1 hd hs
  generalize hN : d*(a-1) + a*a = N at hw
  have hdx : a ≤ d*x := by
    have e1 : d*x = b*x - a*x := by rw [← hd]; exact Nat.sub_mul _ _ _
    have e2 : a*(x+1) = a*x + a := by ring
    omega
  have hdy : d*x < d*y := Nat.mul_lt_mul_of_pos_left hxy (by omega)
  have ha1 : 1 ≤ a := by omega
  have hid : (d*x - a)*(d*y - a) = N := by
    have hdyz : a ≤ d*y := by omega
    rw [← hN]
    have hd' : (d:ℤ) = b - a := by rw [← hd]; push_cast [hc]; ring
    zify [hdx, hdyz, ha1] at heq ⊢
    rw [hd']
    linear_combination ((a:ℤ) - b) * heq
  have hX : 0 < d*x - a := by
    rcases Nat.eq_zero_or_pos (d*x - a) with h | h
    · rw [h, zero_mul] at hid
      have : 0 < a*a := Nat.mul_pos (by omega) (by omega)
      omega
    · exact h
  have hXY : d*x - a < d*y - a := by omega
  have hok := fin_hit hw hs (start_odd A Q lo) (odd_of_prime99 hx (by omega)) (by
      intro i hi hix
      have hmono : d*i - a ≤ d*x - a := Nat.sub_le_sub_right (Nat.mul_le_mul_left d hix) a
      have h1 : (d*i - a)*(d*i - a) < N := by
        rw [← hid]
        calc (d*i - a)*(d*i - a) ≤ (d*x - a)*(d*x - a) := Nat.mul_le_mul hmono hmono
          _ < (d*x - a)*(d*y - a) := Nat.mul_lt_mul_of_pos_left hXY hX
      have h2 : 2641665*Q*i*i < 10^21 := by
        have : i*i ≤ x*y := Nat.mul_le_mul hix (by omega)
        calc 2641665*Q*i*i = 2641665*Q*(i*i) := by ring
          _ ≤ 2641665*Q*(x*y) := Nat.mul_le_mul_left _ this
          _ < _ := hlt
      rw [ble_false h1, ble_false h2]
      rfl)
  have h0 : N % (d*x - a) = 0 := Nat.mod_eq_zero_of_dvd ⟨d*y - a, hid.symm⟩
  simp [ok, h0] at hok

/-! ### Composite skip -/

def smallF (q : ℕ) : Bool :=
  Nat.beq (q % 2) 0 || Nat.beq (q % 3) 0 || Nat.beq (q % 5) 0 || Nat.beq (q % 7) 0 ||
    Nat.beq (q % 11) 0 || Nat.beq (q % 13) 0 || Nat.beq (q % 17) 0 || Nat.beq (q % 19) 0 ||
    Nat.beq (q % 23) 0 || Nat.beq (q % 29) 0 || Nat.beq (q % 31) 0

lemma mask_all : (List.range 1024).all
    (fun q => Nat.blt q 99 || Nat.beq ((MASK >>> q) % 2) 1 || smallF q) = true := by
  decide +kernel

lemma smallF_dvd {q : ℕ} (h : smallF q = true) : ∃ p, 2 ≤ p ∧ p ≤ 31 ∧ p ∣ q := by
  simp only [smallF, Bool.or_eq_true] at h
  rcases h with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h <;>
    exact ⟨_, by norm_num, by norm_num, Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)⟩

lemma skip_false {q : ℕ} (hq : q.Prime) (h99 : 99 ≤ q) : skip q = false := by
  unfold skip
  by_cases hlt : q < 1024
  · have hm : (MASK >>> q) % 2 ≠ 0 := by
      intro h0
      have hall := List.all_eq_true.mp mask_all q (List.mem_range.mpr hlt)
      rw [blt_false h99, beq_false (by omega), Bool.false_or, Bool.false_or] at hall
      obtain ⟨p, hp2, hp31, hpd⟩ := smallF_dvd hall
      rcases hq.eq_one_or_self_of_dvd p hpd with h | h <;> omega
    rw [beq_false hm, Bool.and_false]
  · rw [blt_false (by omega), Bool.false_and]

/-! ### Soundness of the walker -/

theorem walk_ok : ∀ (rs : List ℕ) (A Q lo : ℕ), (∀ r ∈ rs, r.Prime ∧ lo ≤ r) →
    rs.Pairwise (· < ·) → 99 ≤ lo → 2641665*Q*rs.prod < 10^21 →
    walk rs.length A Q lo = true → 172032*A*prodS rs ≠ 176111*Q*rs.prod + 1 := by
  intro rs
  induction rs with
  | nil => intro A Q lo _ _ _ _ hw; simp [walk] at hw
  | cons x rest ih =>
    intro A Q lo hpr hpw h99 hlt hw heq
    have hx := hpr x (by simp)
    have hpw' := List.pairwise_cons.mp hpw
    rcases rest with _ | ⟨y, rest'⟩
    · simp [walk] at hw
    rcases rest' with _ | ⟨z, r⟩
    · have hxy : x < y := hpw'.1 y (by simp)
      refine two_ok hx.1 hx.2 h99 hxy (by simpa [mul_assoc] using hlt) hw ?_
      simpa [prodS, mul_assoc] using heq
    · have hall : ∀ t ∈ x :: y :: z :: r, 0 < t := fun t ht => (hpr t ht).1.pos
      have hxmin : ∀ t ∈ x :: y :: z :: r, x ≤ t := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact le_rfl
        · exact (hpw'.1 t ht).le
      have hc := c_le (x :: y :: z :: r) (List.cons_ne_nil _ _) hall heq
      have heq' : 172032*(A*(x+1))*prodS (y :: z :: r) =
          176111*(Q*x)*(y :: z :: r).prod + 1 := by
        rw [prodS_cons, List.prod_cons] at heq
        calc 172032*(A*(x+1))*prodS (y :: z :: r) = 172032*A*((x+1)*prodS (y :: z :: r)) := by
              ring
          _ = 176111*Q*(x*(y :: z :: r).prod) + 1 := heq
          _ = _ := by ring
      have hc1' := c_le (y :: z :: r) (List.cons_ne_nil _ _)
        (fun t ht => hall t (List.mem_cons_of_mem _ ht)) heq'
      have hc1 : 172032*A*(x+1) ≤ 176111*Q*x := by
        calc 172032*A*(x+1) = 172032*(A*(x+1)) := by ring
          _ ≤ 176111*(Q*x) := hc1'
          _ = 176111*Q*x := by ring
      have hw' : walk (r.length + 3) A Q lo = true := hw
      rw [walk, blt_false hc, Bool.false_or] at hw'
      have hxo := odd_of_prime99 hx.1 (by omega)
      have hacc := scanOddTo_hit hw' (start_le hx.2 hxo hc1) (start_odd A Q lo) hxo
        (fun i hi hix => by
          have hi0 : 0 < i := by have := start_ge A Q lo; omega
          exact stopQ_false (x :: y :: z :: r) hi0 hall
            (fun t ht => hix.trans (hxmin t ht)) hlt heq)
      simp only [skip_false hx.1 (by omega), Bool.false_or] at hacc
      refine ih (A*(x+1)) (Q*x) (x+2) ?_ hpw'.2 (by omega) ?_ hacc heq'
      · intro t ht
        have htp := hpr t (List.mem_cons_of_mem _ ht)
        have hxt := hpw'.1 t ht
        have hto := odd_of_prime99 htp.1 (by omega)
        refine ⟨htp.1, ?_⟩
        rcases hxo with ⟨u, hu⟩
        rcases hto with ⟨v, hv⟩
        omega
      · rw [List.prod_cons] at hlt
        calc 2641665*(Q*x)*(y :: z :: r).prod = 2641665*Q*(x*(y :: z :: r).prod) := by ring
          _ < _ := hlt

/-! ### Splitting the top two levels -/

def Cert (m A Q lo : ℕ) : Prop :=
  ∀ rs : List ℕ, rs.length = m → (∀ r ∈ rs, r.Prime ∧ lo ≤ r) → rs.Pairwise (· < ·) →
    2641665*Q*rs.prod < 10^21 → 172032*A*prodS rs ≠ 176111*Q*rs.prod + 1

lemma cert_of_walk {m A Q lo : ℕ} (h99 : 99 ≤ lo) (hw : walk m A Q lo = true) :
    Cert m A Q lo := by
  intro rs hl hp hpw hlt
  subst hl
  exact walk_ok rs A Q lo hp hpw h99 hlt hw

lemma cert_step {m A Q lo E : ℕ} (h99 : 99 ≤ lo) (hE0 : 0 < E) (hE : stopQ (m+1) A Q E = true)
    (h : ∀ x, lo ≤ x → x < E → x.Prime → Cert m (A*(x+1)) (Q*x) (x+2)) :
    Cert (m+1) A Q lo := by
  intro rs hl hp hpw hlt heq
  rcases rs with _ | ⟨x, rest⟩
  · simp at hl
  have hx := hp x (by simp)
  have hpw' := List.pairwise_cons.mp hpw
  have hall : ∀ t ∈ x :: rest, 0 < t := fun t ht => (hp t ht).1.pos
  by_cases hxE : x < E
  · have hxo := odd_of_prime99 hx.1 (by omega)
    refine h x hx.2 hxE hx.1 rest (by simpa using hl) ?_ hpw'.2 ?_ ?_
    · intro t ht
      have htp := hp t (List.mem_cons_of_mem _ ht)
      have hxt := hpw'.1 t ht
      have hto := odd_of_prime99 htp.1 (by omega)
      refine ⟨htp.1, ?_⟩
      rcases hxo with ⟨u, hu⟩
      rcases hto with ⟨v, hv⟩
      omega
    · rw [List.prod_cons] at hlt
      calc 2641665*(Q*x)*rest.prod = 2641665*Q*(x*rest.prod) := by ring
        _ < _ := hlt
    · rw [prodS_cons, List.prod_cons] at heq
      calc 172032*(A*(x+1))*prodS rest = 172032*A*((x+1)*prodS rest) := by ring
        _ = 176111*Q*(x*rest.prod) + 1 := heq
        _ = _ := by ring
  · have hge : ∀ t ∈ x :: rest, E ≤ t := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · omega
      · exact (by have := hpw'.1 t ht; omega)
    have := stopQ_false (x :: rest) hE0 hall hge hlt heq
    rw [hl] at this
    rw [this] at hE
    exact absurd hE (by decide)

def segRun (accept : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, i, hi => Nat.ble hi i || (accept i && segRun accept f (i+2) hi)

lemma seg_hit {acc : ℕ → Bool} {f lo hi x : ℕ} (h : segRun acc f lo hi = true)
    (h1 : lo ≤ x) (h2 : x < hi) (hpar : x % 2 = lo % 2) : acc x = true := by
  induction f generalizing lo with
  | zero => simp [segRun] at h
  | succ f ih =>
    rw [segRun, ble_false (by omega), Bool.false_or, Bool.and_eq_true] at h
    rcases h1.eq_or_lt with rfl | hlt
    · exact h.1
    · exact ih h.2 (by omega) (by omega)

lemma cert_seg {m A Q lo hi f : ℕ} (h99 : 99 ≤ lo) (hlo : lo % 2 = 1)
    (h : segRun (fun x => skip x || walk m (A*(x+1)) (Q*x) (x+2)) f lo hi = true) :
    ∀ x, lo ≤ x → x < hi → x.Prime → Cert m (A*(x+1)) (Q*x) (x+2) := by
  intro x h1 h2 hp
  have hxo := Nat.odd_iff.mp (odd_of_prime99 hp (by omega))
  have := seg_hit h h1 h2 (by omega)
  simp only [skip_false hp (by omega), Bool.false_or] at this
  exact cert_of_walk (by omega) this

lemma range_union {P : ℕ → Prop} {a b c : ℕ}
    (h1 : ∀ x, a ≤ x → x < b → x.Prime → P x) (h2 : ∀ x, b ≤ x → x < c → x.Prime → P x) :
    ∀ x, a ≤ x → x < c → x.Prime → P x := by
  intro x ha hc hp
  by_cases hb : x < b
  · exact h1 x ha hb hp
  · exact h2 x (by omega) hc hp

/-! ### Divisor sums -/

def sPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sPE p e + p ^ (e + 1)

lemma sPE_eq_sum (p e : ℕ) : sPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sPE]
  | succ e ih => rw [sPE, Finset.sum_range_succ, ih]

lemma sum_div_mul {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

lemma coprime_list {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun x => x.1 ^ x.2).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

lemma sum_div_list : ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, x.1.Prime) →
    l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod.divisors, d =
      (l.map fun (x : ℕ × ℕ) => sPE x.1 x.2).prod
  | [], _, _ => by simp
  | x :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : x.1.Prime := hprimes x (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl : ∀ y ∈ tl, y.1.Prime := fun y hy => hprimes y (List.mem_cons_of_mem _ hy)
    have hcop : Nat.Coprime (x.1 ^ x.2) (tl.map fun y => y.1 ^ y.2).prod :=
      (coprime_list hp fun y hy => ⟨htl y hy, hpw'.1 y hy⟩).pow_left x.2
    rw [sum_div_mul hcop, Nat.sum_divisors_prime_pow hp, ← sPE_eq_sum,
      sum_div_list tl htl hpw'.2]

/-! ### The step -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_101_0 : PLift (segRun (fun x => skip x || walk 4 (102*(x+1)) (101*x) (x+2)) 25 103 149 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_101_1 : PLift (segRun (fun x => skip x || walk 4 (102*(x+1)) (101*x) (x+2)) 6 149 157 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_101_2 : PLift (segRun (fun x => skip x || walk 4 (102*(x+1)) (101*x) (x+2)) 7 157 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_101_3 : PLift (segRun (fun x => skip x || walk 4 (102*(x+1)) (101*x) (x+2)) 8 167 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_101_4 : PLift (segRun (fun x => skip x || walk 4 (102*(x+1)) (101*x) (x+2)) 8 179 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_101_5 : PLift (segRun (fun x => skip x || walk 4 (102*(x+1)) (101*x) (x+2)) 5 191 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_101_6 : PLift (segRun (fun x => skip x || walk 4 (102*(x+1)) (101*x) (x+2)) 9 197 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_101_7 : PLift (segRun (fun x => skip x || walk 4 (102*(x+1)) (101*x) (x+2)) 11 211 229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_101_8 : PLift (segRun (fun x => skip x || walk 4 (102*(x+1)) (101*x) (x+2)) 13 229 251 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_101_9 : PLift (segRun (fun x => skip x || walk 4 (102*(x+1)) (101*x) (x+2)) 41 251 329 = true) := ⟨by decide +kernel⟩

theorem c5_101 : Cert 5 102 101 103 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 102 101 329 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_101_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_101_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_101_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_101_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_101_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_101_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_101_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_101_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_101_8.down)
    (cert_seg (by norm_num) (by norm_num) seg_101_9.down))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_103_0 : PLift (segRun (fun x => skip x || walk 4 (104*(x+1)) (103*x) (x+2)) 19 105 139 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_103_1 : PLift (segRun (fun x => skip x || walk 4 (104*(x+1)) (103*x) (x+2)) 11 139 157 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_103_2 : PLift (segRun (fun x => skip x || walk 4 (104*(x+1)) (103*x) (x+2)) 7 157 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_103_3 : PLift (segRun (fun x => skip x || walk 4 (104*(x+1)) (103*x) (x+2)) 8 167 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_103_4 : PLift (segRun (fun x => skip x || walk 4 (104*(x+1)) (103*x) (x+2)) 8 179 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_103_5 : PLift (segRun (fun x => skip x || walk 4 (104*(x+1)) (103*x) (x+2)) 5 191 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_103_6 : PLift (segRun (fun x => skip x || walk 4 (104*(x+1)) (103*x) (x+2)) 9 197 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_103_7 : PLift (segRun (fun x => skip x || walk 4 (104*(x+1)) (103*x) (x+2)) 11 211 229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_103_8 : PLift (segRun (fun x => skip x || walk 4 (104*(x+1)) (103*x) (x+2)) 13 229 251 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_103_9 : PLift (segRun (fun x => skip x || walk 4 (104*(x+1)) (103*x) (x+2)) 40 251 327 = true) := ⟨by decide +kernel⟩

theorem c5_103 : Cert 5 104 103 105 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 104 103 327 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_103_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_103_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_103_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_103_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_103_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_103_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_103_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_103_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_103_8.down)
    (cert_seg (by norm_num) (by norm_num) seg_103_9.down))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_0 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 17 109 139 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_1 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 8 139 151 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_2 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 8 151 163 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_3 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 7 163 173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_4 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 6 173 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_5 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 8 181 193 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_6 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 5 193 199 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_7 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 14 199 223 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_8 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 7 223 233 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_9 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 20 233 269 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_10 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 30 269 325 = true) := ⟨by decide +kernel⟩

theorem c5_107 : Cert 5 108 107 109 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 108 107 325 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_107_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_107_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_107_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_107_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_107_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_107_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_107_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_107_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_107_8.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_107_9.down)
    (cert_seg (by norm_num) (by norm_num) seg_107_10.down)))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_0 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 15 111 137 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_1 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 8 137 149 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_2 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 6 149 157 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_3 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 7 157 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_4 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 8 167 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_5 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 8 179 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_6 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 5 191 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_7 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 9 197 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_8 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 11 211 229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_9 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 13 229 251 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_10 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 38 251 323 = true) := ⟨by decide +kernel⟩

theorem c5_109 : Cert 5 110 109 111 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 110 109 323 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_109_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_109_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_109_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_109_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_109_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_109_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_109_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_109_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_109_8.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_109_9.down)
    (cert_seg (by norm_num) (by norm_num) seg_109_10.down)))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_0 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 13 115 137 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_1 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 8 137 149 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_2 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 6 149 157 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_3 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 5 157 163 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_4 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 4 163 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_5 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 5 167 173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_6 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 5 173 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_7 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 8 179 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_8 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 5 191 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_9 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 9 197 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_10 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 11 211 229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_11 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 16 229 257 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_12 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 34 257 321 = true) := ⟨by decide +kernel⟩

theorem c5_113 : Cert 5 114 113 115 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 114 113 321 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_8.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_9.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_10.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_11.down)
    (cert_seg (by norm_num) (by norm_num) seg_113_12.down)))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_0 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 6 129 137 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_1 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 3 137 139 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_2 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 7 139 149 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_3 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 3 149 151 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_4 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 5 151 157 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_5 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 5 157 163 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_6 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 4 163 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_7 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 5 167 173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_8 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 5 173 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_9 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 3 179 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_10 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 7 181 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_11 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 5 191 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_12 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 9 197 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_13 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 11 211 229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_14 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 22 229 269 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_15 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 24 269 313 = true) := ⟨by decide +kernel⟩

theorem c5_127 : Cert 5 128 127 129 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 128 127 313 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_8.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_9.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_10.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_11.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_12.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_13.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_14.down)
    (cert_seg (by norm_num) (by norm_num) seg_127_15.down))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_0 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 5 133 139 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_1 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 7 139 149 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_2 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 3 149 151 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_3 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 5 151 157 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_4 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 5 157 163 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_5 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 4 163 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_6 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 5 167 173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_7 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 5 173 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_8 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 3 179 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_9 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 7 181 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_10 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 5 191 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_11 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 9 197 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_12 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 11 211 229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_13 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 23 229 271 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_14 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 22 271 311 = true) := ⟨by decide +kernel⟩

theorem c5_131 : Cert 5 132 131 133 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 132 131 311 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_8.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_9.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_10.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_11.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_12.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_13.down)
    (cert_seg (by norm_num) (by norm_num) seg_131_14.down)))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_0 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 7 139 149 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_1 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 3 149 151 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_2 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 5 151 157 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_3 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 5 157 163 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_4 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 4 163 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_5 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 5 167 173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_6 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 5 173 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_7 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 3 179 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_8 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 7 181 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_9 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 5 191 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_10 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 9 197 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_11 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 11 211 229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_12 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 42 229 309 = true) := ⟨by decide +kernel⟩

theorem c5_137 : Cert 5 138 137 139 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 138 137 309 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_8.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_9.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_10.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_11.down)
    (cert_seg (by norm_num) (by norm_num) seg_137_12.down)))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_0 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 7 141 151 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_1 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 5 151 157 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_2 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 5 157 163 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_3 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 4 163 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_4 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 5 167 173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_5 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 5 173 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_6 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 3 179 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_7 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 7 181 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_8 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 5 191 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_9 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 9 197 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_10 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 11 211 229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_11 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 41 229 307 = true) := ⟨by decide +kernel⟩

theorem c5_139 : Cert 5 140 139 141 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 140 139 307 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_8.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_9.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_10.down)
    (cert_seg (by norm_num) (by norm_num) seg_139_11.down))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_0 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 5 151 157 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_1 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 5 157 163 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_2 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 4 163 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_3 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 5 167 173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_4 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 5 173 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_5 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 3 179 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_6 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 7 181 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_7 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 5 191 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_8 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 9 197 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_9 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 13 211 233 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_10 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 35 233 299 = true) := ⟨by decide +kernel⟩

theorem c5_149 : Cert 5 150 149 151 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 150 149 299 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_149_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_149_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_149_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_149_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_149_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_149_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_149_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_149_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_149_8.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_149_9.down)
    (cert_seg (by norm_num) (by norm_num) seg_149_10.down)))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_151_0 : PLift (segRun (fun x => skip x || walk 4 (152*(x+1)) (151*x) (x+2)) 7 153 163 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_151_1 : PLift (segRun (fun x => skip x || walk 4 (152*(x+1)) (151*x) (x+2)) 4 163 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_151_2 : PLift (segRun (fun x => skip x || walk 4 (152*(x+1)) (151*x) (x+2)) 5 167 173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_151_3 : PLift (segRun (fun x => skip x || walk 4 (152*(x+1)) (151*x) (x+2)) 5 173 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_151_4 : PLift (segRun (fun x => skip x || walk 4 (152*(x+1)) (151*x) (x+2)) 3 179 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_151_5 : PLift (segRun (fun x => skip x || walk 4 (152*(x+1)) (151*x) (x+2)) 7 181 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_151_6 : PLift (segRun (fun x => skip x || walk 4 (152*(x+1)) (151*x) (x+2)) 5 191 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_151_7 : PLift (segRun (fun x => skip x || walk 4 (152*(x+1)) (151*x) (x+2)) 9 197 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_151_8 : PLift (segRun (fun x => skip x || walk 4 (152*(x+1)) (151*x) (x+2)) 13 211 233 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_151_9 : PLift (segRun (fun x => skip x || walk 4 (152*(x+1)) (151*x) (x+2)) 34 233 297 = true) := ⟨by decide +kernel⟩

theorem c5_151 : Cert 5 152 151 153 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 152 151 297 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_151_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_151_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_151_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_151_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_151_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_151_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_151_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_151_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_151_8.down)
    (cert_seg (by norm_num) (by norm_num) seg_151_9.down))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_157_0 : PLift (segRun (fun x => skip x || walk 4 (158*(x+1)) (157*x) (x+2)) 6 159 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_157_1 : PLift (segRun (fun x => skip x || walk 4 (158*(x+1)) (157*x) (x+2)) 5 167 173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_157_2 : PLift (segRun (fun x => skip x || walk 4 (158*(x+1)) (157*x) (x+2)) 5 173 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_157_3 : PLift (segRun (fun x => skip x || walk 4 (158*(x+1)) (157*x) (x+2)) 3 179 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_157_4 : PLift (segRun (fun x => skip x || walk 4 (158*(x+1)) (157*x) (x+2)) 8 181 193 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_157_5 : PLift (segRun (fun x => skip x || walk 4 (158*(x+1)) (157*x) (x+2)) 5 193 199 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_157_6 : PLift (segRun (fun x => skip x || walk 4 (158*(x+1)) (157*x) (x+2)) 17 199 229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_157_7 : PLift (segRun (fun x => skip x || walk 4 (158*(x+1)) (157*x) (x+2)) 34 229 293 = true) := ⟨by decide +kernel⟩

theorem c5_157 : Cert 5 158 157 159 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 158 157 293 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_157_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_157_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_157_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_157_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_157_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_157_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_157_6.down)
    (cert_seg (by norm_num) (by norm_num) seg_157_7.down))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_163_0 : PLift (segRun (fun x => skip x || walk 4 (164*(x+1)) (163*x) (x+2)) 6 165 173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_163_1 : PLift (segRun (fun x => skip x || walk 4 (164*(x+1)) (163*x) (x+2)) 5 173 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_163_2 : PLift (segRun (fun x => skip x || walk 4 (164*(x+1)) (163*x) (x+2)) 3 179 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_163_3 : PLift (segRun (fun x => skip x || walk 4 (164*(x+1)) (163*x) (x+2)) 8 181 193 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_163_4 : PLift (segRun (fun x => skip x || walk 4 (164*(x+1)) (163*x) (x+2)) 5 193 199 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_163_5 : PLift (segRun (fun x => skip x || walk 4 (164*(x+1)) (163*x) (x+2)) 17 199 229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_163_6 : PLift (segRun (fun x => skip x || walk 4 (164*(x+1)) (163*x) (x+2)) 32 229 289 = true) := ⟨by decide +kernel⟩

theorem c5_163 : Cert 5 164 163 165 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 164 163 289 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_163_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_163_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_163_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_163_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_163_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_163_5.down)
    (cert_seg (by norm_num) (by norm_num) seg_163_6.down)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_167_0 : PLift (segRun (fun x => skip x || walk 4 (168*(x+1)) (167*x) (x+2)) 7 169 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_167_1 : PLift (segRun (fun x => skip x || walk 4 (168*(x+1)) (167*x) (x+2)) 3 179 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_167_2 : PLift (segRun (fun x => skip x || walk 4 (168*(x+1)) (167*x) (x+2)) 8 181 193 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_167_3 : PLift (segRun (fun x => skip x || walk 4 (168*(x+1)) (167*x) (x+2)) 5 193 199 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_167_4 : PLift (segRun (fun x => skip x || walk 4 (168*(x+1)) (167*x) (x+2)) 19 199 233 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_167_5 : PLift (segRun (fun x => skip x || walk 4 (168*(x+1)) (167*x) (x+2)) 29 233 287 = true) := ⟨by decide +kernel⟩

theorem c5_167 : Cert 5 168 167 169 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 168 167 287 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_167_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_167_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_167_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_167_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_167_4.down)
    (cert_seg (by norm_num) (by norm_num) seg_167_5.down))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_173_0 : PLift (segRun (fun x => skip x || walk 4 (174*(x+1)) (173*x) (x+2)) 5 175 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_173_1 : PLift (segRun (fun x => skip x || walk 4 (174*(x+1)) (173*x) (x+2)) 8 181 193 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_173_2 : PLift (segRun (fun x => skip x || walk 4 (174*(x+1)) (173*x) (x+2)) 11 193 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_173_3 : PLift (segRun (fun x => skip x || walk 4 (174*(x+1)) (173*x) (x+2)) 38 211 283 = true) := ⟨by decide +kernel⟩

theorem c5_173 : Cert 5 174 173 175 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 174 173 283 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_173_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_173_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_173_2.down)
    (cert_seg (by norm_num) (by norm_num) seg_173_3.down))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_179_0 : PLift (segRun (fun x => skip x || walk 4 (180*(x+1)) (179*x) (x+2)) 8 181 193 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_179_1 : PLift (segRun (fun x => skip x || walk 4 (180*(x+1)) (179*x) (x+2)) 11 193 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_179_2 : PLift (segRun (fun x => skip x || walk 4 (180*(x+1)) (179*x) (x+2)) 37 211 281 = true) := ⟨by decide +kernel⟩

theorem c5_179 : Cert 5 180 179 181 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 180 179 281 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_179_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_179_1.down)
    (cert_seg (by norm_num) (by norm_num) seg_179_2.down)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_181_0 : PLift (segRun (fun x => skip x || walk 4 (182*(x+1)) (181*x) (x+2)) 10 183 199 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_181_1 : PLift (segRun (fun x => skip x || walk 4 (182*(x+1)) (181*x) (x+2)) 42 199 279 = true) := ⟨by decide +kernel⟩

theorem c5_181 : Cert 5 182 181 183 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 182 181 279 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_181_0.down)
    (cert_seg (by norm_num) (by norm_num) seg_181_1.down))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_191_0 : PLift (segRun (fun x => skip x || walk 4 (192*(x+1)) (191*x) (x+2)) 19 193 227 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_191_1 : PLift (segRun (fun x => skip x || walk 4 (192*(x+1)) (191*x) (x+2)) 26 227 275 = true) := ⟨by decide +kernel⟩

theorem c5_191 : Cert 5 192 191 193 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 192 191 275 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_191_0.down)
    (cert_seg (by norm_num) (by norm_num) seg_191_1.down))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_193_0 : PLift (segRun (fun x => skip x || walk 4 (194*(x+1)) (193*x) (x+2)) 42 195 275 = true) := ⟨by decide +kernel⟩

theorem c5_193 : Cert 5 194 193 195 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 194 193 275 = true)
    (cert_seg (by norm_num) (by norm_num) seg_193_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_197_0 : PLift (segRun (fun x => skip x || walk 4 (198*(x+1)) (197*x) (x+2)) 39 199 273 = true) := ⟨by decide +kernel⟩

theorem c5_197 : Cert 5 198 197 199 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 198 197 273 = true)
    (cert_seg (by norm_num) (by norm_num) seg_197_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_199_0 : PLift (segRun (fun x => skip x || walk 4 (200*(x+1)) (199*x) (x+2)) 37 201 271 = true) := ⟨by decide +kernel⟩

theorem c5_199 : Cert 5 200 199 201 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 200 199 271 = true)
    (cert_seg (by norm_num) (by norm_num) seg_199_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_211_0 : PLift (segRun (fun x => skip x || walk 4 (212*(x+1)) (211*x) (x+2)) 29 213 267 = true) := ⟨by decide +kernel⟩

theorem c5_211 : Cert 5 212 211 213 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 212 211 267 = true)
    (cert_seg (by norm_num) (by norm_num) seg_211_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_223_0 : PLift (segRun (fun x => skip x || walk 4 (224*(x+1)) (223*x) (x+2)) 22 225 265 = true) := ⟨by decide +kernel⟩

theorem c5_223 : Cert 5 224 223 225 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 224 223 265 = true)
    (cert_seg (by norm_num) (by norm_num) seg_223_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_227_0 : PLift (segRun (fun x => skip x || walk 4 (228*(x+1)) (227*x) (x+2)) 19 229 263 = true) := ⟨by decide +kernel⟩

theorem c5_227 : Cert 5 228 227 229 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 228 227 263 = true)
    (cert_seg (by norm_num) (by norm_num) seg_227_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_229_0 : PLift (segRun (fun x => skip x || walk 4 (230*(x+1)) (229*x) (x+2)) 18 231 263 = true) := ⟨by decide +kernel⟩

theorem c5_229 : Cert 5 230 229 231 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 230 229 263 = true)
    (cert_seg (by norm_num) (by norm_num) seg_229_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_233_0 : PLift (segRun (fun x => skip x || walk 4 (234*(x+1)) (233*x) (x+2)) 15 235 261 = true) := ⟨by decide +kernel⟩

theorem c5_233 : Cert 5 234 233 235 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 234 233 261 = true)
    (cert_seg (by norm_num) (by norm_num) seg_233_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_239_0 : PLift (segRun (fun x => skip x || walk 4 (240*(x+1)) (239*x) (x+2)) 12 241 261 = true) := ⟨by decide +kernel⟩

theorem c5_239 : Cert 5 240 239 241 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 240 239 261 = true)
    (cert_seg (by norm_num) (by norm_num) seg_239_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_241_0 : PLift (segRun (fun x => skip x || walk 4 (242*(x+1)) (241*x) (x+2)) 10 243 259 = true) := ⟨by decide +kernel⟩

theorem c5_241 : Cert 5 242 241 243 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 242 241 259 = true)
    (cert_seg (by norm_num) (by norm_num) seg_241_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_251_0 : PLift (segRun (fun x => skip x || walk 4 (252*(x+1)) (251*x) (x+2)) 4 253 257 = true) := ⟨by decide +kernel⟩

theorem c5_251 : Cert 5 252 251 253 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 252 251 257 = true)
    (cert_seg (by norm_num) (by norm_num) seg_251_0.down)

theorem top5 : ∀ x, 99 ≤ x → x < 257 → x.Prime → Cert 5 (1*(x+1)) (1*x) (x+2) := by
  intro x h1 h2 hp
  interval_cases x
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_101
  · exact absurd hp (by norm_num)
  · exact c5_103
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_107
  · exact absurd hp (by norm_num)
  · exact c5_109
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_113
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_127
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_131
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_137
  · exact absurd hp (by norm_num)
  · exact c5_139
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_149
  · exact absurd hp (by norm_num)
  · exact c5_151
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_157
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_163
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_167
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_173
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_179
  · exact absurd hp (by norm_num)
  · exact c5_181
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_191
  · exact absurd hp (by norm_num)
  · exact c5_193
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_197
  · exact absurd hp (by norm_num)
  · exact c5_199
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_211
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_223
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_227
  · exact absurd hp (by norm_num)
  · exact c5_229
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_233
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_239
  · exact absurd hp (by norm_num)
  · exact c5_241
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_251
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

theorem cert6 : Cert 6 1 1 99 :=
  cert_step (m := 5) (by norm_num) (by norm_num) (by decide +kernel : stopQ 6 1 1 257 = true) top5

theorem h1_proof : ∀ ys : List (ℕ × ℕ), ys.length = 6 →
    (∀ y ∈ ys, y.1.Prime ∧ 99 ≤ y.1 ∧ y.2 = 1) →
    ys.Pairwise (fun x y => x.1 < y.1) →
    2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod < 10 ^ 21 →
    ∑ d ∈ (2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod).divisors, d ≠
      2 * (2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod) + 30 := by
  intro ys hlen hys hpw hlt
  have hbase_pp : (([(3,1),(5,1),(13,1),(19,1),(23,1),(31,1)] : List (ℕ × ℕ)).map
      fun x => x.1 ^ x.2).prod = 2641665 := by decide
  have hbase_ps : (([(3,1),(5,1),(13,1),(19,1),(23,1),(31,1)] : List (ℕ × ℕ)).map
      fun x => sPE x.1 x.2).prod = 5160960 := by decide
  have hprimes : ∀ x ∈ ([(3,1),(5,1),(13,1),(19,1),(23,1),(31,1)] : List (ℕ × ℕ)) ++ ys,
      x.1.Prime := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact (hys x hx).1
  have hpair : (([(3,1),(5,1),(13,1),(19,1),(23,1),(31,1)] : List (ℕ × ℕ)) ++ ys).Pairwise
      (fun x y => x.1 < y.1) := by
    refine List.pairwise_append.2 ⟨by decide, hpw, ?_⟩
    intro a ha b hb
    have hb99 := (hys b hb).2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  have key : ∑ d ∈ (2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod).divisors, d =
      5160960 * (ys.map fun x => sPE x.1 x.2).prod := by
    have := sum_div_list _ hprimes hpair
    rw [List.map_append, List.prod_append, hbase_pp, List.map_append, List.prod_append,
      hbase_ps] at this
    exact this
  have hP : (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod = (ys.map Prod.fst).prod := by
    congr 1
    apply List.map_congr_left
    intro x hx
    rw [(hys x hx).2.2, pow_one]
  have hS : (ys.map fun x => sPE x.1 x.2).prod = prodS (ys.map Prod.fst) := by
    rw [prodS, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x hx
    rw [(hys x hx).2.2]
    simp [sPE, add_comm]
  rw [key, hS, hP]
  rw [hP] at hlt
  intro hcon
  have heq : 172032*1*prodS (ys.map Prod.fst) = 176111*1*(ys.map Prod.fst).prod + 1 := by
    omega
  refine cert6 (ys.map Prod.fst) (by rw [List.length_map, hlen]) ?_ (List.pairwise_map.2 hpw)
    (by simpa using hlt) heq
  intro r hr
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
  exact ⟨(hys y hy).1, (hys y hy).2.1⟩

end E470H1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro ys hlen hys hpw hlt
  exact E470H1.h1_proof ys hlen
    (fun y hy => ⟨(hys y hy).1, le_trans (by norm_num) (hys y hy).2.1, (hys y hy).2.2⟩) hpw hlt
