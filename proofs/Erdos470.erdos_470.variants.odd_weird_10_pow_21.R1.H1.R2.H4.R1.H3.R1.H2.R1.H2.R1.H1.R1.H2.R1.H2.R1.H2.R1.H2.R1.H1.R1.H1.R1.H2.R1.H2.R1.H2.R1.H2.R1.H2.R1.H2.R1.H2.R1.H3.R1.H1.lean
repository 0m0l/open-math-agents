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
theorem top5 : ∀ x, 121 ≤ x → x < 257 → x.Prime → Cert 5 (1*(x+1)) (1*x) (x+2) := by
  intro x h1 h2 hp
  interval_cases x <;> norm_num at hp <;>
    exact cert_step (E := 330) (by norm_num) (by norm_num) (by decide +kernel) fun y h1 h2 hp => by
      interval_cases y <;> norm_num at hp <;> exact cert_of_walk (by norm_num) (by decide +kernel)

end E470H1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro ys hlen hys hpw hlt
  have hbase_pp : (([(3,1),(5,1),(13,1),(19,1),(23,1),(31,1)] : List (ℕ × ℕ)).map
      fun x => x.1 ^ x.2).prod = 2641665 := by decide
  have hbase_ps : (([(3,1),(5,1),(13,1),(19,1),(23,1),(31,1)] : List (ℕ × ℕ)).map
      fun x => E470H1.sPE x.1 x.2).prod = 5160960 := by decide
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
      5160960 * (ys.map fun x => E470H1.sPE x.1 x.2).prod := by
    have := E470H1.sum_div_list _ hprimes hpair
    rw [List.map_append, List.prod_append, hbase_pp, List.map_append, List.prod_append,
      hbase_ps] at this
    exact this
  have hP : (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod = (ys.map Prod.fst).prod := by
    congr 1
    apply List.map_congr_left
    intro x hx
    rw [(hys x hx).2.2, pow_one]
  have hS : (ys.map fun x => E470H1.sPE x.1 x.2).prod = E470H1.prodS (ys.map Prod.fst) := by
    rw [E470H1.prodS, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x hx
    rw [(hys x hx).2.2]
    simp [E470H1.sPE, add_comm]
  rw [key, hS, hP]
  rw [hP] at hlt
  intro hcon
  have heq : 172032*1*E470H1.prodS (ys.map Prod.fst) = 176111*1*(ys.map Prod.fst).prod + 1 := by
    omega
  refine E470H1.cert_step (m := 5) (by norm_num) (by norm_num)
    (by decide +kernel : E470H1.stopQ 6 1 1 257 = true) E470H1.top5 (ys.map Prod.fst) (by rw [List.length_map, hlen]) ?_ (List.pairwise_map.2 hpw)
    (by simpa using hlt) heq
  intro r hr
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
  exact ⟨(hys y hy).1, (hys y hy).2.1⟩

