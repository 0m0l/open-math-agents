import OMAReductions.R_oeis_a069837_R1_H2_R1

-- Step oeis-a069837.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a069837.R1.H2.R1
-- Credit: @58trgrgy2s-oss
-- Pocklington/digit-check framework adapted from the accepted proof of oeis-a069837.R1.H1 (credit @vadimloginov).
-- For 101 <= n <= 128: N = A*10^g + B with A + B = 77...78, so the repunit R_g divides N - 1;
-- its certified prime factors give a Pocklington certificate (F^2 > N).

namespace OMA.P_a069837_H1

/-- Modular exponentiation by repeated squaring, structurally recursive on a fuel argument. -/
def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, b, e, acc =>
    bif e == 0 then acc else pm m f (b * b % m) (e / 2) (bif e % 2 == 1 then acc * b % m else acc)

lemma pm_spec (m : ℕ) : ∀ f b e acc, e < 2 ^ f → pm m f b e acc ≡ acc * b ^ e [MOD m] := by
  intro f
  induction f with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this
    simp [pm, Nat.ModEq]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0
      simp [pm, Nat.ModEq]
    · have hlt : e / 2 < 2 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        rw [pow_succ] at he
        exact he
      have hrec := ih (b * b % m) (e / 2) (bif e % 2 == 1 then acc * b % m else acc) hlt
      have hstep : pm m (f + 1) b e acc
          = pm m f (b * b % m) (e / 2) (bif e % 2 == 1 then acc * b % m else acc) := by
        have hb : (e == 0) = false := by simpa using h0
        show (bif e == 0 then acc else _) = _
        rw [hb]; rfl
      rw [hstep]
      refine hrec.trans ?_
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      have hsplit : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [hsplit]
      rcases Nat.mod_two_eq_zero_or_one e with h | h
      · simp only [h, pow_zero, mul_one]
        have : ((0 : ℕ) == 1) = false := rfl
        simp only [this, cond_false]
        exact hsq.mul_left _
      · simp only [h, pow_one]
        have : ((1 : ℕ) == 1) = true := rfl
        simp only [this, cond_true]
        calc acc * b % m * (b * b % m) ^ (e / 2)
            ≡ acc * b * (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).mul hsq
          _ = acc * ((b * b) ^ (e / 2) * b) := by ring

lemma order_step {r : ℕ} [Fact r.Prime] (a : ZMod r) {n q k : ℕ} (hq : q.Prime)
    (h1 : a ^ n = 1) (h2 : a ^ (n / q) ≠ 1) (hk : q ^ k ∣ n) : q ^ k ∣ r - 1 := by
  have hd : orderOf a ∣ n := orderOf_dvd_of_pow_eq_one h1
  obtain ⟨m, hm⟩ := hd
  have hqm : ¬ q ∣ m := by
    rintro ⟨m', rfl⟩
    apply h2
    have : n / q = orderOf a * m' := by
      rw [hm, ← mul_assoc, mul_comm (orderOf a) q, mul_assoc]
      exact Nat.mul_div_cancel_left _ hq.pos
    rw [this, pow_mul, pow_orderOf_eq_one, one_pow]
  have hco : Nat.Coprime (q ^ k) m := Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hq).2 hqm)
  have hdo : q ^ k ∣ orderOf a := hco.dvd_of_dvd_mul_right (hm ▸ hk)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at h2
    · rw [zero_pow (by omega)] at h1
      exact zero_ne_one h1
  exact hdo.trans (ZMod.orderOf_dvd_card_sub_one ha0)

/-- Pocklington criterion. -/
theorem pock (N F : ℕ) (hN : 1 < N) (hF : F ∣ N - 1) (hlt : N < F * F)
    (hw : ∀ q, q.Prime → q ∣ F → ∃ a y : ℕ, a ^ (N - 1) ≡ 1 [MOD N] ∧
      y ≡ a ^ ((N - 1) / q) [MOD N] ∧ Nat.gcd (y + (N - 1)) N = 1) : N.Prime := by
  by_contra hnp
  have hr : (N.minFac).Prime := Nat.minFac_prime (by omega)
  have hrN : N.minFac ∣ N := Nat.minFac_dvd N
  have hsq : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
  set r := N.minFac with hrdef
  have : Fact r.Prime := ⟨hr⟩
  have hFr : F ∣ r - 1 := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0; simp
    have hpF : p ∣ F := (dvd_pow_self p (by omega)).trans hpk
    obtain ⟨a, y, h1, h2, h3⟩ := hw p hp hpF
    have e1 : ((a : ZMod r)) ^ (N - 1) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (h1.of_dvd hrN)
      simpa using this
    have e2 : ((a : ZMod r)) ^ ((N - 1) / p) ≠ 1 := by
      intro hc
      have hy : ((y : ℕ) : ZMod r) = 1 := by
        have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (h2.of_dvd hrN)
        simpa [hc] using this
      have hN0 : ((N : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hrN
      have hz : ((y + (N - 1) : ℕ) : ZMod r) = 0 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega), hy, hN0]
        simp
      have hdv : r ∣ y + (N - 1) := (ZMod.natCast_eq_zero_iff _ _).1 hz
      have : r ∣ 1 := h3 ▸ Nat.dvd_gcd hdv hrN
      exact hr.one_lt.ne' (Nat.dvd_one.1 this)
    exact order_step _ hp e1 e2 (hpk.trans hF)
  have hr1 : 0 < r - 1 := by have := hr.two_le; omega
  have hle : F ≤ r - 1 := Nat.le_of_dvd hr1 hFr
  have : F * F < r * r := Nat.mul_lt_mul'' (by omega) (by omega)
  nlinarith [hsq]

/-- Certificate check: entries are `(q, e, a)`; the factored part is `F = ∏ q ^ e`. -/
def chk (N : ℕ) (ws : List (ℕ × ℕ × ℕ)) : Bool :=
  decide (1 < N) && decide (N < 2 ^ 430) &&
    ((N - 1) % (ws.map fun w => w.1 ^ w.2.1).prod == 0) &&
    decide (N < (ws.map fun w => w.1 ^ w.2.1).prod * (ws.map fun w => w.1 ^ w.2.1).prod) &&
    ws.all fun w => (pm N 430 w.2.2 (N - 1) 1 == 1) &&
      (Nat.gcd (pm N 430 w.2.2 ((N - 1) / w.1) 1 + (N - 1)) N == 1)

theorem chk_prime (N : ℕ) (ws : List (ℕ × ℕ × ℕ)) (h : chk N ws = true)
    (hp : ∀ w ∈ ws, w.1.Prime) : N.Prime := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hN, hb⟩, hF⟩, hlt⟩, hall⟩ := h
  refine pock N _ hN (Nat.dvd_of_mod_eq_zero hF) hlt ?_
  intro q hq hqF
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 hqF
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
  have hqw : q = w.1 := (Nat.prime_dvd_prime_iff_eq hq (hp w hw)).1 (hq.dvd_of_dvd_pow hqx)
  subst hqw
  obtain ⟨c1, c2⟩ := hall w hw
  have hlt1 : N - 1 < 2 ^ 430 := by omega
  have hlt2 : (N - 1) / w.1 < 2 ^ 430 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt1
  refine ⟨w.2.2, pm N 430 w.2.2 ((N - 1) / w.1) 1, ?_, ?_, ?_⟩
  · have := pm_spec N 430 w.2.2 (N - 1) 1 hlt1
    rw [c1, one_mul] at this
    exact this.symm
  · have := pm_spec N 430 w.2.2 ((N - 1) / w.1) 1 hlt2
    rw [one_mul] at this
    exact this
  · exact c2

/-- Decimal digits, structurally recursive on fuel. -/
def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => bif n == 0 then [] else (n % 10) :: dg f (n / 10)

lemma dg_eq : ∀ f n, n < 10 ^ f → dg f n = Nat.digits 10 n := by
  intro f
  induction f with
  | zero => intro n hn; have : n = 0 := by simpa using hn
            subst this; simp [dg]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp [dg]
    · have hlt : n / 10 < 10 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hn; exact hn
      rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0), ← ih _ hlt]
      have hb : (n == 0) = false := by simpa using h0
      show (bif n == 0 then [] else _) = _
      rw [hb]; rfl

def good (n p : ℕ) : Bool :=
  decide (p < 10 ^ 129) && ((dg 129 p).length == n) &&
    (dg 129 p).all fun d => d == 2 || d == 3 || d == 5 || d == 7

lemma fin (n p : ℕ) (hp : p.Prime) (h : good n p = true) :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
      ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨hlt, hlen⟩, hall⟩ := h
  rw [dg_eq 129 p hlt] at hlen hall
  exact ⟨p, hp, hlen, fun d hd => by simpa [or_assoc] using hall d hd⟩


theorem pr0 : Nat.Prime 11 := by norm_num
theorem pr1 : Nat.Prime 53 := by norm_num
theorem pr2 : Nat.Prime 79 := by norm_num
theorem pr3 : Nat.Prime 101 := by norm_num
theorem pr4 : Nat.Prime 521 := by norm_num
theorem pr5 : Nat.Prime 859 := by norm_num
theorem pr6 : Nat.Prime 2 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr8 : Nat.Prime 13 := by norm_num
theorem pr9 : Nat.Prime 3 := by norm_num
theorem pr10 : Nat.Prime 104149 :=
  chk_prime _ [(2, 2, 2), (3, 2, 3), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [pr6, pr9, pr0])
theorem pr11 : Nat.Prime 265371653 :=
  chk_prime _ [(2, 2, 2), (7, 2, 2), (13, 1, 2), (104149, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [pr6, pr7, pr8, pr10])
theorem pr12 : Nat.Prime 919 := by norm_num
theorem pr13 : Nat.Prime 1058313049 :=
  chk_prime _ [(2, 3, 7), (3, 1, 2), (13, 1, 2), (919, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr8, pr12])
theorem pr14 : Nat.Prime 5 := by norm_num
theorem pr15 : Nat.Prime 1220347 :=
  chk_prime _ [(2, 1, 2), (3, 9, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr6, pr9])
theorem pr16 : Nat.Prime 34169717 :=
  chk_prime _ [(2, 2, 2), (7, 1, 2), (1220347, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [pr6, pr7, pr15])
theorem pr17 : Nat.Prime 61 := by norm_num
theorem pr18 : Nat.Prime 173 := by norm_num
theorem pr19 : Nat.Prime 11261 := by norm_num
theorem pr20 : Nat.Prime 563051 :=
  chk_prime _ [(2, 1, 2), (5, 2, 3), (11261, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [pr6, pr14, pr19])
theorem pr21 : Nat.Prime 213907579309 :=
  chk_prime _ [(2, 2, 2), (3, 2, 2), (61, 1, 2), (173, 1, 2), (563051, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr17, pr18, pr20])
theorem pr22 : Nat.Prime 1900381976777332243781 :=
  chk_prime _ [(2, 2, 2), (5, 1, 2), (13, 1, 2), (34169717, 1, 2), (213907579309, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [pr6, pr14, pr8, pr16, pr21])
theorem pr23 : Nat.Prime 22225225222252555522555552552522225222252522225257775555255255552522225522222522525555255552525555253 :=
  chk_prime _ [(11, 1, 2), (53, 1, 2), (79, 1, 2), (101, 1, 2), (521, 1, 2), (859, 1, 2), (265371653, 1, 2), (1058313049, 1, 2), (1900381976777332243781, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr0, pr1, pr2, pr3, pr4, pr5, pr11, pr13, pr22])
theorem pr24 : Nat.Prime 19 := by norm_num
theorem pr25 : Nat.Prime 37 := by norm_num
theorem pr26 : Nat.Prime 757 := by norm_num
theorem pr27 : Nat.Prime 52579 := by norm_num
theorem pr28 : Nat.Prime 333667 :=
  chk_prime _ [(2, 1, 2), (3, 3, 2), (37, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [pr6, pr9, pr25])
theorem pr29 : Nat.Prime 131 := by norm_num
theorem pr30 : Nat.Prime 70541929 :=
  chk_prime _ [(2, 3, 7), (3, 5, 7), (131, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [pr6, pr9, pr29])
theorem pr31 : Nat.Prime 14175966169 :=
  chk_prime _ [(2, 3, 11), (3, 4, 2), (7, 2, 2), (13, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr7, pr8])
theorem pr32 : Nat.Prime 31249 := by norm_num
theorem pr33 : Nat.Prime 186391 :=
  chk_prime _ [(2, 1, 3), (3, 2, 2), (5, 1, 2), (19, 1, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr14, pr24])
theorem pr34 : Nat.Prime 52189481 :=
  chk_prime _ [(2, 3, 3), (5, 1, 2), (7, 1, 3), (186391, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [pr6, pr14, pr7, pr33])
theorem pr35 : Nat.Prime 440334654777631 :=
  chk_prime _ [(2, 1, 3), (3, 3, 5), (5, 1, 2), (31249, 1, 2), (52189481, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr14, pr32, pr34])
theorem pr36 : Nat.Prime 552225525525525555525252225555555555525255222225777777225552252252252222252525552222222222252522555553 :=
  chk_prime _ [(3, 3, 2), (7, 1, 2), (11, 1, 2), (13, 1, 2), (19, 1, 2), (37, 1, 2), (757, 1, 2), (52579, 1, 2), (333667, 1, 2), (70541929, 1, 2), (14175966169, 1, 2), (440334654777631, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr9, pr7, pr0, pr8, pr24, pr25, pr26, pr27, pr28, pr30, pr31, pr35])
theorem pr37 : Nat.Prime 5525552552225252525525252225222225525222225555555777772252225225552525252252525552555552252555552222223 :=
  chk_prime _ [(3, 3, 2), (7, 1, 2), (11, 1, 2), (13, 1, 2), (19, 1, 2), (37, 1, 2), (757, 1, 2), (52579, 1, 2), (333667, 1, 2), (70541929, 1, 2), (14175966169, 1, 2), (440334654777631, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr9, pr7, pr0, pr8, pr24, pr25, pr26, pr27, pr28, pr30, pr31, pr35])
theorem pr38 : Nat.Prime 25252225552222225522525555555252552555225252255255777752525552225555552255252222222525225222552525522523 :=
  chk_prime _ [(3, 3, 3), (7, 1, 2), (11, 1, 2), (13, 1, 2), (19, 1, 2), (37, 1, 2), (757, 1, 2), (52579, 1, 2), (333667, 1, 2), (70541929, 1, 2), (14175966169, 1, 2), (440334654777631, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr9, pr7, pr0, pr8, pr24, pr25, pr26, pr27, pr28, pr30, pr31, pr35])
theorem pr39 : Nat.Prime 555222255555255225522552555222552222552225525225225777222555522222522552255225222555225555225552252552553 :=
  chk_prime _ [(3, 3, 3), (7, 1, 2), (11, 1, 2), (13, 1, 2), (19, 1, 2), (37, 1, 2), (757, 1, 2), (52579, 1, 2), (333667, 1, 2), (70541929, 1, 2), (14175966169, 1, 2), (440334654777631, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr9, pr7, pr0, pr8, pr24, pr25, pr26, pr27, pr28, pr30, pr31, pr35])
theorem pr40 : Nat.Prime 41 := by norm_num
theorem pr41 : Nat.Prime 271 := by norm_num
theorem pr42 : Nat.Prime 1321 := by norm_num
theorem pr43 : Nat.Prime 21649 := by norm_num
theorem pr44 : Nat.Prime 62921 := by norm_num
theorem pr45 : Nat.Prime 513239 :=
  chk_prime _ [(2, 1, 11), (11, 1, 2), (41, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [pr6, pr0, pr40])
theorem pr46 : Nat.Prime 9829 := by norm_num
theorem pr47 : Nat.Prime 83251631 :=
  chk_prime _ [(2, 1, 7), (5, 1, 2), (7, 1, 2), (11, 2, 2), (9829, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [pr6, pr14, pr7, pr0, pr46])
theorem pr48 : Nat.Prime 7321 := by norm_num
theorem pr49 : Nat.Prime 131779 :=
  chk_prime _ [(2, 1, 2), (3, 2, 2), (7321, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [pr6, pr9, pr48])
theorem pr50 : Nat.Prime 29 := by norm_num
theorem pr51 : Nat.Prime 3730619 :=
  chk_prime _ [(2, 1, 2), (29, 1, 3), (131, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [pr6, pr50, pr29])
theorem pr52 : Nat.Prime 1300635692678058358830121 :=
  chk_prime _ [(2, 3, 19), (3, 3, 2), (5, 1, 3), (11, 1, 2), (131779, 1, 2), (3730619, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr14, pr0, pr49, pr51])
theorem pr53 : Nat.Prime 5222555252255222222225225522552522225555225252255257777255522252552255555555255225522525555222255252552253 :=
  chk_prime _ [(41, 1, 2), (271, 1, 2), (1321, 1, 2), (21649, 1, 2), (62921, 1, 2), (513239, 1, 2), (83251631, 1, 2), (1300635692678058358830121, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr40, pr41, pr42, pr43, pr44, pr45, pr47, pr52])
theorem pr54 : Nat.Prime 25522222555222555522255222252222225222225255552252557775225555522255522225552255552555555255555252222552523 :=
  chk_prime _ [(41, 1, 2), (271, 1, 2), (1321, 1, 2), (21649, 1, 2), (62921, 1, 2), (513239, 1, 2), (83251631, 1, 2), (1300635692678058358830121, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr40, pr41, pr42, pr43, pr44, pr45, pr47, pr52])
theorem pr55 : Nat.Prime 21319 := by norm_num
theorem pr56 : Nat.Prime 18859 := by norm_num
theorem pr57 : Nat.Prime 10749631 :=
  chk_prime _ [(2, 1, 3), (3, 1, 3), (5, 1, 2), (19, 1, 2), (18859, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr14, pr24, pr56])
theorem pr58 : Nat.Prime 1111111111111111111 :=
  chk_prime _ [(2, 1, 3), (3, 2, 3), (5, 1, 2), (7, 1, 2), (11, 1, 2), (13, 1, 2), (19, 1, 2), (37, 1, 2), (52579, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr14, pr7, pr0, pr8, pr24, pr25, pr27])
theorem pr59 : Nat.Prime 44939 := by norm_num
theorem pr60 : Nat.Prime 122251 :=
  chk_prime _ [(2, 1, 2), (3, 1, 2), (5, 3, 3)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [pr6, pr9, pr14])
theorem pr61 : Nat.Prime 127 := by norm_num
theorem pr62 : Nat.Prime 131501 :=
  chk_prime _ [(2, 2, 2), (5, 3, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr6, pr14])
theorem pr63 : Nat.Prime 2367019 :=
  chk_prime _ [(2, 1, 2), (3, 2, 3), (131501, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [pr6, pr9, pr62])
theorem pr64 : Nat.Prime 69741847817 :=
  chk_prime _ [(2, 3, 3), (29, 1, 2), (127, 1, 2), (2367019, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [pr6, pr50, pr61, pr63])
theorem pr65 : Nat.Prime 255780319124282011 :=
  chk_prime _ [(2, 1, 2), (3, 1, 2), (5, 1, 2), (122251, 1, 2), (69741847817, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr14, pr60, pr64])
theorem pr66 : Nat.Prime 3931123022305129377976519 :=
  chk_prime _ [(2, 1, 3), (3, 2, 2), (19, 1, 2), (44939, 1, 2), (255780319124282011, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr24, pr59, pr65])
theorem pr67 : Nat.Prime 525522225552522525255222255225255252222222552552255777777252255552225255252522555522552522525555555225225523 :=
  chk_prime _ [(3, 1, 2), (37, 1, 2), (21319, 1, 2), (10749631, 1, 2), (1111111111111111111, 1, 2), (3931123022305129377976519, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr9, pr25, pr55, pr57, pr58, pr66])
theorem pr68 : Nat.Prime 2225255555552555255222252255252222225225255225225225777775552522222225222522555525522525555552552522552552553 :=
  chk_prime _ [(3, 1, 2), (37, 1, 2), (21319, 1, 2), (10749631, 1, 2), (1111111111111111111, 1, 2), (3931123022305129377976519, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr9, pr25, pr55, pr57, pr58, pr66])
theorem pr69 : Nat.Prime 52255255225222252525255552222225222255525555522552225777725522522552555525252522225555552555522252222255225553 :=
  chk_prime _ [(3, 1, 2), (37, 1, 2), (21319, 1, 2), (10749631, 1, 2), (1111111111111111111, 1, 2), (3931123022305129377976519, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr9, pr25, pr55, pr57, pr58, pr66])
theorem pr70 : Nat.Prime 252555552522255555522252552522552522555555555555555555777525222225255522222255525225255225255222222222222222223 :=
  chk_prime _ [(3, 1, 2), (37, 1, 2), (21319, 1, 2), (10749631, 1, 2), (1111111111111111111, 1, 2), (3931123022305129377976519, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr9, pr25, pr55, pr57, pr58, pr66])
theorem pr71 : Nat.Prime 59 := by norm_num
theorem pr72 : Nat.Prime 3191 := by norm_num
theorem pr73 : Nat.Prime 16763 := by norm_num
theorem pr74 : Nat.Prime 43037 := by norm_num
theorem pr75 : Nat.Prime 62003 := by norm_num
theorem pr76 : Nat.Prime 25867 := by norm_num
theorem pr77 : Nat.Prime 77843839397 :=
  chk_prime _ [(2, 2, 2), (29, 1, 2), (25867, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [pr6, pr50, pr76])
theorem pr78 : Nat.Prime 31 := by norm_num
theorem pr79 : Nat.Prime 191 := by norm_num
theorem pr80 : Nat.Prime 139 := by norm_num
theorem pr81 : Nat.Prime 13147 := by norm_num
theorem pr82 : Nat.Prime 2208697 :=
  chk_prime _ [(2, 3, 5), (3, 1, 2), (7, 1, 2), (13147, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr7, pr81])
theorem pr83 : Nat.Prime 3684106597 :=
  chk_prime _ [(2, 2, 2), (3, 1, 2), (139, 1, 2), (2208697, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr80, pr82])
theorem pr84 : Nat.Prime 1557912893099779 :=
  chk_prime _ [(2, 1, 2), (3, 3, 2), (41, 1, 2), (191, 1, 3), (3684106597, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr40, pr79, pr83])
theorem pr85 : Nat.Prime 21424249851315706031869 :=
  chk_prime _ [(2, 2, 2), (3, 2, 2), (7, 1, 2), (11, 3, 2), (41, 1, 2), (1557912893099779, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr7, pr0, pr40, pr84])
theorem pr86 : Nat.Prime 154083204930662557781201849 :=
  chk_prime _ [(2, 3, 3), (29, 1, 2), (31, 1, 2), (21424249851315706031869, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [pr6, pr50, pr78, pr85])
theorem pr87 : Nat.Prime 5522255525252552552525525525255555222252222225252552557777225552225252522522525225225252222255552555555252522523 :=
  chk_prime _ [(11, 1, 3), (59, 1, 2), (3191, 1, 2), (16763, 1, 2), (43037, 1, 2), (62003, 1, 2), (77843839397, 1, 2), (154083204930662557781201849, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr0, pr71, pr72, pr73, pr74, pr75, pr77, pr86])
theorem pr88 : Nat.Prime 55252552555525222222225552525255525525555525552255225557772252522522225255555555222525252225225222225222552255223 :=
  chk_prime _ [(11, 1, 2), (59, 1, 2), (3191, 1, 2), (16763, 1, 2), (43037, 1, 2), (62003, 1, 2), (77843839397, 1, 2), (154083204930662557781201849, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr0, pr71, pr72, pr73, pr74, pr75, pr77, pr86])
theorem pr89 : Nat.Prime 211 := by norm_num
theorem pr90 : Nat.Prime 241 := by norm_num
theorem pr91 : Nat.Prime 2161 := by norm_num
theorem pr92 : Nat.Prime 3541 := by norm_num
theorem pr93 : Nat.Prime 9091 := by norm_num
theorem pr94 : Nat.Prime 9901 := by norm_num
theorem pr95 : Nat.Prime 27961 := by norm_num
theorem pr96 : Nat.Prime 12109 := by norm_num
theorem pr97 : Nat.Prime 2906161 :=
  chk_prime _ [(2, 4, 7), (3, 1, 2), (5, 1, 2), (12109, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr14, pr96])
theorem pr98 : Nat.Prime 13963 := by norm_num
theorem pr99 : Nat.Prime 4188901 :=
  chk_prime _ [(2, 2, 2), (3, 1, 2), (5, 2, 2), (13963, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr14, pr98])
theorem pr100 : Nat.Prime 19963 := by norm_num
theorem pr101 : Nat.Prime 39526741 :=
  chk_prime _ [(2, 2, 2), (3, 2, 2), (5, 1, 3), (11, 1, 2), (19963, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr14, pr0, pr100])
theorem pr102 : Nat.Prime 555522552222255525525552225555555255255552222552252255777777222255225555522252252225552222222522522225555225525523 :=
  chk_prime _ [(3, 1, 3), (7, 1, 3), (11, 1, 2), (13, 1, 2), (31, 1, 2), (37, 1, 2), (41, 1, 2), (61, 1, 2), (101, 1, 2), (211, 1, 2), (241, 1, 2), (271, 1, 2), (2161, 1, 2), (3541, 1, 2), (9091, 1, 2), (9901, 1, 2), (27961, 1, 2), (2906161, 1, 2), (4188901, 1, 2), (39526741, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr9, pr7, pr0, pr8, pr78, pr25, pr40, pr17, pr3, pr89, pr90, pr41, pr91, pr92, pr93, pr94, pr95, pr97, pr99, pr101])
theorem pr103 : Nat.Prime 2255222252255255222555525525555552222225555222552555555777775522555525522522555222252252222225555552222555225222223 :=
  chk_prime _ [(3, 1, 5), (7, 1, 2), (11, 1, 2), (13, 1, 2), (31, 1, 2), (37, 1, 2), (41, 1, 2), (61, 1, 2), (101, 1, 2), (211, 1, 2), (241, 1, 2), (271, 1, 2), (2161, 1, 2), (3541, 1, 2), (9091, 1, 2), (9901, 1, 2), (27961, 1, 2), (2906161, 1, 2), (4188901, 1, 2), (39526741, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr9, pr7, pr0, pr8, pr78, pr25, pr40, pr17, pr3, pr89, pr90, pr41, pr91, pr92, pr93, pr94, pr95, pr97, pr99, pr101])
theorem pr104 : Nat.Prime 25222225555522525255522555222255252252552252252522552555777752555552222255252522255222555522525525225525525255225223 :=
  chk_prime _ [(3, 1, 2), (7, 1, 5), (11, 1, 2), (13, 1, 2), (31, 1, 2), (37, 1, 2), (41, 1, 2), (61, 1, 2), (101, 1, 2), (211, 1, 2), (241, 1, 2), (271, 1, 2), (2161, 1, 2), (3541, 1, 2), (9091, 1, 2), (9901, 1, 2), (27961, 1, 2), (2906161, 1, 2), (4188901, 1, 2), (39526741, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr9, pr7, pr0, pr8, pr78, pr25, pr40, pr17, pr3, pr89, pr90, pr41, pr91, pr92, pr93, pr94, pr95, pr97, pr99, pr101])
theorem pr105 : Nat.Prime 225525255255552555525225555552552522522525255522522555225777552252522522225222252552222225225255255252522255255222553 :=
  chk_prime _ [(3, 1, 2), (7, 1, 2), (11, 1, 2), (13, 1, 2), (31, 1, 2), (37, 1, 3), (41, 1, 2), (61, 1, 2), (101, 1, 2), (211, 1, 2), (241, 1, 2), (271, 1, 2), (2161, 1, 2), (3541, 1, 2), (9091, 1, 2), (9901, 1, 2), (27961, 1, 2), (2906161, 1, 2), (4188901, 1, 2), (39526741, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr9, pr7, pr0, pr8, pr78, pr25, pr40, pr17, pr3, pr89, pr90, pr41, pr91, pr92, pr93, pr94, pr95, pr97, pr99, pr101])
theorem pr106 : Nat.Prime 733 := by norm_num
theorem pr107 : Nat.Prime 4637 := by norm_num
theorem pr108 : Nat.Prime 329401 :=
  chk_prime _ [(2, 3, 11), (3, 3, 2), (5, 2, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [pr6, pr9, pr14])
theorem pr109 : Nat.Prime 974293 :=
  chk_prime _ [(2, 2, 2), (3, 1, 2), (11, 3, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [pr6, pr9, pr0])
theorem pr110 : Nat.Prime 45523 := by norm_num
theorem pr111 : Nat.Prime 1360682471 :=
  chk_prime _ [(2, 1, 7), (5, 1, 3), (7, 2, 2), (61, 1, 3), (45523, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [pr6, pr14, pr7, pr17, pr110])
theorem pr112 : Nat.Prime 15919 := by norm_num
theorem pr113 : Nat.Prime 668599 :=
  chk_prime _ [(2, 1, 3), (3, 1, 2), (7, 1, 2), (15919, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr7, pr112])
theorem pr114 : Nat.Prime 1143304291 :=
  chk_prime _ [(2, 1, 2), (3, 2, 3), (5, 1, 3), (19, 1, 3), (668599, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr14, pr24, pr113])
theorem pr115 : Nat.Prime 868911261161 :=
  chk_prime _ [(2, 3, 3), (5, 1, 2), (19, 1, 2), (1143304291, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [pr6, pr14, pr24, pr114])
theorem pr116 : Nat.Prime 106007173861643 :=
  chk_prime _ [(2, 1, 2), (61, 1, 2), (868911261161, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [pr6, pr17, pr115])
theorem pr117 : Nat.Prime 347621 :=
  chk_prime _ [(2, 2, 2), (5, 1, 3), (7, 1, 3), (13, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [pr6, pr14, pr7, pr8])
theorem pr118 : Nat.Prime 137 := by norm_num
theorem pr119 : Nat.Prime 557 := by norm_num
theorem pr120 : Nat.Prime 23787346717 :=
  chk_prime _ [(2, 2, 2), (3, 2, 2), (7, 1, 2), (137, 1, 2), (557, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr7, pr118, pr119])
theorem pr121 : Nat.Prime 7061709990156159479 :=
  chk_prime _ [(2, 1, 7), (7, 1, 2), (61, 1, 2), (347621, 1, 2), (23787346717, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [pr6, pr7, pr17, pr117, pr120])
theorem pr122 : Nat.Prime 5555225552555522252525255552552222222255225555225555225257777222255222522225552525252222522555555552255222255222255253 :=
  chk_prime _ [(733, 1, 2), (4637, 1, 2), (329401, 1, 2), (974293, 1, 2), (1360682471, 1, 2), (106007173861643, 1, 2), (7061709990156159479, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr106, pr107, pr108, pr109, pr111, pr116, pr121])
theorem pr123 : Nat.Prime 25252252222225552522255525222255252225552525252525255552257775252552555555222525552225255552252555222525252525252222553 :=
  chk_prime _ [(733, 1, 2), (4637, 1, 2), (329401, 1, 2), (974293, 1, 2), (1360682471, 1, 2), (106007173861643, 1, 2), (7061709990156159479, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr106, pr107, pr108, pr109, pr111, pr116, pr121])
theorem pr124 : Nat.Prime 43 := by norm_num
theorem pr125 : Nat.Prime 239 := by norm_num
theorem pr126 : Nat.Prime 1933 := by norm_num
theorem pr127 : Nat.Prime 4649 := by norm_num
theorem pr128 : Nat.Prime 10837 := by norm_num
theorem pr129 : Nat.Prime 23311 := by norm_num
theorem pr130 : Nat.Prime 45613 := by norm_num
theorem pr131 : Nat.Prime 10838689 :=
  chk_prime _ [(2, 5, 29), (3, 1, 3), (7, 1, 3), (127, 2, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr7, pr61])
theorem pr132 : Nat.Prime 45121231 :=
  chk_prime _ [(2, 1, 3), (3, 2, 2), (5, 1, 3), (7, 1, 2), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr14, pr7, pr0])
theorem pr133 : Nat.Prime 83 := by norm_num
theorem pr134 : Nat.Prime 6907 := by norm_num
theorem pr135 : Nat.Prime 1921436048294281 :=
  chk_prime _ [(2, 3, 11), (3, 2, 2), (5, 1, 2), (7, 1, 2), (19, 1, 3), (83, 1, 2), (6907, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr14, pr7, pr24, pr133, pr134])
theorem pr136 : Nat.Prime 552525522255252525522252522555255225255255525522525225525777777225252255522525252255525255222522552522522252255252552253 :=
  chk_prime _ [(3, 2, 2), (37, 1, 2), (43, 1, 2), (239, 1, 2), (1933, 1, 2), (4649, 1, 2), (10837, 1, 2), (23311, 1, 2), (45613, 1, 2), (333667, 1, 2), (10838689, 1, 2), (45121231, 1, 2), (1921436048294281, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr9, pr25, pr124, pr125, pr126, pr127, pr128, pr129, pr130, pr28, pr131, pr132, pr135])
theorem pr137 : Nat.Prime 2525255222225255552225252525525522522555522552552555552525777775252522555552522225552525252252255255222255225225222225253 :=
  chk_prime _ [(3, 2, 2), (37, 1, 2), (43, 1, 2), (239, 1, 2), (1933, 1, 2), (4649, 1, 2), (10837, 1, 2), (23311, 1, 2), (45613, 1, 2), (333667, 1, 2), (10838689, 1, 2), (45121231, 1, 2), (1921436048294281, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr9, pr25, pr124, pr125, pr126, pr127, pr128, pr129, pr130, pr28, pr131, pr132, pr135])
theorem pr138 : Nat.Prime 22522555525225252552552555252255525255225225522255552225525777755255222252552525225225222525522252522552552255522225552253 :=
  chk_prime _ [(3, 2, 2), (37, 1, 2), (43, 1, 2), (239, 1, 2), (1933, 1, 2), (4649, 1, 2), (10837, 1, 2), (23311, 1, 2), (45613, 1, 2), (333667, 1, 2), (10838689, 1, 2), (45121231, 1, 2), (1921436048294281, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr9, pr25, pr124, pr125, pr126, pr127, pr128, pr129, pr130, pr28, pr131, pr132, pr135])
theorem pr139 : Nat.Prime 552225552222222555522225555525255252522255225252225555522525777225552225555555222255552222252522525255522552525552222255253 :=
  chk_prime _ [(3, 2, 2), (37, 1, 2), (43, 1, 2), (239, 1, 2), (1933, 1, 2), (4649, 1, 2), (10837, 1, 2), (23311, 1, 2), (45613, 1, 2), (333667, 1, 2), (10838689, 1, 2), (45121231, 1, 2), (1921436048294281, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr9, pr25, pr124, pr125, pr126, pr127, pr128, pr129, pr130, pr28, pr131, pr132, pr135])
theorem pr140 : Nat.Prime 17 := by norm_num
theorem pr141 : Nat.Prime 73 := by norm_num
theorem pr142 : Nat.Prime 353 := by norm_num
theorem pr143 : Nat.Prime 449 := by norm_num
theorem pr144 : Nat.Prime 641 := by norm_num
theorem pr145 : Nat.Prime 1409 := by norm_num
theorem pr146 : Nat.Prime 19841 := by norm_num
theorem pr147 : Nat.Prime 69857 := by norm_num
theorem pr148 : Nat.Prime 2179 := by norm_num
theorem pr149 : Nat.Prime 976193 :=
  chk_prime _ [(2, 6, 3), (7, 1, 7), (2179, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [pr6, pr7, pr148])
theorem pr150 : Nat.Prime 5882353 :=
  chk_prime _ [(2, 4, 5), (3, 1, 3), (7, 2, 2), (41, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr7, pr40])
theorem pr151 : Nat.Prime 6187457 :=
  chk_prime _ [(2, 6, 3), (11, 2, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [pr6, pr0])
theorem pr152 : Nat.Prime 653 := by norm_num
theorem pr153 : Nat.Prime 19267 := by norm_num
theorem pr154 : Nat.Prime 834427406578561 :=
  chk_prime _ [(2, 7, 7), (3, 1, 3), (5, 1, 3), (653, 1, 2), (19267, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr14, pr152, pr153])
theorem pr155 : Nat.Prime 5222555525225252552522252222255222522225525222552252255222257777255522225255252522525552555552255525555225255522552552255553 :=
  chk_prime _ [(11, 1, 2), (17, 1, 2), (73, 1, 2), (101, 1, 2), (137, 1, 2), (353, 1, 2), (449, 1, 2), (641, 1, 2), (1409, 1, 2), (19841, 1, 2), (69857, 1, 2), (976193, 1, 2), (5882353, 1, 2), (6187457, 1, 2), (834427406578561, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr0, pr140, pr141, pr3, pr118, pr142, pr143, pr144, pr145, pr146, pr147, pr149, pr150, pr151, pr154])
theorem pr156 : Nat.Prime 22252225555522222222552222552225255255222222552222222225255557775552555222225555555522555522555252252255555522555555555252223 :=
  chk_prime _ [(11, 1, 2), (17, 1, 2), (73, 1, 2), (101, 1, 2), (137, 1, 2), (353, 1, 2), (449, 1, 2), (641, 1, 2), (1409, 1, 2), (19841, 1, 2), (69857, 1, 2), (976193, 1, 2), (5882353, 1, 2), (6187457, 1, 2), (834427406578561, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr0, pr140, pr141, pr3, pr118, pr142, pr143, pr144, pr145, pr146, pr147, pr149, pr150, pr151, pr154])
theorem pr157 : Nat.Prime 23 := by norm_num
theorem pr158 : Nat.Prime 67 := by norm_num
theorem pr159 : Nat.Prime 4093 := by norm_num
theorem pr160 : Nat.Prime 8779 := by norm_num
theorem pr161 : Nat.Prime 599144041 :=
  chk_prime _ [(2, 3, 7), (3, 4, 2), (5, 1, 2), (11, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr14, pr0])
theorem pr162 : Nat.Prime 51263 := by norm_num
theorem pr163 : Nat.Prime 185264483 :=
  chk_prime _ [(2, 1, 2), (13, 1, 2), (139, 1, 2), (51263, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [pr6, pr8, pr80, pr162])
theorem pr164 : Nat.Prime 183411838171 :=
  chk_prime _ [(2, 1, 2), (3, 2, 2), (5, 1, 2), (11, 1, 2), (185264483, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr14, pr0, pr163])
theorem pr165 : Nat.Prime 109 := by norm_num
theorem pr166 : Nat.Prime 347 := by norm_num
theorem pr167 : Nat.Prime 79165873 :=
  chk_prime _ [(2, 4, 5), (3, 2, 2), (17, 1, 2), (73, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr140, pr141])
theorem pr168 : Nat.Prime 13350691154467 :=
  chk_prime _ [(2, 1, 2), (3, 5, 2), (347, 1, 2), (79165873, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr166, pr167])
theorem pr169 : Nat.Prime 1344628210313298373 :=
  chk_prime _ [(2, 2, 2), (3, 1, 2), (7, 1, 2), (11, 1, 2), (109, 1, 2), (13350691154467, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr6, pr9, pr7, pr0, pr165, pr168])
theorem pr170 : Nat.Prime 222555225522555525225555552522525555525522552552255252522525777777555222552255222252552222225255252222252255225225522525255253 :=
  chk_prime _ [(3, 1, 2), (7, 1, 3), (11, 2, 2), (13, 1, 2), (23, 1, 2), (37, 1, 2), (67, 1, 2), (4093, 1, 2), (8779, 1, 2), (21649, 1, 2), (513239, 1, 2), (599144041, 1, 2), (183411838171, 1, 2), (1344628210313298373, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr9, pr7, pr0, pr8, pr157, pr25, pr158, pr159, pr160, pr43, pr45, pr161, pr164, pr169])
theorem pr171 : Nat.Prime 2552522552555525255222522225255522255255252255225255255552525777775225255225222252522555255552522255522522525522552522522225253 :=
  chk_prime _ [(3, 1, 3), (7, 1, 3), (11, 2, 2), (13, 1, 2), (23, 1, 2), (37, 1, 2), (67, 1, 2), (4093, 1, 2), (8779, 1, 2), (21649, 1, 2), (513239, 1, 2), (599144041, 1, 2), (183411838171, 1, 2), (1344628210313298373, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr9, pr7, pr0, pr8, pr157, pr25, pr158, pr159, pr160, pr43, pr45, pr161, pr164, pr169])
theorem pr172 : Nat.Prime 55222552555255525522225225522525255225225255522522255222552255777722555225222522252255552552255252522552552522255255522555225523 :=
  chk_prime _ [(3, 1, 2), (7, 1, 2), (11, 2, 2), (13, 1, 2), (23, 1, 2), (37, 1, 2), (67, 1, 2), (4093, 1, 2), (8779, 1, 2), (21649, 1, 2), (513239, 1, 2), (599144041, 1, 2), (183411838171, 1, 2), (1344628210313298373, 1, 2)] (by decide +kernel) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pr9, pr7, pr0, pr8, pr157, pr25, pr158, pr159, pr160, pr43, pr45, pr161, pr164, pr169])
end OMA.P_a069837_H1

theorem OMA.solution : OMA.R_oeis_a069837_R1_H2_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact OMA.P_a069837_H1.fin _ 22225225222252555522555552552522225222252522225257775555255255552522225522222522525555255552525555253 OMA.P_a069837_H1.pr23 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 552225525525525555525252225555555555525255222225777777225552252252252222252525552222222222252522555553 OMA.P_a069837_H1.pr36 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 5525552552225252525525252225222225525222225555555777772252225225552525252252525552555552252555552222223 OMA.P_a069837_H1.pr37 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 25252225552222225522525555555252552555225252255255777752525552225555552255252222222525225222552525522523 OMA.P_a069837_H1.pr38 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 555222255555255225522552555222552222552225525225225777222555522222522552255225222555225555225552252552553 OMA.P_a069837_H1.pr39 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 5222555252255222222225225522552522225555225252255257777255522252552255555555255225522525555222255252552253 OMA.P_a069837_H1.pr53 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 25522222555222555522255222252222225222225255552252557775225555522255522225552255552555555255555252222552523 OMA.P_a069837_H1.pr54 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 525522225552522525255222255225255252222222552552255777777252255552225255252522555522552522525555555225225523 OMA.P_a069837_H1.pr67 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 2225255555552555255222252255252222225225255225225225777775552522222225222522555525522525555552552522552552553 OMA.P_a069837_H1.pr68 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 52255255225222252525255552222225222255525555522552225777725522522552555525252522225555552555522252222255225553 OMA.P_a069837_H1.pr69 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 252555552522255555522252552522552522555555555555555555777525222225255522222255525225255225255222222222222222223 OMA.P_a069837_H1.pr70 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 5522255525252552552525525525255555222252222225252552557777225552225252522522525225225252222255552555555252522523 OMA.P_a069837_H1.pr87 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 55252552555525222222225552525255525525555525552255225557772252522522225255555555222525252225225222225222552255223 OMA.P_a069837_H1.pr88 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 555522552222255525525552225555555255255552222552252255777777222255225555522252252225552222222522522225555225525523 OMA.P_a069837_H1.pr102 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 2255222252255255222555525525555552222225555222552555555777775522555525522522555222252252222225555552222555225222223 OMA.P_a069837_H1.pr103 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 25222225555522525255522555222255252252552252252522552555777752555552222255252522255222555522525525225525525255225223 OMA.P_a069837_H1.pr104 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 225525255255552555525225555552552522522525255522522555225777552252522522225222252552222225225255255252522255255222553 OMA.P_a069837_H1.pr105 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 5555225552555522252525255552552222222255225555225555225257777222255222522225552525252222522555555552255222255222255253 OMA.P_a069837_H1.pr122 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 25252252222225552522255525222255252225552525252525255552257775252552555555222525552225255552252555222525252525252222553 OMA.P_a069837_H1.pr123 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 552525522255252525522252522555255225255255525522525225525777777225252255522525252255525255222522552522522252255252552253 OMA.P_a069837_H1.pr136 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 2525255222225255552225252525525522522555522552552555552525777775252522555552522225552525252252255255222255225225222225253 OMA.P_a069837_H1.pr137 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 22522555525225252552552555252255525255225225522255552225525777755255222252552525225225222525522252522552552255522225552253 OMA.P_a069837_H1.pr138 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 552225552222222555522225555525255252522255225252225555522525777225552225555555222255552222252522525255522552525552222255253 OMA.P_a069837_H1.pr139 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 5222555525225252552522252222255222522225525222552252255222257777255522225255252522525552555552255525555225255522552552255553 OMA.P_a069837_H1.pr155 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 22252225555522222222552222552225255255222222552222222225255557775552555222225555555522555522555252252255555522555555555252223 OMA.P_a069837_H1.pr156 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 222555225522555525225555552522525555525522552552255252522525777777555222552255222252552222225255252222252255225225522525255253 OMA.P_a069837_H1.pr170 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 2552522552555525255222522225255522255255252255225255255552525777775225255225222252522555255552522255522522525522552522522225253 OMA.P_a069837_H1.pr171 (by decide +kernel)
  · exact OMA.P_a069837_H1.fin _ 55222552555255525522225225522525255225225255522522255222552255777722555225222522252255552552255252522552552522255255522555225523 OMA.P_a069837_H1.pr172 (by decide +kernel)
