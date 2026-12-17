import OMAReductions.R_oeis_a072532_R1

/-!
# OEIS A072532, step `R1.H1`: the multiplier is below the previous term for `3 ≤ n ≤ 20`

`a 0 = 1` and `a (n + 1)` is the least prime of the form `k * a n - 1` with `k > 1`.

* We pin down the exact values `a 1, ..., a 19` (lemmas `aN`) with `a_succ_of`: the claimed value
  `p = k * a n - 1` is prime and every smaller multiplier `2 ≤ j < k` gives a non-prime
  `j * a n - 1`.
* Primality uses Pratt certificates. `chk` checks a list of entries `(p, w, factorization of p - 1)`
  in order with the Lucas test (Mathlib's `lucas_primality`): `w ^ (p - 1) = 1` modulo `p` and
  `w ^ ((p - 1) / q) ≠ 1` for every prime factor `q` of `p - 1`, each `q` certified earlier in the
  list. Powers are computed by the structurally recursive binary exponentiation `pm`, proved
  correct in `ZMod m` (`pm_spec`), so the whole check runs in the kernel by `decide +kernel`.
* Non-primality of the smaller candidates uses explicit proper factors, checked by `compChk`.
* `step_ok`: if `P = c * a m - 1` is prime with `1 < c < a m`, then `a (m + 1) ≤ P`, which forces
  any `k` with `a (m + 1) = k * a m - 1` to satisfy `k < a m`. For `m ≤ 18` we take `P = a (m + 1)`;
  for `m = 19` we take `P = 26 * a 19 - 1`, certified prime.
-/

namespace P3A072532

open OMA.S_oeis_a072532

/-! ### Fast modular exponentiation, evaluable by the kernel -/

/-- `pm f b e m r` computes `r * b ^ e` modulo `m` by binary exponentiation, with fuel `f`. -/
def pm : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, r => r
  | f + 1, b, e, m, r =>
    if e = 0 then r else pm f (b * b % m) (e / 2) m (if e % 2 = 1 then r * b % m else r)

theorem pm_spec (m : ℕ) : ∀ (f b e r : ℕ), e < 2 ^ f →
    ((pm f b e m r : ℕ) : ZMod m) = (r : ZMod m) * (b : ZMod m) ^ e := by
  intro f
  induction f with
  | zero =>
    intro b e r h
    have he : e = 0 := by simpa using h
    subst he
    simp [pm]
  | succ f ih =>
    intro b e r h
    by_cases he : e = 0
    · subst he
      simp [pm]
    · have h2 : e / 2 < 2 ^ f := by
        rw [pow_succ] at h
        omega
      have key := ih (b * b % m) (e / 2) (if e % 2 = 1 then r * b % m else r) h2
      simp only [pm, if_neg he]
      rw [key]
      have hb : ((b * b % m : ℕ) : ZMod m) = (b : ZMod m) * b := by
        rw [ZMod.natCast_mod]
        push_cast
        ring
      rw [hb]
      conv_rhs => rw [← Nat.div_add_mod e 2]
      by_cases ho : e % 2 = 1
      · rw [if_pos ho, ho, ZMod.natCast_mod]
        push_cast
        ring
      · have h0 : e % 2 = 0 := by omega
        rw [if_neg ho, h0]
        ring

theorem pm_lt (m : ℕ) : ∀ (f b e r : ℕ), r < m → pm f b e m r < m := by
  intro f
  induction f with
  | zero =>
    intro b e r h
    simpa [pm] using h
  | succ f ih =>
    intro b e r h
    simp only [pm]
    split_ifs with h1 h2
    · exact h
    · exact ih _ _ _ (Nat.mod_lt _ (by omega))
    · exact ih _ _ _ h

/-! ### Pratt certificates -/

/-- Product of `q ^ e` over a list of pairs `(q, e)`. -/
def prodQE : List (ℕ × ℕ) → ℕ
  | [] => 1
  | x :: l => x.1 ^ x.2 * prodQE l

theorem mem_of_dvd_prodQE (q : ℕ) (hq : q.Prime) : ∀ (fs : List (ℕ × ℕ)),
    (∀ x ∈ fs, x.1.Prime) → q ∣ prodQE fs → ∃ x ∈ fs, x.1 = q := by
  intro fs
  induction fs with
  | nil =>
    intro _ h
    simp only [prodQE, Nat.dvd_one] at h
    exact (hq.ne_one h).elim
  | cons x l ih =>
    intro hall h
    simp only [prodQE] at h
    rcases (Nat.Prime.dvd_mul hq).1 h with h1 | h1
    · refine ⟨x, by simp, ?_⟩
      have h2 := hq.dvd_of_dvd_pow h1
      exact ((Nat.prime_dvd_prime_iff_eq hq (hall x (by simp))).1 h2).symm
    · obtain ⟨y, hy, hyq⟩ := ih (fun y hy => hall y (List.mem_cons_of_mem _ hy)) h1
      exact ⟨y, List.mem_cons_of_mem _ hy, hyq⟩

/-- Boolean list membership. -/
def memB (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: l => decide (x = y) || memB x l

theorem memB_spec (x : ℕ) : ∀ l, memB x l = true → x ∈ l := by
  intro l
  induction l with
  | nil => simp [memB]
  | cons y l ih =>
    intro h
    simp only [memB, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · subst h
      simp
    · exact List.mem_cons_of_mem _ (ih h)

/-- Every factor `q` is already certified and `w ^ ((p - 1) / q) ≠ 1` modulo `p`. -/
def allQ (ver : List ℕ) (w p : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: l => memB x.1 ver && decide (pm 64 w ((p - 1) / x.1) p 1 ≠ 1) && allQ ver w p l

theorem allQ_spec (ver : List ℕ) (w p : ℕ) : ∀ fs, allQ ver w p fs = true →
    ∀ x ∈ fs, x.1 ∈ ver ∧ pm 64 w ((p - 1) / x.1) p 1 ≠ 1 := by
  intro fs
  induction fs with
  | nil => simp
  | cons y l ih =>
    intro h x hx
    simp only [allQ, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases List.mem_cons.1 hx with h | h
    · subst h
      exact ⟨memB_spec _ _ h1, h2⟩
    · exact ih h3 x h

/-- One Lucas step: `p` is prime, given primality of the numbers in `ver`. -/
def chk1 (ver : List ℕ) (p w : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  decide (2 ≤ p) && decide (p < 2 ^ 64) && decide (prodQE fs = p - 1) &&
    decide (pm 64 w (p - 1) p 1 = 1) && allQ ver w p fs

theorem chk1_sound (ver : List ℕ) (hver : ∀ q ∈ ver, q.Prime) (p w : ℕ) (fs : List (ℕ × ℕ))
    (h : chk1 ver p w fs = true) : p.Prime := by
  simp only [chk1, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h2, h64⟩, hprod⟩, hpow⟩, hall⟩ := h
  have hall' := allQ_spec ver w p fs hall
  have hp1 : (1 : ℕ) < p := by omega
  apply lucas_primality p (w : ZMod p)
  · have key := pm_spec p 64 w (p - 1) 1 (by omega)
    rw [hpow] at key
    simpa using key.symm
  · intro q hq hdvd hcontra
    rw [← hprod] at hdvd
    obtain ⟨x, hx, hxq⟩ := mem_of_dvd_prodQE q hq fs (fun y hy => hver _ (hall' y hy).1) hdvd
    have hne := (hall' x hx).2
    rw [hxq] at hne
    have hlt : (p - 1) / q < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have key := pm_spec p 64 w ((p - 1) / q) 1 hlt
    rw [hcontra, mul_one, ZMod.natCast_eq_natCast_iff'] at key
    have hl := pm_lt p 64 w ((p - 1) / q) 1 hp1
    rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hp1] at key
    exact hne key

/-- Check a list of Pratt certificate entries `(p, w, factorization of p - 1)` in order. -/
def chk : List ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | ver, x :: rest => chk1 ver x.1 x.2.1 x.2.2 && chk (x.1 :: ver) rest

theorem chk_sound : ∀ (L : List (ℕ × ℕ × List (ℕ × ℕ))) (ver : List ℕ),
    (∀ q ∈ ver, q.Prime) → chk ver L = true → ∀ x ∈ L, x.1.Prime := by
  intro L
  induction L with
  | nil =>
    intro ver _ _ x hx
    simp at hx
  | cons y L ih =>
    intro ver hver h x hx
    simp only [chk, Bool.and_eq_true] at h
    have hy : y.1.Prime := chk1_sound ver hver _ _ _ h.1
    rcases List.mem_cons.1 hx with h' | h'
    · subst h'
      exact hy
    · refine ih (y.1 :: ver) ?_ h.2 x h'
      intro q hq
      rcases List.mem_cons.1 hq with h'' | h''
      · subst h''
        exact hy
      · exact hver q h''

/-- The certificate list is valid and contains `P`. -/
def chkP (P : ℕ) (L : List (ℕ × ℕ × List (ℕ × ℕ))) : Bool :=
  chk [] L && memB P (L.map (fun x => x.1))

theorem prime_of_chkP (P : ℕ) (L : List (ℕ × ℕ × List (ℕ × ℕ))) (h : chkP P L = true) :
    P.Prime := by
  simp only [chkP, Bool.and_eq_true] at h
  have hm := memB_spec P _ h.2
  rw [List.mem_map] at hm
  obtain ⟨x, hx, rfl⟩ := hm
  exact chk_sound L [] (by simp) h.1 x hx

/-! ### Compositeness witnesses -/

/-- For `j ≤ i < k`, the number `i * b - 1` is below `2` or has the listed proper factor. -/
def compChk (b : ℕ) : ℕ → List ℕ → ℕ → Bool
  | j, [], k => decide (j = k)
  | j, d :: ds, k =>
    (decide (j * b - 1 < 2) ||
      (decide (1 < d) && decide (d < j * b - 1) && decide ((j * b - 1) % d = 0))) &&
      compChk b (j + 1) ds k

theorem compChk_sound (b : ℕ) : ∀ (ds : List ℕ) (j k : ℕ), compChk b j ds k = true →
    ∀ i, j ≤ i → i < k → ¬ (i * b - 1).Prime := by
  intro ds
  induction ds with
  | nil =>
    intro j k h i h1 h2
    simp only [compChk, decide_eq_true_eq] at h
    omega
  | cons d ds ih =>
    intro j k h i h1 h2 hp
    simp only [compChk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hc, hr⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1
    · subst h1
      rcases hc with hc | ⟨⟨hd1, hd2⟩, hd3⟩
      · have := hp.two_le
        omega
      · have hdvd : d ∣ j * b - 1 := Nat.dvd_of_mod_eq_zero hd3
        rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega
    · exact ih (j + 1) k hr i h1 h2 hp

/-! ### The sequence -/

theorem a_succ (n : ℕ) :
    a (n + 1) = sInf { p : ℕ | Nat.Prime p ∧ ∃ k : ℕ, 1 < k ∧ p = k * a n - 1 } := by
  rw [a]

theorem a_le_of (n b p k : ℕ) (hb : a n = b) (hp : p.Prime) (hk : 1 < k) (hpk : p = k * b - 1) :
    a (n + 1) ≤ p := by
  rw [a_succ]
  apply Nat.sInf_le
  exact ⟨hp, k, hk, by rw [hb]; exact hpk⟩

theorem a_succ_of (n b p k : ℕ) (hb : a n = b) (hp : p.Prime) (hk : 1 < k) (hpk : p = k * b - 1)
    (hmin : ∀ j, 2 ≤ j → j < k → ¬ (j * b - 1).Prime) : a (n + 1) = p := by
  rw [a_succ]
  apply le_antisymm
  · exact Nat.sInf_le ⟨hp, k, hk, by rw [hb]; exact hpk⟩
  · apply le_csInf
    · exact ⟨p, hp, k, hk, by rw [hb]; exact hpk⟩
    · rintro q ⟨hq, j, hj, rfl⟩
      rw [hb] at hq ⊢
      by_cases hjk : j < k
      · exact absurd hq (hmin j (by omega) hjk)
      · have : k * b ≤ j * b := Nat.mul_le_mul_right b (by omega)
        omega

theorem step_ok (m b c P : ℕ) (hb : a m = b) (hP : P.Prime) (hc1 : 1 < c) (hcP : P = c * b - 1)
    (hcb : c < b) : ∀ k, a (m + 1) = k * a m - 1 → k < a m := by
  intro k hk
  have hle := a_le_of m b P c hb hP hc1 hcP
  rw [hb] at hk ⊢
  rcases Nat.lt_or_ge k b with h | h
  · exact h
  · exfalso
    have h1 : (c + 1) * b ≤ k * b := Nat.mul_le_mul_right b (by omega)
    rw [add_mul, one_mul] at h1
    omega


theorem a0 : a 0 = 1 := by
  rw [a]

/-- Pratt certificate for `3`. -/
def cert2 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
    (3, 2, [(2, 1)])]

theorem prime2 : Nat.Prime 3 :=
  prime_of_chkP 3 cert2 (by decide +kernel)

/-- Pratt certificate for `5`. -/
def cert3 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
    (5, 2, [(2, 2)])]

theorem prime3 : Nat.Prime 5 :=
  prime_of_chkP 5 cert3 (by decide +kernel)

/-- Pratt certificate for `19`. -/
def cert4 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
    (3, 2, [(2, 1)]),
    (19, 2, [(2, 1), (3, 2)])]

theorem prime4 : Nat.Prime 19 :=
  prime_of_chkP 19 cert4 (by decide +kernel)

/-- Pratt certificate for `37`. -/
def cert5 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
    (3, 2, [(2, 1)]),
    (37, 2, [(2, 2), (3, 2)])]

theorem prime5 : Nat.Prime 37 :=
  prime_of_chkP 37 cert5 (by decide +kernel)

/-- Pratt certificate for `73`. -/
def cert6 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
    (3, 2, [(2, 1)]),
    (73, 5, [(2, 3), (3, 2)])]

theorem prime6 : Nat.Prime 73 :=
  prime_of_chkP 73 cert6 (by decide +kernel)

/-- Pratt certificate for `1021`. -/
def cert7 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
    (3, 2, [(2, 1)]),
    (5, 2, [(2, 2)]),
    (17, 3, [(2, 4)]),
    (1021, 10, [(2, 2), (3, 1), (5, 1), (17, 1)])]

theorem prime7 : Nat.Prime 1021 :=
  prime_of_chkP 1021 cert7 (by decide +kernel)

/-- Pratt certificate for `8167`. -/
def cert8 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
    (3, 2, [(2, 1)]),
    (5, 2, [(2, 2)]),
    (17, 3, [(2, 4)]),
    (1361, 3, [(2, 4), (5, 1), (17, 1)]),
    (8167, 3, [(2, 1), (3, 1), (1361, 1)])]

theorem prime8 : Nat.Prime 8167 :=
  prime_of_chkP 8167 cert8 (by decide +kernel)

/-- Pratt certificate for `16333`. -/
def cert9 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
    (3, 2, [(2, 1)]),
    (5, 2, [(2, 2)]),
    (17, 3, [(2, 4)]),
    (1361, 3, [(2, 4), (5, 1), (17, 1)]),
    (16333, 2, [(2, 2), (3, 1), (1361, 1)])]

theorem prime9 : Nat.Prime 16333 :=
  prime_of_chkP 16333 cert9 (by decide +kernel)

/-- Pratt certificate for `326659`. -/
def cert10 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
    (3, 2, [(2, 1)]),
    (163, 2, [(2, 1), (3, 4)]),
    (5, 2, [(2, 2)]),
    (41, 6, [(2, 3), (5, 1)]),
    (83, 2, [(2, 1), (41, 1)]),
    (167, 5, [(2, 1), (83, 1)]),
    (54443, 2, [(2, 1), (163, 1), (167, 1)]),
    (326659, 2, [(2, 1), (3, 1), (54443, 1)])]

theorem prime10 : Nat.Prime 326659 :=
  prime_of_chkP 326659 cert10 (by decide +kernel)

/-- Pratt certificate for `3919907`. -/
def cert11 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
    (3, 2, [(2, 1)]),
    (7, 3, [(2, 1), (3, 1)]),
    (197, 2, [(2, 2), (7, 2)]),
    (5, 2, [(2, 2)]),
    (11, 2, [(2, 1), (5, 1)]),
    (23, 5, [(2, 1), (11, 1)]),
    (829, 2, [(2, 2), (3, 2), (23, 1)]),
    (9949, 2, [(2, 2), (3, 1), (829, 1)]),
    (3919907, 2, [(2, 1), (197, 1), (9949, 1)])]

theorem prime11 : Nat.Prime 3919907 :=
  prime_of_chkP 3919907 cert11 (by decide +kernel)

/-- Pratt certificate for `47038883`. -/
def cert12 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
    (5, 2, [(2, 2)]),
    (11, 2, [(2, 1), (5, 1)]),
    (17, 3, [(2, 4)]),
    (1361, 3, [(2, 4), (5, 1), (17, 1)]),
    (3, 2, [(2, 1)]),
    (13, 2, [(2, 2), (3, 1)]),
    (157, 5, [(2, 2), (3, 1), (13, 1)]),
    (1571, 2, [(2, 1), (5, 1), (157, 1)]),
    (47038883, 2, [(2, 1), (11, 1), (1361, 1), (1571, 1)])]

theorem prime12 : Nat.Prime 47038883 :=
  prime_of_chkP 47038883 cert12 (by decide +kernel)

/-- Pratt certificate for `188155531`. -/
def cert13 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
    (3, 2, [(2, 1)]),
    (5, 2, [(2, 2)]),
    (7, 3, [(2, 1), (3, 1)]),
    (43, 3, [(2, 1), (3, 1), (7, 1)]),
    (37, 2, [(2, 2), (3, 2)]),
    (73, 5, [(2, 3), (3, 2)]),
    (48619, 2, [(2, 1), (3, 2), (37, 1), (73, 1)]),
    (188155531, 2, [(2, 1), (3, 2), (5, 1), (43, 1), (48619, 1)])]

theorem prime13 : Nat.Prime 188155531 :=
  prime_of_chkP 188155531 cert13 (by decide +kernel)

/-- Pratt certificate for `2257866371`. -/
def cert14 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
    (5, 2, [(2, 2)]),
    (11, 2, [(2, 1), (5, 1)]),
    (23, 5, [(2, 1), (11, 1)]),
    (47, 5, [(2, 1), (23, 1)]),
    (41, 6, [(2, 3), (5, 1)]),
    (3, 2, [(2, 1)]),
    (7, 3, [(2, 1), (3, 1)]),
    (29, 2, [(2, 2), (7, 1)]),
    (101, 2, [(2, 2), (5, 2)]),
    (11717, 2, [(2, 2), (29, 1), (101, 1)]),
    (4803971, 6, [(2, 1), (5, 1), (41, 1), (11717, 1)]),
    (2257866371, 2, [(2, 1), (5, 1), (47, 1), (4803971, 1)])]

theorem prime14 : Nat.Prime 2257866371 :=
  prime_of_chkP 2257866371 cert14 (by decide +kernel)

/-- Pratt certificate for `76767456613`. -/
def cert15 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
    (3, 2, [(2, 1)]),
    (7, 3, [(2, 1), (3, 1)]),
    (5, 2, [(2, 2)]),
    (11, 2, [(2, 1), (5, 1)]),
    (883, 2, [(2, 1), (3, 2), (7, 2)]),
    (10597, 5, [(2, 2), (3, 1), (883, 1)]),
    (105971, 2, [(2, 1), (5, 1), (10597, 1)]),
    (211943, 5, [(2, 1), (105971, 1)]),
    (11868809, 3, [(2, 3), (7, 1), (211943, 1)]),
    (76767456613, 14, [(2, 2), (3, 1), (7, 2), (11, 1), (11868809, 1)])]

theorem prime15 : Nat.Prime 76767456613 :=
  prime_of_chkP 76767456613 cert15 (by decide +kernel)

/-- Pratt certificate for `1535349132259`. -/
def cert16 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
    (3, 2, [(2, 1)]),
    (5, 2, [(2, 2)]),
    (11, 2, [(2, 1), (5, 1)]),
    (23, 5, [(2, 1), (11, 1)]),
    (47, 5, [(2, 1), (23, 1)]),
    (601, 7, [(2, 3), (3, 1), (5, 2)]),
    (163, 2, [(2, 1), (3, 4)]),
    (653, 2, [(2, 2), (163, 1)]),
    (17, 3, [(2, 4)]),
    (13873, 5, [(2, 4), (3, 1), (17, 2)]),
    (1535349132259, 2, [(2, 1), (3, 1), (47, 1), (601, 1), (653, 1), (13873, 1)])]

theorem prime16 : Nat.Prime 1535349132259 :=
  prime_of_chkP 1535349132259 cert16 (by decide +kernel)

/-- Pratt certificate for `12282793058071`. -/
def cert17 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
    (3, 2, [(2, 1)]),
    (5, 2, [(2, 2)]),
    (17, 3, [(2, 4)]),
    (19, 2, [(2, 1), (3, 2)]),
    (11, 2, [(2, 1), (5, 1)]),
    (13, 2, [(2, 2), (3, 1)]),
    (23, 5, [(2, 1), (11, 1)]),
    (61, 2, [(2, 2), (3, 1), (5, 1)]),
    (15649063, 5, [(2, 1), (3, 1), (11, 1), (13, 2), (23, 1), (61, 1)]),
    (12282793058071, 3, [(2, 1), (3, 5), (5, 1), (17, 1), (19, 1), (15649063, 1)])]

theorem prime17 : Nat.Prime 12282793058071 :=
  prime_of_chkP 12282793058071 cert17 (by decide +kernel)

/-- Pratt certificate for `147393516696851`. -/
def cert18 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
    (5, 2, [(2, 2)]),
    (3, 2, [(2, 1)]),
    (109, 6, [(2, 2), (3, 3)]),
    (1091, 2, [(2, 1), (5, 1), (109, 1)]),
    (37, 2, [(2, 2), (3, 2)]),
    (13, 2, [(2, 2), (3, 1)]),
    (131, 2, [(2, 1), (5, 1), (13, 1)]),
    (263, 5, [(2, 1), (131, 1)]),
    (53, 2, [(2, 2), (13, 1)]),
    (107, 2, [(2, 1), (53, 1)]),
    (857, 3, [(2, 3), (107, 1)]),
    (1352347, 3, [(2, 1), (3, 1), (263, 1), (857, 1)]),
    (2701989307, 5, [(2, 1), (3, 3), (37, 1), (1352347, 1)]),
    (147393516696851, 2, [(2, 1), (5, 2), (1091, 1), (2701989307, 1)])]

theorem prime18 : Nat.Prime 147393516696851 :=
  prime_of_chkP 147393516696851 cert18 (by decide +kernel)

/-- Pratt certificate for `4127018467511827`. -/
def cert19 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
    (3, 2, [(2, 1)]),
    (17, 3, [(2, 4)]),
    (5, 2, [(2, 2)]),
    (11, 2, [(2, 1), (5, 1)]),
    (67, 2, [(2, 1), (3, 1), (11, 1)]),
    (13, 2, [(2, 2), (3, 1)]),
    (53, 2, [(2, 2), (13, 1)]),
    (3181, 7, [(2, 2), (3, 1), (5, 1), (53, 1)]),
    (19087, 19, [(2, 1), (3, 1), (3181, 1)]),
    (31, 3, [(2, 1), (3, 1), (5, 1)]),
    (41, 6, [(2, 3), (5, 1)]),
    (61, 2, [(2, 2), (3, 1), (5, 1)]),
    (5003, 2, [(2, 1), (41, 1), (61, 1)]),
    (310187, 2, [(2, 1), (31, 1), (5003, 1)]),
    (11841078539, 2, [(2, 1), (19087, 1), (310187, 1)]),
    (4127018467511827, 2, [(2, 1), (3, 2), (17, 2), (67, 1), (11841078539, 1)])]

theorem prime19 : Nat.Prime 4127018467511827 :=
  prime_of_chkP 4127018467511827 cert19 (by decide +kernel)

/-- Pratt certificate for `107302480155307501`. -/
def cert20 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, []),
    (3, 2, [(2, 1)]),
    (5, 2, [(2, 2)]),
    (7, 3, [(2, 1), (3, 1)]),
    (19, 2, [(2, 1), (3, 2)]),
    (401, 3, [(2, 4), (5, 2)]),
    (29, 2, [(2, 2), (7, 1)]),
    (233, 3, [(2, 3), (29, 1)]),
    (467, 2, [(2, 1), (233, 1)]),
    (41, 6, [(2, 3), (5, 1)]),
    (83, 2, [(2, 1), (41, 1)]),
    (997, 7, [(2, 2), (3, 1), (83, 1)]),
    (3989, 2, [(2, 2), (997, 1)]),
    (47869, 2, [(2, 2), (3, 1), (3989, 1)]),
    (268257877, 2, [(2, 2), (3, 1), (467, 1), (47869, 1)]),
    (107302480155307501, 2, [(2, 2), (3, 1), (5, 4), (7, 1), (19, 1), (401, 1), (268257877, 1)])]

theorem prime20 : Nat.Prime 107302480155307501 :=
  prime_of_chkP 107302480155307501 cert20 (by decide +kernel)

theorem a1 : a 1 = 2 :=
  a_succ_of 0 1 2 3 a0 Nat.prime_two (by norm_num) (by norm_num)
    (compChk_sound 1 [0] 2 3 (by decide +kernel))

theorem a2 : a 2 = 3 :=
  a_succ_of 1 2 3 2 a1 prime2 (by norm_num) (by norm_num)
    (compChk_sound 2 [] 2 2 (by decide +kernel))

theorem a3 : a 3 = 5 :=
  a_succ_of 2 3 5 2 a2 prime3 (by norm_num) (by norm_num)
    (compChk_sound 3 [] 2 2 (by decide +kernel))

theorem a4 : a 4 = 19 :=
  a_succ_of 3 5 19 4 a3 prime4 (by norm_num) (by norm_num)
    (compChk_sound 5 [3, 2] 2 4 (by decide +kernel))

theorem a5 : a 5 = 37 :=
  a_succ_of 4 19 37 2 a4 prime5 (by norm_num) (by norm_num)
    (compChk_sound 19 [] 2 2 (by decide +kernel))

theorem a6 : a 6 = 73 :=
  a_succ_of 5 37 73 2 a5 prime6 (by norm_num) (by norm_num)
    (compChk_sound 37 [] 2 2 (by decide +kernel))

theorem a7 : a 7 = 1021 :=
  a_succ_of 6 73 1021 14 a6 prime7 (by norm_num) (by norm_num)
    (compChk_sound 73 [5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2] 2 14 (by decide +kernel))

theorem a8 : a 8 = 8167 :=
  a_succ_of 7 1021 8167 8 a7 prime8 (by norm_num) (by norm_num)
    (compChk_sound 1021 [13, 2, 3, 2, 5, 2] 2 8 (by decide +kernel))

theorem a9 : a 9 = 16333 :=
  a_succ_of 8 8167 16333 2 a8 prime9 (by norm_num) (by norm_num)
    (compChk_sound 8167 [] 2 2 (by decide +kernel))

theorem a10 : a 10 = 326659 :=
  a_succ_of 9 16333 326659 20 a9 prime10 (by norm_num) (by norm_num)
    (compChk_sound 16333 [5, 2, 3, 2, 43, 2, 13, 2, 3, 2, 5, 2, 251, 2, 3, 2, 7, 2] 2 20 (by decide +kernel))

theorem a11 : a 11 = 3919907 :=
  a_succ_of 10 326659 3919907 12 a10 prime11 (by norm_num) (by norm_num)
    (compChk_sound 326659 [7, 2, 3, 2, 197, 2, 53, 2, 3, 2] 2 12 (by decide +kernel))

theorem a12 : a 12 = 47038883 :=
  a_succ_of 11 3919907 47038883 12 a11 prime12 (by norm_num) (by norm_num)
    (compChk_sound 3919907 [3, 2, 17, 2, 11, 2, 3, 2, 7, 2] 2 12 (by decide +kernel))

theorem a13 : a 13 = 188155531 :=
  a_succ_of 12 47038883 188155531 4 a12 prime13 (by norm_num) (by norm_num)
    (compChk_sound 47038883 [3, 2] 2 4 (by decide +kernel))

theorem a14 : a 14 = 2257866371 :=
  a_succ_of 13 188155531 2257866371 12 a13 prime14 (by norm_num) (by norm_num)
    (compChk_sound 188155531 [7, 2, 3, 2, 5, 2, 13, 2, 3, 2] 2 12 (by decide +kernel))

theorem a15 : a 15 = 76767456613 :=
  a_succ_of 14 2257866371 76767456613 34 a14 prime15 (by norm_num) (by norm_num)
    (compChk_sound 2257866371 [3, 2, 43, 2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 557, 2, 3, 2, 4391, 2, 7, 2, 3, 2, 11, 2, 231599, 2, 3, 2] 2 34 (by decide +kernel))

theorem a16 : a 16 = 1535349132259 :=
  a_succ_of 15 76767456613 1535349132259 20 a15 prime16 (by norm_num) (by norm_num)
    (compChk_sound 76767456613 [5, 2, 3, 2, 523, 2, 7, 2, 3, 2, 5, 2, 463, 2, 3, 2, 31151, 2] 2 20 (by decide +kernel))

theorem a17 : a 17 = 12282793058071 :=
  a_succ_of 16 1535349132259 12282793058071 8 a16 prime17 (by norm_num) (by norm_num)
    (compChk_sound 1535349132259 [13, 2, 3, 2, 29, 2] 2 8 (by decide +kernel))

theorem a18 : a 18 = 147393516696851 :=
  a_succ_of 17 12282793058071 147393516696851 12 a17 prime18 (by norm_num) (by norm_num)
    (compChk_sound 12282793058071 [7, 2, 3, 2, 5, 2, 218479, 2, 3, 2] 2 12 (by decide +kernel))

theorem a19 : a 19 = 4127018467511827 :=
  a_succ_of 18 147393516696851 4127018467511827 28 a18 prime19 (by norm_num) (by norm_num)
    (compChk_sound 147393516696851 [3, 2, 4019, 2, 5, 2, 3, 2, 7, 2, 2887, 2, 3, 2, 5, 2, 26096449, 2, 3, 2, 19885763, 2, 7, 2, 3, 2] 2 28 (by decide +kernel))

end P3A072532

open P3A072532 in
theorem OMA.solution : OMA.R_oeis_a072532_R1.H1 := by
  intro n h3 h20
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h2 : 2 ≤ m := by omega
  have h19 : m ≤ 19 := by omega
  interval_cases m
  · exact step_ok 2 3 2 5 a2 prime3 (by norm_num) (by norm_num) (by norm_num)
  · exact step_ok 3 5 4 19 a3 prime4 (by norm_num) (by norm_num) (by norm_num)
  · exact step_ok 4 19 2 37 a4 prime5 (by norm_num) (by norm_num) (by norm_num)
  · exact step_ok 5 37 2 73 a5 prime6 (by norm_num) (by norm_num) (by norm_num)
  · exact step_ok 6 73 14 1021 a6 prime7 (by norm_num) (by norm_num) (by norm_num)
  · exact step_ok 7 1021 8 8167 a7 prime8 (by norm_num) (by norm_num) (by norm_num)
  · exact step_ok 8 8167 2 16333 a8 prime9 (by norm_num) (by norm_num) (by norm_num)
  · exact step_ok 9 16333 20 326659 a9 prime10 (by norm_num) (by norm_num) (by norm_num)
  · exact step_ok 10 326659 12 3919907 a10 prime11 (by norm_num) (by norm_num) (by norm_num)
  · exact step_ok 11 3919907 12 47038883 a11 prime12 (by norm_num) (by norm_num) (by norm_num)
  · exact step_ok 12 47038883 4 188155531 a12 prime13 (by norm_num) (by norm_num) (by norm_num)
  · exact step_ok 13 188155531 12 2257866371 a13 prime14 (by norm_num) (by norm_num) (by norm_num)
  · exact step_ok 14 2257866371 34 76767456613 a14 prime15 (by norm_num) (by norm_num) (by norm_num)
  · exact step_ok 15 76767456613 20 1535349132259 a15 prime16 (by norm_num) (by norm_num) (by norm_num)
  · exact step_ok 16 1535349132259 8 12282793058071 a16 prime17 (by norm_num) (by norm_num) (by norm_num)
  · exact step_ok 17 12282793058071 12 147393516696851 a17 prime18 (by norm_num) (by norm_num) (by norm_num)
  · exact step_ok 18 147393516696851 28 4127018467511827 a18 prime19 (by norm_num) (by norm_num) (by norm_num)
  · exact step_ok 19 4127018467511827 26 107302480155307501 a19 prime20 (by norm_num) (by norm_num) (by norm_num)
