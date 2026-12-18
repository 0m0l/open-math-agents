import OMAReductions.R_oeis_a152139_R1

-- Step oeis-a152139.R1.H1: the binary realization theorem of Guibas and Odlyzko. Every word of
-- length n over any alphabet has a binary word of length n with exactly the same periods.
-- Proof (by strong induction on n, along Halava–Harju–Ilie): let p be the least positive period
-- of w and z the suffix after p (the longest border). The periods of w are 0 together with
-- p + (periods of z), so it suffices to build a binary word with period p, suffix z' (a binary
-- realization of z) and no period below p:
--  * p = n: take 0^(n-1) 1;
--  * 2p ≤ n: take z'[0, p) z'; a smaller period would give, by Fine–Wilf, a period of w dividing p;
--  * 2p > n: take z' c^d z' with d = 2p - n, where one of c = 0, 1 always works. A small period
--    of z' c^d z' makes z' constant or puts c at the last d residues modulo a divisor g > d of p;
--    both letters cannot be forced, by a Chinese remainder argument or by Fine–Wilf on z'.
-- Fine–Wilf is Mathlib's `List.HasPeriod.gcd`.
-- Credit: @58trgrgy2s-oss

namespace OMA.P_oeis_a152139_R1_H1

variable {α : Type*}

/-- `i` is a period of the length-`n` prefix of `f`. -/
def Per (f : ℕ → α) (n i : ℕ) : Prop := ∀ k, k + i < n → f k = f (k + i)

lemma per_zero (f : ℕ → α) (n : ℕ) : Per f n 0 := fun k _ => by simp

lemma per_of_le (f : ℕ → α) {n i : ℕ} (h : n ≤ i) : Per f n i := fun k hk => by omega

lemma per_congr {β : Type*} {f g : ℕ → β} {n i : ℕ} (h : ∀ k < n, f k = g k) :
    Per f n i ↔ Per g n i := by
  constructor
  · intro hp k hk
    rw [← h k (by omega), ← h (k + i) hk]
    exact hp k hk
  · intro hp k hk
    rw [h k (by omega), h (k + i) hk]
    exact hp k hk

lemma per_mono {f : ℕ → α} {n m q : ℕ} (hm : m ≤ n) (hp : Per f n q) : Per f m q :=
  fun k hk => hp k (by omega)

lemma per_shift {f : ℕ → α} {n q : ℕ} (a : ℕ) (hp : Per f n q) :
    Per (fun k => f (k + a)) (n - a) q := by
  intro k hk
  show f (k + a) = f (k + q + a)
  rw [show k + q + a = (k + a) + q by ring]
  exact hp _ (by omega)

lemma per_mod {f : ℕ → α} {n q : ℕ} (hq : 0 < q) (hp : Per f n q) :
    ∀ k < n, f k = f (k % q) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hkq : k < q
    · rw [Nat.mod_eq_of_lt hkq]
    · have h1 := hp (k - q) (by omega)
      rw [show k - q + q = k by omega] at h1
      have e : (k - q) % q = k % q := by
        have := Nat.add_mod_right (k - q) q
        rw [Nat.sub_add_cancel (by omega : q ≤ k)] at this
        exact this.symm
      rw [← h1, ih (k - q) (by omega) (by omega), e]

lemma per_of_mod {f : ℕ → α} {n q : ℕ} (h : ∀ k < n, f k = f (k % q)) : Per f n q := by
  intro k hk
  rw [h k (by omega), h (k + q) hk, Nat.add_mod_right]

lemma per_iff_list (f : ℕ → α) (n q : ℕ) :
    Per f n q ↔ List.HasPeriod (List.ofFn (fun i : Fin n => f i)) q := by
  rw [List.hasPeriod_iff_getElem?]
  simp only [List.length_ofFn, List.getElem?_ofFn]
  constructor
  · intro h i hi
    rw [dif_pos (by omega), dif_pos (by omega)]
    simp [h i (by omega)]
  · intro h k hk
    have := h k (by omega)
    rw [dif_pos (by omega), dif_pos (by omega)] at this
    simpa using this

/-- The Fine–Wilf periodicity lemma, from Mathlib's list version. -/
lemma fine_wilf {f : ℕ → α} {n p q : ℕ} (hp : Per f n p) (hq : Per f n q)
    (hlen : p + q - p.gcd q ≤ n) : Per f n (p.gcd q) := by
  rw [per_iff_list] at hp hq ⊢
  exact List.HasPeriod.gcd hp hq (by simpa using hlen)

/-- Periods at least `p` of a word with period `p` are those of its suffix after `p`, shifted. -/
lemma border {f : ℕ → α} {n p i : ℕ} (hp : Per f n p) (hpi : p ≤ i) :
    Per f n i ↔ Per (fun k => f (k + p)) (n - p) (i - p) := by
  constructor
  · intro hi k hk
    show f (k + p) = f (k + (i - p) + p)
    rw [show k + (i - p) + p = k + i by omega, ← hp k (by omega)]
    exact hi k (by omega)
  · intro hz k hk
    have h1 : f (k + p) = f (k + (i - p) + p) := hz k (by omega)
    rw [show k + (i - p) + p = k + i by omega] at h1
    rw [hp k (by omega), h1]

lemma mod_sub {g s j : ℕ} (hj1 : 1 ≤ j) (hjg : j ≤ g) (hs : 0 < s) :
    (g * s - j) % g = g - j := by
  have hm : g * s = g * (s - 1) + g := by
    rw [← Nat.mul_succ]; congr 1; omega
  have e : g * s - j = (g - j) + g * (s - 1) := by omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

section filler

/-- The word `u c^d u`, with `|u| = ℓ`. -/
def Y (u : ℕ → Bool) (ℓ d : ℕ) (c : Bool) : ℕ → Bool := fun k =>
  if k < ℓ then u k else if k < ℓ + d then c else u (k - (ℓ + d))

variable {u : ℕ → Bool} {ℓ d : ℕ}

lemma Y_lt {c : Bool} {k : ℕ} (hk : k < ℓ) : Y u ℓ d c k = u k := by
  simp [Y, hk]

lemma Y_mid {c : Bool} {k : ℕ} (h1 : ℓ ≤ k) (h2 : k < ℓ + d) : Y u ℓ d c k = c := by
  simp [Y, h2, not_lt.2 h1]

lemma Y_hi {c : Bool} {k : ℕ} (h : ℓ + d ≤ k) : Y u ℓ d c k = u (k - (ℓ + d)) := by
  unfold Y
  rw [if_neg (by omega), if_neg (by omega)]

lemma Y_per (c : Bool) : Per (Y u ℓ d c) (2 * ℓ + d) (ℓ + d) := by
  intro k hk
  rw [Y_lt (by omega), Y_hi (by omega)]
  congr 1; omega

/-- A period at most `d` spreads the filler letter over all of `u`. -/
lemma run_case {c : Bool} {q : ℕ} (hq0 : 0 < q) (hqd : q ≤ d)
    (hper : Per (Y u ℓ d c) (2 * ℓ + d) q) : ∀ k < ℓ, u k = c := by
  have key : ∀ m k, ℓ + d - k = m → k < ℓ + d → Y u ℓ d c k = c := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hm hk
      by_cases hkl : ℓ ≤ k
      · exact Y_mid hkl hk
      · rw [hper k (by omega)]
        exact ih (ℓ + d - (k + q)) (by omega) (k + q) rfl (by omega)
  intro k hk
  rw [← Y_lt (u := u) (d := d) (c := c) hk]
  exact key _ k rfl (by omega)

/-- A period strictly between `ℓ` and `ℓ + d` also makes `u` constant. -/
lemma big_case {c : Bool} {q : ℕ} (hlq : ℓ < q) (hq : q < ℓ + d)
    (hper : Per (Y u ℓ d c) (2 * ℓ + d) q) : ∀ k < ℓ, u k = c := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rw [← Y_lt (u := u) (d := d) (c := c) hk, hper k (by omega)]
    by_cases h : k + q < ℓ + d
    · exact Y_mid (by omega) h
    · rw [Y_hi (by omega)]
      exact ih _ (by omega) (by omega)

/-- A period `g > d` dividing `ℓ + d` puts the filler letter at the last `d` residues mod `g`. -/
lemma struct_case {c : Bool} {g : ℕ} (hdg : d < g) (hdvd : g ∣ ℓ + d)
    (hper : Per (Y u ℓ d c) (2 * ℓ + d) g) : ∀ k < ℓ, g - d ≤ k % g → u k = c := by
  intro k hk hr
  have hg0 : 0 < g := by omega
  obtain ⟨t, ht⟩ := hdvd
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h, mul_zero] at ht; omega
    · exact h
  have hm : g * (t - 1) + g = ℓ + d := by
    rw [← Nat.mul_succ, show (t - 1).succ = t by omega]; exact ht.symm
  have hkg : k % g < g := Nat.mod_lt _ hg0
  have hyk : Y u ℓ d c k = Y u ℓ d c (k % g) := per_mod hg0 hper k (by omega)
  have hyj : Y u ℓ d c (k % g + g * (t - 1)) =
      Y u ℓ d c ((k % g + g * (t - 1)) % g) := per_mod hg0 hper _ (by omega)
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod] at hyj
  rw [← Y_lt (u := u) (d := d) (c := c) hk, hyk, ← hyj, Y_mid (by omega) (by omega)]

/-- What a small period of `u c^d u` forces on `u`. -/
def S (u : ℕ → Bool) (ℓ d : ℕ) (c : Bool) : Prop :=
  (∀ k < ℓ, u k = c) ∨
    ∃ g, d < g ∧ g ≤ ℓ ∧ g ∣ ℓ + d ∧ Per u ℓ g ∧ ∀ k < ℓ, g - d ≤ k % g → u k = c

lemma S_of_per {c : Bool} {q : ℕ} (hq0 : 0 < q) (hq : q < ℓ + d)
    (hper : Per (Y u ℓ d c) (2 * ℓ + d) q) : S u ℓ d c := by
  by_cases h1 : q ≤ d
  · exact Or.inl (run_case hq0 h1 hper)
  by_cases h2 : ℓ < q
  · exact Or.inl (big_case h2 hq hper)
  push Not at h1 h2
  have hfw := fine_wilf hper (Y_per c) (by omega)
  have hg0 : 0 < q.gcd (ℓ + d) := Nat.gcd_pos_of_pos_left _ hq0
  have hgq : q.gcd (ℓ + d) ≤ q := Nat.gcd_le_left _ hq0
  have hgd : q.gcd (ℓ + d) ∣ ℓ + d := Nat.gcd_dvd_right _ _
  by_cases h3 : q.gcd (ℓ + d) ≤ d
  · exact Or.inl (run_case hg0 h3 hfw)
  push Not at h3
  refine Or.inr ⟨q.gcd (ℓ + d), h3, by omega, hgd, ?_, struct_case h3 hgd hfw⟩
  have hp' : Per (Y u ℓ d c) ℓ (q.gcd (ℓ + d)) := per_mono (by omega) hfw
  exact (per_congr (fun k hk => Y_lt hk)).1 hp'

lemma both_struct (hd : 0 < d) {g0 g1 : ℕ} (hd0 : d < g0) (hl0 : g0 ≤ ℓ)
    (hdv0 : g0 ∣ ℓ + d) (hp0 : Per u ℓ g0) (hc0 : ∀ k < ℓ, g0 - d ≤ k % g0 → u k = false)
    (hd1 : d < g1) (hl1 : g1 ≤ ℓ) (hdv1 : g1 ∣ ℓ + d) (hp1 : Per u ℓ g1)
    (hc1 : ∀ k < ℓ, g1 - d ≤ k % g1 → u k = true) : False := by
  have hL : Nat.lcm g0 g1 ∣ ℓ + d := Nat.lcm_dvd hdv0 hdv1
  have hLpos : 0 < Nat.lcm g0 g1 := Nat.lcm_pos (by omega) (by omega)
  have hLle : Nat.lcm g0 g1 ≤ ℓ + d := Nat.le_of_dvd (by omega) hL
  -- residues just below a common multiple
  have last0 : ∀ s, 0 < s → (g0 * s - 1) % g0 = g0 - 1 := fun s hs => mod_sub le_rfl (by omega) hs
  have last1 : ∀ s, 0 < s → (g1 * s - 1) % g1 = g1 - 1 := fun s hs => mod_sub le_rfl (by omega) hs
  rcases Nat.lt_or_ge (Nat.lcm g0 g1) (ℓ + d) with hlt | hge
  · -- the common multiple `lcm - 1` lies inside `u`
    obtain ⟨t, ht⟩ := hL
    have ht2 : 2 ≤ t := by
      rcases Nat.lt_or_ge t 2 with h | h
      · interval_cases t <;> simp_all
      · exact h
    have h2L : 2 * Nat.lcm g0 g1 ≤ ℓ + d := by
      rw [ht, mul_comm]; exact Nat.mul_le_mul_left _ ht2
    obtain ⟨s0, hs0⟩ := Nat.dvd_lcm_left g0 g1
    obtain ⟨s1, hs1⟩ := Nat.dvd_lcm_right g0 g1
    have hs0p : 0 < s0 := by
      rcases Nat.eq_zero_or_pos s0 with h | h
      · rw [h, mul_zero] at hs0; omega
      · exact h
    have hs1p : 0 < s1 := by
      rcases Nat.eq_zero_or_pos s1 with h | h
      · rw [h, mul_zero] at hs1; omega
      · exact h
    have hk : Nat.lcm g0 g1 - 1 < ℓ := by omega
    have a := hc0 _ hk (by rw [hs0, last0 s0 hs0p]; omega)
    have b := hc1 _ hk (by rw [hs1, last1 s1 hs1p]; omega)
    rw [a] at b; exact Bool.false_ne_true b
  · have hLeq : Nat.lcm g0 g1 = ℓ + d := le_antisymm hLle hge
    have hh0 : 0 < Nat.gcd g0 g1 := Nat.gcd_pos_of_pos_left _ (by omega)
    obtain ⟨a, ha⟩ := Nat.gcd_dvd_left g0 g1
    obtain ⟨b, hb⟩ := Nat.gcd_dvd_right g0 g1
    have hgl := Nat.gcd_mul_lcm g0 g1
    rw [hLeq] at hgl
    have hpab : ℓ + d = Nat.gcd g0 g1 * (a * b) := by
      apply Nat.eq_of_mul_eq_mul_left hh0
      rw [hgl]
      calc g0 * g1 = (Nat.gcd g0 g1 * a) * (Nat.gcd g0 g1 * b) := by rw [← ha, ← hb]
        _ = Nat.gcd g0 g1 * (Nat.gcd g0 g1 * (a * b)) := by ring
    obtain ⟨s0, hs0⟩ := hdv0
    obtain ⟨s1, hs1⟩ := hdv1
    have hs0p : 0 < s0 := by
      rcases Nat.eq_zero_or_pos s0 with h | h
      · rw [h, mul_zero] at hs0; omega
      · exact h
    have hs1p : 0 < s1 := by
      rcases Nat.eq_zero_or_pos s1 with h | h
      · rw [h, mul_zero] at hs1; omega
      · exact h
    -- residues near the end of the common period
    have end0 : ∀ j, 1 ≤ j → j ≤ d → (ℓ + d - j) % g0 = g0 - j := by
      intro j hj1 hjd; rw [hs0]; exact mod_sub hj1 (by omega) hs0p
    have end1 : ∀ j, 1 ≤ j → j ≤ d → (ℓ + d - j) % g1 = g1 - j := by
      intro j hj1 hjd; rw [hs1]; exact mod_sub hj1 (by omega) hs1p
    generalize hH : Nat.gcd g0 g1 = H at ha hb hgl hh0 hpab
    have ha2 : 2 ≤ a := by
      rcases Nat.lt_or_ge a 2 with h | h
      · interval_cases a
        · rw [mul_zero] at ha; omega
        · rw [mul_one] at ha
          rw [one_mul, ← hb] at hpab; omega
      · exact h
    have hb2 : 2 ≤ b := by
      rcases Nat.lt_or_ge b 2 with h | h
      · interval_cases b
        · rw [mul_zero] at hb; omega
        · rw [mul_one] at hb
          rw [mul_one, ← ha] at hpab; omega
      · exact h
    have hg0m : (g0 - 1) % H = H - 1 := by rw [ha]; exact mod_sub le_rfl (by omega) (by omega)
    have hg1m : (g1 - 1) % H = H - 1 := by rw [hb]; exact mod_sub le_rfl (by omega) (by omega)
    have x0 := hc0 (g0 - 1) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have x1 := hc1 (g1 - 1) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rcases Nat.lt_or_ge H d with hhd | hhd
    · -- Chinese remainder: a point that is `-1` mod `g0` and `-1 - H` mod `g1`
      have hcompat : g0 - 1 ≡ g1 - 1 - H [MOD Nat.gcd g0 g1] := by
        rw [hH]
        unfold Nat.ModEq
        rw [hg0m]
        have e : g1 - 1 - H = H * (b - 1) - 1 := by
          rw [Nat.mul_sub_one, ← hb]; omega
        rw [e, mod_sub le_rfl (by omega) (by omega)]
      have hk_lt := Nat.chineseRemainder'_lt_lcm hcompat (by omega) (by omega)
      have hk0 := (Nat.chineseRemainder' hcompat).prop.1
      have hk1 := (Nat.chineseRemainder' hcompat).prop.2
      generalize (Nat.chineseRemainder' hcompat : ℕ) = K at hk_lt hk0 hk1
      rw [hLeq] at hk_lt
      unfold Nat.ModEq at hk0 hk1
      rw [Nat.mod_eq_of_lt (by omega : g0 - 1 < g0)] at hk0
      rw [Nat.mod_eq_of_lt (by omega : g1 - 1 - H < g1)] at hk1
      by_cases hKl : K < ℓ
      · have y0 := hc0 K hKl (by omega)
        have y1 := hc1 K hKl (by omega)
        rw [y0] at y1; exact Bool.false_ne_true y1
      · have e0 := end0 (ℓ + d - K) (by omega) (by omega)
        have e1 := end1 (ℓ + d - K) (by omega) (by omega)
        rw [show ℓ + d - (ℓ + d - K) = K by omega] at e0 e1
        omega
    · -- Fine–Wilf on `u` gives the common period `H`
      have hlen : g0 + g1 - Nat.gcd g0 g1 ≤ ℓ := by
        have hab : a + b ≤ a * b := by nlinarith
        have := Nat.mul_le_mul_left H hab
        rw [mul_add] at this
        rw [hH]
        omega
      have hfw := fine_wilf hp0 hp1 hlen
      rw [hH] at hfw
      have e0 := per_mod hh0 hfw (g0 - 1) (by omega)
      have e1 := per_mod hh0 hfw (g1 - 1) (by omega)
      rw [hg0m, x0] at e0
      rw [hg1m, x1] at e1
      rw [← e0] at e1; exact Bool.false_ne_true e1.symm

lemma not_both (hℓ : 0 < ℓ) (hd : 0 < d) : ¬ (S u ℓ d false ∧ S u ℓ d true) := by
  rintro ⟨h0, h1⟩
  rcases h0 with h0 | ⟨g0, hd0, hl0, hdv0, hp0, hc0⟩ <;>
    rcases h1 with h1 | ⟨g1, hd1, hl1, hdv1, hp1, hc1⟩
  · have := (h0 0 hℓ).symm.trans (h1 0 hℓ); simp at this
  · have a := h0 (g1 - 1) (by omega)
    have b := hc1 (g1 - 1) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [a] at b; simp at b
  · have a := h1 (g0 - 1) (by omega)
    have b := hc0 (g0 - 1) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [a] at b; simp at b
  · exact both_struct hd hd0 hl0 hdv0 hp0 hc0 hd1 hl1 hdv1 hp1 hc1

/-- One of `u 0^d u` and `u 1^d u` has no period below `ℓ + d`. -/
lemma filler (u : ℕ → Bool) (ℓ d : ℕ) (hℓ : 0 < ℓ) (hd : 0 < d) :
    ∃ c : Bool, ∀ q, 0 < q → q < ℓ + d → ¬ Per (Y u ℓ d c) (2 * ℓ + d) q := by
  by_contra hcon
  push Not at hcon
  obtain ⟨q0, h00, h01, h02⟩ := hcon false
  obtain ⟨q1, h10, h11, h12⟩ := hcon true
  exact not_both hℓ hd ⟨S_of_per h00 h01 h02, S_of_per h10 h11 h12⟩

end filler

/-- Every word has a binary word of the same length with exactly the same periods. -/
theorem realize : ∀ (n : ℕ) (f : ℕ → α), ∃ g : ℕ → Bool, ∀ i, Per g n i ↔ Per f n i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ => false, fun i =>
      ⟨fun _ => per_of_le f (Nat.zero_le _), fun _ => per_of_le _ (Nat.zero_le _)⟩⟩
  classical
  have hex : ∃ p, 0 < p ∧ Per f n p := ⟨n, hn, per_of_le f le_rfl⟩
  obtain ⟨hp0, hpf⟩ := Nat.find_spec hex
  have hmin : ∀ i, 0 < i → i < Nat.find hex → ¬ Per f n i :=
    fun i hi hip h => Nat.find_min hex hip ⟨hi, h⟩
  have hpn : Nat.find hex ≤ n := Nat.find_min' hex ⟨hn, per_of_le f le_rfl⟩
  generalize Nat.find hex = p at hp0 hpf hmin hpn
  -- a binary word with period `p`, the right suffix and no smaller period does the job
  have key : ∀ g : ℕ → Bool, Per g n p →
      (∀ i, Per (fun k => g (k + p)) (n - p) i ↔ Per (fun k => f (k + p)) (n - p) i) →
      (∀ i, 0 < i → i < p → ¬ Per g n i) → ∀ i, Per g n i ↔ Per f n i := by
    intro g hgp hz hsmall i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact ⟨fun _ => per_zero f n, fun _ => per_zero g n⟩
    by_cases hip : i < p
    · exact ⟨fun h => absurd h (hsmall i hi hip), fun h => absurd h (hmin i hi hip)⟩
    · push Not at hip
      rw [border hgp hip, border hpf hip, hz]
  obtain ⟨z', hz'⟩ := ih (n - p) (by omega) (fun k => f (k + p))
  by_cases hpe : p = n
  · -- no proper period: `0^(n-1) 1`
    refine ⟨fun k => decide (k = n - 1), key _ (per_of_le _ (by omega)) ?_ ?_⟩
    · intro i
      exact ⟨fun _ => per_of_le _ (by omega), fun _ => per_of_le _ (by omega)⟩
    · intro i hi hip h
      have := h (n - 1 - i) (by omega)
      simp [show n - 1 - i + i = n - 1 by omega] at this
      omega
  by_cases h2 : 2 * p ≤ n
  · -- long word: prefix the first `p` letters of the suffix's realization
    have hz'p : Per z' (n - p) p := (hz' p).2 (per_shift p hpf)
    have hshift : (fun k => (fun k => if k < p then z' k else z' (k - p)) (k + p)) = z' := by
      funext k
      simp only
      rw [if_neg (by omega), Nat.add_sub_cancel]
    refine ⟨fun k => if k < p then z' k else z' (k - p), key _ ?_ ?_ ?_⟩
    · intro k hk
      simp only
      rw [if_neg (show ¬ (k + p < p) by omega)]
      by_cases hkp : k < p
      · rw [if_pos hkp, Nat.add_sub_cancel]
      · rw [if_neg hkp, show k + p - p = k - p + p by omega]
        exact hz'p (k - p) (by omega)
    · intro i
      rw [hshift]
      exact hz' i
    · intro i hi hip hg
      have hgp : Per (fun k => if k < p then z' k else z' (k - p)) n p := by
        intro k hk
        simp only
        rw [if_neg (show ¬ (k + p < p) by omega)]
        by_cases hkp : k < p
        · rw [if_pos hkp, Nat.add_sub_cancel]
        · rw [if_neg hkp, show k + p - p = k - p + p by omega]
          exact hz'p (k - p) (by omega)
      have hfw := fine_wilf hg hgp (by omega)
      have he0 : 0 < i.gcd p := Nat.gcd_pos_of_pos_left _ hi
      have hep : i.gcd p ∣ p := Nat.gcd_dvd_right i p
      have hei : i.gcd p ≤ i := Nat.gcd_le_left p hi
      have hz_e : Per (fun k => f (k + p)) (n - p) (i.gcd p) := by
        have := per_shift p hfw
        rw [hshift] at this
        exact (hz' _).1 this
      apply hmin (i.gcd p) he0 (by omega)
      apply per_of_mod
      intro k hk
      rw [per_mod hp0 hpf k hk]
      have hkp : k % p < p := Nat.mod_lt _ hp0
      have hke : k % i.gcd p < i.gcd p := Nat.mod_lt _ he0
      have e1 : f (k % p) = f (k % p + p) := hpf (k % p) (by omega)
      have e2 : f (k % p + p) = f (k % p % i.gcd p + p) := per_mod he0 hz_e (k % p) (by omega)
      rw [Nat.mod_mod_of_dvd _ hep] at e2
      have e3 : f (k % i.gcd p) = f (k % i.gcd p + p) := hpf _ (by omega)
      rw [e1, e2, ← e3]
  · -- short word: `z' c^d z'` with the filler letter from `filler`
    have hl : 0 < n - p := by omega
    have hd : 0 < 2 * p - n := by omega
    obtain ⟨c, hc⟩ := filler z' (n - p) (2 * p - n) hl hd
    have hn' : 2 * (n - p) + (2 * p - n) = n := by omega
    have hp' : n - p + (2 * p - n) = p := by omega
    refine ⟨Y z' (n - p) (2 * p - n) c, key _ ?_ ?_ ?_⟩
    · have := Y_per (u := z') (ℓ := n - p) (d := 2 * p - n) c
      rw [hn', hp'] at this
      exact this
    · intro i
      rw [← hz' i]
      apply per_congr
      intro k hk
      show Y z' (n - p) (2 * p - n) c (k + p) = z' k
      rw [Y_hi (by omega)]
      congr 1; omega
    · intro i hi hip
      have := hc i hi (by omega)
      rwa [hn'] at this

lemma per_comp_inj {β γ : Type*} {e : β → γ} (he : Function.Injective e) (g : ℕ → β) (n i : ℕ) :
    Per (fun k => e (g k)) n i ↔ Per g n i :=
  ⟨fun h k hk => he (h k hk), fun h k hk => congrArg e (h k hk)⟩

lemma cor_iff {m : ℕ} {β : Type*} (x : Fin m → β) (f : ℕ → β)
    (hf : ∀ k (h : k < m), f k = x ⟨k, h⟩) (i : Fin m) :
    (∀ j k : Fin m, k.val = i.val + j.val → x k = x j) ↔ Per f m i.val := by
  constructor
  · intro h k hk
    rw [hf k (by omega), hf (k + i.val) hk]
    exact (h ⟨k, by omega⟩ ⟨k + i.val, hk⟩ (by simp only; omega)).symm
  · intro h j k hjk
    have := h j.val (by omega)
    rw [hf j.val j.isLt, hf (j.val + i.val) (by omega)] at this
    rw [this]
    congr 1
    ext
    simp only
    omega

end OMA.P_oeis_a152139_R1_H1

theorem OMA.solution : OMA.R_oeis_a152139_R1.H1 := by
  intro m q hm x
  classical
  let f : ℕ → Fin q := fun k => if h : k < m then x ⟨k, h⟩ else x ⟨0, hm⟩
  obtain ⟨g, hg⟩ := OMA.P_oeis_a152139_R1_H1.realize m f
  let e : Bool → Fin 2 := fun b => if b then 1 else 0
  have he : Function.Injective e := by
    intro a b h
    cases a <;> cases b <;> simp_all [e]
  refine ⟨fun k => e (g k.val), ?_⟩
  funext i
  unfold OMA.S_oeis_a152139.cor
  rw [decide_eq_decide,
    OMA.P_oeis_a152139_R1_H1.cor_iff (fun k : Fin m => e (g k.val)) (fun k => e (g k))
      (fun k h => rfl) i,
    OMA.P_oeis_a152139_R1_H1.cor_iff x f (fun k h => by simp [f, h]) i,
    OMA.P_oeis_a152139_R1_H1.per_comp_inj he, hg]
