import OMAReductions.R_oeis_a260683_R1

-- Reduction oeis-a260683.R1.H1.R2 of step oeis-a260683.R1.H1
-- Credit: @Eloitor

/-!
For k ≥ 2 * 3^19 write k = r + 2 * 3^j * u with r below 2 * 3^19,
j ≥ 19 and u prime to 3. Positions are numbered from zero at the units digit.
We verify the assigned part of the range 12 < k < 2324522934 in the kernel.
In fact the lowest 56 digits suffice there, so periodicity gives the same
conclusion on infinitely many translates (recurring_windows).

At the exceptional roots r = 0, 2, 8 the initial segment can persist
arbitrarily long. Cubing gives a stable multiplier for the next twenty
digits at *every* j ≥ 19. This gives another infinite exclusion
(exceptional_windows). For both cases we also restrict the leading
twenty digits and leave only a carry in the intervening positions to find.

Specifically, the two open steps ask for a carry when doubling the residue
modulo 3^d, with j+21 < d ≤ s. The low block ends at position j+20 and
the leading block starts at position s. The lemma lower_half rules out
such a carry for any number omitting the digit two.
-/

namespace OMA.R_oeis_a260683_R1_H1_R2

/-- With no digit two, each truncation is less than half its modulus. -/
lemma lower_half (x j : ℕ) (h : 2 ∉ Nat.digits 3 x) : 2 * (x % 3 ^ j) < 3 ^ j := by
  induction j generalizing x with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    rcases x.eq_zero_or_pos with rfl | hx
    · simp
    rw [Nat.digits_def' (by decide) hx, List.mem_cons, not_or] at h
    have hu := ih (x / 3) h.2
    have hv := h.1
    rw [pow_succ', Nat.mod_mul]
    omega

lemma digit_bound (x i : ℕ) (h : 2 ∉ Nat.digits 3 x) : x / 3^i % 3 ≠ 2 := by
  have ha := lower_half x (i+1) h
  rw [pow_succ, Nat.mod_mul] at ha
  intro he
  rw [he] at ha
  omega

lemma digit_eq {x y i d : ℕ} (h : x ≡ y [MOD 3^d]) (hi : i < d) :
    x / 3^i % 3 = y / 3^i % 3 := by
  have he : x % (3^i * 3) = y % (3^i * 3) := by
    rw [← pow_succ]
    exact h.of_dvd (pow_dvd_pow 3 hi)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y, he]

lemma period (j : ℕ) : 2^(2*3^j) ≡ 1 [MOD 3^(j+1)] := by
  have h := Nat.ModEq.pow_totient (show Nat.Coprime 2 (3^(j+1)) from
    (show Nat.Coprime 2 3 by decide).pow_right _)
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3), Nat.mul_comm] at h
  exact h

lemma periodic (r j t : ℕ) : 2^(r+2*3^j*t) ≡ 2^r [MOD 3^(j+1)] := by
  rw [pow_add (2:ℕ), pow_mul _ (2*3^j)]
  simpa only [one_pow, mul_one] using ((period j).pow t).mul_left (2^r)

-- Adapted from the exponent tree and modular scan in the following two results.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a102483.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA259667.conjecture_2.R1.lean (via LTS Wiki)
-- At level j, r is the exponent mod 2*3^j, x stores 2^r, and u stores 2^(2*3^j).
-- A two at position j excludes the entire subtree. At depth 19 only k itself remains.
set_option maxHeartbeats 1200000 in
lemma sieve_sound :
  let M : ℕ := 3 ^ 56
  let scan : ℕ → ℕ → Bool := Nat.rec (fun _ => false)
    (fun _ next x => Nat.beq (Nat.mod x 3) 2 || next (Nat.div x 3))
  let tree : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec
    (fun q r x _ => Nat.ble r 12 || scan 37 (Nat.div x q))
    (fun _ next q r x u =>
      Nat.beq (Nat.mod (Nat.div x q) 3) 2 ||
      (next (q*3) r x (u^3%M) &&
       next (q*3) (r+2*q) (x*u%M) (u^3%M) &&
       next (q*3) (r+2*q*2) (x*(u^2%M)%M) (u^3%M)))
  ([0, 2, 8, 24, 26, 72, 80, 126, 164, 186, 188,
      218, 240, 242, 332, 378, 386, 474, 488, 494, 560, 566, 636, 648, 650, 728,
      774, 864, 872, 882, 992, 1028] : List ℕ).all (fun r => tree 12 (3^7) r (2^r%M) (2^(2*3^7)%M)) = true →
  ∀ k : ℕ, 12 < k → k < 2 * 3 ^ 19 → k % 4374 ∈ ({0, 2, 8, 24, 26, 72, 80, 126, 164, 186, 188,
      218, 240, 242, 332, 378, 386, 474, 488, 494, 560, 566, 636, 648, 650, 728,
      774, 864, 872, 882, 992, 1028} : Finset ℕ) →
    ∃ i < 56, 2^k / 3^i % 3 = 2 := by
  intro M scan tree good k hk hb hr
  have scan_ok (s x : ℕ) (h : scan s x = true) : ∃ i < s, x / 3^i % 3 = 2 := by
    induction s generalizing x with
    | zero => cases h
    | succ s ih =>
      rcases Bool.or_eq_true_iff.mp h with hz | hn
      · exact ⟨0, by omega, by rw [pow_zero, Nat.div_one]; exact Nat.eq_of_beq_eq_true hz⟩
      · obtain ⟨i, hi, he⟩ := ih (x/3) hn
        exact ⟨i+1, by omega, by rwa [pow_succ', ← Nat.div_div_eq_div_mul]⟩
  have sound (n j r x u : ℕ) (hj : j+n = 19) (hr : k % (2*3^j) = r)
      (hx : 2^r ≡ x [MOD M]) (hu : 2^(2*3^j) ≡ u [MOD M])
      (ok : tree n (3^j) r x u = true) : ∃ i < 56, 2^k / 3^i % 3 = 2 := by
    induction n generalizing j r x u with
    | zero =>
      have ej : j = 19 := by omega
      subst j
      rw [Nat.mod_eq_of_lt hb] at hr
      subst r
      rcases Bool.or_eq_true_iff.mp ok with h | h
      · exact (Nat.not_le_of_lt hk (Nat.le_of_ble_eq_true h)).elim
      obtain ⟨i, hi, he⟩ := scan_ok 37 (x / 3^19) h
      refine ⟨19+i, by omega, ?_⟩
      rw [digit_eq (d := 56) hx (by omega), pow_add, ← Nat.div_div_eq_div_mul]
      exact he
    | succ n ih =>
      rcases Bool.or_eq_true_iff.mp ok with hz | hs
      · have hk' : r + 2*3^j*(k/(2*3^j)) = k := by rw [← hr, Nat.mod_add_div]
        have he := periodic r j (k/(2*3^j))
        rw [hk'] at he
        refine ⟨j, by omega, ?_⟩
        rw [digit_eq (he.trans (hx.of_dvd (pow_dvd_pow 3 (by omega)))) (by omega)]
        exact Nat.eq_of_beq_eq_true hz
      rcases Bool.and_eq_true_iff.mp hs with ⟨hab, hc⟩
      rcases Bool.and_eq_true_iff.mp hab with ⟨ha, hb'⟩
      have hu' : 2^(2*3^(j+1)) ≡ u^3%M [MOD M] := by
        rw [pow_succ (3:ℕ), ← Nat.mul_assoc, pow_mul]
        exact (hu.pow 3).trans (Nat.mod_modEq _ _).symm
      have he : k % (2*3^(j+1)) = r + 2*3^j*(k/(2*3^j)%3) := by
        rw [pow_succ, ← Nat.mul_assoc, Nat.mod_mul, hr]
      have ht := Nat.mod_lt (k/(2*3^j)) (by decide : 0 < 3)
      interval_cases t : k/(2*3^j)%3
      · exact ih (j+1) r x _ (by omega) (by simpa [t] using he) hx hu' ha
      · refine ih (j+1) (r+2*3^j) (x*u%M) _ (by omega) (by simpa [t] using he) ?_ hu' hb'
        rw [pow_add]
        exact (hx.mul hu).trans (Nat.mod_modEq _ _).symm
      · refine ih (j+1) (r+2*3^j*2) (x*(u^2%M)%M) _ (by omega) he ?_ hu' hc
        rw [pow_add, pow_mul _ (2*3^j)]
        exact (hx.mul ((hu.pow 2).trans (Nat.mod_modEq _ _).symm)).trans (Nat.mod_modEq _ _).symm
  have hmem : k%4374 ∈ ([0, 2, 8, 24, 26, 72, 80, 126, 164, 186, 188,
      218, 240, 242, 332, 378, 386, 474, 488, 494, 560, 566, 636, 648, 650, 728,
      774, 864, 872, 882, 992, 1028] : List ℕ) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
      List.not_mem_nil, or_false] using hr
  exact sound 12 7 (k%4374) (2^(k%4374)%M) (2^(2*3^7)%M) rfl rfl
    (Nat.mod_modEq _ _).symm (Nat.mod_modEq _ _).symm (List.all_eq_true.mp good _ hmem)

set_option maxHeartbeats 8000000 in
lemma prefix56 : ∀ k : ℕ, 12 < k → k < 2 * 3 ^ 19 → k % 4374 ∈ ({0, 2, 8, 24, 26, 72, 80, 126, 164, 186, 188,
      218, 240, 242, 332, 378, 386, 474, 488, 494, 560, 566, 636, 648, 650, 728,
      774, 864, 872, 882, 992, 1028} : Finset ℕ) →
    ∃ i < 56, 2^k / 3^i % 3 = 2 := by
  apply sieve_sound
  decide +kernel

/-- The lowest twenty digits of the normalized increment stabilize under cubing. -/
lemma increment (j : ℕ) (hj : 19 ≤ j) :
    ∃ a : ℕ, 2^(2*3^j) = 1 + 3^(j+1) * (235352482 + 3^20*a) := by
  induction j, hj using Nat.le_induction with
  | base =>
    let m : ℕ := 3^20 * 3^20
    let f : ℕ → ℕ := Nat.rec 4 (fun _ x => x^3 % m)
    have h (n : ℕ) : 2^(2*3^n) ≡ f n [MOD m] := by
      induction n with
      | zero => exact Nat.ModEq.refl _
      | succ n ih =>
        rw [pow_succ (3:ℕ), ← Nat.mul_assoc, pow_mul]
        exact (ih.pow 3).trans (Nat.mod_modEq _ _).symm
    have hc : f 19 % m = 1 + 3^20 * 235352482 := by
      dsimp only [f, m]
      decide +kernel
    let v : ℕ := 2^(2*3^19)
    refine ⟨v / m, ?_⟩
    have hv : v % m = 1 + 3^20 * 235352482 := Eq.trans (h 19) hc
    calc
      v = v % m + m * (v / m) := (Nat.mod_add_div v m).symm
      _ = _ := by rw [hv, Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc]
  | succ j hj ih =>
    obtain ⟨a, ha⟩ := ih
    let q : ℕ := 3^(j+1)
    let w : ℕ := 235352482 + 3^20*a
    obtain ⟨t, ht⟩ : 3^20 ∣ q := pow_dvd_pow _ (by omega : 20 ≤ j+1)
    obtain ⟨b, hb⟩ : 3 ∣ q := dvd_pow_self _ (by omega : j+1 ≠ 0)
    refine ⟨a + t*w^2 + t*b*w^3, ?_⟩
    rw [pow_succ (3:ℕ) j, ← Nat.mul_assoc, pow_mul, ha, pow_succ (3:ℕ) (j+1)]
    change (1 + q*w)^3 = 1 + q*3*(235352482 + 3^20*(a+t*w^2+t*b*w^3))
    calc
      _ = 1 + q*3*(w + q*w^2) + q*q*q*w^3 := by ring
      _ = 1 + q*3*(w + (3^20*t)*w^2) + q*(3^20*t)*(3*b)*w^3 := by rw [← ht, ← hb]
      _ = _ := by unfold w; ring

lemma linearize (q m c a u : ℕ) (hm : m ∣ q) :
    (1+q*(c+m*a))^u ≡ 1+q*c*u [MOD q*m] := by
  obtain ⟨t, ht⟩ := hm
  induction u with
  | zero => simp [Nat.ModEq]
  | succ u ih =>
    rw [pow_succ]
    apply (ih.mul_right (1+q*(c+m*a))).trans
    rw [show (1+q*c*u)*(1+q*(c+m*a)) =
         1+q*c*(u+1)+q*m*(a+t*c*u*(c+m*a)) by rw [ht]; ring]
    exact (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm

/-- The block of twenty digits starting at j+1 is affine in the remaining
exponent u. No exponentiation with exponent u is needed to read the block. -/
lemma block (r j u : ℕ) (hj : 19 ≤ j) :
    2^(r+2*3^j*u) / 3^(j+1) % 3^20 =
      (2^r / 3^(j+1) + 2^r * 235352482 * u) % 3^20 := by
  obtain ⟨a, ha⟩ := increment j hj
  let q := 3^(j+1)
  have he : 2^(r+2*3^j*u) ≡ 2^r + q*(2^r * 235352482 * u) [MOD q*3^20] := by
    rw [pow_add (2:ℕ), pow_mul _ (2*3^j), ha]
    have hl := linearize q (3^20) 235352482 a u (pow_dvd_pow _ (by omega : 20 ≤ j+1))
    rw [show 2^r + q*(2^r * 235352482 * u) = 2^r*(1+q*235352482*u) by ring]
    exact hl.mul_left _
  change _ % (q*3^20) = _ % (q*3^20) at he
  have hc := congrArg (· / q) he
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self,
      Nat.add_mul_div_left _ _ (by unfold q; positivity)] at hc
  exact hc

/-- Expose the first nonzero ternary digit of the quotient. -/
lemma strip (n : ℕ) (hn : 0 < n) : ∃ s u : ℕ, n = 3^s*u ∧ u%3 ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n%3 = 0
    · obtain ⟨s,u,he,hu⟩ := ih (n/3) (Nat.div_lt_self hn (by decide)) (by omega)
      refine ⟨s+1,u,?_,hu⟩
      rw [pow_succ', Nat.mul_assoc, ← he]
      omega
    · exact ⟨0,n,by simp,h⟩

lemma tail_free (x j : ℕ) (h : 2 ∉ Nat.digits 3 x) :
    2 ∉ Nat.digits 3 (x/3^j) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rcases (x/3^j).eq_zero_or_pos with hz | hp
    · simp [hz]
    rw [Nat.digits_def' (by decide) hp, List.mem_cons, not_or] at ih
    exact ih.2

/-- The leading twenty digits give disjoint half-open intervals at every scale. -/
lemma leading (x : ℕ) (hx : 3^19 ≤ x) (h : 2 ∉ Nat.digits 3 x) :
    ∃ s z : ℕ, 3^19 ≤ z ∧ z < 3^20 ∧ 2 ∉ Nat.digits 3 z ∧
      2*z*3^s ≤ 2*x ∧ 2*x < (2*z+1)*3^s := by
  let s := Nat.log 3 x - 19
  have hm : 19 ≤ Nat.log 3 x := Nat.le_log_of_pow_le (by decide) hx
  have hs : s+19 = Nat.log 3 x := Nat.sub_add_cancel hm
  have ha := Nat.pow_log_le_self 3 (show x ≠ 0 by omega)
  have hb := Nat.lt_pow_succ_log_self (by decide : 1 < 3) x
  rw [← hs, pow_add] at ha
  rw [← hs, show (s+19).succ = s+20 by omega, pow_add] at hb
  refine ⟨s, x/3^s, (Nat.le_div_iff_mul_le (by positivity)).mpr ?_,
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr ?_, tail_free x s h, ?_, ?_⟩
  · rwa [Nat.mul_comm]
  · rwa [Nat.mul_comm]
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self x _)
  · have hm' := Nat.div_add_mod x (3^s)
    have hl := lower_half x s h
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm (x/3^s)]
    omega

/-- At any exceptional root, a quotient prime to three that passes the
twenty-digit test is at least 427. -/
lemma unit_bound (r u : ℕ) (hr : r = 0 ∨ r = 2 ∨ r = 8) (hu : u % 3 ≠ 0)
    (hl : ∀ i : ℕ, i ≤ 20 → 2*((2^r * 235352482 * u) % 3^i) < 3^i) :
    427 ≤ u := by
  by_contra! h
  have check : ([0, 2, 8] : List ℕ).all (fun a =>
      (List.range 427).all (fun b => b % 3 == 0 ||
        (List.range 21).any (fun i => decide (3^i ≤ 2*((2^a * 235352482 * b) % 3^i))))) = true := by
    decide +kernel
  have ha := List.all_eq_true.mp check r (by simpa using hr)
  have hb := List.all_eq_true.mp ha u (List.mem_range.mpr h)
  rcases Bool.or_eq_true_iff.mp hb with hz | hn
  · exact hu (beq_iff_eq.mp hz)
  obtain ⟨i, hi, he⟩ := List.any_eq_true.mp hn
  exact Nat.not_le_of_lt (hl i (by have := List.mem_range.mp hi; omega)) (of_decide_eq_true he)

/-- At r = 8, the value 427 passes the block test. This is the sharp
uniform threshold for this test alone. -/
lemma threshold_attained :
    ∀ i : ℕ, i < 21 → 2*((2^8 * 235352482 * 427) % 3^i) < 3^i := by
  decide +kernel

/-- The finite check excludes repeated windows of exponents.
Taking u = 0 gives the whole initial range in the assigned classes. -/
theorem recurring_windows (r j u : ℕ) (hr : 12 < r) (hb : r < 2*3^19)
    (hc : r % 4374 ∈ ({0, 2, 8, 24, 26, 72, 80, 126, 164, 186, 188,
      218, 240, 242, 332, 378, 386, 474, 488, 494, 560, 566, 636, 648, 650, 728,
      774, 864, 872, 882, 992, 1028} : Finset ℕ)) (hj : 55 ≤ j) :
    0 < OMA.S_oeis_a260683.a260683 (r+2*3^j*u) := by
  apply List.count_pos_iff.mpr
  by_contra h
  obtain ⟨i, hi, htwo⟩ := prefix56 r hr hb hc
  exact digit_bound _ i h ((digit_eq (periodic r j u) (by omega : i < j+1)).trans htwo)

/-- A missing two in the full expansion forces every truncation of the
affine block to lie below the midpoint of its modulus. -/
lemma block_free (r j u : ℕ) (hj : 19 ≤ j)
    (h : 2 ∉ Nat.digits 3 (2^(r+2*3^j*u))) (i : ℕ) (hi : i ≤ 20) :
    2*((2^r / 3^(j+1) + 2^r * 235352482 * u) % 3^i) < 3^i := by
  have hm : 2^(r+2*3^j*u) / 3^(j+1) ≡ 2^r / 3^(j+1) + 2^r * 235352482 * u [MOD 3^20] :=
    block r j u hj
  rw [← (hm.of_dvd (pow_dvd_pow 3 hi) : _ % 3^i = _ % 3^i)]
  exact lower_half _ i (tail_free _ (j+1) h)

/-- A uniform exclusion around 0, 2 and 8 for every scale j at least 19. -/
theorem exceptional_windows (r j u : ℕ) (hr : r = 0 ∨ r = 2 ∨ r = 8)
    (hj : 19 ≤ j) (hu : u % 3 ≠ 0) (hb : u % 3^20 < 427) :
    0 < OMA.S_oeis_a260683.a260683 (r+2*3^j*u) := by
  apply List.count_pos_iff.mpr
  by_contra h
  apply Nat.not_le_of_lt hb
  apply unit_bound r _ hr
  · rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 3^20)]
  intro i hi
  have hm := ((Nat.mod_modEq u (3^20)).mul_left (2^r * 235352482)).of_dvd (pow_dvd_pow 3 hi)
  rw [(hm : _ % 3^i = _ % 3^i)]
  have he := block_free r j u hj h i hi
  have hzero : 2^r / 3^(j+1) = 0 := by
    apply Nat.div_eq_of_lt
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r ≤ 8))
      (lt_of_lt_of_le (by decide : 2^8 < 3^20) (Nat.pow_le_pow_right (by decide) (by omega)))
  simpa only [hzero, Nat.zero_add] using he

/-- The suffix agrees with a genuine exception up to digit j.
The next twenty digits constrain the unit u independently of j. -/
def H1 : Prop :=
  ∀ r j u : ℕ, (r = 0 ∨ r = 2 ∨ r = 8) → 19 ≤ j → u % 3 ≠ 0 →
    427 ≤ u % 3^20 →
    (∀ i : ℕ, i ≤ 20 → 2*((2^r * 235352482 * u) % 3^i) < 3^i) →
    let x := 2^(r + 2*3^j*u)
    ∀ s z : ℕ, 3^19 ≤ z → z < 3^20 → 2 ∉ Nat.digits 3 z →
      2*z*3^s ≤ 2*x → 2*x < (2*z+1)*3^s →
      ∃ d : ℕ, j+21 < d ∧ d ≤ s ∧ 3^d ≤ 2*(x % 3^d)

/-- For a nonexceptional base exponent, j is at most 54 and the
next twenty digits have a known affine offset. -/
def H2 : Prop :=
  ∀ r j u : ℕ, 12 < r → r < 2*3^19 → r % 4374 ∈ ({0, 2, 8, 24, 26, 72, 80, 126, 164, 186, 188,
      218, 240, 242, 332, 378, 386, 474, 488, 494, 560, 566, 636, 648, 650, 728,
      774, 864, 872, 882, 992, 1028} : Finset ℕ) →
    19 ≤ j → j < 55 → u % 3 ≠ 0 →
    (∀ i : ℕ, i ≤ j+1 → 2*(2^r % 3^i) < 3^i) →
    (∀ i : ℕ, i ≤ 20 →
      2*((2^r / 3^(j+1) + 2^r * 235352482 * u) % 3^i) < 3^i) →
    let x := 2^(r + 2*3^j*u)
    ∀ s z : ℕ, 3^19 ≤ z → z < 3^20 → 2 ∉ Nat.digits 3 z →
      2*z*3^s ≤ 2*x → 2*x < (2*z+1)*3^s →
      ∃ d : ℕ, j+21 < d ∧ d ≤ s ∧ 3^d ≤ 2*(x % 3^d)

theorem main : H1 → H2 → OMA.R_oeis_a260683_R1.H1 := by
  intro h₁ h₂ k hk hc
  apply List.count_pos_iff.mpr
  by_contra h
  have hb : 2*3^19 ≤ k := by
    by_contra! hlt
    have hw := recurring_windows k 55 0 hk hlt hc le_rfl
    rw [Nat.mul_zero, Nat.add_zero] at hw
    exact h (List.count_pos_iff.mp hw)
  let r := k % (2*3^19)
  have hr : r < 2*3^19 := Nat.mod_lt _ (by decide)
  have hr' : r % 4374 ∈ ({0, 2, 8, 24, 26, 72, 80, 126, 164, 186, 188,
      218, 240, 242, 332, 378, 386, 474, 488, 494, 560, 566, 636, 648, 650, 728,
      774, 864, 872, 882, 992, 1028} : Finset ℕ) := by
    unfold r
    rwa [Nat.mod_mod_of_dvd _ (by decide : 4374 ∣ 2*3^19)]
  obtain ⟨a,u,ha,hu⟩ := strip (k/(2*3^19)) (Nat.div_pos hb (by decide))
  let j := 19 + a
  have hj : 19 ≤ j := by unfold j; omega
  have he : r + 2*3^j*u = k := by
    unfold j r
    rw [pow_add, Nat.mul_assoc 2, Nat.mul_assoc, ← ha, ← Nat.mul_assoc]
    exact Nat.mod_add_div k _
  have hp := periodic r j u
  rw [he] at hp
  have bad : 2 ∉ Nat.digits 3 (2^(r+2*3^j*u)) := by rwa [he]
  have hupp := block_free r j u hj bad
  have hx : 3^19 ≤ 2^k := by
    exact le_trans (by decide : 3^19 ≤ 2^32) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨s,z,hz,hz',hf,hl,hh⟩ := leading _ hx h
  have goal : ∃ d : ℕ, j+21 < d ∧ d ≤ s ∧ 3^d ≤ 2*(2^k % 3^d) := by
    by_cases hsmall : r ≤ 12
    · have hroot : r = 0 ∨ r = 2 ∨ r = 8 := by
        rw [Nat.mod_eq_of_lt (by omega : r < 4374)] at hr'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
        omega
      have hzero : 2^r / 3^(j+1) = 0 := by
        apply Nat.div_eq_of_lt
        exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hsmall)
          (lt_of_lt_of_le (by decide : 2^12 < 3^20) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [hzero, Nat.zero_add] at hupp
      have hunit : 427 ≤ u % 3^20 := by
        by_contra! hlt
        exact bad (List.count_pos_iff.mp (exceptional_windows r j u hroot hj hu hlt))
      have ht := h₁ r j u hroot hj hu hunit hupp
      dsimp only at ht
      rw [he] at ht
      exact ht s z hz hz' hf hl hh
    · have hr12 : 12 < r := by omega
      have hgap : j < 55 := by
        by_contra! hge
        exact bad (List.count_pos_iff.mp (recurring_windows r j u hr12 hr hr' hge))
      have hrLow (i : ℕ) (hi : i ≤ j+1) : 2*(2^r % 3^i) < 3^i := by
        rw [← (hp.of_dvd (pow_dvd_pow 3 hi) : _ % 3^i = _ % 3^i)]
        exact lower_half _ _ h
      have ht := h₂ r j u hr12 hr hr' hj hgap hu hrLow hupp
      dsimp only at ht
      rw [he] at ht
      exact ht s z hz hz' hf hl hh
  obtain ⟨d, -, -, hd⟩ := goal
  exact Nat.not_le_of_lt (lower_half _ d h) hd

end OMA.R_oeis_a260683_R1_H1_R2
