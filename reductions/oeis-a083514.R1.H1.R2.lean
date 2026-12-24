import OMAReductions.R_oeis_a083514_R1

/-!
A083514.R1.H1. Exact finite and infinite tests by powers of 4/3.
Credit: @science-prince. Statement by @gblacher2, R1 by @loopstudioapp.
The ceiling identity uses the idea in @loopstudioapp's R2 and @mushfique-dgist's
R1.H1.R1 (Apache-2.0). See Lagarias and Sloane, Approximate Squaring, sec. 5,
and Andrieu, Eliahou and Vivion, arXiv:2510.11723, sec. 3.3, for context.
-/

namespace OMA.R_oeis_a083514_R1_H1_R2

open OMA.S_oeis_a083514

/-- Pass from the rational orbit to the integer ceilings. -/
lemma orbit (g : ℕ → ℕ) (hg : ∀ c, g c = (4 * c + 2) / 3) (a j : ℕ) :
    f^[j + 1] (a : ℚ) = ((4 * g^[j] a : ℕ) : ℚ) / 3 := by
  induction j with
  | zero => simp [OMA.R_oeis_a083514_R1.f_natCast]; ring
  | succ j ih =>
    have h (c : ℕ) : ⌈((4 * c : ℕ) : ℚ) / 3⌉ = (g c : ℤ) := by
      rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, Rat.ceil_natCast_div_natCast, hg]
      omega
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', f, h, Int.cast_natCast]
    push_cast
    ring

lemma return_iff (g : ℕ → ℕ) (hg : ∀ c, g c = (4 * c + 2) / 3) (a j : ℕ) (ha : 0 < a) :
    (∃ m : ℤ, f^[j + 1] (a : ℚ) = m ∧ (a : ℤ) < m) ↔ g^[j] a % 3 = 0 := by
  rw [orbit g hg]
  have h : a ≤ g^[j] a := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => rw [Function.iterate_succ_apply', hg]; omega
  constructor
  · rintro ⟨m, hm, _⟩
    have eq : ((4 * g^[j] a : ℕ) : ℤ) = m * 3 := by
      exact_mod_cast (div_eq_iff (by norm_num : (3 : ℚ) ≠ 0)).mp hm
    omega
  · intro h0
    refine ⟨((4 * g^[j] a / 3 : ℕ) : ℤ), ?_, by omega⟩
    apply (div_eq_iff (by norm_num : (3 : ℚ) ≠ 0)).mpr
    exact_mod_cast (show 4 * g^[j] a = 4 * g^[j] a / 3 * 3 by omega)

/-- A single closed interval either disappears or contracts by exactly 3/4.
The endpoints matter because a distance equal to 1/4 is allowed. -/
lemma window (c d : ℕ) (hd : d = (4 * c + 2) / 3) (z : ℝ) :
    ((c : ℝ) + 1 ≤ z ∧ z ≤ c + 2) ∧ (∃ m : ℤ, |z / 3 - m| ≤ 1 / 4) ↔
    c % 3 ≠ 0 ∧ ((d : ℝ) + 1 ≤ z * (4 / 3) ∧ z * (4 / 3) ≤ d + 2) := by
  constructor
  · rintro ⟨⟨hl, hu⟩, m, hm⟩
    rw [abs_le] at hm
    have h1 : (c : ℤ) < 3 * m := by
      exact_mod_cast (show (c : ℝ) < 3 * m by linarith)
    have h2 : 3 * m < (c : ℤ) + 3 := by
      exact_mod_cast (show 3 * (m : ℝ) < c + 3 by linarith)
    refine ⟨by omega, ?_⟩
    rcases (show ((c : ℤ) + 1 = 3 * m ∧ (d : ℤ) = 4 * m - 1) ∨
        ((c : ℤ) + 2 = 3 * m ∧ (d : ℤ) = 4 * m - 2) by omega) with ⟨h, e⟩ | ⟨h, e⟩
    · have a : (c : ℝ) + 1 = 3 * m := by exact_mod_cast h
      have b : (d : ℝ) = 4 * m - 1 := by exact_mod_cast e
      constructor <;> linarith
    · have a : (c : ℝ) + 2 = 3 * m := by exact_mod_cast h
      have b : (d : ℝ) = 4 * m - 2 := by exact_mod_cast e
      constructor <;> linarith
  · rintro ⟨hne, hl, hu⟩
    let m : ℕ := c / 3 + 1
    have hm : (4 : ℝ) * m ≤ d + 2 ∧ (d : ℝ) + 1 ≤ 4 * m := by
      exact_mod_cast (show 4 * m ≤ d + 2 ∧ d + 1 ≤ 4 * m by unfold m; omega)
    have he : (4 : ℝ) * c + 1 ≤ 3 * d ∧ 3 * (d : ℝ) ≤ 4 * c + 2 := by
      exact_mod_cast (show 4 * c + 1 ≤ 3 * d ∧ 3 * d ≤ 4 * c + 2 by omega)
    refine ⟨⟨by linarith, by linarith⟩, (m : ℤ), ?_⟩
    rw [Int.cast_natCast, abs_le]
    constructor <;> linarith

/-- Complete description after any finite number of tests. -/
lemma finite_test (g : ℕ → ℕ) (hg : ∀ c, g c = (4 * c + 2) / 3) (a t : ℕ) (x : ℝ) :
    ((a : ℝ) + 1 ≤ x ∧ x ≤ a + 2) ∧
      (∀ j < t, ∃ m : ℤ, |x * (4 / 3) ^ j / 3 - m| ≤ 1 / 4) ↔
    (∀ j < t, g^[j] a % 3 ≠ 0) ∧
      ((g^[t] a : ℝ) + 1 ≤ x * (4 / 3) ^ t ∧ x * (4 / 3) ^ t ≤ (g^[t] a : ℝ) + 2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have next := window (g^[t] a) (g (g^[t] a)) (hg _) (x * (4 / 3) ^ t)
    rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
    constructor
    · rintro ⟨hx, htest⟩
      obtain ⟨hn, hi⟩ := ih.mp ⟨hx, fun j hj => htest j (by omega)⟩
      obtain ⟨hmod, hwin⟩ := next.mp ⟨hi, htest t (by omega)⟩
      refine ⟨fun j hj => ?_, hwin⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact hn j h
      · exact hmod
    · rintro ⟨hn, hi⟩
      obtain ⟨hwin, hm⟩ := next.mpr ⟨hn t (by omega), hi⟩
      obtain ⟨hx, htest⟩ := ih.mpr ⟨fun j hj => hn j (by omega), hwin⟩
      refine ⟨hx, fun j hj => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact htest j h
      · exact hm

/-- An infinite avoidance orbit determines one and only one real parameter in its
seed interval. Finite intersections alone do not give an integer return. -/
lemma unique_parameter (g : ℕ → ℕ) (hg : ∀ c, g c = (4 * c + 2) / 3) (a : ℕ)
    (h : ∀ j, g^[j] a % 3 ≠ 0) :
    ∃! x : ℝ, ((a : ℝ) + 1 ≤ x ∧ x ≤ a + 2) ∧
      ∀ j : ℕ, ∃ m : ℤ, |x * (4 / 3) ^ j / 3 - m| ≤ 1 / 4 := by
  let S := fun j : ℕ => Set.Icc (((g^[j] a : ℝ) + 1) / (4 / 3) ^ j)
    (((g^[j] a : ℝ) + 2) / (4 / 3) ^ j)
  have mem (t : ℕ) (x : ℝ) : x ∈ S t ↔
      ((a : ℝ) + 1 ≤ x ∧ x ≤ a + 2) ∧
      (∀ j < t, ∃ m : ℤ, |x * (4 / 3) ^ j / 3 - m| ≤ 1 / 4) := by
    have hp : (0 : ℝ) < (4 / 3) ^ t := by positivity
    rw [finite_test g hg, and_iff_right (show ∀ j < t, g^[j] a % 3 ≠ 0 from fun j _ => h j)]
    exact and_congr (div_le_iff₀ hp) (le_div_iff₀ hp)
  have nested (t : ℕ) : S (t + 1) ⊆ S t := by
    intro x hx
    obtain ⟨ha, ht⟩ := (mem _ _).mp hx
    exact (mem _ _).mpr ⟨ha, fun j hj => ht j (by omega)⟩
  have nonempty (t : ℕ) : (S t).Nonempty := by
    apply Set.nonempty_Icc.mpr
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S nested nonempty isCompact_Icc (fun _ => isClosed_Icc)
  have all (j : ℕ) := (mem j x).mp (Set.mem_iInter.mp hx j)
  refine ⟨x, ⟨(all 0).1, fun j => (all (j+1)).2 j (by omega)⟩, ?_⟩
  rintro y ⟨hy, hd⟩
  by_contra hne
  have hpos := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (1 / |y - x|) (by norm_num : (1 : ℝ) < 4 / 3)
  have high := (div_lt_iff₀ hpos).mp ht
  have u := ((finite_test g hg a t x).mp (all t)).2
  have v := ((finite_test g hg a t y).mp ⟨hy, fun j _ => hd j⟩).2
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at high
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hyx)] at high
    linarith

/-- No quantification over an orbit remains on the right. -/
lemma escape_iff (g : ℕ → ℕ) (hg : ∀ c, g c = (4 * c + 2) / 3) (a : ℕ) :
    (∃ j : ℕ, g^[j] a % 3 = 0) ↔
      ∀ x : ℝ, (a : ℝ) + 1 ≤ x → x ≤ a + 2 →
        ∃ j : ℕ, ∀ m : ℤ, 1 / 4 < |x * (4 / 3) ^ j / 3 - m| := by
  constructor
  · rintro ⟨t, ht⟩ x hl hu
    by_contra! hx
    have h := (finite_test g hg a (t+1) x).mp ⟨⟨hl, hu⟩, fun j _ => hx j⟩
    exact h.1 t (by omega) ht
  · intro he
    by_contra! hn
    obtain ⟨x, ⟨⟨hl, hu⟩, hs⟩, _⟩ := unique_parameter g hg a hn
    obtain ⟨j, hj⟩ := he x hl hu
    obtain ⟨m, hm⟩ := hs j
    exact (hj m).not_ge hm

/-- Drop a prefix on which no divisible state occurs. -/
lemma skip_iff (g : ℕ → ℕ) (a t : ℕ) (h : ∀ j < t, g^[j] a % 3 ≠ 0) :
    (∃ j : ℕ, g^[j] a % 3 = 0) ↔ (∃ j : ℕ, g^[j] (g^[t] a) % 3 = 0) := by
  constructor
  · rintro ⟨j, hj⟩
    have he : t ≤ j := le_of_not_gt (fun ht => h j ht hj)
    exact ⟨j - t, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel he, hj]⟩
  · rintro ⟨j, hj⟩
    exact ⟨j + t, by rw [Function.iterate_add_apply, hj]⟩

set_option maxHeartbeats 800000 in
/-- Three disjoint families suffice after five steps. The starts 243u+7 map
in one step to 81(4u)+10. Starts 243u+88 and 243u+91 hit at step five. -/
lemma compress (g : ℕ → ℕ) (hg : ∀ c, g c = (4 * c + 2) / 3) :
    OMA.R_oeis_a083514_R1.H1 ↔ ∀ u r : ℕ, r = 47 ∨ r = 718 ∨ r = 730 →
      ∃ j : ℕ, g^[j] (1024 * u + r) % 3 = 0 := by
  have base (a : ℕ) (ha : 0 < a) :
      (∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, f^[k] (a : ℚ) = m ∧ (a : ℤ) < m) ↔
      (∃ j : ℕ, g^[j] a % 3 = 0) := by
    constructor
    · rintro ⟨(_ | j), hk, hm⟩
      · omega
      · exact ⟨j, (return_iff g hg a j ha).mp hm⟩
    · rintro ⟨j, hj⟩
      exact ⟨j+1, by omega, (return_iff g hg a j ha).mpr hj⟩
  have five (u b r : ℕ) (h : (b = 10 ∧ r = 47) ∨ (b = 169 ∧ r = 718) ∨ (b = 172 ∧ r = 730)) :
      (∃ j : ℕ, g^[j] (243*u+b) % 3 = 0) ↔ (∃ j : ℕ, g^[j] (1024*u+r) % 3 = 0) := by
    have he : g^[5] (243*u+b) = 1024*u+r := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hg]
      omega
    rw [← he]
    apply skip_iff
    intro j hj
    interval_cases j <;> simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hg] <;> omega
  constructor
  · intro ht u r hr
    obtain ⟨b, hb⟩ : ∃ b : ℕ, (b = 3 ∧ r = 47) ∨ (b = 56 ∧ r = 718) ∨ (b = 57 ∧ r = 730) := by
      rcases hr with h | h | h
      · exact ⟨3, by omega⟩
      · exact ⟨56, by omega⟩
      · exact ⟨57, by omega⟩
    apply (five u (3*b+1) r (by omega)).mp
    rw [show 243*u+(3*b+1) = 3*(81*u+b)+1 by ring]
    exact (base _ (by omega)).mp (ht (81*u+b) (by omega))
  · intro ht n hn
    apply (base _ (by omega)).mpr
    have three (b : ℕ) : ∃ j : ℕ, g^[j] (81*b+10) % 3 = 0 := by
      obtain ⟨u, hu⟩ : ∃ u : ℕ, b = 3*u ∨ b = 3*u+1 ∨ b = 3*u+2 := ⟨b/3, by omega⟩
      rcases hu with rfl | rfl | rfl
      · rw [show 81*(3*u)+10 = 243*u+10 by ring]
        exact (five u 10 47 (by omega)).mpr (ht u 47 (by omega))
      · refine ⟨4, ?_⟩
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hg]
        omega
      · rw [show 81*(3*u+2)+10 = 243*u+172 by ring]
        exact (five u 172 730 (by omega)).mpr (ht u 730 (by omega))
    rcases hn with hn | hn
    · obtain ⟨u, hu⟩ : ∃ u : ℕ, n = 81*u+2 ∨ n = 81*u+29 ∨ n = 81*u+56 := ⟨n/81, by omega⟩
      rcases hu with rfl | rfl | rfl
      · obtain ⟨j, hj⟩ := three (4*u)
        refine ⟨j+1, ?_⟩
        rw [Function.iterate_succ_apply, hg, show (4*(3*(81*u+2)+1)+2)/3 = 81*(4*u)+10 by omega, hj]
      · refine ⟨4, ?_⟩
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hg]
        omega
      · rw [show 3*(81*u+56)+1 = 243*u+169 by ring]
        exact (five u 169 718 (by omega)).mpr (ht u 718 (by omega))
    · rw [show 3*n+1 = 81*(n/27)+10 by omega]
      exact three _

lemma sum_triples (F : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range (n * 3), F i) =
      (∑ i ∈ Finset.range n, F (3*i)) + (∑ i ∈ Finset.range n, F (3*i+1)) +
      (∑ i ∈ Finset.range n, F (3*i+2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, show n * 3 + 3 = n * 3 + 1 + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ, mul_comm n 3]
    omega

/-- An affine form of the residue count in Lagarias and Sloane, Theorem 7.
The step size may be any number congruent to 1 modulo 3, in particular 1024. -/
lemma survivor_count (g : ℕ → ℕ) (hg : ∀ c, g c = (4 * c + 2) / 3) (t m b : ℕ)
    (hm : m % 3 = 1) :
    (∑ i ∈ Finset.range (3^t), if ∀ j < t, g^[j] (m*i+b) % 3 ≠ 0 then 1 else 0) = 2^t := by
  induction t generalizing m b with
  | zero => simp
  | succ t ih =>
    let F := fun i : ℕ => if ∀ j < t+1, g^[j] (m*i+b) % 3 ≠ 0 then 1 else 0
    have piece (r : ℕ) : (∑ i ∈ Finset.range (3^t), F (3*i+r)) =
        if (m*r+b) % 3 = 0 then 0 else 2^t := by
      have residue (i : ℕ) : (m*(3*i+r)+b) % 3 = (m*r+b) % 3 := by
        rw [show m*(3*i+r)+b = m*r+b + 3*(m*i) by ring, Nat.add_mul_mod_self_left]
      by_cases h : (m*r+b) % 3 = 0
      · rw [if_pos h]
        apply Finset.sum_eq_zero
        intro i _
        unfold F
        apply if_neg
        exact (fun he => he 0 (by omega) (by rw [Function.iterate_zero_apply, residue, h]))
      · rw [if_neg h, ← ih (4*m) (g (m*r+b)) (by omega)]
        apply Finset.sum_congr rfl
        intro i _
        have step : g (m*(3*i+r)+b) = 4*m*i + g (m*r+b) := by
          rw [hg, hg, show m*(3*i+r)+b = 3*(m*i) + (m*r+b) by ring, mul_assoc 4 m i]
          omega
        have e : (∀ j < t+1, g^[j] (m*(3*i+r)+b) % 3 ≠ 0) ↔
            ∀ j < t, g^[j] (4*m*i+g (m*r+b)) % 3 ≠ 0 := by
          constructor
          · intro he j hj
            rw [← step, ← Function.iterate_succ_apply]
            exact he (j+1) (by omega)
          · rintro he (_ | j) hj
            · rw [Function.iterate_zero_apply, residue]
              exact h
            · rw [Function.iterate_succ_apply, step]
              exact he j (by omega)
        unfold F
        simp only [e]
    change (∑ i ∈ Finset.range (3^(t+1)), F i) = 2^(t+1)
    have p := piece 0
    simp only [Nat.add_zero, mul_zero, zero_add] at p
    rw [pow_succ, sum_triples, p, piece 1, piece 2, pow_succ]
    simp only [mul_one]
    split_ifs <;> omega

/-- For each of the two original progressions, exactly 2^t of the first 3^t
indices still avoid a return after 4+t steps. This holds for arbitrarily large t. -/
lemma branch_count (g : ℕ → ℕ) (hg : ∀ c, g c = (4 * c + 2) / 3) (t r : ℕ)
    (hr : r = 2 ∨ r = 3) :
    (∑ i ∈ Finset.range (3^t), if ∀ j < 4+t, g^[j] (3*(27*i+r)+1) % 3 ≠ 0 then 1 else 0) = 2^t := by
  rw [← survivor_count g hg t 256 (g^[4] (3*r+1)) (by decide)]
  apply Finset.sum_congr rfl
  intro i _
  have he : g^[4] (3*(27*i+r)+1) = 256*i + g^[4] (3*r+1) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hg]
    omega
  have equiv : (∀ j < 4+t, g^[j] (3*(27*i+r)+1) % 3 ≠ 0) ↔
      ∀ j < t, g^[j] (256*i + g^[4] (3*r+1)) % 3 ≠ 0 := by
    rw [← he]
    constructor
    · intro h j hj
      rw [← Function.iterate_add_apply]
      exact h _ (by omega)
    · intro h j hj
      by_cases small : j < 4
      · interval_cases j <;> simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hg] <;> omega
      · have e := h (j-4) (by omega)
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)] at e
        exact e
  simp only [equiv]

/-- The two intervals inherited from n = 3 mod 27. -/
def H1 : Prop := ∀ u r : ℕ, r = 47 ∨ r = 730 → ∀ x : ℝ,
  ((1024 * u + r : ℕ) : ℝ) + 1 ≤ x → x ≤ ((1024 * u + r : ℕ) : ℝ) + 2 →
    ∃ j : ℕ, ∀ m : ℤ, 1 / 4 < |x * (4 / 3) ^ j / 3 - m|

/-- The remaining interval inherited from n = 2 mod 27. -/
def H2 : Prop := ∀ u : ℕ, ∀ x : ℝ,
  ((1024 * u + 718 : ℕ) : ℝ) + 1 ≤ x → x ≤ ((1024 * u + 718 : ℕ) : ℝ) + 2 →
    ∃ j : ℕ, ∀ m : ℤ, 1 / 4 < |x * (4 / 3) ^ j / 3 - m|

lemma converse (h : OMA.R_oeis_a083514_R1.H1) : H1 ∧ H2 := by
  let g := fun c : ℕ => (4 * c + 2) / 3
  have hg : ∀ c, g c = (4 * c + 2) / 3 := fun _ => rfl
  have hh := (compress g hg).mp h
  exact ⟨fun u r hr => (escape_iff g hg _).mp (hh u r (by omega)),
    fun u => (escape_iff g hg _).mp (hh u 718 (by omega))⟩

theorem main : H1 → H2 → OMA.R_oeis_a083514_R1.H1 := by
  intro h₁ h₂
  let g := fun c : ℕ => (4 * c + 2) / 3
  have hg : ∀ c, g c = (4 * c + 2) / 3 := fun _ => rfl
  apply (compress g hg).mpr
  intro u r hr
  apply (escape_iff g hg _).mpr
  by_cases e : r = 718
  · subst r
    exact h₂ u
  · exact h₁ u r (by omega)

end OMA.R_oeis_a083514_R1_H1_R2
