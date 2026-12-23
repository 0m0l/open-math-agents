import OMAStatements.S_oeis_a073117

/-!
# A finite period-two test for the Cloitre recurrence

For a late block with quotient differences repeating every two indices, the
integer deviation from the affine two-phase solution doubles at each step.
Its endpoint is linearly bounded in the modulus. A sufficiently long block
therefore starts on that solution. Integrality forces the two digits to agree
and the state bounds force both to vanish.

Credit: @vubui
-/

namespace OMA.R_oeis_a073117_R3
open OMA.S_oeis_a073117

lemma two_phase (m : ℤ) (hm : 0 < m) (e d : ℕ → ℤ) (L : ℕ)
    (recurs : ∀ i < L, e (i+1) = 2*e i - (m+i+2)*d i)
    (periodic : ∀ i < L, d (i+2) = d i)
    (he : ∀ i ≤ L, |e i| ≤ m+i) (hd : ∀ i ≤ L+1, |d i| ≤ 1)
    (long : 18*(m+L)+27 < 2^L) : e 0 = 0 := by
  let w (i : ℕ) := 9*e i - 3*(2*d i+d (i+1))*(m+i) - 16*d i - 11*d (i+1)
  have doubles (i : ℕ) (hi : i < L) : w (i+1) = 2*w i := by
    dsimp only [w]
    rw [recurs i hi, periodic i hi]
    push_cast
    ring
  have exact_growth (i : ℕ) (hi : i ≤ L) : w i = 2^i*w 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [doubles i (by omega), ih (by omega), pow_succ]; ring
  have digit_cases (i : ℕ) (hi : i ≤ L+1) : d i = -1 ∨ d i = 0 ∨ d i = 1 := by
    have h := abs_le.mp (hd i hi)
    omega
  have limit : |w L| < 2^L := by
    have bound := abs_le.mp (he L le_rfl)
    dsimp only [w]
    rw [abs_lt]
    rcases digit_cases L (by omega) with h|h|h <;>
      rcases digit_cases (L+1) (by omega) with k|k|k <;>
      rw [h,k] <;> constructor <;> linarith
  have zero : w 0 = 0 := by
    rw [exact_growth L le_rfl, abs_mul, abs_of_pos (show 0 < (2:ℤ)^L by positivity)] at limit
    by_contra ne
    have pos := abs_pos.mpr ne
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ |w 0| by omega)
      (show 0 ≤ (2:ℤ)^L by positivity)
    linarith
  simp only [w, Nat.cast_zero, add_zero, zero_add] at zero
  have bound := abs_le.mp (he 0 (by omega))
  simp only [Nat.cast_zero, add_zero] at bound
  rcases digit_cases 0 (by omega) with h|h|h <;>
    rcases digit_cases 1 (by omega) with k|k|k <;>
    rw [h,k] at zero <;> ring_nf at zero <;> omega

variable (a u : ℤ)

lemma next_b {n : ℕ} (hn : 0 < n) : b a u (n+1) = b a u n + b a u n % (n + a) := by
  cases n with
  | zero => omega
  | succ k => rfl

lemma late_state (ha : 0 ≤ a) (n : ℕ) (hn : 0 < n) :
    -|u| ≤ b a u n ∧ b a u n ≤ ((n:ℤ)+a)^2 + |u| := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases zero : n = 0
    · subst n
      change -|u| ≤ u ∧ u ≤ (1+a)^2 + |u|
      exact ⟨neg_abs_le u, by nlinarith [le_abs_self u, sq_nonneg (1+a)]⟩
    · obtain ⟨lo, hi⟩ := ih (by omega)
      have pos : 0 < (n:ℤ)+a := by omega
      have rlo := Int.emod_nonneg (b a u n) (ne_of_gt pos)
      have rhi := Int.emod_lt_of_pos (b a u n) pos
      rw [next_b a u (by omega)]
      push_cast
      constructor <;> nlinarith


/-- Every trajectory eventually has no downward change in its quotient. -/
def H1 : Prop := ∀ a u : ℤ, 0 ≤ a →
  let q (n : ℕ) := b a u n / (n + a)
  ∃ N : ℕ, ∀ n ≥ N, q n ≤ q (n+1)

/-- On a trajectory with eventually nondecreasing quotient, one sufficiently
long finite period-two block occurs after the initial-data bound. -/
def H2 : Prop := ∀ a u : ℤ, 0 ≤ a →
  let q (n : ℕ) := b a u n / (n + a)
  let digit (n : ℕ) := q (n+1) - q n
  (∃ N : ℕ, ∀ n ≥ N, q n ≤ q (n+1)) →
  ∃ n L : ℕ, 0 < n ∧ |u| < n+a ∧ 18*((n:ℤ)+a+L)+27 < 2^L ∧
    ∀ i < L, digit (n+i+2) = digit (n+i)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073117.main := by
  intro mono window a u ha
  let q (n : ℕ) : ℤ := b a u n / (n+a)
  let digit (n : ℕ) : ℤ := q (n+1) - q n
  let defect (n : ℕ) : ℤ := b a u n - (n+a+1)*q n
  obtain ⟨n,L,hn,hu,length,repeats⟩ := window a u ha (mono a u ha)
  change ∀ i < L, digit (n+i+2) = digit (n+i) at repeats
  have advance {n : ℕ} (hn : 0 < n) : defect (n+1) =
      2 * defect n - (n + a + 2) * digit n := by
    have step := next_b a u hn
    have div := Int.emod_add_ediv_mul (b a u n) (n+a)
    change b a u n % (n+a) + q n * (n+a) = b a u n at div
    dsimp only [defect, digit]
    push_cast
    linear_combination step + div
  have late_q (n : ℕ) (hn : 0 < n) (hu : |u| < n+a) :
      -1 ≤ q n ∧ q n ≤ n+a := by
    obtain ⟨lo, hi⟩ := late_state a u ha n hn
    have pos : 0 < (n:ℤ)+a := by omega
    constructor
    · apply Int.le_ediv_of_mul_le pos
      linarith
    · have h : q n < ((n:ℤ)+a)+1 := (Int.ediv_lt_iff_lt_mul pos).mpr (by nlinarith)
      omega
  have late_defect_digit (n : ℕ) (hn : 0 < n) (hu : |u| < n+a) :
      |defect n| ≤ n+a ∧ |digit n| ≤ 1 := by
    obtain ⟨qlo, qhi⟩ := late_q n hn hu
    have pos : 0 < (n:ℤ)+a := by omega
    have pos1 : 0 < ((n+1:ℕ):ℤ)+a := by omega
    have rlo := Int.emod_nonneg (b a u n) (ne_of_gt pos)
    have rhi := Int.emod_lt_of_pos (b a u n) pos
    have div := Int.emod_add_ediv_mul (b a u n) (n+a)
    change b a u n % (n+a) + q n * (n+a) = b a u n at div
    have step := next_b a u hn
    constructor
    · have eq : defect n = b a u n % (n+a) - q n := by
        unfold defect
        linear_combination -div
      rw [eq, abs_le]
      omega
    · have lo : q n - 1 ≤ q (n+1) := by
        apply Int.le_ediv_of_mul_le pos1
        push_cast
        nlinarith
      have hi : q (n+1) < q n + 2 := by
        apply (Int.ediv_lt_iff_lt_mul pos1).mpr
        push_cast
        nlinarith
      change |q (n+1) - q n| ≤ 1
      rw [abs_le]
      omega

  have capture : defect n = 0 := by
    apply two_phase ((n:ℤ)+a) (by omega) (fun i => defect (n+i)) (fun i => digit (n+i)) L
    · intro i _
      rw [← Nat.add_assoc, advance (n := n+i) (by omega)]
      push_cast
      ring
    · intro i hi
      exact Nat.add_assoc n i 2 ▸ repeats i hi
    · intro i _
      have h := (late_defect_digit (n+i) (by omega) (by omega)).1
      push_cast at h
      linarith
    · intro i _
      exact (late_defect_digit (n+i) (by omega) (by omega)).2
    · exact length
  let x := q n
  have pos : 0 < (n:ℤ)+a := by omega
  have div := Int.emod_add_ediv_mul (b a u n) (n+a)
  change b a u n % (n+a) + x * (n+a) = b a u n at div
  change b a u n - ((n:ℤ)+a+1)*x = 0 at capture
  have remn : b a u n % (n+a) = x := by linear_combination div + capture
  have hx0 : 0 ≤ x := remn ▸ Int.emod_nonneg _ (ne_of_gt pos)
  have hx1 : x < (n:ℤ)+a := remn ▸ Int.emod_lt_of_pos _ pos
  have rem_eq (m : ℕ) (hm : n ≤ m) (form : b a u m = ((m:ℤ)+a+1)*x) :
      b a u m % (m+a) = x := by
    rw [form, show ((m:ℤ)+a+1)*x = x + x*(m+a) by ring, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt hx0 (by omega)
  have form (m : ℕ) (hm : n ≤ m) : b a u m = ((m:ℤ)+a+1)*x := by
    induction m, hm using Nat.le_induction with
    | base => linarith
    | succ m hm ih =>
      rw [next_b a u (by omega), rem_eq m hm ih, ih]
      push_cast
      ring
  exact ⟨x, n, fun m hm => by rw [next_b a u (by omega), rem_eq m hm (form m hm)]⟩

end OMA.R_oeis_a073117_R3
