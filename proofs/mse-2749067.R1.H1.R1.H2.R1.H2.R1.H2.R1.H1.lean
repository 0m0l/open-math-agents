import OMAReductions.R_mse_2749067_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
For `100000 < m <= 1000000` we check by kernel computation that `(m + 1)^2` does not divide
`m! + 1`. We use a remainder tree over blocks of `64` consecutive values. `M d a` is the product
of `(k + 1)^2` and `P d a` the product of `k + 1` for `a <= k < a + 64 * 2^d`. Given `x` with
`x = a! (mod M d a)`, the left half gets `x mod M (d - 1) a`, and the right half gets
`x * P (d - 1) a` modulo its own product. At a block, `(a + j)! mod M 0 a` is walked one factor
at a time and each test is folded into a natural-number flag. Seven shards of `2^17` values
start at `98304 + 131072 i`; the start `a!` is an exact product tree.
-/

namespace OMA.P_mse_2749067_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

/-- `(a + 1) * ... * (a + n)`. -/
def lp (a : ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun j r => Nat.mul r (Nat.add a (Nat.succ j))) n

/-- `(a + 1)^2 * ... * (a + n)^2`. -/
def lm (a : ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1
    (fun j r => Nat.mul r (Nat.mul (Nat.add a (Nat.succ j)) (Nat.add a (Nat.succ j)))) n

/-- Moduli tree: product of `(k + 1)^2` for `a <= k < a + 64 * 2^d`. -/
def M (d : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun a => lm a 64)
    (fun d r a => Nat.mul (r a) (r (Nat.add a (Nat.mul 64 (Nat.pow 2 d))))) d

/-- Product tree: product of `k + 1` for `a <= k < a + 64 * 2^d`. -/
def P (d : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun a => lp a 64)
    (fun d r a => Nat.mul (r a) (r (Nat.add a (Nat.mul 64 (Nat.pow 2 d))))) d

/-- Product of `k + 1` for `64 lo <= k < 64 (lo + n)`, split in halves. -/
def PR (d : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun lo n => lp (Nat.mul 64 lo) (Nat.mul 64 n))
    (fun _ r lo n => Nat.mul (r lo (Nat.div n 2))
      (r (Nat.add lo (Nat.div n 2)) (Nat.sub n (Nat.div n 2)))) d

/-- Walk `(a + j)!` modulo `Q`, from a start `x`. -/
def xw (a Q x : ℕ) (j : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (Nat.mod x Q)
    (fun j r => Nat.mod (Nat.mul r (Nat.add a (Nat.succ j))) Q) j

/-- Flag: `1` if every test `j < n` passes. -/
def fl (a Q x : ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1
    (fun j f => Nat.mul f (Nat.sub 1 (Nat.sub 1
      (Nat.add (Nat.mod (Nat.succ (xw a Q x j))
        (Nat.mul (Nat.add a (Nat.succ j)) (Nat.add a (Nat.succ j))))
        (Nat.sub 100001 (Nat.add a j)))))) n

/-- Remainder tree check. -/
def R (d : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun a x => Nat.beq (fl a (M 0 a) x 64) 1)
    (fun d r a x => and (r a (Nat.mod x (M d a)))
      (r (Nat.add a (Nat.mul 64 (Nat.pow 2 d)))
        (Nat.mod (Nat.mul (Nat.mod x (M d (Nat.add a (Nat.mul 64 (Nat.pow 2 d))))) (P d a))
          (M d (Nat.add a (Nat.mul 64 (Nat.pow 2 d))))))) d

theorem lp_succ (a n : ℕ) : lp a (n + 1) = lp a n * (a + n + 1) := rfl

theorem lp_eq (a n : ℕ) : lp a n * a.factorial = (a + n).factorial := by
  induction n with
  | zero => show 1 * a.factorial = a.factorial; rw [Nat.one_mul]
  | succ n ih =>
    rw [lp_succ, Nat.mul_right_comm, ih, show a + (n + 1) = (a + n) + 1 by omega,
      Nat.factorial_succ, Nat.mul_comm]

theorem lm_succ (a n : ℕ) : lm a (n + 1) = lm a n * ((a + n + 1) * (a + n + 1)) := rfl

theorem lm_dvd (a n j : ℕ) (hj : j < n) : (a + j + 1) ^ 2 ∣ lm a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lm_succ]
    rcases Nat.lt_or_ge j n with h | h
    · exact Dvd.dvd.mul_right (ih h) _
    · have : j = n := by omega
      subst this
      exact Dvd.intro_left (lm a j) (by ring)

theorem M_zero (a : ℕ) : M 0 a = lm a 64 := rfl

theorem M_succ (d a : ℕ) : M (d + 1) a = M d a * M d (a + 64 * 2 ^ d) := rfl

theorem P_zero (a : ℕ) : P 0 a = lp a 64 := rfl

theorem P_succ (d a : ℕ) : P (d + 1) a = P d a * P d (a + 64 * 2 ^ d) := rfl

theorem M_dvd (d : ℕ) : ∀ a k : ℕ, a ≤ k → k < a + 64 * 2 ^ d → (k + 1) ^ 2 ∣ M d a := by
  induction d with
  | zero =>
    intro a k h1 h2
    rw [M_zero]
    have := lm_dvd a 64 (k - a) (by simp at h2; omega)
    rwa [show a + (k - a) = k by omega] at this
  | succ d ih =>
    intro a k h1 h2
    rw [M_succ]
    rcases Nat.lt_or_ge k (a + 64 * 2 ^ d) with h | h
    · exact Dvd.dvd.mul_right (ih a k h1 h) _
    · refine Dvd.dvd.mul_left (ih _ k h ?_) _
      rw [pow_succ] at h2
      omega

theorem P_eq (d : ℕ) : ∀ a : ℕ, P d a * a.factorial = (a + 64 * 2 ^ d).factorial := by
  induction d with
  | zero => intro a; rw [P_zero, lp_eq]; rfl
  | succ d ih =>
    intro a
    rw [P_succ, Nat.mul_right_comm, ih, Nat.mul_comm, ih, pow_succ]
    congr 1
    ring

theorem PR_zero (lo n : ℕ) : PR 0 lo n = lp (64 * lo) (64 * n) := rfl

theorem PR_succ (d lo n : ℕ) :
    PR (d + 1) lo n = PR d lo (n / 2) * PR d (lo + n / 2) (n - n / 2) := rfl

theorem PR_eq (d : ℕ) : ∀ lo n : ℕ, PR d lo n * (64 * lo).factorial = (64 * (lo + n)).factorial := by
  induction d with
  | zero => intro lo n; rw [PR_zero, lp_eq]; congr 1; ring
  | succ d ih =>
    intro lo n
    rw [PR_succ, Nat.mul_right_comm, ih, Nat.mul_comm, ih]
    congr 2
    omega

theorem xw_succ (a Q x j : ℕ) : xw a Q x (j + 1) = xw a Q x j * (a + j + 1) % Q := rfl

theorem xw_eq (a Q x : ℕ) (hx : x % Q = a.factorial % Q) (j : ℕ) :
    xw a Q x j = (a + j).factorial % Q := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [xw_succ, ih, Nat.mod_mul_mod, show a + (j + 1) = (a + j) + 1 by omega,
      Nat.factorial_succ, Nat.mul_comm]

theorem fl_succ (a Q x n : ℕ) : fl a Q x (n + 1) = fl a Q x n *
    (1 - (1 - ((xw a Q x n + 1) % ((a + n + 1) * (a + n + 1)) + (100001 - (a + n))))) := rfl

theorem fl_sound (a Q x n : ℕ) (h : fl a Q x n = 1) (j : ℕ) (hj : j < n)
    (hm : 100000 < a + j) : (xw a Q x j + 1) % ((a + j + 1) * (a + j + 1)) ≠ 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fl_succ] at h
    have h := And.intro (Nat.eq_one_of_mul_eq_one_right h) (Nat.eq_one_of_mul_eq_one_left h)
    rcases Nat.lt_or_ge j n with hlt | hge
    · exact ih h.1 hlt
    · have : j = n := by omega
      subst this
      have := h.2
      omega

theorem R_zero (a x : ℕ) : R 0 a x = Nat.beq (fl a (M 0 a) x 64) 1 := rfl

theorem R_succ (d a x : ℕ) : R (d + 1) a x =
    (R d a (x % M d a) && R d (a + 64 * 2 ^ d)
      (x % M d (a + 64 * 2 ^ d) * P d a % M d (a + 64 * 2 ^ d))) := rfl

theorem R_sound (d : ℕ) : ∀ a x : ℕ, R d a x = true → x % M d a = a.factorial % M d a →
    ∀ m : ℕ, a ≤ m → m < a + 64 * 2 ^ d → 100000 < m → (m.factorial + 1) % ((m + 1) ^ 2) ≠ 0 := by
  induction d with
  | zero =>
    intro a x h hx m h1 h2 h3
    rw [R_zero, Nat.beq_eq] at h
    have hm2 : m - a < 64 := by simp at h2; omega
    have hs := fl_sound a (M 0 a) x 64 h (m - a) hm2 (by omega)
    rw [xw_eq a (M 0 a) x hx, show a + (m - a) = m by omega] at hs
    have hd := M_dvd 0 a m h1 h2
    rw [pow_two]
    intro hc
    apply hs
    rw [pow_two] at hd
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hd, ← Nat.add_mod]
    exact hc
  | succ d ih =>
    intro a x h hx m h1 h2 h3
    rw [R_succ, Bool.and_eq_true] at h
    have hdL : M d a ∣ M (d + 1) a := by rw [M_succ]; exact Dvd.intro _ rfl
    have hdR : M d (a + 64 * 2 ^ d) ∣ M (d + 1) a := by rw [M_succ]; exact Dvd.intro_left _ rfl
    rcases Nat.lt_or_ge m (a + 64 * 2 ^ d) with hc | hc
    · refine ih a _ h.1 ?_ m h1 hc h3
      rw [Nat.mod_mod_of_dvd _ (dvd_refl _), ← Nat.mod_mod_of_dvd x hdL, hx,
        Nat.mod_mod_of_dvd _ hdL]
    · refine ih _ _ h.2 ?_ m hc ?_ h3
      · rw [Nat.mod_mod_of_dvd _ (dvd_refl _), Nat.mod_mul_mod, Nat.mul_mod,
          ← Nat.mod_mod_of_dvd x hdR, hx, Nat.mod_mod_of_dvd _ hdR, ← Nat.mul_mod,
          Nat.mul_comm a.factorial, P_eq]
      · rw [pow_succ] at h2; omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def s1 : {_u : Unit // R 11 98304 (PR 14 0 1536) = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def s2 : {_u : Unit // R 11 229376 (PR 14 0 3584) = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def s3 : {_u : Unit // R 11 360448 (PR 14 0 5632) = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def s4 : {_u : Unit // R 11 491520 (PR 14 0 7680) = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def s5 : {_u : Unit // R 11 622592 (PR 14 0 9728) = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def s6 : {_u : Unit // R 11 753664 (PR 14 0 11776) = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def s7 : {_u : Unit // R 11 884736 (PR 14 0 13824) = true} := ⟨(), by decide +kernel⟩

theorem shard (a n : ℕ) (ha : a = 64 * n) (h : R 11 a (PR 14 0 n) = true) :
    ∀ m : ℕ, a ≤ m → m < a + 131072 → 100000 < m → (m.factorial + 1) % ((m + 1) ^ 2) ≠ 0 := by
  intro m h1 h2 h3
  have hp := PR_eq 14 0 n
  rw [Nat.mul_zero, Nat.factorial_zero, Nat.mul_one, Nat.zero_add, ← ha] at hp
  refine R_sound 11 a _ h ?_ m h1 (by norm_num; omega) h3
  rw [hp]

theorem all_ok (m : ℕ) (h1 : 100000 < m) (h2 : m ≤ 1000000) :
    (m.factorial + 1) % ((m + 1) ^ 2) ≠ 0 := by
  rcases Nat.lt_or_ge m 229376 with c | c
  · exact shard 98304 1536 rfl s1.2 m (by omega) (by omega) h1
  rcases Nat.lt_or_ge m 360448 with c' | c'
  · exact shard 229376 3584 rfl s2.2 m c (by omega) h1
  rcases Nat.lt_or_ge m 491520 with c | c
  · exact shard 360448 5632 rfl s3.2 m c' (by omega) h1
  rcases Nat.lt_or_ge m 622592 with c' | c'
  · exact shard 491520 7680 rfl s4.2 m c (by omega) h1
  rcases Nat.lt_or_ge m 753664 with c | c
  · exact shard 622592 9728 rfl s5.2 m c' (by omega) h1
  rcases Nat.lt_or_ge m 884736 with c' | c'
  · exact shard 753664 11776 rfl s6.2 m c (by omega) h1
  · exact shard 884736 13824 rfl s7.2 m c' (by omega) h1

end OMA.P_mse_2749067_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mse_2749067_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_2749067_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hm hB hd
  exact all_ok m hm hB (Nat.mod_eq_zero_of_dvd hd)
