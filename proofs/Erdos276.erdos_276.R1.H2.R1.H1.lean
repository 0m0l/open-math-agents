import OMAReductions.R_Erdos276_erdos_276_R1_H2_R1

namespace EvenCertificate

def q : ℕ := 129511502555081082458723990740612592095319437933512025195406541068394745828231264515958532145970461367703231950382110924410768870

-- A common multiple of witnesses, chosen to be smaller than the initial term.
def m : ℕ := 156108997545200082802015858782706905878650617000023644670545134808424800989896372217316890310371175992781392061513387531142104090

def states : ℕ → ℕ × ℕ :=
  Nat.rec (1 + q^2, q * (2 + q)) (fun _ p => (p.2, p.1 + p.2))

def x (i : ℕ) := (states i).1

lemma step (i : ℕ) : x (i+2) = x i + x (i+1) := by rfl

def check : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => true) (fun _ next a b =>
    decide (2 ≤ Nat.gcd m a) && next (a+b) (b+(a+b)))

lemma sound (n i : ℕ) (h : check n (x i) (x (i+1)) = true) :
    ∀ r : ℕ, r < n → 2 ≤ Nat.gcd m (x (i + 2*r)) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    change (decide (2 ≤ Nat.gcd m (x i)) && check n (x (i+2)) (x (i+2+1))) = true at h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    rintro (_ | r) hr
    · simpa using of_decide_eq_true ha
    · rw [show i + 2*r.succ = i+2 + 2*r by omega]
      exact ih (i+2) hb r (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma checked : check 2520 (x 0) (x 1) = true := by decide +kernel

lemma divides : m ∣ Nat.fib 5040 := by
  rw [Nat.fib_eq_fastFib]
  decide +kernel

end EvenCertificate

open EvenCertificate

theorem OMA.solution : OMA.R_Erdos276_erdos_276_R1_H2_R1.H1 := by
  refine ⟨x, rfl, rfl, step, ?_⟩
  intro r hr
  have h := sound 2520 0 checked r hr
  rw [Nat.zero_add] at h
  refine ⟨Nat.gcd m (x (2*r)), h, ?_, dvd_trans (Nat.gcd_dvd_left _ _) divides,
    Nat.gcd_dvd_right _ _⟩
  exact lt_of_le_of_lt (Nat.le_of_dvd (show 0 < m by decide) (Nat.gcd_dvd_left _ _))
    (show m < x 0 by decide)
