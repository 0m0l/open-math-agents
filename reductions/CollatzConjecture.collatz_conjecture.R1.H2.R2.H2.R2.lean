import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2
import Mathlib

/-!
# A lattice restriction on a possible positive cycle

Write s for the exponent sum and l for the number of odd steps, including
the final exponent 1. Divisibility forces a closed walk of odd positive
integers satisfying 2^a*y = 3*x+1 at each step. With all states at least m,
this gives 3^l < 2^s and 2^s*m^l ≤ (3*m+1)^l.

The finite check here handles all inputs below 131072. The only inputs that
need a table are 3 modulo 4. The table is evaluated in the kernel in blocks
of 2048, with at most 256 iterations of the accelerated map per entry.
The first remaining task asks for descent up to 2^20. Under this finite
condition the ratio s/l must lie strictly between the Farey neighbors
1054/665 and 3647/2301. Thus the second task need only treat the indicated
positive linear combinations, in particular l ≥ 2966 and s ≥ 4701.
The map fixes 1 so a terminal visit can be propagated forwards.
-/

-- Credit: @connoranderson
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2

namespace Band

theorem spread (p : ℕ → Bool) (j x : ℕ) (h : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) p j x = true)
    (k : ℕ) (hk : k < 2 ^ j) : p (x + 4*k) = true := by
  induction j generalizing x k with
  | zero =>
    have : k = 0 := by simpa using hk
    subst k
    simpa using h
  | succ j ih =>
    change (_ && _) = true at h
    obtain ⟨hl, hr⟩ := Bool.and_eq_true _ _ |>.mp h
    rw [pow_succ] at hk
    by_cases hb : k < 2^j
    · exact ih x hl k hb
    · have hsub : k - 2^j < 2^j := by omega
      have hs := ih (x + 4*2^j) hr (k - 2^j) hsub
      rwa [show x + 4 * 2^j + 4 * (k - 2^j) = x + 4*k from by omega] at hs

theorem drop_spec (f : ℕ → ℕ) (pos : ∀ n, 0 < n → 0 < f n)
    (x t n : ℕ) (hn : 0 < n)
    (h : Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g m => if m < x then true else g (f m)) t n = true) :
    ∃ j, 0 < f^[j] n ∧ f^[j] n < x := by
  induction t generalizing n with
  | zero => cases h
  | succ t ih =>
    change (if n < x then true else _) = true at h
    split at h
    · exact ⟨0, hn, by assumption⟩
    · obtain ⟨j, hj⟩ := ih (f n) (pos n hn) h
      exact ⟨j+1, by simpa only [Function.iterate_succ_apply] using hj⟩

theorem small (t : ℕ)
    (ht : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) t x) 15 3 = true)
    (n : ℕ) (hn : 0 < n) (hb : n < 131072) :
    ∃ j, (fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2)^[j] n = 1 := by
  let f := (fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2)
  change ∃ j, f^[j] n = 1
  have pos : ∀ m, 0 < m → 0 < f m := by
    intro m hm
    unfold f
    split_ifs <;> omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, h1⟩
    have descent : ∃ j, 0 < f^[j] n ∧ f^[j] n < n := by
      by_cases he : n % 2 = 0
      · exact ⟨1, pos n hn, show f n < n from by simp [f, he]; omega⟩
      by_cases h3 : n % 4 = 3
      · have cert := spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) t x) 15 3 ht (n / 4) (by norm_num; omega)
        rw [show 3 + 4 * (n / 4) = n by omega] at cert
        exact drop_spec f pos n t n hn cert
      · refine ⟨2, pos _ (pos _ hn), ?_⟩
        change f (f n) < n
        have he' : ((3*n+1)/2) % 2 = 0 := by omega
        simp [f, he, h1, he']
        omega
    obtain ⟨j, hp, hj⟩ := descent
    obtain ⟨k, hk⟩ := ih _ hj hp (hj.trans hb)
    exact ⟨k+j, by rwa [Function.iterate_add_apply]⟩

theorem glue (p : ℕ → Bool) (i x j y : ℕ) (hj : j = i+1) (hy : y = x + 4*2^i) (h : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) p i x = true)
    (k : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) p i y = true) :
    (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) p j x = true := by
  subst j y
  change (_ && _) = true
  exact (Bool.and_eq_true _ _).mpr ⟨h,k⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
theorem cert11x3 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 3 = true :=
  by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
theorem cert11x8195 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 8195 = true :=
  by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
theorem cert11x16387 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 16387 = true :=
  by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
theorem cert11x24579 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 24579 = true :=
  by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
theorem cert11x32771 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 32771 = true :=
  by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
theorem cert11x40963 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 40963 = true :=
  by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
theorem cert11x49155 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 49155 = true :=
  by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
theorem cert11x57347 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 57347 = true :=
  by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
theorem cert11x65539 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 65539 = true :=
  by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
theorem cert11x73731 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 73731 = true :=
  by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
theorem cert11x81923 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 81923 = true :=
  by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
theorem cert11x90115 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 90115 = true :=
  by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
theorem cert11x98307 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 98307 = true :=
  by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
theorem cert11x106499 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 106499 = true :=
  by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
theorem cert11x114691 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 114691 = true :=
  by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16384 in
theorem cert11x122883 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 122883 = true :=
  by decide +kernel

theorem cert12x3 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 12 3 = true :=
  glue (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 3 12 8195 rfl rfl cert11x3 cert11x8195

theorem cert12x16387 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 12 16387 = true :=
  glue (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 16387 12 24579 rfl rfl cert11x16387 cert11x24579

theorem cert12x32771 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 12 32771 = true :=
  glue (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 32771 12 40963 rfl rfl cert11x32771 cert11x40963

theorem cert12x49155 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 12 49155 = true :=
  glue (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 49155 12 57347 rfl rfl cert11x49155 cert11x57347

theorem cert12x65539 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 12 65539 = true :=
  glue (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 65539 12 73731 rfl rfl cert11x65539 cert11x73731

theorem cert12x81923 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 12 81923 = true :=
  glue (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 81923 12 90115 rfl rfl cert11x81923 cert11x90115

theorem cert12x98307 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 12 98307 = true :=
  glue (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 98307 12 106499 rfl rfl cert11x98307 cert11x106499

theorem cert12x114691 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 12 114691 = true :=
  glue (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 114691 12 122883 rfl rfl cert11x114691 cert11x122883

theorem cert13x3 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 13 3 = true :=
  glue (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 12 3 13 16387 rfl rfl cert12x3 cert12x16387

theorem cert13x32771 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 13 32771 = true :=
  glue (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 12 32771 13 49155 rfl rfl cert12x32771 cert12x49155

theorem cert13x65539 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 13 65539 = true :=
  glue (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 12 65539 13 81923 rfl rfl cert12x65539 cert12x81923

theorem cert13x98307 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 13 98307 = true :=
  glue (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 12 98307 13 114691 rfl rfl cert12x98307 cert12x114691

theorem cert14x3 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 14 3 = true :=
  glue (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 13 3 14 32771 rfl rfl cert13x3 cert13x32771

theorem cert14x65539 : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 14 65539 = true :=
  glue (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 13 65539 14 98307 rfl rfl cert13x65539 cert13x98307

theorem lowTable : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p
      (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 15 3 = true :=
  glue (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 14 3 15 65539 rfl rfl cert14x3 cert14x65539

theorem low : ∀ n, 0 < n → n < 131072 → ∃ j, (fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2)^[j] n = 1 :=
  small 256 lowTable

theorem reach_back {f : ℕ → ℕ} (hf : f 1 = 1) {x t s : ℕ} (path : f^[s] x = t)
    (safe : ∀ j, f^[j] t ≠ 1) : ∀ j, f^[j] x ≠ 1 := by
  intro j hj
  apply safe j
  rw [← path, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hj]
  exact Function.iterate_fixed hf s

theorem never {f : ℕ → ℕ} (hf : f 1 = 1) {t s : ℕ} (h : 1 < t)
    (hs : 0 < s) (cycle : f^[s] t = t) : ∀ j, f^[j] t ≠ 1 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro he
    by_cases hb : j < s
    · have : f^[s] t = 1 := by
        rw [← Nat.sub_add_cancel hb.le, Function.iterate_add_apply, he]
        exact Function.iterate_fixed hf _
      omega
    · apply ih (j-s) (by omega)
      rwa [← Nat.sub_add_cancel (Nat.le_of_not_lt hb), Function.iterate_add_apply, cycle] at he

theorem edge {f : ℕ → ℕ} (hf : ∀ n, f n = (fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)
    {a x y : ℕ} (ha : 1 ≤ a) (he : 2^a*y = 3*x+1) :
    x % 2 = 1 ∧ (y % 2 = 1 → f^[a] x = y) := by
  have half : ∀ k z : ℕ, f^[k] (2^k * z) = z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply, pow_succ, mul_comm (2^k), mul_assoc, hf]
      simpa using ih z
  rcases a with _ | a
  · omega
  rw [pow_succ, mul_comm (2^a), mul_assoc] at he
  have hx : x % 2 = 1 := by omega
  refine ⟨hx, fun hy => ?_⟩
  rw [Function.iterate_succ_apply, hf]
  by_cases hx1 : x = 1
  · have hy1 : y = 1 := by
      have hle := Nat.le_mul_of_pos_left y (show 0 < (2:ℕ)^a from by positivity)
      omega
    have hfix : f 1 = 1 := by rw [hf]; decide
    simp [hx1, hy1, Function.iterate_fixed hfix]
  · simp only [hx, Nat.one_ne_zero, if_false, hx1, ← he, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact half a y

theorem scaled {m x y t a s l : ℕ} (hx : m ≤ x) (hy : 0 < y)
    (step : 2^a*y = 3*x+1)
    (tail : 2^s*t*m^l ≤ (3*m+1)^l*y) :
    2^(a+s)*t*m^(l+1) ≤ (3*m+1)^(l+1)*x := by
  have hxy : 2^a*y*m ≤ (3*m+1)*x := by rw [step]; nlinarith
  apply Nat.le_of_mul_le_mul_left _ hy
  calc
    y * (2^(a+s)*t*m^(l+1)) = (2^a*y*m)*(2^s*t*m^l) := by rw [pow_add]; ring
    _ ≤ ((3*m+1)*x)*((3*m+1)^l*y) := Nat.mul_le_mul hxy tail
    _ = y * ((3*m+1)^(l+1)*x) := by ring

theorem sums (ds : List ℕ) :
    (List.foldr (fun b (p : ℕ × ℕ) => (p.1 + 1, 3 ^ p.1 + 2 ^ b * p.2)) (0, 0) ds).1 = ds.length ∧
    (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) ds).1 = ds.length ∧
    (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) ds).2 = ((List.foldr (fun b (p : ℕ × ℕ) => (p.1 + 1, 3 ^ p.1 + 2 ^ b * p.2)) (0, 0) ds).2 : ℤ) := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    simp [ih.1, ih.2.1, ih.2.2]

theorem walk {m : ℕ} {f : ℕ → ℕ} (hf : ∀ n, f n = (fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)
    (cut : ∀ n, 0 < n → n < m → ∃ j, f^[j] n = 1)
    (bs : List ℕ) (x t : ℕ) (hp : ∀ b ∈ bs, 1 ≤ b)
    (he : 2^(bs.sum+1)*t = 3^(bs.length+1)*x +
      (List.foldr (fun b (p : ℕ × ℕ) => (p.1 + 1, 3 ^ p.1 + 2 ^ b * p.2)) (0, 0) (bs ++ [1])).2) :
    x % 2 = 1 ∧ 1 < t ∧ (t % 2 = 1 →
      f^[bs.sum+1] x = t ∧ ((∀ j, f^[j] t ≠ 1) →
      2^(bs.sum+1)*t*m^(bs.length+1) ≤ (3*m+1)^(bs.length+1)*x)) := by
  have hf1 : f 1 = 1 := by rw [hf]; decide
  have floorx : ∀ z j, z % 2 = 1 → f^[j] z = t → (∀ i, f^[i] t ≠ 1) → m ≤ z := by
    intro z j hz hzt hs
    by_contra! h
    obtain ⟨k, hk⟩ := cut z (by omega) h
    exact reach_back hf1 hzt hs k hk
  induction bs generalizing x with
  | nil =>
    simp at he
    obtain ⟨hx,ht⟩ := edge hf (show 1 ≤ 1 by decide) (x := x) (y := t) (by simpa using he)
    refine ⟨hx, by omega, fun ho => ⟨ht ho, fun hs => ?_⟩⟩
    have h := floorx x 1 hx (ht ho) hs
    simp
    nlinarith
  | cons a bs ih =>
    have ha := hp a (by simp)
    rw [List.sum_cons, Nat.add_assoc, List.length_cons, List.cons_append,
        List.foldr_cons, pow_add, pow_succ 3] at he
    simp only [(sums (bs ++ [1])).1, List.length_append, List.length_cons, List.length_nil,
        zero_add] at he
    have hd : 2^a ∣ 3^(bs.length+1)*(3*x+1) := by
      refine ⟨2^(bs.sum+1)*t - (List.foldr (fun b (p : ℕ × ℕ) => (p.1 + 1, 3 ^ p.1 + 2 ^ b * p.2)) (0, 0) (bs ++ [1])).2, ?_⟩
      rw [Nat.mul_sub]
      rw [mul_assoc (2^a)] at he
      rw [he]
      ring_nf
      omega
    obtain ⟨y, hy⟩ := ((show Nat.Coprime 2 3 by decide).pow a (bs.length+1)).dvd_of_dvd_mul_left hd
    have tail : 2^(bs.sum+1)*t = 3^(bs.length+1)*y + (List.foldr (fun b (p : ℕ × ℕ) => (p.1 + 1, 3 ^ p.1 + 2 ^ b * p.2)) (0, 0) (bs ++ [1])).2 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < (2:ℕ)^a by positivity)
      rw [← mul_assoc, he, Nat.mul_add (2^a), mul_left_comm (2^a) _ y, ← hy]
      ring
    obtain ⟨hyo, ht, ih'⟩ := ih y (fun b hb => hp b (List.mem_cons_of_mem _ hb)) tail
    obtain ⟨hxo, step⟩ := edge hf ha hy.symm
    refine ⟨hxo, ht, fun ho => ?_⟩
    obtain ⟨path, bound⟩ := ih' ho
    rw [List.sum_cons, Nat.add_assoc, List.length_cons]
    have join : f^[a+(bs.sum+1)] x = t := by
      rw [Nat.add_comm a, Function.iterate_add_apply, step hyo, path]
    exact ⟨join, fun hs => scaled (floorx x _ hxo join hs) (by omega : 0 < y) hy.symm (bound hs)⟩

theorem constrain {s l m a b c d : ℕ} (hl : 0 < l)
    (hb : 0 < b)
    (left : 2^a < 3^b) (right : (3*m+1)^d < 2^c * m^d)
    (lo : 3^l < 2^s) (hi : 2^s * m^l ≤ (3*m+1)^l) :
    a*l < b*s ∧ d*s < c*l := by
  constructor
  · by_contra! h
    have chain : (2^s)^b < (2^s)^b :=
      calc
        (2^s)^b = 2^(b*s) := by rw [← pow_mul, Nat.mul_comm s]
        _ ≤ 2^(a*l) := Nat.pow_le_pow_right (by decide) h
        _ = (2^a)^l := pow_mul _ _ _
        _ < (3^b)^l := pow_lt_pow_left₀ left (Nat.zero_le _) hl.ne'
        _ = (3^l)^b := by rw [← pow_mul, ← pow_mul, Nat.mul_comm b]
        _ < (2^s)^b := pow_lt_pow_left₀ lo (Nat.zero_le _) hb.ne'
    exact lt_irrefl _ chain
  · by_contra! h
    have chain : ((3*m+1)^d)^l < ((3*m+1)^d)^l :=
      calc
        ((3*m+1)^d)^l < (2^c*m^d)^l := pow_lt_pow_left₀ right (Nat.zero_le _) hl.ne'
        _ = 2^(c*l) * m^(d*l) := by rw [mul_pow, pow_mul, pow_mul]
        _ ≤ 2^(d*s) * m^(d*l) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
        _ = (2^s * m^l)^d := by rw [Nat.mul_comm d s, Nat.mul_comm d l, pow_mul, pow_mul, mul_pow]
        _ ≤ ((3*m+1)^l)^d := Nat.pow_le_pow_left hi d
        _ = ((3*m+1)^d)^l := by rw [← pow_mul, ← pow_mul, Nat.mul_comm l]
    exact lt_irrefl _ chain

theorem close {m : ℕ} (cut : ∀ n, 0 < n → n < m → ∃ j, (fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2)^[j] n = 1)
    (bs : List ℕ) (hp : ∀ b ∈ bs, 1 ≤ b)
    (hd : 0 < (2:ℤ)^(bs.sum+1)-3^(bs.length+1))
    (dv : (2:ℤ)^(bs.sum+1)-3^(bs.length+1) ∣ (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2) :
    3^(bs.length+1) < (2:ℕ)^(bs.sum+1) ∧
    2^(bs.sum+1)*m^(bs.length+1) ≤ (3*m+1)^(bs.length+1) ∧
    ∃ x : ℕ, m ≤ x ∧ x % 2 = 1 ∧
      (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2 =
       ((2:ℤ)^(bs.sum+1)-3^(bs.length+1))*x := by
  obtain ⟨q, hq⟩ := dv
  have hq' := hq
  rw [(sums _).2.2] at hq'
  have hn : 0 ≤ q := by
    by_contra! h
    have hneg := mul_neg_of_pos_of_neg hd h
    rw [← hq'] at hneg
    omega
  lift q to ℕ using hn
  let f := (fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2)
  have he : 2^(bs.sum+1)*q = 3^(bs.length+1)*q + (List.foldr (fun b (p : ℕ × ℕ) => (p.1 + 1, 3 ^ p.1 + 2 ^ b * p.2)) (0, 0) (bs ++ [1])).2 := by
    rw [sub_mul] at hq'
    have H := (eq_sub_iff_add_eq.mp hq').symm
    rw [add_comm _ ((3:ℤ)^(bs.length+1)*q)] at H
    exact_mod_cast H
  obtain ⟨odd, big, H⟩ := walk (f := f) (fun _ => rfl) cut bs q q hp he
  obtain ⟨cycle, bound⟩ := H odd
  have safe := never (f := f) (by rfl) big (by omega : 0 < bs.sum+1) cycle
  have hm : m ≤ q := by
    by_contra! h
    obtain ⟨j, hj⟩ := cut q (by omega) h
    exact safe j hj
  refine ⟨?_, ?_, q, hm, odd, hq⟩
  · exact_mod_cast sub_pos.mp hd
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < q by omega)
    rw [mul_right_comm]
    exact bound safe

theorem narrowed (cut : ∀ n, 0 < n → n < 1048576 → ∃ j, (fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2)^[j] n = 1)
    (bs : List ℕ) (hp : ∀ b ∈ bs, 1 ≤ b)
    (hd : 0 < (2:ℤ)^(bs.sum+1)-3^(bs.length+1))
    (dv : (2:ℤ)^(bs.sum+1)-3^(bs.length+1) ∣ (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
      bs.length+1 = 665*u + 2301*v ∧ bs.sum+1 = 1054*u + 3647*v ∧
      ∃ x : ℕ, 1048576 ≤ x ∧ x % 2 = 1 ∧
        (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2 =
          ((2:ℤ)^(bs.sum+1)-3^(bs.length+1))*x := by
  obtain ⟨lower, upper, wit⟩ := close cut bs hp hd dv
  obtain ⟨h1,h2⟩ := constrain (a := 1054) (b := 665) (c := 3647) (d := 2301)
    (by omega : 0 < bs.length+1) (by decide) (by decide +kernel) (by decide +kernel) lower upper
  exact ⟨3647*(bs.length+1)-2301*(bs.sum+1), 665*(bs.sum+1)-1054*(bs.length+1),
    by omega, by omega, by omega, by omega, wit⟩

end Band

def H1 : Prop := ∀ n : ℕ, 131072 ≤ n → n < 1048576 →
  ∃ j, (fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2)^[j] n < n

def H2 : Prop := ∀ u v : ℕ, 0 < u → 0 < v → ∀ bs : List ℕ,
    bs.length+1 = 665*u + 2301*v → bs.sum+1 = 1054*u + 3647*v →
    (∀ b ∈ bs, 1 ≤ b) → ∀ x : ℕ, 1048576 ≤ x → x % 2 = 1 →
    (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2 ≠
      ((2:ℤ)^(bs.sum+1)-3^(bs.length+1))*x

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 bs D C _ hp hd dv
  let f := (fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2)
  have cut : ∀ n, 0 < n → n < 1048576 → ∃ j, f^[j] n = 1 := by
    intro n hn hlt
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hsmall : n < 131072
      · exact Band.low n hn hsmall
      obtain ⟨j,hj⟩ := h1 n (by omega) hlt
      have pos : 0 < f^[j] n := by
        clear hj
        induction j with
        | zero => exact hn
        | succ j h =>
          rw [Function.iterate_succ_apply']
          change 0 < (if (f^[j] n)%2 = 0 then (f^[j] n)/2 else
            if f^[j] n = 1 then 1 else (3*(f^[j] n)+1)/2)
          split_ifs <;> omega
      obtain ⟨k,hk⟩ := ih _ hj pos (hj.trans hlt)
      exact ⟨k+j, by rwa [Function.iterate_add_apply]⟩
  obtain ⟨u,v,hu,hv,len,sum,x,hx,ho,eqn⟩ := Band.narrowed cut bs hp hd dv
  exact h2 u v hu hv bs len sum hp x hx ho eqn

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2
