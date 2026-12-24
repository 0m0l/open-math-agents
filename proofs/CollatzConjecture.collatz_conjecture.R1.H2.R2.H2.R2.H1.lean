import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2

-- Step CollatzConjecture.collatz_conjecture.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R1.H2.R2.H2.R2
-- Credit: @survexman
-- Kernel descent tables for n = 3 mod 4 in blocks of 2048, reusing the parent Band.spread / Band.drop_spec.

namespace OMA.CollatzR2H1Proof

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk16 : ∀ k : ℕ, 32768 ≤ k → k < 34816 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 131075 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 131075 c (k - 32768) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 131075 + 4 * (k - 32768) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk17 : ∀ k : ℕ, 34816 ≤ k → k < 36864 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 139267 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 139267 c (k - 34816) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 139267 + 4 * (k - 34816) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk18 : ∀ k : ℕ, 36864 ≤ k → k < 38912 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 147459 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 147459 c (k - 36864) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 147459 + 4 * (k - 36864) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk19 : ∀ k : ℕ, 38912 ≤ k → k < 40960 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 155651 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 155651 c (k - 38912) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 155651 + 4 * (k - 38912) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk20 : ∀ k : ℕ, 40960 ≤ k → k < 43008 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 163843 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 163843 c (k - 40960) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 163843 + 4 * (k - 40960) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk21 : ∀ k : ℕ, 43008 ≤ k → k < 45056 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 172035 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 172035 c (k - 43008) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 172035 + 4 * (k - 43008) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk22 : ∀ k : ℕ, 45056 ≤ k → k < 47104 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 180227 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 180227 c (k - 45056) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 180227 + 4 * (k - 45056) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk23 : ∀ k : ℕ, 47104 ≤ k → k < 49152 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 188419 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 188419 c (k - 47104) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 188419 + 4 * (k - 47104) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk24 : ∀ k : ℕ, 49152 ≤ k → k < 51200 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 196611 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 196611 c (k - 49152) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 196611 + 4 * (k - 49152) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk25 : ∀ k : ℕ, 51200 ≤ k → k < 53248 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 204803 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 204803 c (k - 51200) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 204803 + 4 * (k - 51200) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk26 : ∀ k : ℕ, 53248 ≤ k → k < 55296 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 212995 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 212995 c (k - 53248) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 212995 + 4 * (k - 53248) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk27 : ∀ k : ℕ, 55296 ≤ k → k < 57344 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 221187 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 221187 c (k - 55296) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 221187 + 4 * (k - 55296) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk28 : ∀ k : ℕ, 57344 ≤ k → k < 59392 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 229379 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 229379 c (k - 57344) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 229379 + 4 * (k - 57344) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk29 : ∀ k : ℕ, 59392 ≤ k → k < 61440 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 237571 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 237571 c (k - 59392) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 237571 + 4 * (k - 59392) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk30 : ∀ k : ℕ, 61440 ≤ k → k < 63488 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 245763 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 245763 c (k - 61440) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 245763 + 4 * (k - 61440) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk31 : ∀ k : ℕ, 63488 ≤ k → k < 65536 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 253955 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 253955 c (k - 63488) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 253955 + 4 * (k - 63488) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk32 : ∀ k : ℕ, 65536 ≤ k → k < 67584 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 262147 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 262147 c (k - 65536) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 262147 + 4 * (k - 65536) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk33 : ∀ k : ℕ, 67584 ≤ k → k < 69632 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 270339 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 270339 c (k - 67584) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 270339 + 4 * (k - 67584) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk34 : ∀ k : ℕ, 69632 ≤ k → k < 71680 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 278531 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 278531 c (k - 69632) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 278531 + 4 * (k - 69632) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk35 : ∀ k : ℕ, 71680 ≤ k → k < 73728 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 286723 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 286723 c (k - 71680) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 286723 + 4 * (k - 71680) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk36 : ∀ k : ℕ, 73728 ≤ k → k < 75776 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 294915 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 294915 c (k - 73728) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 294915 + 4 * (k - 73728) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk37 : ∀ k : ℕ, 75776 ≤ k → k < 77824 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 303107 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 303107 c (k - 75776) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 303107 + 4 * (k - 75776) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk38 : ∀ k : ℕ, 77824 ≤ k → k < 79872 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 311299 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 311299 c (k - 77824) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 311299 + 4 * (k - 77824) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk39 : ∀ k : ℕ, 79872 ≤ k → k < 81920 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 319491 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 319491 c (k - 79872) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 319491 + 4 * (k - 79872) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk40 : ∀ k : ℕ, 81920 ≤ k → k < 83968 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 327683 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 327683 c (k - 81920) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 327683 + 4 * (k - 81920) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk41 : ∀ k : ℕ, 83968 ≤ k → k < 86016 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 335875 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 335875 c (k - 83968) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 335875 + 4 * (k - 83968) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk42 : ∀ k : ℕ, 86016 ≤ k → k < 88064 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 344067 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 344067 c (k - 86016) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 344067 + 4 * (k - 86016) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk43 : ∀ k : ℕ, 88064 ≤ k → k < 90112 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 352259 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 352259 c (k - 88064) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 352259 + 4 * (k - 88064) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk44 : ∀ k : ℕ, 90112 ≤ k → k < 92160 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 360451 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 360451 c (k - 90112) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 360451 + 4 * (k - 90112) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk45 : ∀ k : ℕ, 92160 ≤ k → k < 94208 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 368643 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 368643 c (k - 92160) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 368643 + 4 * (k - 92160) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk46 : ∀ k : ℕ, 94208 ≤ k → k < 96256 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 376835 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 376835 c (k - 94208) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 376835 + 4 * (k - 94208) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk47 : ∀ k : ℕ, 96256 ≤ k → k < 98304 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 385027 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 385027 c (k - 96256) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 385027 + 4 * (k - 96256) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk48 : ∀ k : ℕ, 98304 ≤ k → k < 100352 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 393219 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 393219 c (k - 98304) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 393219 + 4 * (k - 98304) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk49 : ∀ k : ℕ, 100352 ≤ k → k < 102400 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 401411 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 401411 c (k - 100352) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 401411 + 4 * (k - 100352) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk50 : ∀ k : ℕ, 102400 ≤ k → k < 104448 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 409603 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 409603 c (k - 102400) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 409603 + 4 * (k - 102400) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk51 : ∀ k : ℕ, 104448 ≤ k → k < 106496 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 417795 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 417795 c (k - 104448) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 417795 + 4 * (k - 104448) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk52 : ∀ k : ℕ, 106496 ≤ k → k < 108544 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 425987 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 425987 c (k - 106496) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 425987 + 4 * (k - 106496) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk53 : ∀ k : ℕ, 108544 ≤ k → k < 110592 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 434179 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 434179 c (k - 108544) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 434179 + 4 * (k - 108544) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk54 : ∀ k : ℕ, 110592 ≤ k → k < 112640 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 442371 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 442371 c (k - 110592) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 442371 + 4 * (k - 110592) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk55 : ∀ k : ℕ, 112640 ≤ k → k < 114688 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 450563 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 450563 c (k - 112640) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 450563 + 4 * (k - 112640) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk56 : ∀ k : ℕ, 114688 ≤ k → k < 116736 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 458755 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 458755 c (k - 114688) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 458755 + 4 * (k - 114688) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk57 : ∀ k : ℕ, 116736 ≤ k → k < 118784 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 466947 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 466947 c (k - 116736) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 466947 + 4 * (k - 116736) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk58 : ∀ k : ℕ, 118784 ≤ k → k < 120832 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 475139 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 475139 c (k - 118784) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 475139 + 4 * (k - 118784) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk59 : ∀ k : ℕ, 120832 ≤ k → k < 122880 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 483331 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 483331 c (k - 120832) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 483331 + 4 * (k - 120832) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk60 : ∀ k : ℕ, 122880 ≤ k → k < 124928 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 491523 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 491523 c (k - 122880) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 491523 + 4 * (k - 122880) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk61 : ∀ k : ℕ, 124928 ≤ k → k < 126976 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 499715 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 499715 c (k - 124928) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 499715 + 4 * (k - 124928) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk62 : ∀ k : ℕ, 126976 ≤ k → k < 129024 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 507907 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 507907 c (k - 126976) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 507907 + 4 * (k - 126976) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk63 : ∀ k : ℕ, 129024 ≤ k → k < 131072 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 516099 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 516099 c (k - 129024) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 516099 + 4 * (k - 129024) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk64 : ∀ k : ℕ, 131072 ≤ k → k < 133120 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 524291 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 524291 c (k - 131072) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 524291 + 4 * (k - 131072) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk65 : ∀ k : ℕ, 133120 ≤ k → k < 135168 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 532483 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 532483 c (k - 133120) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 532483 + 4 * (k - 133120) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk66 : ∀ k : ℕ, 135168 ≤ k → k < 137216 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 540675 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 540675 c (k - 135168) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 540675 + 4 * (k - 135168) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk67 : ∀ k : ℕ, 137216 ≤ k → k < 139264 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 548867 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 548867 c (k - 137216) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 548867 + 4 * (k - 137216) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk68 : ∀ k : ℕ, 139264 ≤ k → k < 141312 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 557059 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 557059 c (k - 139264) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 557059 + 4 * (k - 139264) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk69 : ∀ k : ℕ, 141312 ≤ k → k < 143360 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 565251 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 565251 c (k - 141312) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 565251 + 4 * (k - 141312) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk70 : ∀ k : ℕ, 143360 ≤ k → k < 145408 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 573443 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 573443 c (k - 143360) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 573443 + 4 * (k - 143360) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk71 : ∀ k : ℕ, 145408 ≤ k → k < 147456 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 581635 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 581635 c (k - 145408) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 581635 + 4 * (k - 145408) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk72 : ∀ k : ℕ, 147456 ≤ k → k < 149504 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 589827 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 589827 c (k - 147456) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 589827 + 4 * (k - 147456) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk73 : ∀ k : ℕ, 149504 ≤ k → k < 151552 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 598019 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 598019 c (k - 149504) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 598019 + 4 * (k - 149504) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk74 : ∀ k : ℕ, 151552 ≤ k → k < 153600 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 606211 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 606211 c (k - 151552) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 606211 + 4 * (k - 151552) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk75 : ∀ k : ℕ, 153600 ≤ k → k < 155648 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 614403 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 614403 c (k - 153600) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 614403 + 4 * (k - 153600) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk76 : ∀ k : ℕ, 155648 ≤ k → k < 157696 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 622595 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 622595 c (k - 155648) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 622595 + 4 * (k - 155648) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk77 : ∀ k : ℕ, 157696 ≤ k → k < 159744 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 630787 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 630787 c (k - 157696) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 630787 + 4 * (k - 157696) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk78 : ∀ k : ℕ, 159744 ≤ k → k < 161792 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 638979 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 638979 c (k - 159744) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 638979 + 4 * (k - 159744) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk79 : ∀ k : ℕ, 161792 ≤ k → k < 163840 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 647171 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 647171 c (k - 161792) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 647171 + 4 * (k - 161792) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk80 : ∀ k : ℕ, 163840 ≤ k → k < 165888 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 655363 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 655363 c (k - 163840) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 655363 + 4 * (k - 163840) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk81 : ∀ k : ℕ, 165888 ≤ k → k < 167936 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 663555 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 663555 c (k - 165888) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 663555 + 4 * (k - 165888) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk82 : ∀ k : ℕ, 167936 ≤ k → k < 169984 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 671747 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 671747 c (k - 167936) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 671747 + 4 * (k - 167936) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk83 : ∀ k : ℕ, 169984 ≤ k → k < 172032 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 679939 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 679939 c (k - 169984) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 679939 + 4 * (k - 169984) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk84 : ∀ k : ℕ, 172032 ≤ k → k < 174080 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 688131 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 688131 c (k - 172032) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 688131 + 4 * (k - 172032) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk85 : ∀ k : ℕ, 174080 ≤ k → k < 176128 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 696323 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 696323 c (k - 174080) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 696323 + 4 * (k - 174080) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk86 : ∀ k : ℕ, 176128 ≤ k → k < 178176 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 704515 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 704515 c (k - 176128) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 704515 + 4 * (k - 176128) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk87 : ∀ k : ℕ, 178176 ≤ k → k < 180224 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 712707 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 712707 c (k - 178176) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 712707 + 4 * (k - 178176) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk88 : ∀ k : ℕ, 180224 ≤ k → k < 182272 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 720899 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 720899 c (k - 180224) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 720899 + 4 * (k - 180224) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk89 : ∀ k : ℕ, 182272 ≤ k → k < 184320 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 729091 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 729091 c (k - 182272) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 729091 + 4 * (k - 182272) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk90 : ∀ k : ℕ, 184320 ≤ k → k < 186368 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 737283 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 737283 c (k - 184320) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 737283 + 4 * (k - 184320) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk91 : ∀ k : ℕ, 186368 ≤ k → k < 188416 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 745475 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 745475 c (k - 186368) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 745475 + 4 * (k - 186368) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk92 : ∀ k : ℕ, 188416 ≤ k → k < 190464 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 753667 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 753667 c (k - 188416) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 753667 + 4 * (k - 188416) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk93 : ∀ k : ℕ, 190464 ≤ k → k < 192512 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 761859 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 761859 c (k - 190464) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 761859 + 4 * (k - 190464) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk94 : ∀ k : ℕ, 192512 ≤ k → k < 194560 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 770051 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 770051 c (k - 192512) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 770051 + 4 * (k - 192512) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk95 : ∀ k : ℕ, 194560 ≤ k → k < 196608 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 778243 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 778243 c (k - 194560) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 778243 + 4 * (k - 194560) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk96 : ∀ k : ℕ, 196608 ≤ k → k < 198656 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 786435 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 786435 c (k - 196608) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 786435 + 4 * (k - 196608) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk97 : ∀ k : ℕ, 198656 ≤ k → k < 200704 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 794627 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 794627 c (k - 198656) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 794627 + 4 * (k - 198656) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk98 : ∀ k : ℕ, 200704 ≤ k → k < 202752 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 802819 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 802819 c (k - 200704) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 802819 + 4 * (k - 200704) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk99 : ∀ k : ℕ, 202752 ≤ k → k < 204800 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 811011 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 811011 c (k - 202752) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 811011 + 4 * (k - 202752) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk100 : ∀ k : ℕ, 204800 ≤ k → k < 206848 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 819203 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 819203 c (k - 204800) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 819203 + 4 * (k - 204800) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk101 : ∀ k : ℕ, 206848 ≤ k → k < 208896 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 827395 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 827395 c (k - 206848) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 827395 + 4 * (k - 206848) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk102 : ∀ k : ℕ, 208896 ≤ k → k < 210944 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 835587 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 835587 c (k - 208896) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 835587 + 4 * (k - 208896) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk103 : ∀ k : ℕ, 210944 ≤ k → k < 212992 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 843779 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 843779 c (k - 210944) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 843779 + 4 * (k - 210944) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk104 : ∀ k : ℕ, 212992 ≤ k → k < 215040 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 851971 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 851971 c (k - 212992) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 851971 + 4 * (k - 212992) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk105 : ∀ k : ℕ, 215040 ≤ k → k < 217088 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 860163 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 860163 c (k - 215040) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 860163 + 4 * (k - 215040) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk106 : ∀ k : ℕ, 217088 ≤ k → k < 219136 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 868355 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 868355 c (k - 217088) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 868355 + 4 * (k - 217088) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk107 : ∀ k : ℕ, 219136 ≤ k → k < 221184 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 876547 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 876547 c (k - 219136) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 876547 + 4 * (k - 219136) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk108 : ∀ k : ℕ, 221184 ≤ k → k < 223232 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 884739 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 884739 c (k - 221184) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 884739 + 4 * (k - 221184) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk109 : ∀ k : ℕ, 223232 ≤ k → k < 225280 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 892931 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 892931 c (k - 223232) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 892931 + 4 * (k - 223232) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk110 : ∀ k : ℕ, 225280 ≤ k → k < 227328 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 901123 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 901123 c (k - 225280) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 901123 + 4 * (k - 225280) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk111 : ∀ k : ℕ, 227328 ≤ k → k < 229376 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 909315 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 909315 c (k - 227328) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 909315 + 4 * (k - 227328) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk112 : ∀ k : ℕ, 229376 ≤ k → k < 231424 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 917507 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 917507 c (k - 229376) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 917507 + 4 * (k - 229376) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk113 : ∀ k : ℕ, 231424 ≤ k → k < 233472 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 925699 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 925699 c (k - 231424) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 925699 + 4 * (k - 231424) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk114 : ∀ k : ℕ, 233472 ≤ k → k < 235520 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 933891 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 933891 c (k - 233472) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 933891 + 4 * (k - 233472) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk115 : ∀ k : ℕ, 235520 ≤ k → k < 237568 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 942083 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 942083 c (k - 235520) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 942083 + 4 * (k - 235520) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk116 : ∀ k : ℕ, 237568 ≤ k → k < 239616 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 950275 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 950275 c (k - 237568) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 950275 + 4 * (k - 237568) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk117 : ∀ k : ℕ, 239616 ≤ k → k < 241664 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 958467 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 958467 c (k - 239616) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 958467 + 4 * (k - 239616) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk118 : ∀ k : ℕ, 241664 ≤ k → k < 243712 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 966659 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 966659 c (k - 241664) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 966659 + 4 * (k - 241664) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk119 : ∀ k : ℕ, 243712 ≤ k → k < 245760 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 974851 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 974851 c (k - 243712) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 974851 + 4 * (k - 243712) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk120 : ∀ k : ℕ, 245760 ≤ k → k < 247808 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 983043 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 983043 c (k - 245760) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 983043 + 4 * (k - 245760) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk121 : ∀ k : ℕ, 247808 ≤ k → k < 249856 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 991235 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 991235 c (k - 247808) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 991235 + 4 * (k - 247808) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk122 : ∀ k : ℕ, 249856 ≤ k → k < 251904 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 999427 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 999427 c (k - 249856) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 999427 + 4 * (k - 249856) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk123 : ∀ k : ℕ, 251904 ≤ k → k < 253952 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 1007619 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 1007619 c (k - 251904) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 1007619 + 4 * (k - 251904) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk124 : ∀ k : ℕ, 253952 ≤ k → k < 256000 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 1015811 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 1015811 c (k - 253952) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 1015811 + 4 * (k - 253952) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk125 : ∀ k : ℕ, 256000 ≤ k → k < 258048 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 1024003 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 1024003 c (k - 256000) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 1024003 + 4 * (k - 256000) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk126 : ∀ k : ℕ, 258048 ≤ k → k < 260096 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 1032195 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 1032195 c (k - 258048) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 1032195 + 4 * (k - 258048) = 3 + 4 * k by omega] at s

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem blk127 : ∀ k : ℕ, 260096 ≤ k → k < 262144 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  have c : (fun (p : ℕ → Bool) (j : ℕ) (x : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) p (fun i g y => g y && g (y + 4 * 2^i)) j x) (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 1040387 = true := by decide +kernel
  intro k h1 h2
  have s := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.spread (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) 11 1040387 c (k - 260096) (by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega)
  rwa [show 1040387 + 4 * (k - 260096) = 3 + 4 * k by omega] at s

theorem key : ∀ k : ℕ, 32768 ≤ k → k < 262144 → (fun x : ℕ => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun _ g n => if n < x then true else g ((fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) n)) 256 x) (3 + 4 * k) = true := by
  intro k h1 h2
  obtain ⟨b, hb⟩ : ∃ b, b = k / 2048 := ⟨_, rfl⟩
  have hb1 : 16 ≤ b := by omega
  have hb2 : b < 128 := by omega
  interval_cases b
  · exact blk16 k (by omega) (by omega)
  · exact blk17 k (by omega) (by omega)
  · exact blk18 k (by omega) (by omega)
  · exact blk19 k (by omega) (by omega)
  · exact blk20 k (by omega) (by omega)
  · exact blk21 k (by omega) (by omega)
  · exact blk22 k (by omega) (by omega)
  · exact blk23 k (by omega) (by omega)
  · exact blk24 k (by omega) (by omega)
  · exact blk25 k (by omega) (by omega)
  · exact blk26 k (by omega) (by omega)
  · exact blk27 k (by omega) (by omega)
  · exact blk28 k (by omega) (by omega)
  · exact blk29 k (by omega) (by omega)
  · exact blk30 k (by omega) (by omega)
  · exact blk31 k (by omega) (by omega)
  · exact blk32 k (by omega) (by omega)
  · exact blk33 k (by omega) (by omega)
  · exact blk34 k (by omega) (by omega)
  · exact blk35 k (by omega) (by omega)
  · exact blk36 k (by omega) (by omega)
  · exact blk37 k (by omega) (by omega)
  · exact blk38 k (by omega) (by omega)
  · exact blk39 k (by omega) (by omega)
  · exact blk40 k (by omega) (by omega)
  · exact blk41 k (by omega) (by omega)
  · exact blk42 k (by omega) (by omega)
  · exact blk43 k (by omega) (by omega)
  · exact blk44 k (by omega) (by omega)
  · exact blk45 k (by omega) (by omega)
  · exact blk46 k (by omega) (by omega)
  · exact blk47 k (by omega) (by omega)
  · exact blk48 k (by omega) (by omega)
  · exact blk49 k (by omega) (by omega)
  · exact blk50 k (by omega) (by omega)
  · exact blk51 k (by omega) (by omega)
  · exact blk52 k (by omega) (by omega)
  · exact blk53 k (by omega) (by omega)
  · exact blk54 k (by omega) (by omega)
  · exact blk55 k (by omega) (by omega)
  · exact blk56 k (by omega) (by omega)
  · exact blk57 k (by omega) (by omega)
  · exact blk58 k (by omega) (by omega)
  · exact blk59 k (by omega) (by omega)
  · exact blk60 k (by omega) (by omega)
  · exact blk61 k (by omega) (by omega)
  · exact blk62 k (by omega) (by omega)
  · exact blk63 k (by omega) (by omega)
  · exact blk64 k (by omega) (by omega)
  · exact blk65 k (by omega) (by omega)
  · exact blk66 k (by omega) (by omega)
  · exact blk67 k (by omega) (by omega)
  · exact blk68 k (by omega) (by omega)
  · exact blk69 k (by omega) (by omega)
  · exact blk70 k (by omega) (by omega)
  · exact blk71 k (by omega) (by omega)
  · exact blk72 k (by omega) (by omega)
  · exact blk73 k (by omega) (by omega)
  · exact blk74 k (by omega) (by omega)
  · exact blk75 k (by omega) (by omega)
  · exact blk76 k (by omega) (by omega)
  · exact blk77 k (by omega) (by omega)
  · exact blk78 k (by omega) (by omega)
  · exact blk79 k (by omega) (by omega)
  · exact blk80 k (by omega) (by omega)
  · exact blk81 k (by omega) (by omega)
  · exact blk82 k (by omega) (by omega)
  · exact blk83 k (by omega) (by omega)
  · exact blk84 k (by omega) (by omega)
  · exact blk85 k (by omega) (by omega)
  · exact blk86 k (by omega) (by omega)
  · exact blk87 k (by omega) (by omega)
  · exact blk88 k (by omega) (by omega)
  · exact blk89 k (by omega) (by omega)
  · exact blk90 k (by omega) (by omega)
  · exact blk91 k (by omega) (by omega)
  · exact blk92 k (by omega) (by omega)
  · exact blk93 k (by omega) (by omega)
  · exact blk94 k (by omega) (by omega)
  · exact blk95 k (by omega) (by omega)
  · exact blk96 k (by omega) (by omega)
  · exact blk97 k (by omega) (by omega)
  · exact blk98 k (by omega) (by omega)
  · exact blk99 k (by omega) (by omega)
  · exact blk100 k (by omega) (by omega)
  · exact blk101 k (by omega) (by omega)
  · exact blk102 k (by omega) (by omega)
  · exact blk103 k (by omega) (by omega)
  · exact blk104 k (by omega) (by omega)
  · exact blk105 k (by omega) (by omega)
  · exact blk106 k (by omega) (by omega)
  · exact blk107 k (by omega) (by omega)
  · exact blk108 k (by omega) (by omega)
  · exact blk109 k (by omega) (by omega)
  · exact blk110 k (by omega) (by omega)
  · exact blk111 k (by omega) (by omega)
  · exact blk112 k (by omega) (by omega)
  · exact blk113 k (by omega) (by omega)
  · exact blk114 k (by omega) (by omega)
  · exact blk115 k (by omega) (by omega)
  · exact blk116 k (by omega) (by omega)
  · exact blk117 k (by omega) (by omega)
  · exact blk118 k (by omega) (by omega)
  · exact blk119 k (by omega) (by omega)
  · exact blk120 k (by omega) (by omega)
  · exact blk121 k (by omega) (by omega)
  · exact blk122 k (by omega) (by omega)
  · exact blk123 k (by omega) (by omega)
  · exact blk124 k (by omega) (by omega)
  · exact blk125 k (by omega) (by omega)
  · exact blk126 k (by omega) (by omega)
  · exact blk127 k (by omega) (by omega)

end OMA.CollatzR2H1Proof

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.H1 := by
  intro n h1 h2
  have pos : ∀ m, 0 < m → 0 < (fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) m := by
    intro m hm
    dsimp only
    split_ifs <;> omega
  by_cases he : n % 2 = 0
  · refine ⟨1, ?_⟩
    simp only [Function.iterate_one, he, if_true]
    omega
  have h1' : n ≠ 1 := by omega
  by_cases h3 : n % 4 = 3
  · have cert := OMA.CollatzR2H1Proof.key (n / 4) (by omega) (by omega)
    rw [show 3 + 4 * (n / 4) = n by omega] at cert
    beta_reduce at cert
    obtain ⟨j, -, hj⟩ := OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2.Band.drop_spec (fun n : ℕ => if n % 2 = 0 then n / 2 else if n = 1 then 1 else (3*n+1)/2) pos n 256 n (by omega) cert
    exact ⟨j, hj⟩
  · refine ⟨2, ?_⟩
    have he' : ((3*n+1)/2) % 2 = 0 := by omega
    have hne : (3*n+1)/2 ≠ 1 := by omega
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, he, h1', he', if_false, if_true]
    omega
