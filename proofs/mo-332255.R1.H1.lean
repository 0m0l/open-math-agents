import OMAReductions.R_mo_332255_R1
import Mathlib

/-!
# mo-332255.R1.H1: the finite range 5 < p ≤ 15000

For every prime p in the range some 0 < m < 123 with m^2 < p makes q = (m^2)^(p-2) mod p a prime with
q m^2 ≡ 1 (mod p) (checked directly). A Boolean search with a trial-division primality test proved
equal to Nat.Prime, checked by the kernel.
-/

namespace MO332255F

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

def qof (p m : ℕ) : ℕ := (m * m) ^ (p - 2) % p

def wit (p : ℕ) : Bool :=
  (List.range 123).any fun m => decide (m * m < p) && ptest (qof p m) && (qof p m * m ^ 2 % p == 1 % p)

def allok : Bool := (List.range 15001).all fun p => decide (p ≤ 5) || !ptest p || wit p

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma allok_true : allok = true := by decide +kernel

end MO332255F

theorem OMA.solution : OMA.R_mo_332255_R1.H1 := by
  intro p hpr h5 hp
  have h1 := List.all_eq_true.mp MO332255F.allok_true p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
  rcases h1 with (h1 | h1) | h1
  · omega
  · rw [(MO332255F.ptest_iff p).mpr hpr] at h1
    exact absurd h1 (by decide)
  · simp only [MO332255F.wit, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at h1
    obtain ⟨m, -, ⟨hm, hq⟩, hmod⟩ := h1
    refine ⟨MO332255F.qof p m, m, (MO332255F.ptest_iff _).mp hq, ?_, by nlinarith, hmod⟩
    exact Nat.mod_lt _ (by omega)
