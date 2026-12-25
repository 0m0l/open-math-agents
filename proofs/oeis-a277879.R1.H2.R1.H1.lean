import OMAReductions.R_oeis_a277879_R1_H2_R1
import Mathlib

namespace Fast236531

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def prAux (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if n < d*d then true else if n % d = 0 then false else prAux n f (d+1)

def pr (n : ℕ) : Bool := decide (2 ≤ n) && prAux n (Nat.sqrt n + 2) 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem prAux_sound (n : ℕ) (hn : 2 ≤ n) : ∀ (f d : ℕ), prAux n f d = true →
    (∀ m, 2 ≤ m → m < d → ¬ m ∣ n) → n.Prime := by
  intro f
  induction f with
  | zero => intro d h; simp [prAux] at h
  | succ f ih =>
    intro d h hd
    unfold prAux at h
    split_ifs at h with h1 h2
    · by_contra hp
      have h3 := Nat.minFac_sq_le_self (by omega) hp
      have h4 : n.minFac < d := by
        by_contra hc
        have : d*d ≤ n.minFac*n.minFac := Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      exact hd _ (Nat.minFac_prime (by omega)).two_le h4 (Nat.minFac_dvd n)
    · exact ih (d+1) h (fun m hm hlt => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h5 | h5
        · exact hd m hm h5
        · subst h5; exact fun hdv => h2 (Nat.mod_eq_zero_of_dvd hdv))

theorem pr_sound {n : ℕ} (h : pr n = true) : n.Prime := by
  unfold pr at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact prAux_sound n h.1 _ 2 h.2 (fun m hm hlt => by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem prAux_complete {n : ℕ} (hn : n.Prime) (f : ℕ) :
    ∀ d : ℕ, 2 ≤ d → n < (d+f)*(d+f) → prAux n (f+1) d = true := by
  induction f with
  | zero =>
    intro d hd h
    have h' : n < d*d := by simpa using h
    simp [prAux, h']
  | succ f ih =>
    intro d hd h
    by_cases h1 : n < d*d
    · simp [prAux, h1]
    · have h2 : n % d ≠ 0 := by
        intro hm
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hm
        rcases hn.eq_one_or_self_of_dvd d hdvd with he | he
        · omega
        · subst d
          have := hn.two_le
          nlinarith
      simp only [prAux, if_neg h1, if_neg h2]
      apply ih (d+1) (by omega)
      simpa only [show d+1+f = d+f.succ by omega] using h

theorem pr_iff (n : ℕ) : pr n = true ↔ n.Prime := by
  constructor
  · exact pr_sound
  · intro hn
    have h := Nat.lt_succ_sqrt n
    have hh : n < (2 + (Nat.sqrt n + 1)) * (2 + (Nat.sqrt n + 1)) := by
      have : (Nat.sqrt n).succ * (Nat.sqrt n).succ ≤
          (2 + (Nat.sqrt n + 1)) * (2 + (Nat.sqrt n + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    unfold pr
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hn.two_le, prAux_complete hn (Nat.sqrt n + 1) 2 (by omega) hh⟩

theorem count_eq (n : ℕ) : Nat.count Nat.Prime n = Nat.count (fun k => pr k = true) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, ih]
    simp only [pr_iff]

end Fast236531

theorem OMA.solution : OMA.R_oeis_a277879_R1_H2_R1.H1 := by
  intro n hn he
  subst n
  have hp : Nat.Prime 1229 := by norm_num
  have hc : Nat.count Nat.Prime 1229 = 200 := by
    rw [Fast236531.count_eq]
    have h1 : Nat.count (fun k => Fast236531.pr k = true) 64 = 18 := by
      rw [show 64 = 0 + 64 from rfl, Nat.count_add]
      decide +kernel
    have h2 : Nat.count (fun k => Fast236531.pr k = true) 128 = 31 := by
      rw [show 128 = 64 + 64 from rfl, Nat.count_add, h1]
      decide +kernel
    have h3 : Nat.count (fun k => Fast236531.pr k = true) 192 = 43 := by
      rw [show 192 = 128 + 64 from rfl, Nat.count_add, h2]
      decide +kernel
    have h4 : Nat.count (fun k => Fast236531.pr k = true) 256 = 54 := by
      rw [show 256 = 192 + 64 from rfl, Nat.count_add, h3]
      decide +kernel
    have h5 : Nat.count (fun k => Fast236531.pr k = true) 320 = 66 := by
      rw [show 320 = 256 + 64 from rfl, Nat.count_add, h4]
      decide +kernel
    have h6 : Nat.count (fun k => Fast236531.pr k = true) 384 = 76 := by
      rw [show 384 = 320 + 64 from rfl, Nat.count_add, h5]
      decide +kernel
    have h7 : Nat.count (fun k => Fast236531.pr k = true) 448 = 86 := by
      rw [show 448 = 384 + 64 from rfl, Nat.count_add, h6]
      decide +kernel
    have h8 : Nat.count (fun k => Fast236531.pr k = true) 512 = 97 := by
      rw [show 512 = 448 + 64 from rfl, Nat.count_add, h7]
      decide +kernel
    have h9 : Nat.count (fun k => Fast236531.pr k = true) 576 = 105 := by
      rw [show 576 = 512 + 64 from rfl, Nat.count_add, h8]
      decide +kernel
    have h10 : Nat.count (fun k => Fast236531.pr k = true) 640 = 115 := by
      rw [show 640 = 576 + 64 from rfl, Nat.count_add, h9]
      decide +kernel
    have h11 : Nat.count (fun k => Fast236531.pr k = true) 704 = 126 := by
      rw [show 704 = 640 + 64 from rfl, Nat.count_add, h10]
      decide +kernel
    have h12 : Nat.count (fun k => Fast236531.pr k = true) 768 = 135 := by
      rw [show 768 = 704 + 64 from rfl, Nat.count_add, h11]
      decide +kernel
    have h13 : Nat.count (fun k => Fast236531.pr k = true) 832 = 145 := by
      rw [show 832 = 768 + 64 from rfl, Nat.count_add, h12]
      decide +kernel
    have h14 : Nat.count (fun k => Fast236531.pr k = true) 896 = 154 := by
      rw [show 896 = 832 + 64 from rfl, Nat.count_add, h13]
      decide +kernel
    have h15 : Nat.count (fun k => Fast236531.pr k = true) 960 = 162 := by
      rw [show 960 = 896 + 64 from rfl, Nat.count_add, h14]
      decide +kernel
    have h16 : Nat.count (fun k => Fast236531.pr k = true) 1024 = 172 := by
      rw [show 1024 = 960 + 64 from rfl, Nat.count_add, h15]
      decide +kernel
    have h17 : Nat.count (fun k => Fast236531.pr k = true) 1088 = 181 := by
      rw [show 1088 = 1024 + 64 from rfl, Nat.count_add, h16]
      decide +kernel
    have h18 : Nat.count (fun k => Fast236531.pr k = true) 1152 = 190 := by
      rw [show 1152 = 1088 + 64 from rfl, Nat.count_add, h17]
      decide +kernel
    have h19 : Nat.count (fun k => Fast236531.pr k = true) 1216 = 198 := by
      rw [show 1216 = 1152 + 64 from rfl, Nat.count_add, h18]
      decide +kernel
    have h20 : Nat.count (fun k => Fast236531.pr k = true) 1229 = 200 := by
      rw [show 1229 = 1216 + 13 from rfl, Nat.count_add, h19]
      decide +kernel
    exact h20
  have hprime : OMA.S_oeis_a277879.prime 201 = 1229 := by
    change Nat.nth Nat.Prime 200 = 1229
    rw [← hc, Nat.nth_count hp]
  refine ⟨71, 87187, ?_⟩
  rw [hprime]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
