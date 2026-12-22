import OMAReductions.R_oeis_a082871_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.Aux_wilson563

def chk (p : ℕ) : Bool :=
  (List.range p).any (fun d => decide (2 ≤ d) && p % d == 0) ||
    ((1 + Nat.factorial (p - 1)) % p ^ 2 != 0)

lemma chk_all : (List.range 563).all (fun p => decide (p < 14) || chk p) = true := by
  decide +kernel

lemma chk_sound (p : ℕ) (hp : p < 563) (h14 : 13 < p) (hpr : p.Prime) :
    ¬ p ^ 2 ∣ 1 + Nat.factorial (p - 1) := by
  have h := List.all_eq_true.mp chk_all p (List.mem_range.mpr hp)
  have h2 : chk p = true := by
    simpa [show ¬ p < 14 by omega] using h
  unfold chk at h2
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne, ne_eq, List.mem_range] at h2
  rcases h2 with ⟨d, hd, h2d, hmod⟩ | h2
  · have : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    have := (Nat.dvd_prime hpr).mp this
    omega
  · intro hdvd
    exact h2 (Nat.mod_eq_zero_of_dvd hdvd)

lemma nsq_aux (q : ℕ) (h : (List.range 563).all (fun k => k * k % 563 != q % 563) = true) :
    ¬ IsSquare q := by
  rintro ⟨k, hk⟩
  have := List.all_eq_true.mp h (k % 563) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  simp only [bne_iff_ne, ne_eq] at this
  apply this
  rw [hk]
  exact (Nat.mul_mod k k 563).symm

lemma nsq_563 : ¬ IsSquare ((1 + Nat.factorial (563 - 1)) / 563 ^ 2) :=
  nsq_aux _ (by decide +kernel)

end OMA.Aux_wilson563

theorem OMA.solution : OMA.R_oeis_a082871_R1_H1_R1_H1_R1.H1 := by
  intro p h13 h563 hp hdvd
  rcases lt_or_eq_of_le h563 with hlt | heq
  · exact (OMA.Aux_wilson563.chk_sound p hlt h13 hp hdvd).elim
  · subst heq
    exact OMA.Aux_wilson563.nsq_563
