import OMAReductions.R_oeis_a056921_R1_H1_R1_H2_R1

open OMA.S_oeis_a056921

-- Maintain the two consecutive entries needed for the next update.
private def block : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | n + 1 =>
    let t := block n
    let x := (n+1)*t.2 + t.1
    (x, x+t.2)

private theorem block_eq (n : ℕ) : block n = (a (2*n), a (2*n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [block, ih]
    have he : a (2*(n+1)) = (n+1)*a (2*n+1) + a (2*n) := by
      rw [show 2*(n+1) = 2*n+2 by omega, a, if_pos (by omega),
        show (2*n+2)/2 = n+1 by omega]
    have ho : a (2*(n+1)+1) = a (2*(n+1)) + a (2*n+1) := by
      rw [show 2*(n+1)+1 = 2*n+1+2 by omega, a, if_neg (by omega),
        show 2*n+1+1 = 2*(n+1) by omega]
    rw [ho,he]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem cert : ∀ i : Fin 75, let p := 769 + 4*i.val
    p.minFac = p → (block ((p-1)/2)).1 % p ≠ 0 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a056921_R1_H1_R1_H2_R1.H1 := by
  intro p hp hl hh hm
  let i : Fin 75 := ⟨(p-769)/4,by omega⟩
  have e : p = 769 + 4*i.val := by dsimp [i]; omega
  have h : (block ((p-1)/2)).1 % p ≠ 0 := by
    rw [e] at hp ⊢
    exact cert i (Nat.prime_def_minFac.mp hp).2
  rw [block_eq, show 2*((p-1)/2) = p-1 by omega] at h
  exact fun hd => h (Nat.mod_eq_zero_of_dvd hd)
