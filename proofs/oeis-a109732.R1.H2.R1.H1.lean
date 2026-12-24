import OMAReductions.R_oeis_a109732_R1_H2_R1

/-!
Zero-sorry proof of `OMA.R_oeis_a109732_R1_H2_R1.H1`:
Every positive cycle of `det` contains a minimum element `m` satisfying
`0 < m`, `m % 4 = 1`, and `¬ 3 ∣ m`.
-/

namespace OMA.Proof_oeis_a109732_R1_H2_R1_H1

lemma step_pos {x : ℕ} (hx : 0 < x) :
    0 < (fun y : ℕ => if Even y then y / 2 else 3 * y - 1) x := by
  dsimp only
  split_ifs with h
  · obtain ⟨r, hr⟩ := h; omega
  · omega

lemma iter_pos {x : ℕ} (hx : 0 < x) (j : ℕ) :
    0 < (fun y : ℕ => if Even y then y / 2 else 3 * y - 1)^[j] x := by
  induction j generalizing x with
  | zero => simpa using hx
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact ih (step_pos hx)

lemma iter_mod {f : ℕ → ℕ} {n k : ℕ} (_hk : 0 < k) (hcyc : f^[k] n = n) (r : ℕ) :
    f^[r % k] n = f^[r] n := by
  have hmul : ∀ q : ℕ, f^[q * k] n = n := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hcyc, ih]
  have hdiv : r = r % k + r / k * k := by
    rw [add_comm, mul_comm]; exact (Nat.div_add_mod r k).symm
  conv_rhs => rw [hdiv, Function.iterate_add_apply, hmul]

lemma not_dvd3_step {x : ℕ} (h : ¬ 3 ∣ x) :
    ¬ 3 ∣ (fun y : ℕ => if Even y then y / 2 else 3 * y - 1) x := by
  dsimp only
  split_ifs with he
  · obtain ⟨r, hr⟩ := he; omega
  · omega

lemma not_dvd3_iter {x : ℕ} (h : ¬ 3 ∣ x) (j : ℕ) :
    ¬ 3 ∣ (fun y : ℕ => if Even y then y / 2 else 3 * y - 1)^[j] x := by
  induction j generalizing x with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact ih (not_dvd3_step h)

end OMA.Proof_oeis_a109732_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a109732_R1_H2_R1.H1 := by
  intro n k hn hk hcyc
  set f : ℕ → ℕ := fun x => if Even x then x / 2 else 3 * x - 1 with hf
  obtain ⟨j₀, hj₀, hmin₀⟩ :=
    Finset.exists_min_image (Finset.range k) (fun j => f^[j] n) ⟨0, Finset.mem_range.mpr hk⟩
  set m := f^[j₀] n with hm
  have hmpos : 0 < m := by rw [hm]; exact OMA.Proof_oeis_a109732_R1_H2_R1_H1.iter_pos hn j₀
  have hcycm : f^[k] m = m := by
    rw [hm, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hcyc]
  have hmin : ∀ j : ℕ, m ≤ f^[j] m := by
    intro j
    have heq : f^[j] m = f^[(j₀ + j) % k] n := by
      rw [hm, ← Function.iterate_add_apply, add_comm j j₀,
          OMA.Proof_oeis_a109732_R1_H2_R1_H1.iter_mod hk hcyc]
    rw [heq]
    exact hmin₀ ((j₀ + j) % k) (Finset.mem_range.mpr (Nat.mod_lt _ hk))
  have hmod : m % 4 = 1 := by
    have hnot_even : ¬ Even m := by
      intro he
      have h1 : f^[1] m < m := by
        simp only [Function.iterate_one, hf, if_pos he]
        obtain ⟨r, hr⟩ := he; omega
      exact (Nat.not_lt.mpr (hmin 1)) h1
    have hnot3 : m % 4 ≠ 3 := by
      intro h3
      have hstep : f^[3] m < m := by
        have h1 : f m = 3 * m - 1 := if_neg hnot_even
        have he2 : Even (3 * m - 1) := ⟨(3 * m - 1) / 2, by omega⟩
        have h2 : f (3 * m - 1) = (3 * m - 1) / 2 := if_pos he2
        have he3 : Even ((3 * m - 1) / 2) := ⟨((3 * m - 1) / 2) / 2, by omega⟩
        have h3 : f ((3 * m - 1) / 2) = (3 * m - 1) / 2 / 2 := if_pos he3
        have hf3 : f^[3] m = (3 * m - 1) / 2 / 2 := by
          change f (f (f m)) = _
          rw [h1, h2, h3]
        omega
      exact (Nat.not_lt.mpr (hmin 3)) hstep
    have ho : m % 2 = 1 := by
      rw [Nat.even_iff] at hnot_even
      omega
    omega
  have hndiv3 : ¬ 3 ∣ m := by
    have hex_odd : ∃ j : ℕ, ¬ Even (f^[j] m) := by
      by_contra hall
      push Not at hall
      have hdec : ∀ r : ℕ, 0 < r → f^[r] m < m := by
        intro r hr
        induction r with
        | zero => omega
        | succ r ih =>
          rcases r with _ | r
          · have h1 : f^[0 + 1] m = m / 2 := by
              change f m = _
              exact if_pos (hall 0)
            omega
          · have hlt := ih (Nat.succ_pos r)
            have hstep : f (f^[r + 1] m) = f^[r + 1] m / 2 := if_pos (hall (r + 1))
            rw [Function.iterate_succ_apply', hstep]
            omega
      exact (Nat.lt_irrefl m) (by simpa [hcycm] using hdec k hk)
    obtain ⟨j, hjodd⟩ := hex_odd
    have hypos : 0 < f^[j] m := OMA.Proof_oeis_a109732_R1_H2_R1_H1.iter_pos hmpos j
    have hnot3_succ : ¬ 3 ∣ f^[j + 1] m := by
      rw [Function.iterate_succ_apply']
      have hstep : f (f^[j] m) = 3 * f^[j] m - 1 := if_neg hjodd
      rw [hstep]
      omega
    have hmul : ∀ q : ℕ, f^[q * k] m = m := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, Function.iterate_add_apply, hcycm, ih]
    have hle : j + 1 ≤ (j + 1) * k := Nat.le_mul_of_pos_right (j + 1) hk
    have hrew : f^[(j + 1) * k - (j + 1)] (f^[j + 1] m) = m := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hmul (j + 1)]
    rw [← hrew]
    exact OMA.Proof_oeis_a109732_R1_H2_R1_H1.not_dvd3_iter hnot3_succ _
  exact ⟨m, j₀, hmpos, rfl, hcycm, hmin, hmod, hndiv3⟩
