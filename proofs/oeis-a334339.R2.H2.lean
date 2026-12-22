import OMAReductions.R_oeis_a334339_R2

open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a334339_R2.H2 := by
  classical
  intro mix
  by_contra fail
  push Not at fail
  have bad : ∀ b : ℕ, ∃ n R : ℕ, 0 < n ∧ 0 < R ∧
      (0 < b → b.Coprime n ∧
        ∀ x t : ℕ, 0 < x → R.Coprime x → sigma 1 x ≠ sigma 1 n * t ^ 3) := by
    intro b
    by_cases h : 0 < b
    · obtain ⟨n,hn,co,R,hR,no⟩ := fail b h
      exact ⟨n,R,hn,hR,fun _ => ⟨co,no⟩⟩
    · exact ⟨1,1,by decide,by decide,fun p => (h p).elim⟩
  choose n R h using bad
  let B : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 1 (fun _ b => b*R b)
  have succ (i : ℕ) : B (i+1) = B i * R (B i) := rfl
  have pos (i : ℕ) : 0 < B i := by
    induction i with
    | zero => exact Nat.one_pos
    | succ i ih => rw [succ]; exact Nat.mul_pos ih (h _).2.1
  have chain (i j : ℕ) (lt : i < j) : R (B i) ∣ B j := by
    change i+1 ≤ j at lt
    induction j,lt using Nat.le_induction with
    | base => rw [succ]; exact dvd_mul_left _ _
    | succ j _ ih => rw [succ]; exact dvd_mul_of_dvd_left ih _
  obtain ⟨i,j,lt,pair⟩ := mix (fun i => sigma 1 (n (B i)))
    (fun i => sigma_pos _ _ (h _).1.ne')
  have co : (R (B i)).Coprime (n (B j)) :=
    Nat.Coprime.of_dvd_left (chain i j lt) ((h _).2.2 (pos j)).1
  obtain ⟨x,t,hx,cx,sx⟩ := pair (R (B i)*n (B j))
    (Nat.mul_pos (h _).2.1 (h _).1)
  obtain ⟨rx,nx⟩ := Nat.coprime_mul_iff_left.mp cx
  apply ((h _).2.2 (pos i)).2 (n (B j)*x) (sigma 1 (n (B j))*t)
    (Nat.mul_pos (h _).1 hx) (co.mul_right rx)
  rw [isMultiplicative_sigma.map_mul_of_coprime nx,sx]
  ring
