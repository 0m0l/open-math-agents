import OMAStatements.S_oeis_a364608

-- Reduction oeis-a364608.R2 of oeis-a364608
-- Credit: @kasugan0-haruka
namespace OMA.R_oeis_a364608_R2

/-- Bases outside the separated-block construction. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  (¬ ∃ c w u t : ℕ, (0 < c ∧ u + 2*c = 2^w ∧ 0 < u ∧ (Nat.digits 2 u).length = w ∧ (Nat.digits 2 (c^2)).length ≤ w) ∧ 2*n+1 = 2^(w+t)-c) → (∃ k : ℕ, 1 ≤ k ∧ (Nat.digits 2 ((2*n+1)^k)).count 0 = (Nat.digits 2 ((2*n+1)^k)).count 1)

/-- For a separated family whose seed square is unbalanced, find a balanced power. -/
def H2 : Prop := ∀ c w u : ℕ, (0 < c ∧ u + 2*c = 2^w ∧ 0 < u ∧ (Nat.digits 2 u).length = w ∧ (Nat.digits 2 (c^2)).length ≤ w) → ¬ ((Nat.digits 2 ((2^w-c)^2)).count 0 = (Nat.digits 2 ((2^w-c)^2)).count 1) →
  ∀ t n : ℕ, 1 ≤ n → 2*n+1 = 2^(w+t)-c → (∃ k : ℕ, 1 ≤ k ∧ (Nat.digits 2 ((2*n+1)^k)).count 0 = (Nat.digits 2 ((2*n+1)^k)).count 1)

theorem onesBlock (t : ℕ) :
    Nat.digits 2 (2^t-1) = List.replicate t 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hp : 0 < 2^t := by positivity
    rw [show 2^(t+1)-1 = 1 + 2*(2^t-1) by rw [pow_succ]; omega]
    rw [Nat.digits_add 2 (by decide) 1 (2^t-1) (by decide) (Or.inl (by decide))]
    simp [ih, List.replicate_succ]

/-- A square just below a power of two has a fixed low block and a high
block which gains one leading one whenever the binary width grows by one. -/
theorem squareBlocks (c w u t : ℕ) (hu : u + 2*c = 2^w)
    (huPos : 0 < u) (huLen : (Nat.digits 2 u).length = w)
    (hcLen : (Nat.digits 2 (c^2)).length ≤ w) :
    Nat.digits 2 ((2^(w+t)-c)^2) =
      Nat.digits 2 (c^2) ++ List.replicate (w - (Nat.digits 2 (c^2)).length + t) 0 ++
        (Nat.digits 2 u ++ List.replicate t 1) := by
  let v := u + 2^w * (2^t-1)
  have hv : 0 < v := by dsimp [v]; omega
  have ht : 0 < (2:ℕ)^t := by positivity
  have hpow : 2^(w+t) = 2^w * 2^t := pow_add _ _ _
  have he : v + 2*c = 2^(w+t) := by
    have hh : 2^t - 1 + 1 = 2^t := by omega
    have hm := congrArg (fun z : ℕ => 2^w * z) hh
    dsimp [v]
    simp only [Nat.mul_add, Nat.mul_one] at hm
    omega
  have hd : Nat.digits 2 v = Nat.digits 2 u ++ List.replicate t 1 := by
    rw [← onesBlock, Nat.digits_append_digits (by decide), huLen]
  have hs : (2^(w+t)-c)^2 = c^2 + 2^(w+t)*v := by
    rw [← he, show v+2*c-c = v+c by omega]
    ring
  rw [hs, ← hd]
  have hb := Nat.digits_append_zeroes_append_digits
    (b := 2) (n := c^2) (m := v) (k := w - (Nat.digits 2 (c^2)).length + t)
    (by decide) hv
  rw [show (Nat.digits 2 (c^2)).length + (w - (Nat.digits 2 (c^2)).length + t) = w+t by omega] at hb
  exact hb.symm

theorem extendBalance (c w u t : ℕ) (hu : u + 2*c = 2^w)
    (huPos : 0 < u) (huLen : (Nat.digits 2 u).length = w)
    (hcLen : (Nat.digits 2 (c^2)).length ≤ w)
    (h : (Nat.digits 2 ((2^w-c)^2)).count 0 = (Nat.digits 2 ((2^w-c)^2)).count 1) :
    (Nat.digits 2 ((2^(w+t)-c)^2)).count 0 = (Nat.digits 2 ((2^(w+t)-c)^2)).count 1 := by
  have base := squareBlocks c w u 0 hu huPos huLen hcLen
  simp only [Nat.add_zero, List.replicate_zero, List.append_nil] at base
  rw [base] at h
  rw [squareBlocks c w u t hu huPos huLen hcLen]
  simp [List.count_append, List.count_replicate] at h ⊢
  omega

theorem nearPowerThree (t : ℕ) :
    (Nat.digits 2 ((2^(4+t)-3)^2)).count 0 = (Nat.digits 2 ((2^(4+t)-3)^2)).count 1 :=
  extendBalance 3 4 10 t (by decide) (by decide) (by decide) (by decide) (by decide)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364608.main := by
  intro outside unbalanced n hn
  change (∃ k : ℕ, 1 ≤ k ∧ (Nat.digits 2 ((2*n+1)^k)).count 0 = (Nat.digits 2 ((2*n+1)^k)).count 1)
  by_cases h : ∃ c w u t : ℕ, (0 < c ∧ u + 2*c = 2^w ∧ 0 < u ∧ (Nat.digits 2 u).length = w ∧ (Nat.digits 2 (c^2)).length ≤ w) ∧ 2*n+1 = 2^(w+t)-c
  · obtain ⟨c,w,u,t,hs,he⟩ := h
    by_cases hb : ((Nat.digits 2 ((2^w-c)^2)).count 0 = (Nat.digits 2 ((2^w-c)^2)).count 1)
    · refine ⟨2, by decide, ?_⟩
      rw [he]
      exact extendBalance c w u t hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 hb
    · exact unbalanced c w u hs hb t n hn he
  · exact outside n hn h

end OMA.R_oeis_a364608_R2
