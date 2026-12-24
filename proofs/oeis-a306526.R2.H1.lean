import OMAReductions.R_oeis_a306526_R2

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a306526

theorem OMA.solution : OMA.R_oeis_a306526_R2.H1 := by
  classical
  intro b L U M hL hLU hlo hhi hmid
  have ub (k : ℕ) : k.primeCounting ≤ k + 1 := Nat.count_le Nat.Prime
  have step (k : ℕ) : (k + 1).primeCounting = k.primeCounting +
      (if (k + 1).Prime then 1 else 0) := Nat.count_succ Nat.Prime (k + 1)
  let f : ℕ → ℕ := fun k => k + 1 - k.primeCounting
  have fs (k : ℕ) : f (k + 1) = f k + (if (k + 1).Prime then 0 else 1) := by
    dsimp only [f]
    rw [step]
    split_ifs <;> have := ub k <;> omega
  have mono : Monotone f := monotone_nat_of_le_succ fun k => by rw [fs]; split_ifs <;> omega
  have upper (k : ℕ) : f (k + 1) ≤ f k + 1 := by rw [fs]; split_ifs <;> omega
  have bridge (k : ℕ) (hk : L ≤ k) (hk' : k ≤ U) :
      (k.primeCounting ≤ zeroDigitCount b k ↔ M ≤ f k) ∧
      (zeroDigitCount b k ≤ k.primeCounting ↔ f k ≤ M) := by
    have := hmid k hk hk'
    have := ub k
    dsimp only [f]
    omega
  have fL : f L < M := by
    have := hlo L hL le_rfl
    have := hmid L le_rfl hLU.le
    have := ub L
    dsimp only [f]
    omega
  have fU : M < f U := by
    have := hhi U le_rfl
    have := hmid U hLU.le le_rfl
    have := ub U
    dsimp only [f]
    omega
  constructor
  · intro hc
    rintro ⟨p, hp, he⟩
    have fp : f p = M := by dsimp only [f]; omega
    have lp : L < p := by
      by_contra! h
      have := mono h
      omega
    have pu : p < U := by
      by_contra! h
      have := mono h
      omega
    have prev : f (p - 1) = M := by
      have h := fs (p - 1)
      rw [show p - 1 + 1 = p by have := hp.pos; omega, if_pos hp] at h
      omega
    obtain ⟨c, hc₁, hc₂⟩ := hc
    have cp : c ≤ p - 1 := hc₁.2 ⟨by omega, (bridge (p - 1) (by omega) (by omega)).1.mpr prev.ge⟩
    have pc : p ≤ c := hc₂.2 ((bridge p (by omega) (by omega)).2.mpr fp.le)
    omega
  · intro hno
    have hex : ∃ k : ℕ, M ≤ f k := ⟨U, fU.le⟩
    let c := Nat.find hex
    have hc : M ≤ f c := Nat.find_spec hex
    have cu : c ≤ U := Nat.find_min' hex fU.le
    have lc : L < c := by
      by_contra! h
      have := mono h
      omega
    have prev : f (c - 1) < M := Nat.lt_of_not_ge (Nat.find_min hex (show c - 1 < c by omega))
    have up := upper (c - 1)
    rw [show c - 1 + 1 = c by omega] at up
    have fc : f c = M := by omega
    have bc := bridge c (by omega) cu
    refine ⟨c, ⟨⟨by omega, bc.1.mpr fc.ge⟩, ?_⟩, ⟨bc.2.mpr fc.le, ?_⟩⟩
    · intro k hk
      by_contra! hkc
      by_cases kl : k ≤ L
      · have := hlo k hk.1 kl
        have := hk.2
        omega
      have bk := bridge k (by omega) (by omega)
      exact (Nat.find_min hex hkc) (bk.1.mp hk.2)
    · intro k hk
      by_contra! hck
      by_cases uk : U ≤ k
      · have := hhi k uk
        have hk' : zeroDigitCount b k ≤ k.primeCounting := hk
        omega
      have bk := bridge k (by omega) (by omega)
      have fk : f k ≤ M := bk.2.mp hk
      have fnext : f (c + 1) = M := by
        have h₁ := mono (show c ≤ c + 1 by omega)
        have h₂ := mono (show c + 1 ≤ k by omega)
        omega
      have prime : (c + 1).Prime := by
        have h := fs c
        by_contra hn
        rw [if_neg hn] at h
        omega
      apply hno
      refine ⟨c + 1, prime, ?_⟩
      have := ub (c + 1)
      dsimp only [f] at fnext
      omega
