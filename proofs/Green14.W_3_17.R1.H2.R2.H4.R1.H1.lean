import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1

-- Credit: @vavo

private theorem seven : ∀ a b c d e f g : Bool,
    ¬ (a = b ∧ b = c) →
    ¬ (b = c ∧ c = d) →
    ¬ (c = d ∧ d = e) →
    ¬ (d = e ∧ e = f) →
    ¬ (e = f ∧ f = g) →
    ¬ (a = c ∧ c = e) →
    ¬ (b = d ∧ d = f) →
    ¬ (c = e ∧ e = g) →
    ¬ (a = d ∧ d = g) →
    f ≠ g → d ≠ f → b ≠ e →
    False := by decide +kernel

set_option synthInstance.maxSize 4096 in
private theorem nine : ∀ a b c d e f g h i : Bool,
    ¬ (a = b ∧ b = c) →
    ¬ (b = c ∧ c = d) →
    ¬ (c = d ∧ d = e) →
    ¬ (d = e ∧ e = f) →
    ¬ (e = f ∧ f = g) →
    ¬ (f = g ∧ g = h) →
    ¬ (g = h ∧ h = i) →
    ¬ (a = c ∧ c = e) →
    ¬ (b = d ∧ d = f) →
    ¬ (c = e ∧ e = g) →
    ¬ (d = f ∧ f = h) →
    ¬ (e = g ∧ g = i) →
    ¬ (a = d ∧ d = g) →
    ¬ (b = e ∧ e = h) →
    ¬ (c = f ∧ f = i) →
    ¬ (a = e ∧ e = i) →
    False := by decide +kernel

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1.H1 := by
  classical
  intro c free
  let L := fun j : ℕ => c (128 + j)
  let R := fun j : ℕ => c (150 - j)
  have sides (i d : ℕ) (hd : 0 < d) (hi : i + 2*d ≤ 8) :
      ¬ (L i = true ∧ L (i+d) = true ∧ L (i+2*d) = true) ∧
      ¬ (R i = true ∧ R (i+d) = true ∧ R (i+2*d) = true) := by
    constructor
    · simpa only [L, Nat.add_assoc] using free (128+i) d hd (by omega)
    · rintro ⟨a,b,e⟩
      apply free (150-(i+2*d)) d hd (by omega)
      rw [show 150-(i+2*d)+d = 150-(i+d) by omega,
        show 150-(i+2*d)+2*d = 150-i by omega]
      exact ⟨e,b,a⟩
  have mono (n : ℕ) (hn : n ≤ 9) (opp : ∀ j < n, L j ≠ R j)
      (i d : ℕ) (hd : 0 < d) (hi : i+2*d < n) :
      ¬ (L i = L (i+d) ∧ L (i+d) = L (i+2*d)) := by
    obtain ⟨a,b⟩ := sides i d hd (by omega)
    have x := opp i (by omega)
    have y := opp (i+d) (by omega)
    have z := opp (i+2*d) hi
    grind
  have existsPair : ∃ k : ℕ, k < 9 ∧ L k = R k := by
    by_contra! neg
    have h := mono 9 le_rfl neg
    exact nine (L 0) (L 1) (L 2) (L 3) (L 4) (L 5) (L 6) (L 7) (L 8)
      (h 0 1 (by decide) (by decide))
      (h 1 1 (by decide) (by decide))
      (h 2 1 (by decide) (by decide))
      (h 3 1 (by decide) (by decide))
      (h 4 1 (by decide) (by decide))
      (h 5 1 (by decide) (by decide))
      (h 6 1 (by decide) (by decide))
      (h 0 2 (by decide) (by decide))
      (h 1 2 (by decide) (by decide))
      (h 2 2 (by decide) (by decide))
      (h 3 2 (by decide) (by decide))
      (h 4 2 (by decide) (by decide))
      (h 0 3 (by decide) (by decide))
      (h 1 3 (by decide) (by decide))
      (h 2 3 (by decide) (by decide))
      (h 0 4 (by decide) (by decide))
  let k := Nat.find existsPair
  obtain ⟨hk,eq⟩ : k < 9 ∧ L k = R k := Nat.find_spec existsPair
  have opp (i : ℕ) (hi : i < k) : L i ≠ R i :=
    fun he => Nat.find_min existsPair hi ⟨by omega,he⟩
  refine ⟨k,hk,eq,opp,?_⟩
  intro red
  change L k = true at red
  by_contra! high
  have diff (d : ℕ) (hd : 0 < d) (le : 2*d ≤ k) : L (k-2*d) ≠ L (k-d) := by
    have h := sides (k-2*d) d hd (by omega)
    rw [show k-2*d+d = k-d by omega, show k-2*d+2*d = k by omega] at h
    have x := opp (k-2*d) (by omega)
    have y := opp (k-d) (by omega)
    grind
  have h := mono k (by omega) opp
  have endpair (d : ℕ) (hd : 0 < d) (le : d ≤ 3) :
      L (k-7+(7-2*d)) ≠ L (k-7+(7-d)) := by
    rw [show k-7+(7-2*d) = k-2*d by omega, show k-7+(7-d) = k-d by omega]
    exact diff d hd (by omega)
  exact seven (L (k-7+0)) (L (k-7+1)) (L (k-7+2)) (L (k-7+3)) (L (k-7+4)) (L (k-7+5)) (L (k-7+6))
    (by simpa only [Nat.add_assoc] using h (k-7+0) 1 (by decide) (by omega))
    (by simpa only [Nat.add_assoc] using h (k-7+1) 1 (by decide) (by omega))
    (by simpa only [Nat.add_assoc] using h (k-7+2) 1 (by decide) (by omega))
    (by simpa only [Nat.add_assoc] using h (k-7+3) 1 (by decide) (by omega))
    (by simpa only [Nat.add_assoc] using h (k-7+4) 1 (by decide) (by omega))
    (by simpa only [Nat.add_assoc] using h (k-7+0) 2 (by decide) (by omega))
    (by simpa only [Nat.add_assoc] using h (k-7+1) 2 (by decide) (by omega))
    (by simpa only [Nat.add_assoc] using h (k-7+2) 2 (by decide) (by omega))
    (by simpa only [Nat.add_assoc] using h (k-7+0) 3 (by decide) (by omega))
    (endpair 1 (by decide) (by decide))
    (endpair 2 (by decide) (by decide))
    (endpair 3 (by decide) (by decide))
