import OMAReductions.R_arxiv_2106_00335_R1

/-!
# Definability and the scalar central obstruction
Credit: @qixingyiguan

For the noncommutative case of @dynamicwebpaige's reduction, separate the
existence of a defining system from ordinary vanishing for defined products.
The latter allows reselection of the system. Requiring the obstruction of
every defining system to vanish would be stronger than necessary.
-/

namespace OMA.R_arxiv_2106_00335_R1_H2_R1

open OMA.S_arxiv_2106_00335 Matrix

/-- Definability only, with an unrestricted defect at the central entry. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G],
    (¬ ∀ g h : G, g * h = h * g) → IsProP p G → ∀ θ : G →* ℤ_[p]ˣ,
    IsTorsionFreeOrientation p θ → IsOneCyclotomic p θ → IsTopologicallyFG G →
    ∀ n : ℕ, 3 ≤ n → ∀ α : Fin n → G → ZMod p,
    (∀ i, IsCharacter p (α i)) →
    (∀ i j : Fin n, j.val = i.val + 1 → CupProductVanishes p (α i) (α j)) →
    ∃ (A : G → Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p)) (d : G → G → ZMod p),
      A 1 = 1 ∧ (∀ i j, Continuous fun g => A g i j) ∧
      (∀ g i j, j < i → A g i j = 0) ∧ (∀ g i, A g i i = 1) ∧
      (∀ (i : Fin n) g, A g i.castSucc i.succ = α i g) ∧
      (∀ g h, A g * A h = A (g*h) + single 0 (Fin.last n) (d g h))

/-- Given definability, the set of scalar obstruction classes contains zero. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G],
    (¬ ∀ g h : G, g * h = h * g) → IsProP p G → ∀ θ : G →* ℤ_[p]ˣ,
    IsTorsionFreeOrientation p θ → IsOneCyclotomic p θ → IsTopologicallyFG G →
    ∀ n : ℕ, 3 ≤ n → ∀ α : Fin n → G → ZMod p,
    (∃ (A : G → Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p)) (d : G → G → ZMod p),
      A 1 = 1 ∧ (∀ i j, Continuous fun g => A g i j) ∧
      (∀ g i j, j < i → A g i j = 0) ∧ (∀ g i, A g i i = 1) ∧
      (∀ (i : Fin n) g, A g i.castSucc i.succ = α i g) ∧
      (∀ g h, A g * A h = A (g*h) + single 0 (Fin.last n) (d g h))) →
    ∃ (A : G → Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p)) (d : G → G → ZMod p),
      A 1 = 1 ∧ (∀ i j, Continuous fun g => A g i j) ∧
      (∀ g i j, j < i → A g i j = 0) ∧ (∀ g i, A g i i = 1) ∧
      (∀ (i : Fin n) g, A g i.castSucc i.succ = α i g) ∧
      (∀ g h, A g * A h = A (g*h) + single 0 (Fin.last n) (d g h)) ∧
      ∃ f : G → ZMod p, Continuous f ∧ ∀ g h, d g h = f g + f h - f (g*h)

section

private lemma corner {n p : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p))
    (lo : ∀ i j, j < i → M i j = 0) (diag : ∀ i, M i i = 1) (x : ZMod p) :
    M * single 0 (Fin.last n) x = single 0 (Fin.last n) x ∧
    single 0 (Fin.last n) x * M = single 0 (Fin.last n) x := by
  constructor
  · ext i j
    by_cases hj : j = Fin.last n
    · subst j
      rw [mul_single_apply_same]
      by_cases hi : i = 0
      · subst i
        rw [diag, one_mul, single_apply_same]
      · rw [lo i 0 (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi)), zero_mul, single_apply_of_row_ne (Ne.symm hi)]
    · rw [mul_single_apply_of_ne _ _ _ _ _ hj, single_apply_of_col_ne _ _ (Ne.symm hj)]
  · ext i j
    by_cases hi : i = 0
    · subst i
      rw [single_mul_apply_same]
      by_cases hj : j = Fin.last n
      · subst j
        rw [diag, mul_one, single_apply_same]
      · rw [lo _ j (lt_of_le_of_ne (Fin.le_last j) hj), mul_zero,
            single_apply_of_col_ne _ _ (Ne.symm hj)]
    · rw [single_mul_apply_of_ne _ _ _ _ _ hi, single_apply_of_row_ne (Ne.symm hi)]

end

theorem main : H1 → H2 → OMA.R_arxiv_2106_00335_R1.H2 := by
  intro h1 h2 p _ G _ _ _ _ _ _ hna hp θ ht hc hg n hn α ha hu
  have defined := h1 p G hna hp θ ht hc hg n hn α ha hu
  obtain ⟨A, d, oneA, cont, lo, diag, sup, prod, f, cf, df⟩ :=
    h2 p G hna hp θ ht hc hg n hn α defined
  have hf : f 1 = 0 := by
    have z := prod 1 1
    rw [df, one_mul, oneA, one_mul, add_sub_cancel_right] at z
    have e := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p) =>
      M 0 (Fin.last n)) z
    simp only [Matrix.add_apply, single_apply_same] at e
    exact (add_left_cancel (e.symm.trans (add_zero _).symm))
  have ne : Fin.last n ≠ (0 : Fin (n+1)) := by
    intro h
    have t := congrArg Fin.val h
    simp only [Fin.val_last, Fin.val_zero] at t
    omega
  let ρ : G →* Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p) :=
    { toFun := fun g => A g - single 0 (Fin.last n) (f g)
      map_one' := by rw [oneA, hf, single_zero, sub_zero]
      map_mul' := by
        intro g h
        rw [sub_mul, mul_sub, mul_sub, prod]
        let E : ZMod p → Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p) :=
          fun x => single 0 (Fin.last n) x
        have z : E (f g) * E (f h) = 0 :=
          single_mul_single_of_ne (f g) 0 (Fin.last n) 0 ne (f h)
        have u : A g * E (f h) = E (f h) := (corner (A g) (lo g) (diag g) (f h)).1
        have v : E (f g) * A h = E (f g) := by
          -- The second identity of corner has rows indexed by ℕ.
          -- Transfer its only nonzero row to the square matrix.
          ext i j
          dsimp only [E]
          by_cases hi : i = 0
          · subst i
            have row := congrArg (fun B : Matrix ℕ (Fin (n+1)) (ZMod p) => B 0 j)
              (corner (A h) (lo h) (diag h) (f g)).2
            simpa only [single_mul_apply_same, single_apply, true_and, eq_self_iff_true] using row
          · rw [single_mul_apply_of_ne _ _ _ _ _ hi, single_apply_of_row_ne (Ne.symm hi)]
        have e : E (d g h) = E (f g) + E (f h) - E (f (g*h)) := by
          rw [df]
          ext i j
          simp only [E, Matrix.add_apply, Matrix.sub_apply, single_apply]
          split <;> simp
        symm
        calc
          _ = A (g*h) + (E (f g) + E (f h) - E (f (g*h))) - E (f h) - (E (f g) - 0) :=
            congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg (A (g*h) + ·) e) u)
              (congrArg₂ (· - ·) v z)
          _ = A (g*h) - E (f (g*h)) := by abel }
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · intro i j
    change Continuous fun g => A g i j - single 0 (Fin.last n) (f g) i j
    apply (cont i j).sub
    by_cases h : (0 : Fin (n+1)) = i ∧ Fin.last n = j
    · simp only [single_apply, if_pos h]
      exact cf
    · simp only [single_apply, if_neg h]
      exact continuous_const
  · intro g i j h
    change A g i j - single 0 (Fin.last n) (f g) i j = 0
    rw [lo g i j h, single_apply_of_row_ne (show 0 ≠ i from ne_of_lt (lt_of_le_of_lt (Fin.zero_le j) h)), sub_zero]
  · intro g i
    change A g i i - single 0 (Fin.last n) (f g) i i = 1
    rw [diag, single_apply, if_neg (fun h => ne (h.2.trans h.1.symm)), sub_zero]
  · intro i g
    have diff : ¬ ((0 : Fin (n+1)) = i.castSucc ∧ Fin.last n = i.succ) := by
      rintro ⟨h, k⟩
      have a := congrArg Fin.val h
      have b := congrArg Fin.val k
      simp only [Fin.val_zero, Fin.val_castSucc, Fin.val_last, Fin.val_succ] at a b
      omega
    change A g i.castSucc i.succ - single 0 (Fin.last n) (f g) i.castSucc i.succ = α i g
    rw [sup, single_apply, if_neg diff, sub_zero]

end OMA.R_arxiv_2106_00335_R1_H2_R1
