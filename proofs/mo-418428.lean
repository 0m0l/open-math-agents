import OMAStatements.S_mo_418428

open OMA.S_mo_418428

private theorem left_stats (i j : ℕ) :
    stats [(i,j), (i+2,j)] = stats [(i+1,j), (i+1,j)] := by
  simp only [stats]
  congr 1 <;> ring

private theorem right_stats (i j : ℕ) :
    stats [(i,j), (i,j+2)] = stats [(i,j+1), (i,j+1)] := by
  simp only [stats]
  congr 1 <;> ring

private theorem affine_of_second (m : ℕ) (f : ℕ → ℝ)
    (h : ∀ i, i+2 ≤ m → f i - 2*f (i+1) + f (i+2) = 0) :
    affineOn m f := by
  refine ⟨f 1 - f 0, f 0, ?_⟩
  intro i
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one => intro hi; simp
  | more i ih ih' =>
    intro hi
    have h0 := ih (by omega)
    have h1 := ih' (by omega)
    have hs := h i (by omega)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at *
    linarith [show (f 1 - f 0) * ((i : ℝ) + 2) =
      (f 1 - f 0) * (i : ℝ) + 2 * (f 1 - f 0) by ring,
      show (f 1 - f 0) * ((i : ℝ) + 1) =
      (f 1 - f 0) * (i : ℝ) + (f 1 - f 0) by ring]

private theorem decoded_affine (m n : ℕ) (f g : ℕ → ℝ)
    (a b c d : ℝ) (hf : ∀ i ≤ m, f i = a * i + b)
    (hg : ∀ j ≤ n, g j = c * j + d) (l : List (ℕ × ℕ)) :
    allowed m n l →
      decoded f g l = a*c*(stats l).dot + a*d*(stats l).leftSum +
        b*c*(stats l).rightSum + b*d*(stats l).count := by
  induction l with
  | nil => simp [stats, decoded]
  | cons p l ih =>
    rcases p with ⟨i,j⟩
    intro hl
    have hp := hl (i,j) (by simp)
    have ht : allowed m n l := fun q hq => hl q (by simp [hq])
    rw [decoded, hf i hp.1, hg j hp.2, ih ht]
    simp only [stats, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_418428.main := by
  intro m n f g
  constructor
  · constructor
    · rintro ⟨post, hp⟩
      by_cases hf : zeroOn m f
      · exact Or.inl hf
      by_cases hg : zeroOn n g
      · exact Or.inr (Or.inl hg)
      right
      right
      have ⟨j, hj, hgj⟩ : ∃ j ≤ n, g j ≠ 0 := by
        simpa [zeroOn, not_forall, _root_.not_imp] using hg
      have ⟨i, hi, hfi⟩ : ∃ i ≤ m, f i ≠ 0 := by
        simpa [zeroOn, not_forall, _root_.not_imp] using hf
      constructor
      · apply affine_of_second
        intro k hk
        have ha : allowed m n [(k,j), (k+2,j)] := by
          simp [allowed, hj]
          omega
        have hb : allowed m n [(k+1,j), (k+1,j)] := by
          simp [allowed, hj]
          omega
        have he := (hp _ ha).symm.trans ((congrArg post (left_stats k j)).trans (hp _ hb))
        simp only [decoded] at he
        have hz : (f k - 2*f (k+1) + f (k+2))*g j = 0 := by
          linear_combination he
        exact (mul_eq_zero.mp hz).resolve_right hgj
      · apply affine_of_second
        intro k hk
        have ha : allowed m n [(i,k), (i,k+2)] := by
          simp [allowed, hi]
          omega
        have hb : allowed m n [(i,k+1), (i,k+1)] := by
          simp [allowed, hi]
          omega
        have he := (hp _ ha).symm.trans ((congrArg post (right_stats i k)).trans (hp _ hb))
        simp only [decoded] at he
        have hz : f i * (g k - 2*g (k+1) + g (k+2)) = 0 := by
          linear_combination he
        exact (mul_eq_zero.mp hz).resolve_left hfi
    · rintro (hf | hg | ⟨⟨a,b,hf⟩, ⟨c,d,hg⟩⟩)
      · refine ⟨fun _ => 0, ?_⟩
        intro l
        induction l with
        | nil => simp [decoded]
        | cons p l ih =>
          rcases p with ⟨i,j⟩
          intro hl
          have h := hl (i,j) (by simp)
          have ht : allowed m n l := fun q hq => hl q (by simp [hq])
          simp [decoded, hf i h.1, ← ih ht]
      · refine ⟨fun _ => 0, ?_⟩
        intro l
        induction l with
        | nil => simp [decoded]
        | cons p l ih =>
          rcases p with ⟨i,j⟩
          intro hl
          have h := hl (i,j) (by simp)
          have ht : allowed m n l := fun q hq => hl q (by simp [hq])
          simp [decoded, hg j h.2, ← ih ht]
      · exact ⟨fun s => a*c*s.dot + a*d*s.leftSum + b*c*s.rightSum + b*d*s.count,
          fun l hl => (decoded_affine m n f g a b c d hf hg l hl).symm⟩
  · intro post i j hi hj
    dsimp only
    refine ⟨left_stats i j, ?_⟩
    rw [← left_stats i j]
    have he : (f i - 2*f (i+1) + f (i+2))*g j =
        (post (stats [(i,j), (i+2,j)]) - decoded f g [(i+1,j), (i+1,j)]) -
        (post (stats [(i,j), (i+2,j)]) - decoded f g [(i,j), (i+2,j)]) := by
      simp only [decoded]
      ring
    rw [he]
    generalize post (stats [(i,j), (i+2,j)]) - decoded f g [(i,j), (i+2,j)] = x
    generalize post (stats [(i,j), (i+2,j)]) - decoded f g [(i+1,j), (i+1,j)] = y
    have hx := abs_le.mp (le_max_left |x| |y|)
    have hy := abs_le.mp (le_max_right |x| |y|)
    apply div_le_iff₀ (by norm_num : (0:ℝ) < 2) |>.2
    apply abs_le.mpr
    constructor <;> linarith
