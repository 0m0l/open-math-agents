import OMAStatements.S_oeis_a271510

-- Reduction oeis-a271510.R1 of A271510
-- Credit: @EN1AK

/-!
Scaling a representation by `m` gives a representation of `m^2*n`.  Thus
positivity descends to the squarefree kernel, and a count one also forces the
kernel's count to be one.  The two remaining tasks are the squarefree case and
lifting the exceptional-list conclusion back to square multiples.
-/

namespace OMA.R_oeis_a271510_R1

open OMA.S_oeis_a271510

/-- The conjecture on squarefree inputs. -/
def H1 : Prop := ∀ n : ℕ, Squarefree n → 0 < a n ∧ (a n = 1 →
  n ∈ ({0, 7, 23, 71, 77, 105, 191, 215, 311, 335, 2903} : Finset ℕ) ∨
  (∃ k m : ℕ, m ∈ ({6, 15, 47, 138} : Finset ℕ) ∧ n = 4 ^ k * m))

/-- Passing the exceptional-list conclusion from a squarefree kernel to one of
its nonzero square multiples. -/
def H2 : Prop := ∀ scale kernel : ℕ, 0 < scale → Squarefree kernel →
  (kernel ∈ ({0, 7, 23, 71, 77, 105, 191, 215, 311, 335, 2903} : Finset ℕ) ∨
    (∃ k m : ℕ, m ∈ ({6, 15, 47, 138} : Finset ℕ) ∧ kernel = 4 ^ k * m)) →
  a (scale ^ 2 * kernel) = 1 →
  scale ^ 2 * kernel ∈ ({0, 7, 23, 71, 77, 105, 191, 215, 311, 335, 2903} : Finset ℕ) ∨
    (∃ k m : ℕ, m ∈ ({6, 15, 47, 138} : Finset ℕ) ∧ scale ^ 2 * kernel = 4 ^ k * m)

lemma representations_finite (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply Set.Finite.subset ((Set.finite_Iic (a := n)).prod
    ((Set.finite_Iic (a := n)).prod ((Set.finite_Iic (a := n)).prod (Set.finite_Iic (a := n)))))
  intro t present
  have xSquare : t.1 ≤ t.1 ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  have ySquare : t.2.1 ≤ t.2.1 ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  have zSquare : t.2.2.1 ≤ t.2.2.1 ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  have wSquare : t.2.2.2 ≤ t.2.2.2 ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  have xBound : t.1 ≤ n := by
    have sum := present.2.2
    omega
  have yBound : t.2.1 ≤ n := by
    have sum := present.2.2
    omega
  have zBound : t.2.2.1 ≤ n := by
    have sum := present.2.2
    omega
  have wBound : t.2.2.2 ≤ n := by
    have sum := present.2.2
    omega
  exact ⟨xBound, yBound, zBound, wBound⟩

lemma scale_representation (scale n x y z w : ℕ)
    (present : P n x y z w) : P (scale ^ 2 * n) (scale * x) (scale * y) (scale * z) (scale * w) := by
  obtain ⟨ordered, square, sum⟩ := present
  obtain ⟨root, rootSquare⟩ := square
  refine ⟨Nat.mul_le_mul_left scale ordered, ⟨scale * root, ?_⟩, ?_⟩
  · calc
      (scale * x) ^ 2 + 8 * (scale * y) ^ 2 + 16 * (scale * z) ^ 2 =
          scale ^ 2 * (x ^ 2 + 8 * y ^ 2 + 16 * z ^ 2) := by ring
      _ = scale ^ 2 * (root * root) := by rw [rootSquare]
      _ = scale * root * (scale * root) := by ring
  · calc
      (scale * x) ^ 2 + (scale * y) ^ 2 + (scale * z) ^ 2 + (scale * w) ^ 2 =
          scale ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by ring
      _ = scale ^ 2 * n := by rw [sum]

lemma count_le_scale (scale n : ℕ) (positive : 0 < scale) : a n ≤ a (scale ^ 2 * n) := by
  apply Set.ncard_le_ncard_of_injOn
    (fun t : ℕ × ℕ × ℕ × ℕ => (scale * t.1, scale * t.2.1, scale * t.2.2.1, scale * t.2.2.2))
    (ht := representations_finite (scale ^ 2 * n))
  · intro t present
    exact scale_representation scale n t.1 t.2.1 t.2.2.1 t.2.2.2 present
  · intro first _ second _ equality
    have xEqual : scale * first.1 = scale * second.1 := congrArg Prod.fst equality
    have restEqual : (scale * first.2.1, scale * first.2.2.1, scale * first.2.2.2) =
        (scale * second.2.1, scale * second.2.2.1, scale * second.2.2.2) := congrArg Prod.snd equality
    have yEqual : scale * first.2.1 = scale * second.2.1 := congrArg Prod.fst restEqual
    have restEqual' : (scale * first.2.2.1, scale * first.2.2.2) =
        (scale * second.2.2.1, scale * second.2.2.2) := congrArg Prod.snd restEqual
    have zEqual : scale * first.2.2.1 = scale * second.2.2.1 := congrArg Prod.fst restEqual'
    have wEqual : scale * first.2.2.2 = scale * second.2.2.2 := congrArg Prod.snd restEqual'
    have x : first.1 = second.1 := Nat.eq_of_mul_eq_mul_left positive xEqual
    have y : first.2.1 = second.2.1 := Nat.eq_of_mul_eq_mul_left positive yEqual
    have z : first.2.2.1 = second.2.2.1 := Nat.eq_of_mul_eq_mul_left positive zEqual
    have w : first.2.2.2 = second.2.2.2 := Nat.eq_of_mul_eq_mul_left positive wEqual
    apply Prod.ext x
    apply Prod.ext y
    exact Prod.ext z w

lemma count_zero : a 0 = 1 := by
  have representations : {t : ℕ × ℕ × ℕ × ℕ | P 0 t.1 t.2.1 t.2.2.1 t.2.2.2} =
      {(0, 0, 0, 0)} := by
    ext t
    constructor
    · intro present
      rcases t with ⟨x, y, z, w⟩
      have sum := present.2.2
      change x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 0 at sum
      have xZero : x = 0 := sq_eq_zero_iff.mp (by omega)
      have yZero : y = 0 := sq_eq_zero_iff.mp (by omega)
      have zZero : z = 0 := sq_eq_zero_iff.mp (by omega)
      have wZero : w = 0 := sq_eq_zero_iff.mp (by omega)
      subst x
      subst y
      subst z
      subst w
      rfl
    · intro zero
      simp only [Set.mem_singleton_iff] at zero
      subst t
      exact ⟨by decide, ⟨0, by simp⟩, by simp⟩
  rw [a, representations]
  exact Set.ncard_singleton _

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271510.main := by
  intro squarefreeCase lift n
  by_cases zero : n = 0
  · subst n
    rw [count_zero]
    exact ⟨by decide, fun _ => Or.inl (by simp)⟩
  · have positive : 0 < n := Nat.pos_of_ne_zero zero
    obtain ⟨kernel, scale, kernelPositive, scalePositive, decomposition, squarefree⟩ :=
      Nat.sq_mul_squarefree_of_pos positive
    rw [← decomposition]
    have monotonic := count_le_scale scale kernel scalePositive
    have kernelResult := squarefreeCase kernel squarefree
    refine ⟨by omega, fun countOne => ?_⟩
    have kernelCount : a kernel = 1 := by omega
    exact lift scale kernel scalePositive squarefree (kernelResult.2 kernelCount) countOne

end OMA.R_oeis_a271510_R1
