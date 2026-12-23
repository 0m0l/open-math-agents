import OMAStatements.S_mo_81495
import Mathlib

-- Problem: mo-81495
-- Upstream: https://mathoverflow.net/questions/81495
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_81495
namespace OMA.Aux_mo_81495

def u (t : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => t * u t (n+1) - u t n

theorem form (a b t : ℤ) (h : a*b = t+2) (n : ℕ) :
    mat2PowInt (cartanCoxInt a b) n =
    ⟨u t (n+1) + u t n, a * u t n, -b * u t n, u t (n+1) - (t+1)*u t n⟩ := by
  induction n with
  | zero => simp [mat2PowInt, mat2OneInt, u]
  | succ n ih =>
    rw [mat2PowInt, ih, u.eq_3]
    simp only [mat2MulInt, cartanCoxInt, cartanS1Int, cartanS2Int, Mat2.mk.injEq]
    have ht : t = a*b-2 := by omega
    subst t
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem grow (t : ℤ) (ht : 2 ≤ |t|) (n : ℕ) :
    |u t n| < |u t (n+1)| := by
  induction n with
  | zero => simp [u]
  | succ n ih =>
    rw [u.eq_3]
    have h := abs_sub_abs_le_abs_sub (t * u t (n+1)) (u t n)
    rw [abs_mul] at h
    linarith [mul_le_mul_of_nonneg_right ht (abs_nonneg (u t (n+1)))]

theorem quad (p q : ℤ) (hq : q ≠ 0) : p*p - 3*p*q + q*q ≠ 0 := by
  intro h
  have he : p % 2 = 0 ∧ q % 2 = 0 := by
    have hh := congrArg (fun z : ℤ => z % 2) h
    dsimp at hh
    rw [Int.add_emod, Int.sub_emod, Int.mul_emod p p, Int.mul_emod (3*p),
      Int.mul_emod 3 p, Int.mul_emod q q] at hh
    have hp0 := Int.emod_nonneg p (by decide : (2 : ℤ) ≠ 0)
    have hp2 := Int.emod_lt_of_pos p (by decide : (0 : ℤ) < 2)
    have hq0 := Int.emod_nonneg q (by decide : (2 : ℤ) ≠ 0)
    have hq2 := Int.emod_lt_of_pos q (by decide : (0 : ℤ) < 2)
    interval_cases hp : p % 2 <;> interval_cases hr : q % 2 <;> simp_all
  apply quad (p/2) (q/2) (by omega)
  have hp : p = 2*(p/2) := by omega
  have hr : q = 2*(q/2) := by omega
  rw [hp, hr] at h
  linarith
termination_by q.natAbs
decreasing_by omega

theorem infiniteOrder (a b : ℤ) (h0 : a*b ≠ 0) (h1 : a*b ≠ 1)
    (h2 : a*b ≠ 2) (h3 : a*b ≠ 3) (n : ℕ) (hn : 1 ≤ n) :
    mat2PowInt (cartanCoxInt a b) n ≠ mat2OneInt := by
  intro h
  have ha : a ≠ 0 := left_ne_zero_of_mul h0
  obtain _ | n := n
  · omega
  rw [form a b (a*b-2) (by omega)] at h
  have he := congrArg Mat2.a12 h
  simp [mat2OneInt, ha] at he
  have hg := grow (a*b-2) (by rw [le_abs]; omega) n
  rw [he, abs_zero] at hg
  exact (abs_nonneg _).not_gt hg

theorem small : (∀ a b : Int, (a = 0 ↔ b = 0) →
        (a * b = 0 → mat2PowInt (cartanCoxInt a b) 2 = mat2OneInt) ∧
        (a * b = 1 → mat2PowInt (cartanCoxInt a b) 3 = mat2OneInt ∧
                      mat2PowInt (cartanCoxInt a b) 2 ≠ mat2OneInt) ∧
        (a * b = 2 → mat2PowInt (cartanCoxInt a b) 4 = mat2OneInt ∧
                      mat2PowInt (cartanCoxInt a b) 2 ≠ mat2OneInt ∧
                      mat2PowInt (cartanCoxInt a b) 3 ≠ mat2OneInt) ∧
        (a * b = 3 → mat2PowInt (cartanCoxInt a b) 6 = mat2OneInt ∧
                      mat2PowInt (cartanCoxInt a b) 2 ≠ mat2OneInt ∧
                      mat2PowInt (cartanCoxInt a b) 3 ≠ mat2OneInt ∧
                      mat2PowInt (cartanCoxInt a b) 4 ≠ mat2OneInt ∧
                      mat2PowInt (cartanCoxInt a b) 5 ≠ mat2OneInt)) := by
  intro a b hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have ha : a = 0 := (mul_eq_zero.mp h).elim id hab.mpr
    rw [hab.mp ha, ha]
    decide
  · intro h
    have ha : a ≠ 0 := by
      intro hz
      simp [hz] at h
    norm_num [form a b (-1) (by omega), u, mat2OneInt, ha]
  · intro h
    have ha : a ≠ 0 := by
      intro hz
      simp [hz] at h
    norm_num [form a b (0) (by omega), u, mat2OneInt, ha]
  · intro h
    have ha : a ≠ 0 := by
      intro hz
      simp [hz] at h
    norm_num [form a b (1) (by omega), u, mat2OneInt, ha]
theorem orders (a b : ℤ) (m : ℕ) (hm : 1 ≤ m)
    (hne : cartanCoxInt a b ≠ mat2OneInt)
    (he : mat2PowInt (cartanCoxInt a b) m = mat2OneInt)
    (hmin : ∀ k : ℕ, 1 ≤ k → k < m → mat2PowInt (cartanCoxInt a b) k ≠ mat2OneInt) :
    m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 := by
  have hm2 : 2 ≤ m := by
    by_contra! h
    obtain rfl : m = 1 := by omega
    apply hne
    simpa [mat2PowInt, mat2OneInt, mat2MulInt, cartanCoxInt] using he
  have bound (k : ℕ) (hk : 1 ≤ k) (e : mat2PowInt (cartanCoxInt a b) k = mat2OneInt) :
      m ≤ k := le_of_not_gt fun h => hmin k hk h e
  by_cases h0 : a*b = 0
  · have hu : u (-2) m ≠ 0 := by
      have g := grow (-2) (by decide) (m-1)
      rw [Nat.sub_add_cancel hm] at g
      exact abs_pos.mp ((abs_nonneg _).trans_lt g)
    rw [form a b (-2) (by omega)] at he
    have ha := congrArg Mat2.a12 he
    have hb := congrArg Mat2.a21 he
    simp [mat2OneInt, hu] at ha hb
    have := bound 2 (by decide) ((small a b (by simp [ha,hb])).1 h0)
    omega
  have hs := small a b (iff_of_false (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0))
  by_cases h1 : a*b = 1
  · have := bound 3 (by decide) (hs.2.1 h1).1
    omega
  by_cases h2 : a*b = 2
  · have := bound 4 (by decide) (hs.2.2.1 h2).1
    omega
  by_cases h3 : a*b = 3
  · have := bound 6 (by decide) (hs.2.2.2 h3).1
    have h5 : m ≠ 5 := by
      rintro rfl
      exact (hs.2.2.2 h3).2.2.2.2 he
    omega
  exact (infiniteOrder a b h0 h1 h2 h3 m hm he).elim

theorem allD {P : D5 → Prop} (h : ∀ i : Fin 5, ∀ b : Bool, P ⟨i,b⟩) :
    ∀ x, P x := fun ⟨i,b⟩ => h i b

end OMA.Aux_mo_81495

open OMA.Aux_mo_81495

theorem OMA.solution : type_of% @OMA.S_mo_81495.main := by
  refine ⟨⟨?_, small, infiniteOrder, orders, quad⟩, ?_, ?_, ?_⟩
  · intro a b
    simp [mat2PowInt, mat2OneInt, mat2MulInt, cartanCoxInt, cartanS1Int,
      cartanS2Int, mat2TrInt, mat2DetInt]
    ring
  · decide
  · refine ⟨by decide, allD (by decide), by decide, by decide, by decide,
      ?_, ?_, allD (by decide)⟩
    · apply allD
      intro i b
      apply allD
      fin_cases i <;> cases b <;> decide
    · decide
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, by decide⟩
    · intro x y
      refine ⟨rfl, rfl, ?_⟩
      simp only [fibMul, FibRing.mk.injEq]
      constructor <;> ring
    · intro x y z
      simp only [fibMul, FibRing.mk.injEq]
      constructor <;> ring
