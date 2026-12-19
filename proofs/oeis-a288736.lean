import OMAStatements.S_oeis_a288736
import Mathlib

open OMA.S_oeis_a288736

def B : ℕ → List Bool
  | 0 => [false, false]
  | m + 1 => true :: true :: false :: B m

theorem k0 : ∀ m r, step (B m ++ r) = (true :: false :: B m) ++ step r
  | 0, _ => rfl
  | m + 1, r => congrArg (true :: false :: true :: ·) (k0 m r)

theorem gen {f g : ℕ → List Bool} (h : ∀ m r, step (f m ++ r) = g m ++ step r)
    (e : ∀ m, (g m).length = (f m).length + 2) :
    ∀ L : List ℕ, step (L.flatMap f) = L.flatMap g ∧
      (L.flatMap g).length = (L.flatMap f).length + 2 * L.length
  | [] => ⟨rfl, rfl⟩
  | m :: L => by
    have := gen h e L
    constructor <;> simp [h, this, e]; omega

theorem D (k) : ∀ i < 4, (w (4 * k + i + 1)).length = (w (4 * k + i)).length + 2 * 2 ^ k := by
  have g1 := gen (g := fun m => true :: false :: B m) k0 (by simp)
  have g2 := gen (f := fun m => true :: false :: B m) (g := fun m => false :: B (m + 1))
    (fun m r => congrArg (false :: true :: ·) (k0 m r)) (by simp [B])
  have g3 := gen (f := fun m => false :: B (m + 1))
    (g := fun m => false :: true :: false :: B (m + 1))
    (fun m r => congrArg (false :: true :: false :: true :: ·) (k0 m r)) (by simp)
  have g4 := gen (f := fun m => false :: true :: false :: B (m + 1)) (g := fun m => B 0 ++ B (m + 2))
    (fun m r => congrArg (false :: false :: true :: true :: false :: true :: ·) (k0 m r))
    (by simp [B])
  obtain ⟨L, hL, hw⟩ : ∃ L : List ℕ, L.length = 2 ^ k ∧ w (4 * k) = L.flatMap B := by
    induction k with
    | zero => exact ⟨[0], rfl, rfl⟩
    | succ k ih =>
      obtain ⟨L, hL, hw⟩ := ih
      refine ⟨L.flatMap fun m => [0, m + 2], by simp [hL, pow_succ], ?_⟩
      rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by ring]
      simp only [w, hw, (g1 L).1, (g2 L).1, (g3 L).1, (g4 L).1, List.flatMap_assoc]
      simp
  have := (g1 L).2; have := (g2 L).2; have := (g3 L).2; have := (g4 L).2
  intro i hi
  interval_cases i <;> simp only [w, hw, (g1 L).1, (g2 L).1, (g3 L).1, (g4 L).1, Nat.add_zero] <;> omega

theorem S : ∀ n, ((w n).length : ℤ) = A288732 n
  | 0 | 1 | 2 | 3 | 4 => by decide
  | n + 5 => by
    show ((w (n + 4 + 1)).length : ℤ) = _
    have := S n; have := S (n + 1); have := S (n + 4)
    have := D (n / 4) (n % 4) (by omega)
    have := D (n / 4 + 1) (n % 4) (by omega)
    rw [show 4 * (n / 4) + n % 4 = n by omega] at *
    rw [show 4 * (n / 4 + 1) + n % 4 = n + 4 by omega, pow_succ] at *
    rw [A288732]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a288736.main := S
