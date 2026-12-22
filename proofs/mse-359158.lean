import OMAStatements.S_mse_359158
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

open OMA.S_mse_359158

namespace OMA.P_mse_359158

theorem addSum_zero {A : Type} [AddCommGroup A] (n : Nat) :
    addSum (fun _ => (0 : A)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [addSum, ih]

theorem orient_zero {A : Type} [AddCommGroup A] (g : Nat) (α : Nat → A) :
    orientCoboundary g α = 0 := by
  unfold orientCoboundary
  have : (fun i => (α (2 * i) + α (2 * i + 1)) - α (2 * i) - α (2 * i + 1)) = fun _ => (0 : A) := by
    funext i; abel
  rw [this, addSum_zero]

theorem addSum_double {A : Type} [AddCommGroup A] (α : Nat → A) (n : Nat) :
    addSum (fun i => α i + α i) n = addSum α n + addSum α n := by
  induction n with
  | zero => simp [addSum]
  | succ n ih => simp only [addSum, ih]; abel

theorem addSum_single {A : Type} [AddCommGroup A] (x : A) (n : Nat) (hn : 1 ≤ n) :
    addSum (fun i => if i = 0 then x else 0) n = x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [addSum]
    · rw [addSum, ih (by omega)]
      have : n ≠ 0 := by omega
      simp [this]

theorem nonOrient_iff {A : Type} [AddCommGroup A] (c : Nat) (hc : 1 ≤ c) (c1 c2 : A) :
    NonOrientBundleEq A c c1 c2 ↔ ∃ x : A, c1 - c2 = x + x := by
  constructor
  · rintro ⟨α, h⟩
    refine ⟨addSum α c, ?_⟩
    rw [h, nonOrientCoboundary, addSum_double]
  · rintro ⟨x, h⟩
    refine ⟨fun i => if i = 0 then x else 0, ?_⟩
    unfold nonOrientCoboundary
    rw [addSum_double, addSum_single x c hc, h]

theorem conj_prod {Q : Type} [Group Q] (g : Nat) (a b a' b' : Nat → Q) (q : Q)
    (h : ∀ i : Nat, i < g → a' i = q * a i * q⁻¹ ∧ b' i = q * b i * q⁻¹) :
    ∀ n, n ≤ g → surfaceCommProd a' b' n = q * surfaceCommProd a b n * q⁻¹ := by
  intro n
  induction n with
  | zero => intro _; simp [surfaceCommProd]
  | succ n ih =>
    intro hn
    rw [surfaceCommProd, surfaceCommProd, ih (by omega), (h n (by omega)).1, (h n (by omega)).2]
    group

end OMA.P_mse_359158

open OMA.P_mse_359158 in
theorem OMA.solution : type_of% @OMA.S_mse_359158.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A _ g
    refine ⟨?_, ?_⟩
    · intro c1 c2
      constructor
      · rintro ⟨α, h⟩
        rw [orient_zero] at h
        exact sub_eq_zero.mp h
      · intro h
        exact ⟨fun _ => 0, by rw [orient_zero, h, sub_self]⟩
    · intro hA c
      exact ⟨fun _ => 0, by rw [orient_zero, hA (c - 0)]⟩
  · intro A _ c hc
    refine ⟨nonOrient_iff c hc, ?_, ?_, ?_, ?_⟩
    · intro x
      exact (nonOrient_iff c hc x x).2 ⟨0, by simp⟩
    · intro x y h
      obtain ⟨t, ht⟩ := (nonOrient_iff c hc x y).1 h
      refine (nonOrient_iff c hc y x).2 ⟨-t, ?_⟩
      rw [show y - x = -(x - y) by abel, ht]; abel
    · intro x y z h1 h2
      obtain ⟨s, hs⟩ := (nonOrient_iff c hc x y).1 h1
      obtain ⟨t, ht⟩ := (nonOrient_iff c hc y z).1 h2
      refine (nonOrient_iff c hc x z).2 ⟨s + t, ?_⟩
      rw [show x - z = (x - y) + (y - z) by abel, hs, ht]; abel
    · intro hs c0
      obtain ⟨x, hx⟩ := hs c0
      exact (nonOrient_iff c hc c0 0).2 ⟨x, by rw [sub_zero]; exact hx⟩
  · intro c hc
    refine ⟨?_, ?_⟩
    · intro z
      rcases Int.emod_two_eq_zero_or_one z with h | h
      · left; exact (nonOrient_iff c hc z 0).2 ⟨z / 2, by omega⟩
      · right; exact (nonOrient_iff c hc z 1).2 ⟨z / 2, by omega⟩
    · intro h
      obtain ⟨x, hx⟩ := (nonOrient_iff c hc 0 1).1 h
      omega
  · intro A _ g k hk c1 c2
    refine ⟨fun i => if i = 2 * g then c1 - c2 else 0, ?_⟩
    unfold puncCoboundary
    have : (fun j => (fun i => if i = 2 * g then c1 - c2 else (0 : A)) (2 * g + j))
        = fun j => if j = 0 then c1 - c2 else 0 := by
      funext j
      by_cases hj : j = 0
      · subst hj; simp
      · have : 2 * g + j ≠ 2 * g := by omega
        simp [hj, this]
    rw [orient_zero, this, addSum_single _ k hk, zero_add]
  · intro Q _ g
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      exact ⟨1, fun i _ => by simp⟩
    · rintro a b a' b' ⟨q, hq⟩
      refine ⟨q⁻¹, fun i hi => ?_⟩
      obtain ⟨h1, h2⟩ := hq i hi
      rw [h1, h2]
      constructor <;> group
    · rintro a b a' b' a'' b'' ⟨q, hq⟩ ⟨q', hq'⟩
      refine ⟨q' * q, fun i hi => ?_⟩
      obtain ⟨h1, h2⟩ := hq i hi
      obtain ⟨h1', h2'⟩ := hq' i hi
      rw [h1', h2', h1, h2]
      constructor <;> group
    · rintro a b a' b' hab ⟨q, hq⟩
      unfold IsSurfaceRep at *
      rw [conj_prod g a b a' b' q hq g le_rfl, hab]
      group
    · intro hg a b a' b'
      subst hg
      exact ⟨rfl, ⟨1, fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩
    · intro hc
      have hcomm : ∀ x y : Q, x * y * x⁻¹ * y⁻¹ = 1 := by
        intro x y
        rw [hc x y]; group
      refine ⟨?_, ?_⟩
      · intro a b
        unfold IsSurfaceRep
        induction g with
        | zero => rfl
        | succ n ih => rw [surfaceCommProd, ih, hcomm]; group
      · intro a b a' b'
        constructor
        · rintro ⟨q, hq⟩ i hi
          obtain ⟨h1, h2⟩ := hq i hi
          rw [h1, h2, hc q (a i), hc q (b i)]
          constructor <;> group
        · intro h
          refine ⟨1, fun i hi => ?_⟩
          obtain ⟨h1, h2⟩ := h i hi
          rw [h1, h2]; simp
