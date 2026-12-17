import OMAStatements.S_mo_206807
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open OMA.S_mo_206807

namespace OMA.P_mo_206807

def pad (d : ℕ) (x : W) : W :=
  List.replicate ((x.length + 2) ^ ((d + 1) * 2)) false ++ (true :: x)

theorem polyPad (d : ℕ) : Poly (pad d) :=
  FP.seq FP.append (FP.zeros _) (FP.seq FP.append (FP.const [true]) FP.fst)

theorem compPad (d : ℕ) {g : Op} (hg : FP g) : FP (fun x y => pad d (g x y)) :=
  FP.seq (f := fun x _ => pad d x) (polyPad d) hg FP.snd

theorem stripZeros (k : ℕ) (x : W) :
    strip (List.replicate k false ++ (true :: x)) = x := by
  induction k with
  | zero => simp [strip, List.dropWhile]
  | succ k ih =>
    simpa only [strip, List.replicate_succ, List.cons_append, List.dropWhile,
      Bool.not_false, Bool.true_eq, if_true] using ih

theorem stripPad (d : ℕ) (x : W) : strip (pad d x) = x :=
  stripZeros _ _

theorem powBound (d : ℕ) (x : W) : (x.length + 2) ^ (d + 1) ≤ (pad d x).length.sqrt := by
  apply Nat.le_sqrt'.2
  rw [← pow_mul]
  simp [pad]

theorem lengthBound (d : ℕ) (x : W) : x.length ≤ (pad d x).length.sqrt := by
  have h : (x.length + 2) ^ 1 ≤ (x.length + 2) ^ (d + 1) :=
    pow_le_pow_right₀ (by omega) (by omega)
  exact (show x.length ≤ (x.length + 2) ^ 1 by simp).trans (h.trans (powBound d x))

def num : W → ℕ
  | [] => 1
  | b :: x => 2 * num x + (if b then 1 else 0)

theorem numPos (x : W) : 0 < num x := by
  induction x with
  | nil => decide
  | cons b x ih => simp only [num]; omega

theorem numBound (x : W) : num x < 2 ^ (x.length + 1) := by
  induction x with
  | nil => decide
  | cons b x ih =>
    simp only [num, List.length_cons, pow_succ' (n := x.length + 1)]
    cases b <;> simp <;> omega

theorem numInj : Function.Injective num := by
  intro x
  induction x with
  | nil =>
    intro y h
    cases y with
    | nil => rfl
    | cons b y =>
      have hp := numPos y
      simp only [num] at h
      omega
  | cons b x ih =>
    intro y h
    cases y with
    | nil =>
      have hp := numPos x
      simp only [num] at h
      omega
    | cons c y =>
      simp only [num] at h
      have hb : b = c := by cases b <;> cases c <;> simp at h ⊢ <;> omega
      subst c
      rw [ih (by omega : num x = num y)]

end OMA.P_mo_206807

open OMA.P_mo_206807

theorem OMA.solution : type_of% @OMA.S_mo_206807.main := by
  classical
  constructor
  · intro A hA ⟨yes, hy⟩ ⟨no, hn⟩ hc
    by_contra h
    apply hc
    refine ⟨hA, fun L hL => ?_⟩
    obtain ⟨f, hf, hs⟩ : P L := by
      by_contra hp
      exact h ⟨L, hL, hp⟩
    refine ⟨fun x => if f x = [true] then yes else no,
      FP.branch hf (FP.const _) (FP.const _) (FP.const _), fun x => ?_⟩
    rw [hs x]
    by_cases hfx : f x = [true] <;> simp [hfx, hy, hn]
  · intro A hA
    obtain ⟨v, ⟨hv, hspec⟩, d, hd⟩ := hA.1
    let B : Lang := fun y => pad d (strip y) = y ∧ A (strip y)
    let u : Op := fun y w => if pad d (strip y) = y then v (strip y) w else []
    have hu : Verifies B u := by
      refine ⟨FP.branch (compPad d FP.skip) FP.fst
        (FP.seq hv FP.skip FP.snd) (FP.const []), fun y => ?_⟩
      by_cases h : pad d (strip y) = y <;> simp [B, u, h, hspec]
    have hlen : ∀ y w, u y w = [true] → w.length ≤ y.length.sqrt := by
      intro y w h
      by_cases he : pad d (strip y) = y
      · have hw := hd (strip y) w (by simpa [u, he] using h)
        have hp := pow_le_pow_right₀ (show 1 ≤ (strip y).length + 2 by omega)
          (show d ≤ d + 1 by omega)
        rw [← he]
        exact hw.trans (hp.trans (powBound d (strip y)))
      · simp [u, he] at h
    have hred : ∀ x, A x ↔ B (pad d x) := by
      intro x
      simp [B, stripPad]
    refine ⟨B, ⟨⟨u, hu, 1, fun y w h => ?_⟩, fun L hL => ?_⟩,
      ⟨pad d, polyPad d, hred⟩, ?_, ⟨u, hu, hlen⟩⟩
    · have hh := (hlen y w h).trans (Nat.sqrt_le_self _)
      simpa using hh.trans (show y.length ≤ y.length + 2 by omega)
    · obtain ⟨f, hf, hs⟩ := hA.2 L hL
      exact ⟨fun x => pad d (f x), compPad d hf,
        fun x => (hs x).trans (hred _)⟩
    · intro n S hS
      have hshort : ∀ y ∈ S, (strip y).length ≤ n.sqrt := by
        intro y hy
        have h := lengthBound d (strip y)
        rw [(hS y hy).1.1] at h
        exact h.trans (Nat.sqrt_le_sqrt (hS y hy).2)
      have hcard := Finset.card_le_card_of_injOn (t := Finset.range (2 ^ (n.sqrt + 1)))
        (fun y => num (strip y))
        (fun y hy => Finset.mem_range.mpr ((numBound _).trans_le
          (pow_le_pow_right₀ (by decide) (Nat.succ_le_succ (hshort y hy)))))
        (fun y hy z hz he => by
          have hs := numInj he
          rw [← (hS y hy).1.1, ← (hS z hz).1.1, hs])
      simpa using hcard
