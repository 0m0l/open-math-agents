import OMAReductions.R_Erdos556_erdos_556_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos556.erdos_556.R1.H2.R1.H1.R1.H1
-- Credit: @lastguru-net

namespace NineCycle

/- Select a vertex and order its neighbors by color. After a color swap
at least four incident edges are red. Either the first five are red or the
first four are red and the last four blue. A binary tree in each case
branches on one remaining edge at a time, until a specific pentagon
is monochromatic. The kernel checks every branch. -/
namespace Witness

inductive Tree where
  | leaf (b : Bool) (x y z u v : Fin 9)
  | node (i j : Fin 9) (lo hi : Tree)

def mark (m : ℕ) (i j : Fin 9) : ℕ :=
  (m ||| 2 ^ (9*i.val + j.val)) ||| 2 ^ (9*j.val + i.val)

def Fits (c : Fin 9 → Fin 9 → Bool) (b : Bool) (m : ℕ) : Prop :=
  ∀ i j : Fin 9, m.testBit (9*i.val + j.val) = true → c i j = b

lemma Fits.empty (c : Fin 9 → Fin 9 → Bool) (b : Bool) : Fits c b 0 := by
  intro i j h
  simp at h

lemma Fits.step {c : Fin 9 → Fin 9 → Bool} {b : Bool} {m : ℕ} (h : Fits c b m)
    (sym : ∀ i j, c i j = c j i) {i j : Fin 9} (hij : c i j = b) : Fits c b (mark m i j) := by
  intro u v huv
  simp only [mark, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq] at huv
  rcases huv with (huv | huv) | huv
  · exact h u v huv
  · rw [show u = i by omega, show v = j by omega]
    exact hij
  · rw [show u = j by omega, show v = i by omega, sym]
    exact hij

def win (m : ℕ) (x y z u v : Fin 9) : Bool :=
  decide (x ≠ y ∧ x ≠ z ∧ x ≠ u ∧ x ≠ v ∧ y ≠ z ∧ y ≠ u ∧ y ≠ v ∧
    z ≠ u ∧ z ≠ v ∧ u ≠ v) &&
  m.testBit (9*x.val + y.val) && m.testBit (9*y.val + z.val) &&
  m.testBit (9*z.val + u.val) && m.testBit (9*u.val + v.val) &&
  m.testBit (9*v.val + x.val)

def check : Tree → ℕ → ℕ → Bool
  | .leaf b x y z u v, s, t => win (if b then t else s) x y z u v
  | .node i j lo hi, s, t => check lo (mark s i j) t && check hi s (mark t i j)

lemma sound (c : Fin 9 → Fin 9 → Bool) (sym : ∀ i j, c i j = c j i) (T : Tree)
    (s t : ℕ) (hs : Fits c false s) (ht : Fits c true t) (h : check T s t = true) :
    ∃ (b : Bool) (f : Fin 5 ↪ Fin 9), ∀ i : Fin 5, c (f i) (f (i + 1)) = b := by
  induction T generalizing s t with
  | node x y lo hi il ih =>
    rw [check, Bool.and_eq_true] at h
    cases e : c x y with
    | false => exact il _ _ (hs.step sym e) ht h.1
    | true => exact ih _ _ hs (ht.step sym e) h.2
  | leaf b x y z u v =>
    have hb : Fits c b (if b then t else s) := by cases b <;> assumption
    simp only [check, win, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hxy,hxz,hxu,hxv,hyz,hyu,hyv,hzu,hzv,huv⟩,e₁⟩,e₂⟩,e₃⟩,e₄⟩,e₅⟩ := h
    have inj : Function.Injective ![x,y,z,u,v] := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [hxy,hxz,hxu,hxv,hyz,hyu,hyv,hzu,hzv,huv,ne_comm]
    refine ⟨b, ⟨_, inj⟩, ?_⟩
    intro i
    fin_cases i
    · exact hb x y e₁
    · exact hb y z e₂
    · exact hb z u e₃
    · exact hb u v e₄
    · exact hb v x e₅

def red4 : ℕ := mark (mark (mark (mark 0 0 1) 0 2) 0 3) 0 4
def blue4 : ℕ := mark (mark (mark (mark 0 0 5) 0 6) 0 7) 0 8

set_option maxHeartbeats 16000000 in
def tree4 : Tree :=
  (.node 2 5
 (.node 2 6
  (.node 2 7
   (.node 2 8
    (.node 5 6
     (.leaf false 0 5 6 2 7)
     (.node 3 5
      (.node 3 6
       (.node 3 7
        (.node 3 8
         (.node 7 8
          (.leaf false 0 5 2 7 8)
          (.node 5 7
           (.leaf false 0 5 7 2 6)
           (.node 6 8
            (.leaf false 0 5 2 6 8)
            (.node 5 8
             (.leaf false 0 5 8 2 6)
             (.node 6 7
              (.leaf false 0 5 2 6 7)
              (.node 2 3
               (.leaf false 0 5 2 3 6)
               (.node 1 2
                (.node 1 5 (.leaf false 0 5 1 2 6) (.node 1 6 (.leaf false 0 5 2 1 6) (.leaf true 1 5 7 8 6)))
                (.node 2 4
                 (.node 4 5 (.leaf false 0 5 4 2 6) (.node 4 6 (.leaf false 0 5 2 4 6) (.leaf true 4 5 7 8 6)))
                 (.node 3 4 (.node 4 5 (.leaf false 0 5 4 3 6) (.node 4 6 (.leaf false 0 5 3 4 6) (.leaf true 4 5 7 8 6))) (.leaf true 0 1 2 3 4))))))))))
         (.node 5 8
          (.leaf false 0 5 8 2 6)
          (.node 7 8
           (.leaf false 0 5 2 7 8)
           (.node 6 7
            (.leaf false 0 5 2 6 7)
            (.node 1 5
             (.node 1 6
              (.node 2 3
               (.leaf false 0 5 2 3 6)
               (.node 1 2
                (.leaf false 0 5 1 2 6)
                (.node 1 3
                 (.leaf false 0 5 1 3 6)
                 (.node 2 4 (.node 5 7 (.leaf false 0 5 7 2 6) (.node 6 8 (.leaf false 0 5 1 6 8) (.node 4 7 (.leaf false 0 5 2 4 7) (.leaf true 0 3 8 7 4)))) (.leaf true 0 1 3 2 4)))))
              (.node 1 8 (.node 1 3 (.leaf false 0 5 1 3 6) (.leaf true 1 3 8 5 6)) (.node 4 7 (.node 3 4 (.leaf false 0 5 3 4 7) (.leaf true 0 1 8 3 4)) (.leaf true 0 1 6 7 4))))
             (.leaf true 0 1 5 8 3))))))
        (.node 5 7
         (.leaf false 0 5 7 2 6)
         (.node 3 8
          (.node 7 8
           (.leaf false 0 5 2 7 8)
           (.node 6 8
            (.leaf false 0 5 2 6 8)
            (.node 1 5
             (.node 1 6
              (.node 2 3
               (.leaf false 0 5 2 3 6)
               (.node 1 2
                (.leaf false 0 5 1 2 6)
                (.node 1 3
                 (.leaf false 0 5 1 3 6)
                 (.node 2 4 (.node 5 8 (.leaf false 0 5 8 2 6) (.node 6 7 (.leaf false 0 5 1 6 7) (.node 4 8 (.leaf false 0 5 2 4 8) (.leaf true 0 3 7 8 4)))) (.leaf true 0 1 3 2 4)))))
              (.node 1 7 (.node 1 3 (.leaf false 0 5 1 3 6) (.leaf true 1 3 7 5 6)) (.node 4 8 (.node 3 4 (.leaf false 0 5 3 4 8) (.leaf true 0 1 7 3 4)) (.leaf true 0 1 6 8 4))))
             (.leaf true 0 1 5 7 3))))
          (.node 4 8
           (.node 6 8 (.leaf false 0 5 2 6 8) (.leaf true 3 7 5 6 8))
           (.node 1 8
            (.node 1 7
             (.node 1 3 (.leaf false 0 5 3 1 7) (.leaf true 0 1 3 8 4))
             (.node 5 8
              (.leaf false 0 5 8 2 6)
              (.node 1 5
               (.node 1 6
                (.node 1 4 (.node 4 7 (.leaf false 0 5 1 4 7) (.node 2 3 (.leaf false 0 5 2 3 6) (.leaf true 0 1 7 3 2))) (.leaf true 0 1 4 8 3))
                (.node 6 8 (.leaf false 0 5 1 8 6) (.leaf true 0 1 6 8 3)))
               (.leaf true 0 1 5 7 3))))
            (.node 4 7
             (.node 4 5 (.node 4 6 (.node 2 4 (.leaf false 0 5 2 4 6) (.leaf true 0 1 8 4 2)) (.node 6 7 (.leaf false 0 5 2 6 7) (.leaf true 0 3 7 6 4))) (.leaf true 0 3 7 5 4))
             (.node 1 7
              (.node 1 5
               (.node 1 6 (.node 5 8 (.leaf false 0 5 8 2 6) (.node 1 3 (.leaf false 0 5 1 3 6) (.leaf true 0 1 3 7 4))) (.node 6 7 (.leaf false 0 5 1 7 6) (.leaf true 0 1 6 7 3)))
               (.leaf true 0 1 5 7 3))
              (.node 5 8
               (.leaf false 0 5 8 2 6)
               (.node 1 5
                (.node 1 6
                 (.node 4 5 (.node 4 6 (.node 1 2 (.leaf false 0 5 1 2 6) (.leaf true 0 2 1 7 3)) (.node 3 4 (.leaf false 0 5 4 3 6) (.leaf true 0 1 7 3 4))) (.leaf true 0 1 7 5 4))
                 (.node 4 5 (.node 4 6 (.node 1 3 (.leaf false 0 5 1 3 6) (.leaf true 0 1 3 7 4)) (.node 6 7 (.leaf false 0 5 2 6 7) (.leaf true 0 1 6 7 3))) (.leaf true 0 1 6 5 4)))
                (.leaf true 0 1 5 7 3))))))))))
       (.node 3 7
        (.node 3 8
         (.node 2 3
          (.leaf false 0 5 2 3 7)
          (.node 6 7
           (.leaf false 0 5 2 6 7)
           (.node 1 5
            (.node 1 2
             (.leaf false 0 5 1 2 6)
             (.node 2 4 (.node 3 4 (.node 4 7 (.leaf false 0 5 2 4 7) (.leaf true 0 3 6 7 4)) (.leaf true 0 1 2 3 4)) (.node 1 3 (.leaf false 0 5 1 3 7) (.leaf true 0 1 3 2 4))))
            (.leaf true 0 1 5 6 3))))
         (.node 5 8
          (.leaf false 0 5 8 2 6)
          (.node 1 5
           (.node 1 6
            (.node 1 8
             (.node 6 7 (.leaf false 0 5 1 6 7) (.node 7 8 (.leaf false 0 5 1 8 7) (.node 1 7 (.node 5 7 (.leaf false 0 5 7 1 6) (.leaf true 3 6 5 7 8)) (.leaf true 0 1 7 6 3))))
             (.node 6 7 (.leaf false 0 5 1 6 7) (.node 1 7 (.node 4 5 (.node 1 4 (.leaf false 0 5 4 1 6) (.leaf true 0 3 8 1 4)) (.leaf true 0 1 8 5 4)) (.leaf true 0 1 7 6 3))))
            (.node 1 8
             (.node 7 8 (.leaf false 0 5 1 8 7) (.node 1 7 (.node 4 5 (.node 1 4 (.leaf false 0 5 4 1 7) (.leaf true 0 3 6 1 4)) (.leaf true 0 1 6 5 4)) (.leaf true 0 1 7 8 3)))
             (.node 4 6
              (.node 4 5
               (.node 4 8
                (.node 6 7 (.leaf false 0 5 2 6 7) (.node 7 8 (.leaf false 0 5 2 7 8) (.node 4 7 (.node 2 3 (.leaf false 0 5 2 3 7) (.leaf true 0 1 6 3 2)) (.leaf true 0 1 6 7 4))))
                (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 1 6 3 4)))
               (.leaf true 0 1 6 5 4))
              (.node 4 8 (.node 4 5 (.node 3 4 (.leaf false 0 5 3 4 8) (.leaf true 0 1 6 3 4)) (.leaf true 0 1 6 5 4)) (.node 1 3 (.leaf false 0 5 1 3 7) (.leaf true 0 1 3 6 4))))))
           (.leaf true 0 1 5 6 3))))
        (.node 4 7
         (.node 4 8
          (.node 5 7
           (.leaf false 0 5 7 2 6)
           (.node 4 5
            (.node 4 6
             (.node 6 8 (.leaf false 0 5 2 6 8) (.node 7 8 (.leaf false 0 5 2 7 8) (.node 5 8 (.leaf false 0 5 8 2 6) (.leaf true 3 6 5 8 7))))
             (.node 1 5 (.node 1 7 (.node 2 4 (.leaf false 0 5 2 4 7) (.leaf true 0 2 4 6 3)) (.node 1 4 (.leaf false 0 5 1 4 7) (.leaf true 0 1 4 6 3))) (.leaf true 0 1 5 6 3)))
            (.leaf true 0 3 6 5 4)))
          (.node 1 8
           (.node 1 7
            (.node 1 5 (.node 1 6 (.node 7 8 (.leaf false 0 5 1 7 8) (.leaf true 0 3 7 8 4)) (.node 7 8 (.leaf false 0 5 1 7 8) (.leaf true 0 3 7 8 4))) (.leaf true 0 1 5 6 3))
            (.node 7 8 (.leaf false 0 5 2 7 8) (.leaf true 0 1 7 8 4)))
           (.node 4 6
            (.node 4 5 (.node 6 8 (.leaf false 0 5 2 6 8) (.leaf true 0 1 8 6 3)) (.leaf true 0 3 6 5 4))
            (.node 3 8
             (.node 7 8 (.leaf false 0 5 2 7 8) (.leaf true 0 1 8 7 3))
             (.node 1 6
              (.node 1 5
               (.node 1 7
                (.node 5 8 (.leaf false 0 5 8 2 6) (.node 5 7 (.leaf false 0 5 7 1 6) (.node 4 5 (.node 1 4 (.leaf false 0 5 1 4 7) (.leaf true 0 1 4 6 3)) (.leaf true 0 1 8 5 4))))
                (.node 6 7 (.leaf false 0 5 1 6 7) (.leaf true 0 1 7 6 3)))
               (.leaf true 0 1 5 6 3))
              (.node 4 5 (.node 7 8 (.leaf false 0 5 2 7 8) (.leaf true 0 1 8 7 3)) (.leaf true 0 1 6 5 4)))))))
         (.node 1 7
          (.node 1 6
           (.node 1 5
            (.node 1 8
             (.node 5 7 (.leaf false 0 5 7 1 6) (.node 6 8 (.leaf false 0 5 1 6 8) (.node 7 8 (.leaf false 0 5 1 7 8) (.node 5 8 (.leaf false 0 5 8 1 6) (.leaf true 3 6 5 8 7)))))
             (.node 7 8 (.leaf false 0 5 1 7 8) (.leaf true 0 1 8 7 3)))
            (.leaf true 0 1 5 6 3))
           (.node 1 8
            (.node 5 7
             (.leaf false 0 5 7 1 8)
             (.node 1 5
              (.node 1 4
               (.node 4 6
                (.leaf false 0 5 1 4 6)
                (.node 3 8
                 (.node 2 3 (.leaf false 0 5 2 3 8) (.leaf true 0 1 6 3 2))
                 (.node 5 8 (.leaf false 0 5 8 1 7) (.node 4 8 (.leaf false 0 5 1 4 8) (.node 6 7 (.leaf false 0 5 1 7 6) (.leaf true 0 1 6 7 3))))))
               (.leaf true 0 1 4 7 3))
              (.leaf true 0 1 5 6 3)))
            (.node 7 8 (.leaf false 0 5 2 7 8) (.leaf true 0 1 8 7 3))))
          (.node 4 6
           (.node 4 5 (.node 4 8 (.node 2 4 (.leaf false 0 5 2 4 6) (.leaf true 0 1 7 4 2)) (.node 6 8 (.leaf false 0 5 2 6 8) (.leaf true 0 3 6 8 4))) (.leaf true 0 3 6 5 4))
           (.node 1 6
            (.node 1 5
             (.node 1 8 (.node 5 7 (.leaf false 0 5 7 2 6) (.node 1 3 (.leaf false 0 5 3 1 6) (.leaf true 0 1 3 6 4))) (.node 6 8 (.leaf false 0 5 1 6 8) (.leaf true 0 1 8 6 3)))
             (.leaf true 0 1 5 6 3))
            (.node 3 8
             (.node 5 7 (.leaf false 0 5 7 2 6) (.node 1 5 (.node 1 3 (.leaf false 0 5 1 3 8) (.leaf true 0 1 3 6 4)) (.leaf true 0 1 5 6 3)))
             (.node 7 8 (.leaf false 0 5 2 7 8) (.leaf true 0 1 7 8 3)))))))))
      (.node 4 5
       (.node 4 6
        (.node 4 7
         (.node 4 8
          (.node 6 7
           (.leaf false 0 5 2 6 7)
           (.node 7 8
            (.leaf false 0 5 2 7 8)
            (.node 5 8
             (.leaf false 0 5 8 2 6)
             (.node 6 8
              (.leaf false 0 5 2 6 8)
              (.node 5 7
               (.leaf false 0 5 7 2 6)
               (.node 1 6
                (.node 1 2
                 (.leaf false 0 5 2 1 6)
                 (.node 1 4 (.leaf false 0 5 4 1 6) (.node 2 4 (.leaf false 0 5 2 4 6) (.node 3 7 (.node 2 3 (.leaf false 0 5 2 3 7) (.leaf true 0 1 4 2 3)) (.leaf true 3 5 6 8 7)))))
                (.leaf true 0 1 6 5 3)))))))
          (.node 5 8 (.leaf false 0 5 8 2 6) (.leaf true 0 3 5 8 4)))
         (.node 5 7 (.leaf false 0 5 7 2 6) (.leaf true 0 3 5 7 4)))
        (.leaf true 0 3 5 6 4))
       (.node 1 6
        (.node 1 5
         (.node 1 7
          (.node 1 8
           (.node 6 7
            (.leaf false 0 5 1 6 7)
            (.node 7 8
             (.leaf false 0 5 1 7 8)
             (.node 5 8
              (.leaf false 0 5 8 1 6)
              (.node 6 8
               (.leaf false 0 5 1 6 8)
               (.node 5 7 (.leaf false 0 5 7 1 6) (.node 3 6 (.node 3 7 (.node 2 3 (.leaf false 0 5 2 3 6) (.leaf true 0 2 3 5 4)) (.leaf true 0 3 7 5 4)) (.leaf true 0 3 6 5 4)))))))
           (.node 5 8 (.leaf false 0 5 8 2 6) (.leaf true 0 1 8 5 3)))
          (.node 5 7 (.leaf false 0 5 7 2 6) (.leaf true 0 1 7 5 3)))
         (.node 1 7
          (.node 1 8
           (.node 1 2 (.leaf false 0 5 2 1 6) (.leaf true 0 2 1 5 3))
           (.node 3 8
            (.node 6 8
             (.leaf false 0 5 2 6 8)
             (.node 3 6 (.node 7 8 (.leaf false 0 5 2 7 8) (.node 3 7 (.node 1 2 (.leaf false 0 5 2 1 6) (.leaf true 0 2 1 5 3)) (.leaf true 0 1 8 7 3))) (.leaf true 0 1 5 6 3)))
            (.node 4 8
             (.node 6 8 (.leaf false 0 5 2 6 8) (.node 4 6 (.node 1 4 (.leaf false 0 6 1 4 8) (.leaf true 0 1 4 5 3)) (.leaf true 0 1 5 6 4)))
             (.node 6 8 (.leaf false 0 5 2 6 8) (.node 3 6 (.node 1 3 (.leaf false 0 6 3 1 7) (.leaf true 0 1 3 5 4)) (.leaf true 0 1 5 6 3))))))
          (.node 3 7
           (.node 3 8
            (.node 6 7
             (.leaf false 0 5 2 6 7)
             (.node 3 6
              (.node 4 7 (.node 4 6 (.node 2 3 (.leaf false 0 5 2 3 6) (.leaf true 0 1 5 3 2)) (.leaf true 0 1 5 6 4)) (.node 1 3 (.leaf false 0 6 1 3 7) (.leaf true 0 1 3 5 4)))
              (.leaf true 0 1 5 6 3)))
            (.node 4 8
             (.node 4 7 (.node 4 6 (.node 7 8 (.leaf false 0 5 2 7 8) (.leaf true 0 1 7 8 3)) (.leaf true 0 1 5 6 4)) (.node 7 8 (.leaf false 0 5 2 7 8) (.leaf true 0 1 7 8 3)))
             (.node 1 8 (.node 7 8 (.leaf false 0 5 2 7 8) (.leaf true 0 1 7 8 3)) (.node 3 6 (.node 7 8 (.leaf false 0 5 2 7 8) (.leaf true 0 1 7 8 3)) (.leaf true 0 1 5 6 3)))))
           (.node 4 7
            (.node 4 8
             (.node 6 7 (.leaf false 0 5 2 6 7) (.node 4 6 (.node 1 4 (.leaf false 0 6 1 4 7) (.leaf true 0 1 4 5 3)) (.leaf true 0 1 5 6 4)))
             (.node 7 8 (.leaf false 0 5 2 7 8) (.leaf true 0 1 7 8 4)))
            (.node 1 8
             (.node 6 7 (.leaf false 0 5 2 6 7) (.node 3 6 (.node 1 3 (.leaf false 0 6 3 1 8) (.leaf true 0 1 3 5 4)) (.leaf true 0 1 5 6 3)))
             (.node 7 8 (.leaf false 0 5 2 7 8) (.leaf true 0 1 8 7 3)))))))
        (.leaf true 0 1 6 5 3)))))
    (.node 3 8
     (.node 2 3
      (.leaf false 0 5 2 3 8)
      (.node 4 8
       (.node 2 4
        (.leaf false 0 5 2 4 8)
        (.node 3 5
         (.node 3 6
          (.node 3 7
           (.node 5 8
            (.leaf false 0 5 8 3 6)
            (.node 6 8 (.leaf false 0 5 2 6 8) (.node 7 8 (.leaf false 0 5 2 7 8) (.node 1 3 (.node 1 5 (.leaf false 0 5 1 3 6) (.leaf true 0 1 5 8 2)) (.leaf true 0 1 3 2 4)))))
           (.node 7 8 (.leaf false 0 5 2 7 8) (.leaf true 0 2 8 7 3)))
          (.node 4 6
           (.node 4 7 (.node 6 8 (.leaf false 0 5 2 6 8) (.leaf true 0 2 8 6 3)) (.node 3 7 (.node 6 7 (.leaf false 0 5 2 6 7) (.leaf true 0 3 6 7 4)) (.leaf true 0 2 3 7 4)))
           (.leaf true 0 2 3 6 4)))
         (.node 4 5
          (.node 4 6
           (.node 4 7 (.node 5 8 (.leaf false 0 5 8 4 6) (.leaf true 0 2 8 5 3)) (.node 7 8 (.leaf false 0 5 2 7 8) (.leaf true 0 2 8 7 4)))
           (.node 6 8 (.leaf false 0 5 2 6 8) (.leaf true 0 2 8 6 4)))
          (.leaf true 0 2 3 5 4))))
       (.leaf true 0 3 2 8 4)))
     (.node 4 8
      (.node 2 4 (.leaf false 0 5 2 4 8) (.leaf true 0 3 8 2 4))
      (.node 1 8
       (.node 1 2 (.leaf false 0 5 2 1 8) (.leaf true 0 1 2 8 3))
       (.node 3 5
        (.node 3 6
         (.node 3 7
          (.node 2 3 (.leaf false 0 5 2 3 6) (.leaf true 0 1 8 2 3))
          (.node 4 7
           (.node 3 4 (.leaf false 0 5 3 4 7) (.leaf true 0 1 8 3 4))
           (.node 1 7 (.node 1 3 (.leaf false 0 5 3 1 7) (.leaf true 0 1 3 7 4)) (.node 2 3 (.leaf false 0 5 2 3 6) (.leaf true 0 1 7 3 2)))))
         (.node 4 6
          (.node 4 7
           (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 1 8 3 4))
           (.node 3 7
            (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 1 8 3 4))
            (.node 1 7 (.node 1 4 (.leaf false 0 6 4 1 7) (.leaf true 0 1 4 7 3)) (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 1 7 3 4)))))
          (.node 1 6 (.node 1 3 (.leaf false 0 5 3 1 6) (.leaf true 0 1 3 6 4)) (.node 6 8 (.leaf false 0 5 2 6 8) (.leaf true 0 1 6 8 2)))))
        (.node 4 5
         (.node 4 6
          (.node 4 7
           (.node 1 5
            (.node 1 2 (.leaf false 0 5 1 2 6) (.leaf true 0 1 2 8 3))
            (.node 1 2 (.node 1 4 (.node 1 6 (.leaf false 0 5 2 1 6) (.node 5 6 (.leaf false 0 5 6 2 7) (.leaf true 0 1 6 5 3))) (.leaf true 0 1 4 8 2)) (.leaf true 0 1 2 8 3)))
           (.node 1 7
            (.node 1 4 (.leaf false 0 5 4 1 7) (.leaf true 0 1 4 8 2))
            (.node 3 7 (.node 3 4 (.leaf false 0 5 4 3 7) (.leaf true 0 1 7 4 3)) (.node 7 8 (.leaf false 0 5 2 7 8) (.leaf true 0 1 7 8 2)))))
          (.node 1 6
           (.node 1 4 (.leaf false 0 5 4 1 6) (.leaf true 0 1 4 8 2))
           (.node 3 6 (.node 3 4 (.leaf false 0 5 4 3 6) (.leaf true 0 1 6 4 3)) (.node 6 8 (.leaf false 0 5 2 6 8) (.leaf true 0 1 6 8 2)))))
         (.node 1 5
          (.node 1 6
           (.node 1 7
            (.node 2 3 (.node 1 3 (.node 3 6 (.leaf false 0 5 1 3 6) (.node 5 6 (.leaf false 0 5 6 1 7) (.leaf true 0 3 6 5 4))) (.leaf true 0 1 3 5 4)) (.leaf true 0 1 8 2 3))
            (.node 1 3
             (.node 3 7 (.leaf false 0 5 1 3 7) (.node 1 4 (.node 4 7 (.leaf false 0 5 1 4 7) (.node 5 8 (.leaf false 0 6 1 5 8) (.leaf true 0 1 8 5 3))) (.leaf true 0 1 4 5 3)))
             (.leaf true 0 1 3 5 4)))
           (.node 1 3
            (.node 3 6 (.leaf false 0 5 1 3 6) (.node 1 4 (.node 4 6 (.leaf false 0 5 1 4 6) (.node 6 8 (.leaf false 0 5 2 6 8) (.leaf true 0 1 6 8 2))) (.leaf true 0 1 4 5 3)))
            (.leaf true 0 1 3 5 4)))
          (.node 5 8 (.leaf false 0 6 2 5 8) (.leaf true 0 1 5 8 2)))))))))
   (.node 2 8
    (.node 3 7
     (.node 2 3
      (.leaf false 0 5 2 3 7)
      (.node 4 7
       (.node 2 4
        (.leaf false 0 5 2 4 7)
        (.node 3 5
         (.node 3 6
          (.node 3 8
           (.node 5 7
            (.leaf false 0 5 7 3 6)
            (.node 6 7 (.leaf false 0 5 2 6 7) (.node 7 8 (.leaf false 0 5 2 8 7) (.node 1 3 (.node 1 5 (.leaf false 0 5 1 3 6) (.leaf true 0 1 5 7 2)) (.leaf true 0 1 3 2 4)))))
           (.node 7 8 (.leaf false 0 5 2 8 7) (.leaf true 0 2 7 8 3)))
          (.node 4 6
           (.node 4 8 (.node 6 7 (.leaf false 0 5 2 6 7) (.leaf true 0 2 7 6 3)) (.node 3 8 (.node 6 8 (.leaf false 0 5 2 6 8) (.leaf true 0 3 6 8 4)) (.leaf true 0 2 3 8 4)))
           (.leaf true 0 2 3 6 4)))
         (.node 4 5
          (.node 4 6
           (.node 4 8 (.node 5 7 (.leaf false 0 5 7 4 6) (.leaf true 0 2 7 5 3)) (.node 7 8 (.leaf false 0 5 2 8 7) (.leaf true 0 2 7 8 4)))
           (.node 6 7 (.leaf false 0 5 2 6 7) (.leaf true 0 2 7 6 4)))
          (.leaf true 0 2 3 5 4))))
       (.leaf true 0 3 2 7 4)))
     (.node 4 7
      (.node 2 4 (.leaf false 0 5 2 4 7) (.leaf true 0 3 7 2 4))
      (.node 1 7
       (.node 1 2 (.leaf false 0 5 2 1 7) (.leaf true 0 1 2 7 3))
       (.node 3 5
        (.node 3 6
         (.node 3 8
          (.node 2 3 (.leaf false 0 5 2 3 6) (.leaf true 0 1 7 2 3))
          (.node 4 8
           (.node 3 4 (.leaf false 0 5 3 4 8) (.leaf true 0 1 7 3 4))
           (.node 1 8 (.node 1 3 (.leaf false 0 5 3 1 8) (.leaf true 0 1 3 7 2)) (.node 2 3 (.leaf false 0 5 2 3 6) (.leaf true 0 1 7 2 3)))))
         (.node 4 6
          (.node 4 8
           (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 1 7 3 4))
           (.node 3 8
            (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 1 7 3 4))
            (.node 1 8 (.node 1 4 (.leaf false 0 6 4 1 8) (.leaf true 0 1 4 7 2)) (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 1 7 3 4)))))
          (.node 1 6 (.node 1 3 (.leaf false 0 5 3 1 6) (.leaf true 0 1 3 6 4)) (.node 6 7 (.leaf false 0 5 2 6 7) (.leaf true 0 1 6 7 2)))))
        (.node 4 5
         (.node 4 6
          (.node 4 8
           (.node 1 5
            (.node 1 2 (.leaf false 0 5 1 2 6) (.leaf true 0 1 2 7 3))
            (.node 1 2 (.node 1 4 (.node 1 6 (.leaf false 0 5 2 1 6) (.node 5 6 (.leaf false 0 5 6 2 8) (.leaf true 0 1 6 5 3))) (.leaf true 0 1 4 7 2)) (.leaf true 0 1 2 7 3)))
           (.node 1 8
            (.node 1 4 (.leaf false 0 5 4 1 8) (.leaf true 0 1 4 7 2))
            (.node 3 8 (.node 3 4 (.leaf false 0 5 4 3 8) (.leaf true 0 1 7 3 4)) (.node 7 8 (.leaf false 0 5 2 8 7) (.leaf true 0 1 7 8 3)))))
          (.node 1 6
           (.node 1 4 (.leaf false 0 5 4 1 6) (.leaf true 0 1 4 7 2))
           (.node 3 6 (.node 3 4 (.leaf false 0 5 4 3 6) (.leaf true 0 1 6 4 3)) (.node 6 7 (.leaf false 0 5 2 6 7) (.leaf true 0 1 6 7 2)))))
         (.node 1 5
          (.node 1 6
           (.node 1 8
            (.node 2 3 (.node 1 3 (.node 3 6 (.leaf false 0 5 1 3 6) (.node 5 6 (.leaf false 0 5 6 1 8) (.leaf true 0 3 6 5 4))) (.leaf true 0 1 3 5 4)) (.leaf true 0 1 7 2 3))
            (.node 1 3
             (.node 3 8 (.leaf false 0 5 1 3 8) (.node 1 4 (.node 4 8 (.leaf false 0 5 1 4 8) (.node 5 7 (.leaf false 0 6 1 5 7) (.leaf true 0 1 7 5 3))) (.leaf true 0 1 4 5 3)))
             (.leaf true 0 1 3 5 4)))
           (.node 1 3
            (.node 3 6 (.leaf false 0 5 1 3 6) (.node 1 4 (.node 4 6 (.leaf false 0 5 1 4 6) (.node 6 7 (.leaf false 0 5 2 6 7) (.leaf true 0 1 6 7 2))) (.leaf true 0 1 4 5 3)))
            (.leaf true 0 1 3 5 4)))
          (.node 5 7 (.leaf false 0 6 2 5 7) (.leaf true 0 1 5 7 2))))))))
    (.node 3 7
     (.node 3 8
      (.node 3 5
       (.node 3 6
        (.node 5 7
         (.leaf false 0 5 7 3 6)
         (.node 5 8
          (.leaf false 0 5 8 3 6)
          (.node 1 5
           (.node 1 7
            (.node 1 8
             (.node 6 7 (.leaf false 0 5 1 7 6) (.node 6 8 (.leaf false 0 5 1 8 6) (.node 1 6 (.node 5 6 (.leaf false 0 5 6 1 7) (.leaf true 2 7 5 6 8)) (.leaf true 0 1 6 7 2))))
             (.node 6 7 (.leaf false 0 5 1 7 6) (.node 1 6 (.node 4 5 (.node 1 4 (.leaf false 0 5 4 1 6) (.leaf true 0 2 8 1 4)) (.leaf true 0 1 8 5 4)) (.leaf true 0 1 6 7 2))))
            (.node 1 8
             (.node 6 8 (.leaf false 0 5 1 8 6) (.node 1 6 (.node 4 5 (.node 1 4 (.leaf false 0 5 4 1 6) (.leaf true 0 2 7 1 4)) (.leaf true 0 1 7 5 4)) (.leaf true 0 1 6 8 2)))
             (.node 4 7
              (.node 4 5
               (.node 4 8
                (.node 6 7 (.leaf false 0 5 2 6 7) (.node 6 8 (.leaf false 0 5 2 6 8) (.node 4 6 (.node 2 3 (.leaf false 0 5 2 3 6) (.leaf true 0 1 7 2 3)) (.leaf true 0 1 7 6 4))))
                (.node 2 4 (.leaf false 0 5 2 4 7) (.leaf true 0 1 7 2 4)))
               (.leaf true 0 1 7 5 4))
              (.node 4 8 (.node 4 5 (.node 2 4 (.leaf false 0 5 2 4 8) (.leaf true 0 1 7 2 4)) (.leaf true 0 1 7 5 4)) (.node 1 2 (.leaf false 0 5 1 2 6) (.leaf true 0 1 2 7 4))))))
           (.leaf true 0 1 5 7 2))))
        (.node 6 7 (.leaf false 0 5 2 6 7) (.leaf true 0 2 7 6 3)))
       (.node 2 3
        (.leaf false 0 5 2 3 7)
        (.node 3 6
         (.node 5 7 (.leaf false 0 5 7 3 6) (.leaf true 0 2 7 5 3))
         (.node 4 7
          (.node 4 8 (.node 4 5 (.node 4 6 (.node 5 7 (.leaf false 0 5 7 3 8) (.leaf true 0 2 7 5 3)) (.leaf true 0 2 3 6 4)) (.leaf true 0 2 3 5 4)) (.leaf true 0 3 2 8 4))
          (.leaf true 0 3 2 7 4)))))
      (.node 4 8
       (.node 4 7
        (.node 2 4 (.leaf false 0 5 2 4 7) (.leaf true 0 3 8 2 4))
        (.node 1 7
         (.node 1 8 (.node 1 2 (.leaf false 0 5 2 1 7) (.leaf true 0 1 2 7 4)) (.node 3 4 (.leaf false 0 7 3 4 8) (.leaf true 0 1 8 3 4)))
         (.node 3 4 (.leaf false 0 7 3 4 8) (.leaf true 0 1 7 4 3))))
       (.node 1 8
        (.node 1 7 (.node 1 2 (.leaf false 0 5 2 1 7) (.leaf true 0 1 2 8 3)) (.node 1 3 (.leaf false 0 7 3 1 8) (.leaf true 0 1 3 8 2)))
        (.node 2 3 (.leaf false 0 5 2 3 7) (.leaf true 0 1 8 2 3)))))
     (.node 4 7
      (.node 4 8
       (.node 1 7
        (.node 1 8
         (.node 4 5
          (.node 4 6
           (.node 1 5
            (.node 1 6
             (.node 5 8
              (.leaf false 0 5 8 1 6)
              (.node 5 7 (.leaf false 0 5 7 1 6) (.node 6 8 (.leaf false 0 5 1 6 8) (.node 6 7 (.leaf false 0 5 1 6 7) (.node 1 2 (.leaf false 0 5 1 2 6) (.leaf true 0 1 2 7 3))))))
             (.node 6 8 (.leaf false 0 5 1 8 6) (.leaf true 0 1 6 8 2)))
            (.node 5 7 (.leaf false 0 5 7 1 8) (.leaf true 0 1 5 7 2)))
           (.node 1 6 (.node 6 7 (.leaf false 0 5 2 6 7) (.leaf true 0 2 7 6 4)) (.node 6 7 (.leaf false 0 5 2 6 7) (.leaf true 0 1 6 7 2))))
          (.node 1 5 (.node 2 4 (.leaf false 0 5 2 4 7) (.leaf true 0 3 7 2 4)) (.node 5 7 (.leaf false 0 5 7 1 8) (.leaf true 0 1 5 7 2))))
         (.node 2 4 (.leaf false 0 5 2 4 7) (.leaf true 0 1 8 2 4)))
        (.node 2 4 (.leaf false 0 5 2 4 7) (.leaf true 0 1 7 2 4)))
       (.node 1 7
        (.node 1 8 (.node 1 2 (.leaf false 0 5 2 1 7) (.leaf true 0 1 2 7 3)) (.node 1 2 (.leaf false 0 5 2 1 7) (.leaf true 0 1 2 7 3)))
        (.node 3 8
         (.node 3 4 (.leaf false 0 7 4 3 8) (.leaf true 0 1 7 3 4))
         (.node 1 8 (.node 1 4 (.leaf false 0 7 4 1 8) (.leaf true 0 1 4 8 2)) (.node 2 4 (.leaf false 0 5 2 4 7) (.leaf true 0 1 7 2 4))))))
      (.node 1 7
       (.node 1 8
        (.node 1 2 (.leaf false 0 5 2 1 7) (.leaf true 0 1 2 7 3))
        (.node 3 8
         (.node 1 3 (.leaf false 0 7 1 3 8) (.leaf true 0 1 3 7 2))
         (.node 4 8 (.node 1 4 (.leaf false 0 7 1 4 8) (.leaf true 0 1 4 7 2)) (.node 1 2 (.leaf false 0 5 2 1 7) (.leaf true 0 1 2 7 3)))))
       (.node 3 8
        (.node 2 3 (.leaf false 0 5 2 3 8) (.leaf true 0 1 7 2 3))
        (.node 4 8
         (.node 1 8 (.node 1 2 (.leaf false 0 5 2 1 8) (.leaf true 0 1 2 7 3)) (.node 2 4 (.leaf false 0 5 2 4 8) (.leaf true 0 1 7 2 4)))
         (.node 1 8
          (.node 1 2 (.leaf false 0 5 2 1 8) (.leaf true 0 1 2 7 3))
          (.node 3 4
           (.node 1 3
            (.node 1 2
             (.node 2 4
              (.node 1 4
               (.node 2 3 (.node 1 5 (.leaf false 0 5 1 2 6) (.node 3 5 (.leaf false 0 5 3 2 6) (.node 5 7 (.leaf false 0 6 2 5 7) (.leaf true 0 1 5 7 2)))) (.leaf true 0 1 7 2 3))
               (.leaf true 0 1 4 7 2))
              (.leaf true 0 1 7 2 4))
             (.leaf true 0 1 2 7 3))
            (.leaf true 0 1 3 7 2))
           (.leaf true 0 1 7 3 4))))))))))
  (.node 3 6
   (.node 3 7
    (.node 3 8
     (.node 3 5
      (.node 5 6
       (.leaf false 0 5 6 3 7)
       (.node 2 7
        (.node 2 8
         (.node 2 3
          (.leaf false 0 5 2 3 6)
          (.node 6 7
           (.leaf false 0 5 2 7 6)
           (.node 1 5
            (.node 1 3
             (.leaf false 0 5 1 3 6)
             (.node 3 4 (.node 2 4 (.node 4 7 (.leaf false 0 5 2 4 7) (.leaf true 0 2 6 7 4)) (.leaf true 0 1 3 2 4)) (.node 1 2 (.leaf false 0 5 1 2 7) (.leaf true 0 1 2 3 4))))
            (.leaf true 0 1 5 6 2))))
         (.node 5 8
          (.leaf false 0 5 8 3 6)
          (.node 1 5
           (.node 1 6
            (.node 1 8
             (.node 6 7 (.leaf false 0 5 1 6 7) (.node 7 8 (.leaf false 0 5 1 8 7) (.node 1 7 (.node 5 7 (.leaf false 0 5 7 1 6) (.leaf true 2 6 5 7 8)) (.leaf true 0 1 7 6 2))))
             (.node 6 7 (.leaf false 0 5 1 6 7) (.node 1 7 (.node 4 5 (.node 1 4 (.leaf false 0 5 4 1 6) (.leaf true 0 2 8 1 4)) (.leaf true 0 1 8 5 4)) (.leaf true 0 1 7 6 2))))
            (.node 1 8
             (.node 7 8 (.leaf false 0 5 1 8 7) (.node 1 7 (.node 4 5 (.node 1 4 (.leaf false 0 5 4 1 7) (.leaf true 0 2 6 1 4)) (.leaf true 0 1 6 5 4)) (.leaf true 0 1 7 8 2)))
             (.node 4 6
              (.node 4 5
               (.node 4 8
                (.node 6 7 (.leaf false 0 5 2 7 6) (.node 7 8 (.leaf false 0 5 2 7 8) (.node 4 7 (.node 2 3 (.leaf false 0 5 2 3 6) (.leaf true 0 1 6 2 3)) (.leaf true 0 1 6 7 4))))
                (.node 2 4 (.leaf false 0 5 2 4 6) (.leaf true 0 1 6 2 4)))
               (.leaf true 0 1 6 5 4))
              (.node 4 8 (.node 4 5 (.node 2 4 (.leaf false 0 5 2 4 8) (.leaf true 0 1 6 2 4)) (.leaf true 0 1 6 5 4)) (.node 1 2 (.leaf false 0 5 1 2 7) (.leaf true 0 1 2 6 4))))))
           (.leaf true 0 1 5 6 2))))
        (.node 4 7
         (.node 4 8
          (.node 5 7
           (.leaf false 0 5 7 3 6)
           (.node 4 5
            (.node 4 6
             (.node 6 8 (.leaf false 0 5 3 6 8) (.node 7 8 (.leaf false 0 5 3 7 8) (.node 5 8 (.leaf false 0 5 8 3 6) (.leaf true 2 6 5 8 7))))
             (.node 1 5 (.node 1 7 (.node 3 4 (.leaf false 0 5 3 4 7) (.leaf true 0 2 6 4 3)) (.node 1 4 (.leaf false 0 5 1 4 7) (.leaf true 0 1 4 6 2))) (.leaf true 0 1 5 6 2)))
            (.leaf true 0 2 6 5 4)))
          (.node 1 8
           (.node 1 7
            (.node 1 5 (.node 1 6 (.node 7 8 (.leaf false 0 5 1 7 8) (.leaf true 0 2 7 8 4)) (.node 7 8 (.leaf false 0 5 1 7 8) (.leaf true 0 2 7 8 4))) (.leaf true 0 1 5 6 2))
            (.node 7 8 (.leaf false 0 5 3 7 8) (.leaf true 0 1 7 8 4)))
           (.node 4 6
            (.node 4 5 (.node 6 8 (.leaf false 0 5 3 6 8) (.leaf true 0 1 8 6 2)) (.leaf true 0 2 6 5 4))
            (.node 2 8
             (.node 7 8 (.leaf false 0 5 2 8 7) (.leaf true 0 1 8 7 2))
             (.node 1 6
              (.node 1 5
               (.node 1 7
                (.node 5 8 (.leaf false 0 5 8 3 6) (.node 5 7 (.leaf false 0 5 7 1 6) (.node 4 5 (.node 1 4 (.leaf false 0 5 1 4 7) (.leaf true 0 1 4 6 2)) (.leaf true 0 1 8 5 4))))
                (.node 6 7 (.leaf false 0 5 1 6 7) (.leaf true 0 1 7 6 2)))
               (.leaf true 0 1 5 6 2))
              (.node 4 5 (.node 7 8 (.leaf false 0 5 3 7 8) (.leaf true 0 1 8 7 2)) (.leaf true 0 1 6 5 4)))))))
         (.node 1 7
          (.node 1 6
           (.node 1 5
            (.node 1 8
             (.node 5 7 (.leaf false 0 5 7 1 6) (.node 6 8 (.leaf false 0 5 1 6 8) (.node 7 8 (.leaf false 0 5 1 7 8) (.node 5 8 (.leaf false 0 5 8 1 6) (.leaf true 2 6 5 8 7)))))
             (.node 7 8 (.leaf false 0 5 1 7 8) (.leaf true 0 1 8 7 2)))
            (.leaf true 0 1 5 6 2))
           (.node 1 8
            (.node 5 7
             (.leaf false 0 5 7 1 8)
             (.node 1 5
              (.node 1 4
               (.node 4 6
                (.leaf false 0 5 1 4 6)
                (.node 2 8
                 (.node 2 3 (.leaf false 0 5 2 3 6) (.leaf true 0 1 6 2 3))
                 (.node 5 8 (.leaf false 0 5 8 1 7) (.node 4 8 (.leaf false 0 5 1 4 8) (.node 6 7 (.leaf false 0 5 1 7 6) (.leaf true 0 1 6 7 2))))))
               (.leaf true 0 1 4 7 2))
              (.leaf true 0 1 5 6 2)))
            (.node 7 8 (.leaf false 0 5 3 7 8) (.leaf true 0 1 8 7 2))))
          (.node 4 6
           (.node 4 5 (.node 4 8 (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 1 7 4 3)) (.node 6 8 (.leaf false 0 5 3 6 8) (.leaf true 0 2 6 8 4))) (.leaf true 0 2 6 5 4))
           (.node 1 6
            (.node 1 5
             (.node 1 8 (.node 5 7 (.leaf false 0 5 7 3 6) (.node 1 2 (.leaf false 0 5 2 1 6) (.leaf true 0 1 2 6 4))) (.node 6 8 (.leaf false 0 5 1 6 8) (.leaf true 0 1 8 6 2)))
             (.leaf true 0 1 5 6 2))
            (.node 2 8
             (.node 5 7 (.leaf false 0 5 7 3 6) (.node 1 5 (.node 1 2 (.leaf false 0 5 1 2 8) (.leaf true 0 1 2 6 4)) (.leaf true 0 1 5 6 2)))
             (.node 7 8 (.leaf false 0 5 3 7 8) (.leaf true 0 1 7 8 2)))))))))
      (.node 5 6 (.leaf false 0 5 6 3 7) (.leaf true 0 2 6 5 3)))
     (.node 2 8
      (.node 2 3 (.leaf false 0 5 2 3 6) (.node 6 8 (.leaf false 0 5 2 8 6) (.leaf true 0 2 6 8 3)))
      (.node 4 8
       (.node 4 6
        (.node 4 7
         (.node 4 5
          (.node 5 6
           (.leaf false 0 5 6 3 7)
           (.node 3 5
            (.node 5 8
             (.leaf false 0 5 8 4 6)
             (.node 1 5 (.node 1 6 (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 2 8 3 4)) (.node 1 3 (.leaf false 0 5 1 3 6) (.leaf true 0 1 3 8 2))) (.leaf true 0 1 5 6 2)))
            (.leaf true 0 2 6 5 3)))
          (.node 3 5 (.node 5 8 (.leaf false 0 5 8 4 6) (.leaf true 0 2 8 5 4)) (.node 5 6 (.leaf false 0 5 6 3 7) (.leaf true 0 2 6 5 3))))
         (.node 7 8 (.leaf false 0 6 3 7 8) (.leaf true 0 2 8 7 4)))
        (.node 3 4 (.leaf false 0 6 3 4 8) (.leaf true 0 2 6 4 3)))
       (.node 1 8
        (.node 1 6
         (.node 3 5
          (.node 1 7
           (.node 1 5 (.node 1 3 (.leaf false 0 5 1 3 6) (.leaf true 0 1 3 8 2)) (.node 5 8 (.leaf false 0 5 8 1 6) (.leaf true 0 1 5 8 2)))
           (.node 7 8 (.leaf false 0 5 3 7 8) (.leaf true 0 1 7 8 2)))
          (.node 1 5
           (.node 1 7 (.node 5 6 (.leaf false 0 5 6 1 7) (.leaf true 0 2 6 5 3)) (.node 7 8 (.leaf false 0 5 1 8 7) (.leaf true 0 1 7 8 2)))
           (.node 1 2 (.leaf false 0 5 2 1 6) (.leaf true 0 1 2 8 3))))
         (.node 1 3 (.leaf false 0 6 3 1 8) (.leaf true 0 1 3 8 2)))
        (.node 2 3 (.leaf false 0 5 2 3 6) (.leaf true 0 1 8 2 3))))))
    (.node 2 7
     (.node 2 8
      (.node 6 7 (.leaf false 0 5 2 7 6) (.leaf true 0 2 6 7 3))
      (.node 3 8
       (.node 2 3
        (.leaf false 0 5 2 3 6)
        (.node 3 5
         (.node 6 7 (.leaf false 0 5 2 7 6) (.leaf true 0 2 6 7 3))
         (.node 4 6
          (.node 4 8 (.node 4 5 (.node 4 7 (.node 5 6 (.leaf false 0 5 6 3 8) (.leaf true 0 2 6 5 3)) (.leaf true 0 2 3 7 4)) (.leaf true 0 2 3 5 4)) (.leaf true 0 3 2 8 4))
          (.leaf true 0 3 2 6 4))))
       (.node 4 8
        (.node 4 6
         (.node 4 7
          (.node 4 5 (.node 6 7 (.leaf false 0 5 2 7 6) (.leaf true 0 2 6 7 3)) (.node 5 8 (.leaf false 0 5 8 4 6) (.leaf true 0 2 8 5 4)))
          (.node 2 4 (.leaf false 0 5 2 4 6) (.leaf true 0 2 4 7 3)))
         (.node 1 8
          (.node 1 6
           (.node 6 7 (.leaf false 0 5 2 7 6) (.leaf true 0 2 6 7 3))
           (.node 4 7
            (.node 3 4 (.leaf false 0 6 3 4 7) (.leaf true 0 1 6 4 3))
            (.node 1 7 (.node 1 3 (.leaf false 0 6 3 1 7) (.leaf true 0 1 3 7 4)) (.node 1 2 (.leaf false 0 5 2 1 8) (.leaf true 0 1 2 6 4)))))
          (.node 3 4 (.leaf false 0 6 3 4 8) (.leaf true 0 1 8 3 4))))
        (.node 1 8
         (.node 1 7
          (.node 1 6
           (.node 1 5 (.node 6 7 (.leaf false 0 5 1 6 7) (.leaf true 0 2 6 7 3)) (.node 5 8 (.leaf false 0 5 8 1 6) (.leaf true 0 1 5 8 2)))
           (.node 1 3 (.leaf false 0 6 3 1 7) (.leaf true 0 1 3 8 2)))
          (.node 1 2 (.leaf false 0 5 2 1 8) (.leaf true 0 1 2 8 3)))
         (.node 2 3 (.leaf false 0 5 2 3 6) (.leaf true 0 1 8 2 3))))))
     (.node 4 7
      (.node 4 6
       (.node 4 8
        (.node 4 5
         (.node 1 7
          (.node 1 6
           (.node 1 8
            (.node 1 5
             (.node 5 6
              (.leaf false 0 5 6 1 7)
              (.node 6 8
               (.leaf false 0 5 1 6 8)
               (.node 5 7 (.leaf false 0 5 7 1 6) (.node 3 8 (.node 7 8 (.leaf false 0 5 1 7 8) (.node 5 8 (.leaf false 0 5 8 1 6) (.leaf true 2 6 5 8 7))) (.leaf true 0 2 6 8 3)))))
             (.node 5 7 (.leaf false 0 5 7 1 6) (.leaf true 0 1 5 7 2)))
            (.node 7 8 (.leaf false 0 5 4 7 8) (.leaf true 0 1 8 7 2)))
           (.node 6 7 (.leaf false 0 5 4 6 7) (.leaf true 0 1 6 7 2)))
          (.node 3 8
           (.node 3 5 (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 1 7 3 4)) (.node 5 6 (.leaf false 0 5 6 3 8) (.leaf true 0 2 6 5 3)))
           (.node 6 8 (.leaf false 0 5 4 6 8) (.leaf true 0 2 6 8 3))))
         (.node 5 7 (.leaf false 0 5 7 4 6) (.leaf true 0 2 7 5 4)))
        (.node 3 8
         (.node 7 8 (.leaf false 0 6 3 8 7) (.leaf true 0 2 7 8 4))
         (.node 1 7
          (.node 1 8 (.node 6 8 (.leaf false 0 6 8 1 7) (.leaf true 0 2 6 8 3)) (.node 2 4 (.leaf false 0 5 2 4 6) (.leaf true 0 1 8 4 2)))
          (.node 2 4 (.leaf false 0 5 2 4 6) (.leaf true 0 1 7 2 4)))))
       (.node 1 6
        (.node 1 7
         (.node 1 8
          (.node 1 5 (.node 6 7 (.leaf false 0 5 1 6 7) (.leaf true 0 2 6 7 3)) (.node 5 6 (.leaf false 0 5 6 1 7) (.leaf true 0 1 5 6 2)))
          (.node 3 8
           (.node 7 8 (.leaf false 0 6 1 7 8) (.leaf true 0 1 8 7 2))
           (.node 4 8 (.node 6 8 (.leaf false 0 6 8 4 7) (.leaf true 0 1 8 6 2)) (.node 1 2 (.leaf false 0 5 2 1 6) (.leaf true 0 1 2 6 4)))))
         (.node 3 4 (.leaf false 0 6 3 4 7) (.leaf true 0 1 7 3 4)))
        (.node 3 4 (.leaf false 0 6 3 4 7) (.leaf true 0 1 6 4 3))))
      (.node 1 7
       (.node 1 6
        (.node 1 8
         (.node 1 5
          (.node 3 8
           (.node 3 5 (.node 1 3 (.leaf false 0 5 1 3 6) (.leaf true 0 1 3 7 2)) (.node 5 6 (.leaf false 0 5 6 1 7) (.leaf true 0 2 6 5 3)))
           (.node 6 8 (.leaf false 0 5 1 6 8) (.leaf true 0 2 6 8 3)))
          (.node 3 5 (.node 5 7 (.leaf false 0 5 7 1 6) (.leaf true 0 1 5 7 2)) (.node 1 2 (.leaf false 0 5 2 1 6) (.leaf true 0 1 2 7 3))))
         (.node 3 8 (.node 7 8 (.leaf false 0 6 1 7 8) (.leaf true 0 1 8 7 2)) (.node 1 2 (.leaf false 0 5 2 1 6) (.leaf true 0 1 2 7 3))))
        (.node 1 3 (.leaf false 0 6 3 1 7) (.leaf true 0 1 3 7 2)))
       (.node 2 3 (.leaf false 0 5 2 3 6) (.leaf true 0 1 7 2 3))))))
   (.node 4 6
    (.node 1 6
     (.node 4 7
      (.node 4 8
       (.node 4 5
        (.node 1 7
         (.node 1 8
          (.node 1 5
           (.node 7 8
            (.leaf false 0 5 1 7 8)
            (.node 5 6
             (.leaf false 0 5 6 1 7)
             (.node 5 7
              (.leaf false 0 5 7 1 6)
              (.node 5 8
               (.leaf false 0 5 8 1 6)
               (.node 6 7 (.leaf false 0 5 1 6 7) (.node 2 8 (.node 6 8 (.leaf false 0 5 1 6 8) (.node 1 2 (.leaf false 0 5 1 2 8) (.leaf true 0 1 2 6 3))) (.leaf true 2 6 5 7 8)))))))
           (.node 5 6 (.leaf false 0 5 6 1 7) (.leaf true 0 1 5 6 2)))
          (.node 6 8 (.leaf false 0 5 4 6 8) (.leaf true 0 1 8 6 2)))
         (.node 6 7 (.leaf false 0 5 4 6 7) (.leaf true 0 1 7 6 2)))
        (.node 5 6 (.leaf false 0 5 6 4 7) (.leaf true 0 2 6 5 4)))
       (.node 1 8
        (.node 1 7
         (.node 1 5
          (.node 6 8 (.leaf false 0 5 1 6 8) (.leaf true 0 2 6 8 4))
          (.node 4 5 (.node 5 8 (.leaf false 0 5 8 1 6) (.leaf true 0 1 5 8 4)) (.node 5 6 (.leaf false 0 5 6 1 7) (.leaf true 0 1 5 6 2))))
         (.node 7 8 (.leaf false 0 6 1 8 7) (.leaf true 0 1 7 8 4)))
        (.node 2 8
         (.node 6 8 (.leaf false 0 5 2 8 6) (.leaf true 0 1 8 6 2))
         (.node 3 8 (.node 3 4 (.leaf false 0 6 4 3 8) (.leaf true 0 1 8 4 3)) (.node 1 2 (.leaf false 0 5 2 1 6) (.leaf true 0 1 2 6 3))))))
      (.node 1 7
       (.node 1 8
        (.node 1 5 (.node 6 7 (.leaf false 0 5 1 6 7) (.leaf true 0 2 6 7 4)) (.node 5 6 (.leaf false 0 5 6 1 7) (.leaf true 0 1 5 6 2)))
        (.node 4 8
         (.node 7 8 (.leaf false 0 6 1 7 8) (.leaf true 0 1 8 7 4))
         (.node 2 8
          (.node 6 8 (.leaf false 0 5 2 8 6) (.leaf true 0 1 8 6 2))
          (.node 3 8 (.node 1 3 (.leaf false 0 6 1 3 8) (.leaf true 0 1 3 6 2)) (.node 2 4 (.leaf false 0 5 2 4 6) (.leaf true 0 1 8 2 4))))))
       (.node 2 7
        (.node 6 7 (.leaf false 0 5 2 7 6) (.leaf true 0 1 7 6 2))
        (.node 3 7 (.node 3 4 (.leaf false 0 6 4 3 7) (.leaf true 0 1 7 4 3)) (.node 1 2 (.leaf false 0 5 2 1 6) (.leaf true 0 1 2 6 3))))))
     (.node 4 7
      (.node 4 8
       (.node 4 5
        (.node 2 7
         (.node 2 8
          (.node 2 4 (.leaf false 0 5 2 4 6) (.leaf true 0 1 6 2 4))
          (.node 3 8
           (.node 5 8
            (.leaf false 0 5 8 4 6)
            (.node 3 5 (.node 7 8 (.leaf false 0 5 2 7 8) (.node 3 7 (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 1 6 3 4)) (.leaf true 0 2 8 7 3))) (.leaf true 0 2 8 5 3)))
           (.node 1 8
            (.node 5 8
             (.leaf false 0 5 8 4 6)
             (.node 1 5 (.node 7 8 (.leaf false 0 5 1 8 7) (.node 1 7 (.node 2 4 (.leaf false 0 5 2 4 6) (.leaf true 0 1 6 2 4)) (.leaf true 0 1 7 8 2))) (.leaf true 0 1 5 8 2)))
            (.node 5 6 (.leaf false 0 5 6 4 7) (.node 5 8 (.leaf false 0 5 8 4 6) (.node 1 5 (.node 1 2 (.leaf false 0 5 1 2 7) (.leaf true 0 1 2 6 3)) (.leaf true 0 1 5 6 2)))))))
         (.node 3 7
          (.node 3 8
           (.node 3 5 (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 1 6 3 4)) (.node 5 7 (.leaf false 0 5 7 3 8) (.leaf true 0 2 7 5 3)))
           (.node 7 8 (.leaf false 0 5 4 7 8) (.leaf true 0 2 7 8 3)))
          (.node 1 7
           (.node 1 8
            (.node 1 5 (.node 1 4 (.leaf false 0 5 1 4 6) (.leaf true 0 2 6 1 4)) (.node 5 7 (.leaf false 0 5 7 1 8) (.leaf true 0 1 5 7 2)))
            (.node 7 8 (.leaf false 0 5 4 7 8) (.leaf true 0 1 8 7 2)))
           (.node 2 8
            (.node 5 6 (.leaf false 0 5 6 4 7) (.node 5 7 (.leaf false 0 5 7 4 6) (.node 1 5 (.node 1 2 (.leaf false 0 5 1 2 8) (.leaf true 0 1 2 6 3)) (.leaf true 0 1 5 6 2))))
            (.node 6 8 (.leaf false 0 5 4 6 8) (.leaf true 0 1 6 8 2))))))
        (.node 2 4 (.leaf false 0 5 2 4 6) (.leaf true 0 1 6 2 4)))
       (.node 2 8
        (.node 2 4 (.leaf false 0 5 2 4 6) (.leaf true 0 1 6 2 4))
        (.node 3 8
         (.node 3 4 (.leaf false 0 6 4 3 8) (.leaf true 0 1 6 3 4))
         (.node 1 8 (.node 1 4 (.leaf false 0 6 4 1 8) (.leaf true 0 1 4 8 2)) (.node 2 4 (.leaf false 0 5 2 4 6) (.leaf true 0 1 6 2 4))))))
      (.node 2 7
       (.node 2 4 (.leaf false 0 5 2 4 6) (.leaf true 0 1 6 2 4))
       (.node 3 7
        (.node 3 4 (.leaf false 0 6 4 3 7) (.leaf true 0 1 6 3 4))
        (.node 1 7 (.node 1 4 (.leaf false 0 6 4 1 7) (.leaf true 0 1 4 7 2)) (.node 2 4 (.leaf false 0 5 2 4 6) (.leaf true 0 1 6 2 4)))))))
    (.node 1 6
     (.node 1 7
      (.node 1 8
       (.node 1 5
        (.node 2 7
         (.node 2 8
          (.node 1 2 (.leaf false 0 5 1 2 7) (.leaf true 0 1 2 6 3))
          (.node 3 8
           (.node 5 8
            (.leaf false 0 5 8 1 6)
            (.node 3 5 (.node 7 8 (.leaf false 0 5 1 7 8) (.node 3 7 (.node 1 3 (.leaf false 0 5 1 3 7) (.leaf true 0 1 3 6 2)) (.leaf true 0 2 8 7 3))) (.leaf true 0 2 8 5 3)))
           (.node 4 8
            (.node 5 8
             (.leaf false 0 5 8 1 6)
             (.node 4 5 (.node 7 8 (.leaf false 0 5 1 7 8) (.node 4 7 (.node 1 2 (.leaf false 0 5 1 2 7) (.leaf true 0 1 2 6 3)) (.leaf true 0 2 8 7 4))) (.leaf true 0 2 8 5 4)))
            (.node 5 6 (.leaf false 0 5 6 1 7) (.node 5 8 (.leaf false 0 5 8 1 6) (.node 3 5 (.node 2 3 (.leaf false 0 5 3 2 7) (.leaf true 0 2 3 6 4)) (.leaf true 0 2 6 5 3)))))))
         (.node 3 7
          (.node 3 8
           (.node 3 5 (.node 1 3 (.leaf false 0 5 1 3 7) (.leaf true 0 1 3 6 2)) (.node 5 7 (.leaf false 0 5 7 1 6) (.leaf true 0 2 7 5 3)))
           (.node 7 8 (.leaf false 0 5 1 7 8) (.leaf true 0 2 7 8 3)))
          (.node 4 7
           (.node 4 8
            (.node 4 5 (.node 1 4 (.leaf false 0 5 1 4 7) (.leaf true 0 1 4 6 2)) (.node 5 7 (.leaf false 0 5 7 1 6) (.leaf true 0 2 7 5 4)))
            (.node 7 8 (.leaf false 0 5 1 7 8) (.leaf true 0 2 7 8 4)))
           (.node 2 8
            (.node 5 6 (.leaf false 0 5 6 1 7) (.node 5 7 (.leaf false 0 5 7 1 6) (.node 3 5 (.node 2 3 (.leaf false 0 5 3 2 8) (.leaf true 0 2 3 6 4)) (.leaf true 0 2 6 5 3))))
            (.node 6 8 (.leaf false 0 5 1 6 8) (.leaf true 0 2 8 6 3))))))
        (.node 1 2 (.leaf false 0 5 2 1 6) (.leaf true 0 1 2 6 3)))
       (.node 2 8
        (.node 1 2 (.leaf false 0 5 2 1 6) (.leaf true 0 1 2 6 3))
        (.node 3 8
         (.node 1 3 (.leaf false 0 6 1 3 8) (.leaf true 0 1 3 6 2))
         (.node 4 8 (.node 1 4 (.leaf false 0 6 1 4 8) (.leaf true 0 1 4 6 2)) (.node 1 2 (.leaf false 0 5 2 1 6) (.leaf true 0 1 2 6 3))))))
      (.node 2 7
       (.node 1 2 (.leaf false 0 5 2 1 6) (.leaf true 0 1 2 6 3))
       (.node 3 7
        (.node 1 3 (.leaf false 0 6 1 3 7) (.leaf true 0 1 3 6 2))
        (.node 4 7 (.node 1 4 (.leaf false 0 6 1 4 7) (.leaf true 0 1 4 6 2)) (.node 1 2 (.leaf false 0 5 2 1 6) (.leaf true 0 1 2 6 3))))))
     (.node 2 7
      (.node 2 8
       (.node 3 5
        (.node 3 7
         (.node 3 8
          (.node 2 3 (.leaf false 0 5 2 3 7) (.leaf true 0 1 6 2 3))
          (.node 4 8
           (.node 3 4 (.leaf false 0 5 3 4 8) (.leaf true 0 1 6 3 4))
           (.node 1 8 (.node 1 3 (.leaf false 0 5 3 1 8) (.leaf true 0 1 3 6 2)) (.node 2 3 (.leaf false 0 5 2 3 7) (.leaf true 0 1 6 2 3)))))
         (.node 4 7
          (.node 4 8
           (.node 3 4 (.leaf false 0 5 3 4 7) (.leaf true 0 1 6 3 4))
           (.node 3 8
            (.node 3 4 (.leaf false 0 5 3 4 7) (.leaf true 0 1 6 3 4))
            (.node 1 8 (.node 1 4 (.leaf false 0 7 4 1 8) (.leaf true 0 1 4 6 2)) (.node 3 4 (.leaf false 0 5 3 4 7) (.leaf true 0 1 6 3 4)))))
          (.node 1 7 (.node 1 3 (.leaf false 0 5 3 1 7) (.leaf true 0 1 3 6 2)) (.node 6 7 (.leaf false 0 5 2 7 6) (.leaf true 0 1 6 7 3)))))
        (.node 4 5
         (.node 4 7
          (.node 4 8
           (.node 1 5
            (.node 1 2 (.leaf false 0 5 1 2 7) (.leaf true 0 1 2 6 3))
            (.node 1 2 (.node 1 4 (.node 1 7 (.leaf false 0 5 2 1 7) (.node 5 7 (.leaf false 0 5 7 2 8) (.leaf true 0 1 7 5 3))) (.leaf true 0 1 4 6 2)) (.leaf true 0 1 2 6 3)))
           (.node 1 8
            (.node 1 4 (.leaf false 0 5 4 1 8) (.leaf true 0 1 4 6 2))
            (.node 3 8 (.node 3 4 (.leaf false 0 5 4 3 8) (.leaf true 0 1 6 3 4)) (.node 6 8 (.leaf false 0 5 2 8 6) (.leaf true 0 1 6 8 3)))))
          (.node 1 7
           (.node 1 4 (.leaf false 0 5 4 1 7) (.leaf true 0 1 4 6 2))
           (.node 3 7 (.node 3 4 (.leaf false 0 5 4 3 7) (.leaf true 0 1 6 3 4)) (.node 6 7 (.leaf false 0 5 2 7 6) (.leaf true 0 1 6 7 3)))))
         (.node 1 5
          (.node 1 7
           (.node 1 8
            (.node 2 3 (.node 1 3 (.node 3 7 (.leaf false 0 5 1 3 7) (.node 5 7 (.leaf false 0 5 7 1 8) (.leaf true 0 3 7 5 4))) (.leaf true 0 1 3 5 4)) (.leaf true 0 1 6 2 3))
            (.node 1 3
             (.node 3 8 (.leaf false 0 5 1 3 8) (.node 1 4 (.node 4 8 (.leaf false 0 5 1 4 8) (.node 5 6 (.leaf false 0 6 5 1 7) (.leaf true 0 1 6 5 3))) (.leaf true 0 1 4 5 3)))
             (.leaf true 0 1 3 5 4)))
           (.node 1 3
            (.node 3 7 (.leaf false 0 5 1 3 7) (.node 1 4 (.node 4 7 (.leaf false 0 5 1 4 7) (.node 6 7 (.leaf false 0 5 2 7 6) (.leaf true 0 1 6 7 3))) (.leaf true 0 1 4 5 3)))
            (.leaf true 0 1 3 5 4)))
          (.node 5 6 (.leaf false 0 6 5 2 7) (.leaf true 0 1 5 6 2)))))
       (.node 3 8
        (.node 2 3 (.leaf false 0 5 2 3 8) (.leaf true 0 1 6 2 3))
        (.node 4 8
         (.node 1 8 (.node 1 2 (.leaf false 0 5 2 1 8) (.leaf true 0 1 2 6 3)) (.node 2 4 (.leaf false 0 5 2 4 8) (.leaf true 0 1 6 2 4)))
         (.node 1 8
          (.node 1 2 (.leaf false 0 5 2 1 8) (.leaf true 0 1 2 6 3))
          (.node 3 4
           (.node 1 3
            (.node 1 2
             (.node 2 4
              (.node 1 4
               (.node 2 3 (.node 1 5 (.leaf false 0 5 1 2 7) (.node 3 5 (.leaf false 0 5 3 2 7) (.node 5 6 (.leaf false 0 6 5 2 7) (.leaf true 0 1 5 6 2)))) (.leaf true 0 1 6 2 3))
               (.leaf true 0 1 4 6 2))
              (.leaf true 0 1 6 2 4))
             (.leaf true 0 1 2 6 3))
            (.leaf true 0 1 3 6 2))
           (.leaf true 0 1 6 3 4))))))
      (.node 3 7
       (.node 2 3 (.leaf false 0 5 2 3 7) (.leaf true 0 1 6 2 3))
       (.node 4 7
        (.node 1 7 (.node 1 2 (.leaf false 0 5 2 1 7) (.leaf true 0 1 2 6 3)) (.node 2 4 (.leaf false 0 5 2 4 7) (.leaf true 0 1 6 2 4)))
        (.node 1 7
         (.node 1 2 (.leaf false 0 5 2 1 7) (.leaf true 0 1 2 6 3))
         (.node 3 4
          (.node 2 3
           (.node 1 4
            (.node 1 2
             (.node 1 3
              (.node 2 4
               (.node 3 8
                (.leaf false 0 5 2 3 8)
                (.node 6 8
                 (.node 7 8 (.node 6 7 (.node 1 5 (.leaf false 1 3 4 2 5) (.node 5 6 (.leaf false 0 5 6 7 8) (.leaf true 0 1 5 6 2))) (.leaf true 0 1 6 7 2)) (.leaf true 0 1 7 8 3))
                 (.leaf true 0 1 6 8 3)))
               (.leaf true 0 1 6 2 4))
              (.leaf true 0 1 3 6 2))
             (.leaf true 0 1 2 6 3))
            (.leaf true 0 1 4 6 2))
           (.leaf true 0 1 6 2 3))
          (.leaf true 0 1 6 3 4))))))))))
 (.node 3 5
  (.node 3 6
   (.node 3 7
    (.node 3 8
     (.node 4 5
      (.node 4 6
       (.node 4 7
        (.node 4 8
         (.node 6 7
          (.leaf false 0 5 3 6 7)
          (.node 5 6
           (.leaf false 0 5 6 3 7)
           (.node 7 8
            (.leaf false 0 5 3 7 8)
            (.node 5 8
             (.leaf false 0 5 8 3 6)
             (.node 6 8
              (.leaf false 0 5 3 6 8)
              (.node 5 7
               (.leaf false 0 5 7 3 6)
               (.node 1 6
                (.node 1 3
                 (.leaf false 0 5 3 1 6)
                 (.node 1 4 (.leaf false 0 5 4 1 6) (.node 3 4 (.leaf false 0 5 3 4 6) (.node 2 7 (.node 2 3 (.leaf false 0 5 3 2 7) (.leaf true 0 1 4 3 2)) (.leaf true 2 5 6 8 7)))))
                (.leaf true 0 1 6 5 2))))))))
         (.node 5 8 (.leaf false 0 5 8 3 6) (.leaf true 0 2 5 8 4)))
        (.node 4 8 (.node 5 7 (.leaf false 0 5 7 3 6) (.leaf true 0 2 5 7 4)) (.node 5 7 (.leaf false 0 5 7 3 6) (.leaf true 0 2 5 7 4))))
       (.node 5 6 (.leaf false 0 5 6 3 7) (.leaf true 0 2 5 6 4)))
      (.node 1 5
       (.node 1 6
        (.node 1 7
         (.node 1 8
          (.node 6 7
           (.leaf false 0 5 1 6 7)
           (.node 6 8
            (.leaf false 0 5 1 6 8)
            (.node 5 7
             (.leaf false 0 5 7 1 6)
             (.node 5 8
              (.leaf false 0 5 8 1 6)
              (.node 7 8
               (.leaf false 0 5 1 7 8)
               (.node 5 6 (.leaf false 0 5 6 1 7) (.node 2 6 (.node 2 7 (.node 1 2 (.leaf false 0 5 1 2 6) (.leaf true 0 1 2 5 4)) (.leaf true 0 2 7 5 4)) (.leaf true 0 2 6 5 4))))))))
          (.node 5 8 (.leaf false 0 5 8 3 6) (.leaf true 0 1 8 5 2)))
         (.node 1 8 (.node 5 7 (.leaf false 0 5 7 3 6) (.leaf true 0 1 7 5 2)) (.node 5 7 (.leaf false 0 5 7 3 6) (.leaf true 0 1 7 5 2))))
        (.node 5 6 (.leaf false 0 5 6 3 7) (.leaf true 0 1 6 5 2)))
       (.node 2 6
        (.node 2 7
         (.node 2 8
          (.node 2 3 (.leaf false 0 5 3 2 6) (.leaf true 0 1 5 2 3))
          (.node 4 8
           (.node 6 8
            (.leaf false 0 5 3 6 8)
            (.node 4 6 (.node 7 8 (.leaf false 0 5 3 7 8) (.node 4 7 (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 1 5 4 3)) (.leaf true 0 2 8 7 4))) (.leaf true 0 2 8 6 4)))
           (.node 1 8
            (.node 6 8
             (.leaf false 0 5 3 6 8)
             (.node 1 6 (.node 7 8 (.leaf false 0 5 3 7 8) (.node 1 7 (.node 2 3 (.leaf false 0 5 3 2 6) (.leaf true 0 1 5 2 3)) (.leaf true 0 1 7 8 2))) (.leaf true 0 1 6 8 2)))
            (.node 5 6 (.leaf false 0 5 6 2 7) (.node 6 8 (.leaf false 0 5 3 6 8) (.node 4 6 (.node 2 4 (.leaf false 0 6 4 2 7) (.leaf true 0 1 5 2 4)) (.leaf true 0 1 5 6 4)))))))
         (.node 4 7
          (.node 4 8
           (.node 4 6 (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 1 5 4 3)) (.node 6 7 (.leaf false 0 5 3 6 7) (.leaf true 0 2 7 6 4)))
           (.node 7 8 (.leaf false 0 5 3 7 8) (.leaf true 0 2 7 8 4)))
          (.node 1 7
           (.node 1 8
            (.node 1 6 (.node 1 3 (.leaf false 0 5 3 1 6) (.leaf true 0 2 5 1 3)) (.node 6 7 (.leaf false 0 5 3 6 7) (.leaf true 0 1 6 7 2)))
            (.node 7 8 (.leaf false 0 5 3 7 8) (.leaf true 0 1 8 7 2)))
           (.node 2 8
            (.node 5 6 (.leaf false 0 5 6 2 8) (.node 6 7 (.leaf false 0 5 3 6 7) (.node 4 6 (.node 2 4 (.leaf false 0 6 4 2 8) (.leaf true 0 1 5 2 4)) (.leaf true 0 1 5 6 4))))
            (.node 5 8 (.leaf false 0 5 8 3 6) (.leaf true 0 1 5 8 2))))))
        (.node 4 6
         (.node 4 7
          (.node 4 8 (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 1 5 4 3)) (.node 6 8 (.leaf false 0 5 3 6 8) (.leaf true 0 2 6 8 4)))
          (.node 1 7
           (.node 1 6
            (.node 1 8 (.node 6 7 (.leaf false 0 5 3 6 7) (.leaf true 0 2 6 7 4)) (.node 7 8 (.leaf false 0 5 3 7 8) (.leaf true 0 1 8 7 4)))
            (.node 6 7 (.leaf false 0 5 3 6 7) (.leaf true 0 1 6 7 4)))
           (.node 6 7 (.leaf false 0 5 3 6 7) (.leaf true 0 1 7 6 2))))
         (.node 1 6
          (.node 1 7
           (.node 1 8 (.node 5 6 (.leaf false 0 5 6 1 7) (.leaf true 0 1 5 6 2)) (.node 6 8 (.leaf false 0 5 3 6 8) (.leaf true 0 1 8 6 2)))
           (.node 6 7 (.leaf false 0 5 3 6 7) (.leaf true 0 1 7 6 2)))
          (.node 5 6 (.leaf false 0 5 6 3 7) (.leaf true 0 1 5 6 2)))))))
     (.node 4 8
      (.node 4 5
       (.node 4 6
        (.node 4 7 (.node 5 8 (.leaf false 0 5 8 4 6) (.leaf true 0 2 5 8 3)) (.node 7 8 (.leaf false 0 5 3 7 8) (.leaf true 0 3 8 7 4)))
        (.node 6 8 (.leaf false 0 5 3 6 8) (.leaf true 0 3 8 6 4)))
       (.node 5 8 (.leaf false 0 6 3 5 8) (.leaf true 0 2 5 8 3)))
      (.node 1 8
       (.node 1 5
        (.node 1 6
         (.node 1 7 (.node 5 8 (.leaf false 0 5 8 1 6) (.leaf true 0 2 5 8 3)) (.node 7 8 (.leaf false 0 5 1 8 7) (.leaf true 0 1 7 8 3)))
         (.node 6 8 (.leaf false 0 5 1 8 6) (.leaf true 0 1 6 8 3)))
        (.node 5 8 (.leaf false 0 6 3 5 8) (.leaf true 0 1 5 8 3)))
       (.node 2 8
        (.node 2 3 (.leaf false 0 5 3 2 8) (.leaf true 0 1 8 3 2))
        (.node 4 5
         (.node 4 6
          (.node 4 7
           (.node 1 5
            (.node 1 3 (.leaf false 0 5 1 3 6) (.leaf true 0 1 3 8 2))
            (.node 2 3 (.node 2 4 (.node 2 6 (.leaf false 0 5 3 2 6) (.node 5 6 (.leaf false 0 5 6 3 7) (.leaf true 0 1 5 6 2))) (.leaf true 0 1 5 2 4)) (.leaf true 0 1 5 2 3)))
           (.node 1 7
            (.node 1 4 (.leaf false 0 5 4 1 7) (.leaf true 0 1 4 8 2))
            (.node 2 7 (.node 2 4 (.leaf false 0 5 4 2 7) (.leaf true 0 1 7 4 2)) (.node 7 8 (.leaf false 0 5 3 7 8) (.leaf true 0 1 7 8 2)))))
          (.node 1 6
           (.node 1 4 (.leaf false 0 5 4 1 6) (.leaf true 0 1 4 8 2))
           (.node 2 6 (.node 2 4 (.leaf false 0 5 4 2 6) (.leaf true 0 1 6 4 2)) (.node 6 8 (.leaf false 0 5 3 6 8) (.leaf true 0 1 6 8 2)))))
         (.node 1 5
          (.node 1 6
           (.node 1 7
            (.node 1 2 (.node 2 3 (.node 2 6 (.leaf false 0 5 1 2 6) (.node 5 6 (.leaf false 0 5 6 1 7) (.leaf true 0 2 6 5 4))) (.leaf true 0 1 8 2 3)) (.leaf true 0 1 2 5 4))
            (.node 1 2
             (.node 2 7 (.leaf false 0 5 1 2 7) (.node 1 4 (.node 4 7 (.leaf false 0 5 1 4 7) (.node 5 8 (.leaf false 0 6 1 5 8) (.leaf true 0 1 8 5 2))) (.leaf true 0 1 4 5 2)))
             (.leaf true 0 1 2 5 4)))
           (.node 1 2
            (.node 2 6 (.leaf false 0 5 1 2 6) (.node 1 4 (.node 4 6 (.leaf false 0 5 1 4 6) (.node 6 8 (.leaf false 0 5 3 6 8) (.leaf true 0 1 6 8 2))) (.leaf true 0 1 4 5 2)))
            (.leaf true 0 1 2 5 4)))
          (.node 5 8 (.leaf false 0 6 3 5 8) (.leaf true 0 1 5 8 2))))))))
    (.node 3 8
     (.node 4 7
      (.node 4 5
       (.node 4 6
        (.node 4 8 (.node 5 7 (.leaf false 0 5 7 4 6) (.leaf true 0 2 5 7 3)) (.node 7 8 (.leaf false 0 5 3 8 7) (.leaf true 0 3 7 8 4)))
        (.node 6 7 (.leaf false 0 5 3 6 7) (.leaf true 0 3 7 6 4)))
       (.node 5 7 (.leaf false 0 6 3 5 7) (.leaf true 0 2 5 7 3)))
      (.node 1 7
       (.node 1 5
        (.node 1 6
         (.node 1 8 (.node 5 7 (.leaf false 0 5 7 1 6) (.leaf true 0 2 5 7 3)) (.node 7 8 (.leaf false 0 5 1 7 8) (.leaf true 0 1 8 7 3)))
         (.node 6 7 (.leaf false 0 5 1 7 6) (.leaf true 0 1 6 7 3)))
        (.node 5 7 (.leaf false 0 6 3 5 7) (.leaf true 0 1 5 7 3)))
       (.node 2 7
        (.node 2 3 (.leaf false 0 5 3 2 7) (.leaf true 0 1 7 3 2))
        (.node 4 5
         (.node 4 6
          (.node 4 8
           (.node 1 5
            (.node 1 3 (.leaf false 0 5 1 3 6) (.leaf true 0 1 3 7 2))
            (.node 2 3 (.node 2 4 (.node 2 6 (.leaf false 0 5 3 2 6) (.node 5 6 (.leaf false 0 5 6 3 8) (.leaf true 0 1 5 6 2))) (.leaf true 0 1 5 2 4)) (.leaf true 0 1 5 2 3)))
           (.node 1 8
            (.node 1 4 (.leaf false 0 5 4 1 8) (.leaf true 0 1 4 7 2))
            (.node 2 8 (.node 2 4 (.leaf false 0 5 4 2 8) (.leaf true 0 1 7 2 4)) (.node 7 8 (.leaf false 0 5 3 8 7) (.leaf true 0 1 7 8 2)))))
          (.node 1 6
           (.node 1 4 (.leaf false 0 5 4 1 6) (.leaf true 0 1 4 7 2))
           (.node 2 6 (.node 2 4 (.leaf false 0 5 4 2 6) (.leaf true 0 1 6 4 2)) (.node 6 7 (.leaf false 0 5 3 6 7) (.leaf true 0 1 6 7 2)))))
         (.node 1 5
          (.node 1 6
           (.node 1 8
            (.node 1 2 (.node 2 3 (.node 2 6 (.leaf false 0 5 1 2 6) (.node 5 6 (.leaf false 0 5 6 1 8) (.leaf true 0 2 6 5 4))) (.leaf true 0 1 7 2 3)) (.leaf true 0 1 2 5 4))
            (.node 1 2
             (.node 2 8 (.leaf false 0 5 1 2 8) (.node 1 4 (.node 4 8 (.leaf false 0 5 1 4 8) (.node 5 7 (.leaf false 0 6 1 5 7) (.leaf true 0 1 7 5 2))) (.leaf true 0 1 4 5 2)))
             (.leaf true 0 1 2 5 4)))
           (.node 1 2
            (.node 2 6 (.leaf false 0 5 1 2 6) (.node 1 4 (.node 4 6 (.leaf false 0 5 1 4 6) (.node 6 7 (.leaf false 0 5 3 6 7) (.leaf true 0 1 6 7 2))) (.leaf true 0 1 4 5 2)))
            (.leaf true 0 1 2 5 4)))
          (.node 5 7 (.leaf false 0 6 3 5 7) (.leaf true 0 1 5 7 2)))))))
     (.node 4 7
      (.node 4 8
       (.node 4 5
        (.node 4 6 (.node 5 7 (.leaf false 0 5 7 4 6) (.leaf true 0 2 5 7 3)) (.node 6 7 (.leaf false 0 5 3 6 7) (.leaf true 0 3 7 6 4)))
        (.node 3 4 (.leaf false 0 5 3 4 7) (.leaf true 0 2 5 4 3)))
       (.node 1 8
        (.node 1 7
         (.node 1 5
          (.node 1 6 (.node 5 7 (.leaf false 0 5 7 1 6) (.leaf true 0 2 5 7 3)) (.node 6 8 (.leaf false 0 5 1 8 6) (.leaf true 0 1 6 8 3)))
          (.node 1 3 (.leaf false 0 5 3 1 7) (.leaf true 0 1 3 8 4)))
         (.node 1 4 (.leaf false 0 7 4 1 8) (.leaf true 0 1 4 8 3)))
        (.node 2 8 (.node 2 3 (.leaf false 0 5 3 2 8) (.leaf true 0 1 8 3 2)) (.node 3 4 (.leaf false 0 5 3 4 7) (.leaf true 0 1 8 3 4)))))
      (.node 1 7
       (.node 1 8
        (.node 1 5
         (.node 1 6 (.node 5 8 (.leaf false 0 5 8 1 6) (.leaf true 0 2 5 8 3)) (.node 6 7 (.leaf false 0 5 1 7 6) (.leaf true 0 1 6 7 3)))
         (.node 1 3 (.leaf false 0 5 3 1 7) (.leaf true 0 1 3 7 4)))
        (.node 4 8
         (.node 1 4 (.leaf false 0 7 1 4 8) (.leaf true 0 1 4 7 3))
         (.node 2 8
          (.node 2 7 (.node 2 3 (.leaf false 0 5 3 2 7) (.leaf true 0 1 8 3 2)) (.node 1 2 (.leaf false 0 7 1 2 8) (.leaf true 0 1 2 7 3)))
          (.node 1 3 (.leaf false 0 5 3 1 7) (.leaf true 0 1 3 7 4)))))
       (.node 2 7
        (.node 2 3 (.leaf false 0 5 3 2 7) (.leaf true 0 1 7 3 2))
        (.node 4 8
         (.node 3 4 (.leaf false 0 5 3 4 8) (.leaf true 0 1 7 3 4))
         (.node 1 8
          (.node 1 3 (.leaf false 0 5 3 1 8) (.leaf true 0 1 3 7 2))
          (.node 2 8
           (.node 2 3 (.leaf false 0 5 3 2 8) (.leaf true 0 1 7 2 3))
           (.node 1 4
            (.node 2 3
             (.node 1 2
              (.node 2 4
               (.node 1 3 (.node 4 5 (.leaf false 1 2 3 5 4) (.node 3 4 (.node 5 7 (.leaf false 0 6 3 5 7) (.leaf true 0 1 7 5 2)) (.leaf true 0 1 7 3 4))) (.leaf true 0 1 3 7 2))
               (.leaf true 0 1 7 2 4))
              (.leaf true 0 1 2 7 3))
             (.leaf true 0 1 7 2 3))
            (.leaf true 0 1 4 7 2))))))))))
   (.node 4 6
    (.node 4 5
     (.node 4 7
      (.node 4 8
       (.node 5 6 (.leaf false 0 5 6 4 7) (.leaf true 0 2 5 6 3))
       (.node 3 8
        (.node 6 8 (.leaf false 0 5 3 8 6) (.leaf true 0 3 6 8 4))
        (.node 1 8
         (.node 1 6 (.node 5 8 (.leaf false 0 5 8 1 6) (.leaf true 0 2 5 8 3)) (.node 1 4 (.leaf false 0 5 4 1 8) (.leaf true 0 1 4 8 3)))
         (.node 2 8
          (.node 2 4 (.leaf false 0 5 4 2 8) (.leaf true 0 1 8 4 2))
          (.node 1 6
           (.node 1 3 (.leaf false 0 5 3 1 6) (.leaf true 0 1 3 8 2))
           (.node 2 6 (.node 2 3 (.leaf false 0 5 3 2 6) (.leaf true 0 1 6 3 2)) (.node 6 8 (.leaf false 0 5 4 6 8) (.leaf true 0 1 6 8 2))))))))
      (.node 3 7
       (.node 3 8
        (.node 6 7 (.leaf false 0 5 3 7 6) (.leaf true 0 3 6 7 4))
        (.node 4 8
         (.node 6 7 (.leaf false 0 5 3 7 6) (.leaf true 0 3 6 7 4))
         (.node 1 8
          (.node 1 6
           (.node 1 7 (.node 5 8 (.leaf false 0 5 8 1 6) (.leaf true 0 2 5 8 3)) (.node 1 3 (.leaf false 0 5 3 1 6) (.leaf true 0 1 3 8 4)))
           (.node 1 4 (.leaf false 0 5 4 1 8) (.leaf true 0 1 4 8 3)))
          (.node 2 8 (.node 2 3 (.leaf false 0 5 3 2 8) (.leaf true 0 1 8 3 2)) (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 1 8 3 4))))))
       (.node 1 7
        (.node 4 8
         (.node 1 6 (.node 5 7 (.leaf false 0 5 7 1 6) (.leaf true 0 2 5 7 3)) (.node 1 4 (.leaf false 0 5 4 1 7) (.leaf true 0 1 4 7 3)))
         (.node 1 8
          (.node 1 6 (.node 5 7 (.leaf false 0 5 7 1 6) (.leaf true 0 2 5 7 3)) (.node 1 4 (.leaf false 0 5 4 1 7) (.leaf true 0 1 4 7 3)))
          (.node 3 8
           (.node 1 3 (.leaf false 0 5 3 1 7) (.leaf true 0 1 3 7 4))
           (.node 2 8
            (.node 2 7 (.node 2 4 (.leaf false 0 5 4 2 7) (.leaf true 0 1 8 4 2)) (.node 1 2 (.leaf false 0 7 1 2 8) (.leaf true 0 1 2 7 3)))
            (.node 1 4 (.leaf false 0 5 4 1 7) (.leaf true 0 1 4 7 3))))))
        (.node 2 7
         (.node 2 4 (.leaf false 0 5 4 2 7) (.leaf true 0 1 7 4 2))
         (.node 4 8
          (.node 1 6
           (.node 1 3 (.leaf false 0 5 3 1 6) (.leaf true 0 1 3 7 2))
           (.node 2 6 (.node 2 3 (.leaf false 0 5 3 2 6) (.leaf true 0 1 6 3 2)) (.node 6 7 (.leaf false 0 5 4 6 7) (.leaf true 0 1 6 7 2))))
          (.node 3 8
           (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 1 7 3 4))
           (.node 1 8
            (.node 1 4 (.leaf false 0 5 4 1 8) (.leaf true 0 1 4 7 2))
            (.node 2 8
             (.node 2 4 (.leaf false 0 5 4 2 8) (.leaf true 0 1 7 2 4))
             (.node 2 3
              (.node 1 3
               (.node 2 4 (.node 1 6 (.leaf false 0 5 3 1 6) (.node 1 4 (.node 1 2 (.leaf false 1 2 3 5 4) (.leaf true 0 1 2 7 3)) (.leaf true 0 1 4 7 2))) (.leaf true 0 1 7 2 4))
               (.leaf true 0 1 3 7 2))
              (.leaf true 0 1 7 2 3))))))))))
     (.node 1 5
      (.node 1 6
       (.node 1 7
        (.node 1 8
         (.node 5 6 (.leaf false 0 5 6 1 7) (.leaf true 0 2 5 6 3))
         (.node 4 8
          (.node 5 8 (.leaf false 0 5 8 4 6) (.leaf true 0 1 8 5 2))
          (.node 3 8
           (.node 6 8 (.leaf false 0 5 1 6 8) (.leaf true 0 1 8 6 3))
           (.node 2 8 (.node 1 2 (.leaf false 0 5 1 2 8) (.leaf true 0 1 2 5 4)) (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 1 8 3 4))))))
        (.node 3 7
         (.node 1 8
          (.node 6 7 (.leaf false 0 5 1 6 7) (.leaf true 0 1 7 6 3))
          (.node 3 8
           (.node 4 7
            (.node 4 8 (.node 5 7 (.leaf false 0 5 7 3 8) (.leaf true 0 1 7 5 2)) (.node 6 8 (.leaf false 0 5 1 6 8) (.leaf true 0 1 8 6 3)))
            (.node 6 7 (.leaf false 0 5 1 6 7) (.leaf true 0 1 7 6 3)))
           (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 1 8 3 4))))
         (.node 4 7
          (.node 5 7 (.leaf false 0 5 7 4 6) (.leaf true 0 1 7 5 2))
          (.node 2 7 (.node 1 2 (.leaf false 0 5 1 2 7) (.leaf true 0 1 2 5 4)) (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 1 7 3 4))))))
       (.node 5 6
        (.node 2 6
         (.node 2 7
          (.leaf false 0 5 6 2 7)
          (.node 4 7 (.leaf false 0 5 6 4 7) (.node 3 7 (.leaf false 0 6 5 3 7) (.node 1 7 (.leaf false 0 6 5 1 7) (.node 1 2 (.leaf false 0 5 1 2 6) (.leaf true 0 1 2 5 4))))))
         (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 1 6 3 4)))
        (.leaf true 0 1 6 5 2)))
      (.node 3 4 (.leaf false 0 5 3 4 6) (.leaf true 0 1 5 4 3))))
    (.node 1 6
     (.node 1 5
      (.node 1 7
       (.node 1 8
        (.node 5 6 (.leaf false 0 5 6 1 7) (.leaf true 0 2 5 6 3))
        (.node 3 8
         (.node 6 8 (.leaf false 0 5 1 6 8) (.leaf true 0 1 8 6 3))
         (.node 2 6
          (.node 2 8
           (.node 5 8 (.leaf false 0 5 8 2 6) (.leaf true 0 1 8 5 2))
           (.node 4 8 (.node 1 4 (.leaf false 0 5 1 4 8) (.leaf true 0 1 4 6 3)) (.node 2 3 (.leaf false 0 5 3 2 6) (.leaf true 0 1 8 2 3))))
          (.node 4 8
           (.node 1 4 (.leaf false 0 5 1 4 8) (.leaf true 0 1 4 6 2))
           (.node 2 8 (.node 1 2 (.leaf false 0 5 1 2 8) (.leaf true 0 1 2 6 3)) (.node 6 8 (.leaf false 0 5 1 6 8) (.leaf true 0 1 8 6 2)))))))
       (.node 3 7
        (.node 6 7 (.leaf false 0 5 1 6 7) (.leaf true 0 1 7 6 3))
        (.node 4 7
         (.node 1 4 (.leaf false 0 5 1 4 7) (.leaf true 0 1 4 6 3))
         (.node 2 7
          (.node 2 6 (.node 2 3 (.leaf false 0 5 3 2 6) (.leaf true 0 1 7 3 2)) (.node 1 2 (.leaf false 0 5 1 2 7) (.leaf true 0 1 2 6 3)))
          (.node 2 3
           (.node 2 6
            (.leaf false 0 5 3 2 6)
            (.node 1 2
             (.node 2 8 (.leaf false 0 5 1 2 8) (.node 3 8 (.node 6 8 (.leaf false 0 5 1 6 8) (.leaf true 0 2 8 6 3)) (.node 6 7 (.leaf false 0 5 1 6 7) (.leaf true 0 1 7 6 2))))
             (.leaf true 0 1 2 6 3)))
           (.leaf true 0 1 7 2 3))))))
      (.node 5 6 (.node 1 3 (.leaf false 0 5 3 1 6) (.leaf true 0 1 3 6 4)) (.leaf true 0 1 5 6 3)))
     (.node 2 6
      (.node 2 3 (.leaf false 0 5 3 2 6) (.leaf true 0 1 6 3 2))
      (.node 2 3
       (.node 4 5
        (.node 4 7
         (.node 4 8
          (.node 3 7
           (.node 3 8
            (.node 1 5
             (.node 1 4 (.leaf false 0 5 1 4 7) (.leaf true 0 1 4 6 2))
             (.node 2 4 (.node 2 7 (.leaf false 0 5 3 2 7) (.node 5 7 (.leaf false 0 5 7 3 8) (.leaf true 0 1 5 7 2))) (.leaf true 0 1 5 2 4)))
            (.node 2 8
             (.leaf false 0 5 3 2 8)
             (.node 1 8 (.node 1 3 (.leaf false 0 5 3 1 8) (.leaf true 0 1 3 6 2)) (.node 2 4 (.node 5 8 (.leaf false 0 5 8 4 7) (.leaf true 0 1 8 5 2)) (.leaf true 0 1 6 2 4)))))
           (.node 2 7 (.leaf false 0 5 3 2 7) (.node 1 7 (.node 1 3 (.leaf false 0 5 3 1 7) (.leaf true 0 1 3 6 2)) (.node 6 7 (.leaf false 0 5 4 7 6) (.leaf true 0 1 6 7 2)))))
          (.node 3 8
           (.node 1 8
            (.node 1 4 (.leaf false 0 5 4 1 8) (.leaf true 0 1 4 6 2))
            (.node 2 4
             (.node 2 8
              (.leaf false 0 5 3 2 8)
              (.node 7 8
               (.leaf false 0 5 3 8 7)
               (.node 3 7
                (.node 1 5
                 (.node 1 2 (.node 1 7 (.node 1 3 (.leaf false 0 5 1 3 7) (.leaf true 0 1 3 6 2)) (.leaf true 0 1 7 8 2)) (.leaf true 0 1 2 6 3))
                 (.node 5 6 (.leaf false 0 6 5 3 7) (.leaf true 0 1 5 6 2)))
                (.leaf true 0 1 8 7 3))))
             (.leaf true 0 1 6 2 4)))
           (.node 2 8
            (.leaf false 0 5 3 2 8)
            (.node 1 8
             (.node 1 4 (.leaf false 0 5 4 1 8) (.leaf true 0 1 4 6 2))
             (.node 2 4 (.node 1 3 (.node 1 4 (.node 1 2 (.leaf false 1 2 3 5 4) (.leaf true 0 1 2 6 3)) (.leaf true 0 1 4 6 2)) (.leaf true 0 1 3 6 2)) (.leaf true 0 1 6 2 4))))))
         (.node 1 7
          (.node 1 8
           (.node 3 7
            (.node 1 5
             (.node 3 8
              (.node 2 7 (.leaf false 0 5 3 2 7) (.node 1 4 (.leaf false 0 5 4 1 7) (.leaf true 0 1 4 6 2)))
              (.node 2 8
               (.leaf false 0 5 3 2 8)
               (.node 4 8
                (.node 3 4 (.leaf false 0 5 3 4 8) (.leaf true 0 1 6 3 4))
                (.node 1 2 (.node 2 4 (.node 2 7 (.leaf false 0 5 1 2 7) (.node 7 8 (.leaf false 0 5 1 7 8) (.leaf true 0 2 7 8 3))) (.leaf true 0 1 6 2 4)) (.leaf true 0 1 2 6 3)))))
             (.node 1 4 (.leaf false 0 5 4 1 7) (.leaf true 0 1 4 6 2)))
            (.node 2 7 (.leaf false 0 5 3 2 7) (.node 1 3 (.leaf false 0 5 3 1 7) (.leaf true 0 1 3 6 2))))
           (.node 4 8
            (.node 1 4 (.leaf false 0 5 4 1 7) (.leaf true 0 1 4 6 2))
            (.node 2 8 (.leaf false 0 5 3 2 8) (.node 3 8 (.node 1 4 (.leaf false 0 5 4 1 7) (.leaf true 0 1 4 6 2)) (.node 1 4 (.leaf false 0 5 4 1 7) (.leaf true 0 1 4 6 2))))))
          (.node 2 4
           (.node 2 7
            (.leaf false 0 5 3 2 7)
            (.node 3 7
             (.node 2 8 (.leaf false 0 5 3 2 8) (.node 4 8 (.node 7 8 (.leaf false 0 5 3 7 8) (.leaf true 0 1 7 8 2)) (.node 6 7 (.leaf false 0 5 3 7 6) (.leaf true 0 1 6 7 2))))
             (.node 1 3 (.node 1 4 (.node 1 2 (.leaf false 1 2 3 5 4) (.leaf true 0 1 2 6 3)) (.leaf true 0 1 4 6 2)) (.leaf true 0 1 3 6 2))))
           (.leaf true 0 1 6 2 4))))
        (.node 1 5
         (.node 1 2
          (.node 2 7
           (.leaf false 0 5 1 2 7)
           (.node 3 7
            (.node 1 7
             (.node 3 8
              (.node 1 8 (.node 5 7 (.leaf false 0 5 7 1 8) (.leaf true 0 2 7 5 4)) (.node 2 8 (.leaf false 0 5 1 2 8) (.node 5 8 (.leaf false 0 5 8 3 7) (.leaf true 0 1 8 5 2))))
              (.node 2 8
               (.leaf false 0 5 1 2 8)
               (.node 1 8
                (.node 5 8 (.leaf false 0 5 8 1 7) (.leaf true 0 2 5 8 3))
                (.node 3 4 (.node 1 4 (.node 4 8 (.leaf false 0 5 1 4 8) (.node 5 6 (.leaf false 0 6 5 1 7) (.leaf true 0 1 6 5 2))) (.leaf true 0 1 4 5 2)) (.leaf true 0 1 6 3 4)))))
             (.node 1 4 (.node 4 7 (.leaf false 0 5 1 4 7) (.node 2 8 (.leaf false 0 5 1 2 8) (.node 7 8 (.leaf false 0 5 3 7 8) (.leaf true 0 1 7 8 2)))) (.leaf true 0 1 4 5 2)))
            (.node 1 7
             (.node 3 4 (.node 4 7 (.leaf false 0 5 3 4 7) (.node 2 8 (.leaf false 0 5 1 2 8) (.node 7 8 (.leaf false 0 5 1 7 8) (.leaf true 0 2 8 7 3)))) (.leaf true 0 1 6 3 4))
             (.node 3 4 (.node 1 4 (.node 4 7 (.leaf false 0 5 1 4 7) (.node 2 4 (.leaf false 1 2 4 3 5) (.leaf true 0 1 6 2 4))) (.leaf true 0 1 4 5 2)) (.leaf true 0 1 6 3 4)))))
          (.leaf true 0 1 2 5 4))
         (.node 5 6
          (.node 3 4
           (.node 2 7
            (.leaf false 0 5 3 2 7)
            (.node 6 7
             (.node 6 8 (.node 5 7 (.leaf false 0 5 7 6 8) (.leaf true 0 1 5 7 2)) (.node 5 8 (.leaf false 0 7 6 5 8) (.node 4 8 (.leaf false 0 5 3 4 8) (.leaf true 0 1 5 8 4))))
             (.leaf true 0 1 6 7 2)))
           (.leaf true 0 1 5 4 3))
          (.leaf true 0 1 5 6 2))))
       (.leaf true 0 1 6 2 3))))))
  (.node 4 5
   (.node 1 5
    (.node 4 6
     (.node 4 7
      (.node 4 8
       (.node 1 6
        (.node 1 7
         (.node 1 8
          (.node 6 7
           (.leaf false 0 5 1 6 7)
           (.node 6 8
            (.leaf false 0 5 1 6 8)
            (.node 5 7
             (.leaf false 0 5 7 1 6)
             (.node 5 8
              (.leaf false 0 5 8 1 6)
              (.node 7 8
               (.leaf false 0 5 1 7 8)
               (.node 5 6 (.leaf false 0 5 6 1 7) (.node 2 6 (.node 2 7 (.node 1 2 (.leaf false 0 5 1 2 6) (.leaf true 0 1 2 5 3)) (.leaf true 0 2 7 5 3)) (.leaf true 0 2 6 5 3))))))))
          (.node 5 8 (.leaf false 0 5 8 4 6) (.leaf true 0 1 8 5 2)))
         (.node 1 8 (.node 5 7 (.leaf false 0 5 7 4 6) (.leaf true 0 1 7 5 2)) (.node 5 7 (.leaf false 0 5 7 4 6) (.leaf true 0 1 7 5 2))))
        (.node 5 6 (.leaf false 0 5 6 4 7) (.leaf true 0 1 6 5 2)))
       (.node 1 8
        (.node 1 6
         (.node 1 7 (.node 5 8 (.leaf false 0 5 8 1 6) (.leaf true 0 2 5 8 4)) (.node 7 8 (.leaf false 0 5 1 8 7) (.leaf true 0 1 7 8 4)))
         (.node 6 8 (.leaf false 0 5 1 8 6) (.leaf true 0 1 6 8 4)))
        (.node 5 8 (.leaf false 0 6 4 5 8) (.leaf true 0 1 8 5 2))))
      (.node 1 7
       (.node 4 8
        (.node 1 6
         (.node 1 8 (.node 5 7 (.leaf false 0 5 7 1 6) (.leaf true 0 2 5 7 4)) (.node 7 8 (.leaf false 0 5 1 7 8) (.leaf true 0 1 8 7 4)))
         (.node 6 7 (.leaf false 0 5 1 7 6) (.leaf true 0 1 6 7 4)))
        (.node 1 8 (.node 5 7 (.leaf false 0 5 7 1 8) (.leaf true 0 2 5 7 4)) (.node 5 8 (.leaf false 0 6 4 5 8) (.leaf true 0 1 8 5 2))))
       (.node 4 8
        (.node 5 7 (.leaf false 0 6 4 5 7) (.leaf true 0 1 7 5 2))
        (.node 1 8
         (.node 5 7 (.leaf false 0 6 4 5 7) (.leaf true 0 1 7 5 2))
         (.node 2 7
          (.node 2 8 (.node 2 4 (.leaf false 0 5 4 2 7) (.leaf true 0 1 7 4 2)) (.node 5 7 (.leaf false 0 6 4 5 7) (.leaf true 0 1 7 5 2)))
          (.node 3 7
           (.node 3 8 (.node 3 4 (.leaf false 0 5 4 3 7) (.leaf true 0 1 7 4 3)) (.node 3 4 (.leaf false 0 5 4 3 7) (.leaf true 0 1 7 4 3)))
           (.node 2 8
            (.node 2 4 (.leaf false 0 5 4 2 8) (.leaf true 0 1 7 2 4))
            (.node 3 8
             (.node 1 3 (.leaf false 0 5 1 3 8) (.leaf true 0 1 3 5 2))
             (.node 1 2
              (.node 2 4 (.node 1 3 (.node 3 4 (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 7 2 3)) (.leaf true 0 1 7 3 4)) (.leaf true 0 1 3 5 2)) (.leaf true 0 1 7 2 4))
              (.leaf true 0 1 2 5 3))))))))))
     (.node 1 6
      (.node 1 7
       (.node 1 8
        (.node 5 6 (.leaf false 0 5 6 1 7) (.leaf true 0 2 5 6 4))
        (.node 4 8 (.node 6 8 (.leaf false 0 5 1 6 8) (.leaf true 0 1 8 6 4)) (.node 5 8 (.leaf false 0 6 1 5 8) (.leaf true 0 1 8 5 2))))
       (.node 4 7
        (.node 4 8
         (.node 6 7 (.leaf false 0 5 1 6 7) (.leaf true 0 1 7 6 4))
         (.node 1 8 (.node 6 7 (.leaf false 0 5 1 6 7) (.leaf true 0 1 7 6 4)) (.node 5 8 (.leaf false 0 6 1 5 8) (.leaf true 0 1 8 5 2))))
        (.node 5 7 (.leaf false 0 6 1 5 7) (.leaf true 0 1 7 5 2))))
      (.node 2 6
       (.node 5 6
        (.node 3 6
         (.node 2 7
          (.leaf false 0 5 6 2 7)
          (.node 3 7 (.leaf false 0 5 6 3 7) (.node 4 7 (.leaf false 0 6 5 4 7) (.node 1 7 (.leaf false 0 6 5 1 7) (.node 1 2 (.leaf false 0 5 1 2 6) (.leaf true 0 1 2 5 3))))))
         (.node 1 2 (.leaf false 0 5 1 2 6) (.leaf true 0 1 2 5 3)))
        (.leaf true 0 1 6 5 2))
       (.node 3 6
        (.node 3 4 (.leaf false 0 5 4 3 6) (.leaf true 0 1 6 4 3))
        (.node 1 2
         (.node 2 4
          (.node 2 7
           (.leaf false 0 5 1 2 7)
           (.node 4 7
            (.node 1 7
             (.node 4 8
              (.node 1 8 (.node 5 7 (.leaf false 0 5 7 1 8) (.leaf true 0 2 7 5 3)) (.node 2 8 (.leaf false 0 5 1 2 8) (.node 5 8 (.leaf false 0 5 8 4 7) (.leaf true 0 1 8 5 2))))
              (.node 2 8
               (.leaf false 0 5 1 2 8)
               (.node 1 8
                (.node 5 8 (.leaf false 0 5 8 1 7) (.leaf true 0 2 5 8 4))
                (.node 1 3 (.node 3 4 (.node 3 8 (.leaf false 0 5 1 3 8) (.node 5 6 (.leaf false 0 6 5 1 7) (.leaf true 0 1 6 5 2))) (.leaf true 0 1 6 3 4)) (.leaf true 0 1 3 5 2)))))
             (.node 1 3 (.node 3 7 (.leaf false 0 5 1 3 7) (.node 2 8 (.leaf false 0 5 1 2 8) (.node 7 8 (.leaf false 0 5 4 7 8) (.leaf true 0 1 7 8 2)))) (.leaf true 0 1 3 5 2)))
            (.node 1 7
             (.node 3 4 (.node 3 7 (.leaf false 0 5 4 3 7) (.node 2 8 (.leaf false 0 5 1 2 8) (.node 7 8 (.leaf false 0 5 1 7 8) (.leaf true 0 2 8 7 3)))) (.leaf true 0 1 6 3 4))
             (.node 1 3 (.node 3 4 (.node 3 7 (.leaf false 0 5 1 3 7) (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 6 2 3))) (.leaf true 0 1 6 3 4)) (.leaf true 0 1 3 5 2)))))
          (.leaf true 0 1 6 2 4))
         (.leaf true 0 1 2 5 3))))))
    (.node 4 6
     (.node 4 7
      (.node 4 8
       (.node 2 6
        (.node 2 7
         (.node 2 8
          (.node 2 4 (.leaf false 0 5 4 2 6) (.leaf true 0 1 5 2 4))
          (.node 3 8
           (.node 6 8
            (.leaf false 0 5 4 6 8)
            (.node 3 6 (.node 7 8 (.leaf false 0 5 4 7 8) (.node 3 7 (.node 3 4 (.leaf false 0 5 4 3 6) (.leaf true 0 1 5 3 4)) (.leaf true 0 2 8 7 3))) (.leaf true 0 2 8 6 3)))
           (.node 1 8
            (.node 6 8
             (.leaf false 0 5 4 6 8)
             (.node 1 6 (.node 7 8 (.leaf false 0 5 4 7 8) (.node 1 7 (.node 2 4 (.leaf false 0 5 4 2 6) (.leaf true 0 1 5 2 4)) (.leaf true 0 1 7 8 2))) (.leaf true 0 1 6 8 2)))
            (.node 5 6 (.leaf false 0 5 6 2 7) (.node 6 8 (.leaf false 0 5 4 6 8) (.node 3 6 (.node 2 3 (.leaf false 0 6 3 2 7) (.leaf true 0 1 5 2 3)) (.leaf true 0 1 5 6 3)))))))
         (.node 3 7
          (.node 3 8
           (.node 3 6 (.node 3 4 (.leaf false 0 5 4 3 6) (.leaf true 0 1 5 3 4)) (.node 6 7 (.leaf false 0 5 4 6 7) (.leaf true 0 2 7 6 3)))
           (.node 7 8 (.leaf false 0 5 4 7 8) (.leaf true 0 2 7 8 3)))
          (.node 1 7
           (.node 1 8
            (.node 1 6 (.node 1 4 (.leaf false 0 5 4 1 6) (.leaf true 0 2 5 1 4)) (.node 6 7 (.leaf false 0 5 4 6 7) (.leaf true 0 1 6 7 2)))
            (.node 7 8 (.leaf false 0 5 4 7 8) (.leaf true 0 1 8 7 2)))
           (.node 2 8
            (.node 5 6 (.leaf false 0 5 6 2 8) (.node 6 7 (.leaf false 0 5 4 6 7) (.node 3 6 (.node 2 3 (.leaf false 0 6 3 2 8) (.leaf true 0 1 5 2 3)) (.leaf true 0 1 5 6 3))))
            (.node 5 8 (.leaf false 0 5 8 4 6) (.leaf true 0 1 5 8 2))))))
        (.node 3 6
         (.node 3 7
          (.node 3 8 (.node 3 4 (.leaf false 0 5 4 3 6) (.leaf true 0 1 5 3 4)) (.node 6 8 (.leaf false 0 5 4 6 8) (.leaf true 0 2 6 8 3)))
          (.node 1 7
           (.node 1 6
            (.node 1 8 (.node 6 7 (.leaf false 0 5 4 6 7) (.leaf true 0 2 6 7 3)) (.node 7 8 (.leaf false 0 5 4 7 8) (.leaf true 0 1 8 7 3)))
            (.node 6 7 (.leaf false 0 5 4 6 7) (.leaf true 0 1 6 7 3)))
           (.node 6 7 (.leaf false 0 5 4 6 7) (.leaf true 0 1 7 6 2))))
         (.node 1 6
          (.node 1 7
           (.node 1 8 (.node 5 6 (.leaf false 0 5 6 1 7) (.leaf true 0 1 5 6 2)) (.node 6 8 (.leaf false 0 5 4 6 8) (.leaf true 0 1 8 6 2)))
           (.node 6 7 (.leaf false 0 5 4 6 7) (.leaf true 0 1 7 6 2)))
          (.node 5 6 (.leaf false 0 5 6 4 7) (.leaf true 0 1 5 6 2)))))
       (.node 5 8 (.leaf false 0 6 4 5 8) (.leaf true 0 1 5 8 4)))
      (.node 5 7 (.leaf false 0 6 4 5 7) (.leaf true 0 1 5 7 4)))
     (.node 5 6
      (.node 4 7
       (.leaf false 0 6 5 4 7)
       (.node 5 7
        (.node 2 6
         (.node 2 7
          (.leaf false 0 5 6 2 7)
          (.node 3 7
           (.node 3 4 (.leaf false 0 5 4 3 7) (.leaf true 0 1 5 3 4))
           (.node 1 7 (.node 1 4 (.leaf false 0 5 4 1 7) (.leaf true 0 1 4 7 2)) (.node 2 4 (.leaf false 0 5 4 2 6) (.leaf true 0 1 5 2 4)))))
         (.node 3 6
          (.node 3 7
           (.leaf false 0 5 6 3 7)
           (.node 1 7 (.node 1 6 (.leaf false 0 5 6 1 7) (.node 1 3 (.leaf false 0 6 3 1 7) (.leaf true 0 1 3 5 2))) (.node 3 4 (.leaf false 0 5 4 3 6) (.leaf true 0 1 5 3 4))))
          (.node 1 6
           (.node 1 4 (.leaf false 0 5 4 1 6) (.leaf true 0 1 4 6 2))
           (.node 3 4
            (.node 2 4 (.node 1 4 (.node 6 8 (.leaf false 0 7 5 6 8) (.node 2 8 (.leaf false 0 5 4 2 8) (.leaf true 0 1 6 8 2))) (.leaf true 0 1 4 6 2)) (.leaf true 0 1 5 2 4))
            (.leaf true 0 1 5 3 4)))))
        (.leaf true 0 1 5 7 4)))
      (.leaf true 0 1 5 6 4))))
   (.node 1 5
    (.node 1 6
     (.node 1 7
      (.node 1 8
       (.node 2 6
        (.node 2 7
         (.node 2 8
          (.node 1 2 (.leaf false 0 5 1 2 6) (.leaf true 0 1 2 5 3))
          (.node 3 8
           (.node 6 8
            (.leaf false 0 5 1 6 8)
            (.node 3 6 (.node 7 8 (.leaf false 0 5 1 7 8) (.node 3 7 (.node 1 3 (.leaf false 0 5 1 3 6) (.leaf true 0 1 3 5 2)) (.leaf true 0 2 8 7 3))) (.leaf true 0 2 8 6 3)))
           (.node 4 8
            (.node 6 8
             (.leaf false 0 5 1 6 8)
             (.node 4 6 (.node 7 8 (.leaf false 0 5 1 7 8) (.node 4 7 (.node 1 2 (.leaf false 0 5 1 2 6) (.leaf true 0 1 2 5 3)) (.leaf true 0 2 8 7 4))) (.leaf true 0 2 8 6 4)))
            (.node 5 6 (.leaf false 0 5 6 1 7) (.node 6 8 (.leaf false 0 5 1 6 8) (.node 3 6 (.node 2 3 (.leaf false 0 6 3 2 7) (.leaf true 0 2 3 5 4)) (.leaf true 0 2 5 6 3)))))))
         (.node 3 7
          (.node 3 8
           (.node 3 6 (.node 1 3 (.leaf false 0 5 1 3 6) (.leaf true 0 1 3 5 2)) (.node 6 7 (.leaf false 0 5 1 6 7) (.leaf true 0 2 7 6 3)))
           (.node 7 8 (.leaf false 0 5 1 7 8) (.leaf true 0 2 7 8 3)))
          (.node 4 7
           (.node 4 8
            (.node 4 6 (.node 1 4 (.leaf false 0 5 1 4 6) (.leaf true 0 1 4 5 2)) (.node 6 7 (.leaf false 0 5 1 6 7) (.leaf true 0 2 7 6 4)))
            (.node 7 8 (.leaf false 0 5 1 7 8) (.leaf true 0 2 7 8 4)))
           (.node 2 8
            (.node 5 6 (.leaf false 0 5 6 1 7) (.node 6 7 (.leaf false 0 5 1 6 7) (.node 3 6 (.node 2 3 (.leaf false 0 6 3 2 8) (.leaf true 0 2 3 5 4)) (.leaf true 0 2 5 6 3))))
            (.node 5 8 (.leaf false 0 5 8 1 6) (.leaf true 0 2 8 5 3))))))
        (.node 3 6
         (.node 3 7
          (.node 3 8 (.node 1 3 (.leaf false 0 5 1 3 6) (.leaf true 0 1 3 5 2)) (.node 6 8 (.leaf false 0 5 1 6 8) (.leaf true 0 2 6 8 3)))
          (.node 4 7
           (.node 4 6
            (.node 4 8 (.node 6 7 (.leaf false 0 5 1 6 7) (.leaf true 0 2 6 7 3)) (.node 7 8 (.leaf false 0 5 1 7 8) (.leaf true 0 3 7 8 4)))
            (.node 6 7 (.leaf false 0 5 1 6 7) (.leaf true 0 2 6 7 3)))
           (.node 6 7 (.leaf false 0 5 1 6 7) (.leaf true 0 2 6 7 3))))
         (.node 4 6
          (.node 4 7
           (.node 4 8 (.node 5 6 (.leaf false 0 5 6 1 7) (.leaf true 0 2 5 6 3)) (.node 6 8 (.leaf false 0 5 1 6 8) (.leaf true 0 2 6 8 4)))
           (.node 6 7 (.leaf false 0 5 1 6 7) (.leaf true 0 2 6 7 4)))
          (.node 5 6 (.leaf false 0 5 6 1 7) (.leaf true 0 2 5 6 3)))))
       (.node 5 8 (.leaf false 0 6 1 5 8) (.leaf true 0 1 8 5 2)))
      (.node 5 7 (.leaf false 0 6 1 5 7) (.leaf true 0 1 7 5 2)))
     (.node 5 6
      (.node 1 7
       (.leaf false 0 6 5 1 7)
       (.node 5 7
        (.node 2 6
         (.node 2 7
          (.leaf false 0 5 6 2 7)
          (.node 3 7
           (.node 1 3 (.leaf false 0 5 1 3 7) (.leaf true 0 1 3 5 2))
           (.node 4 7 (.node 1 4 (.leaf false 0 5 1 4 7) (.leaf true 0 1 4 5 2)) (.node 1 2 (.leaf false 0 5 1 2 6) (.leaf true 0 1 2 5 3)))))
         (.node 3 6
          (.node 3 7
           (.leaf false 0 5 6 3 7)
           (.node 4 7 (.node 4 6 (.leaf false 0 5 6 4 7) (.node 3 4 (.leaf false 0 6 3 4 7) (.leaf true 0 1 6 4 3))) (.node 1 3 (.leaf false 0 5 1 3 6) (.leaf true 0 1 3 5 2))))
          (.node 4 6
           (.node 1 4 (.leaf false 0 5 1 4 6) (.leaf true 0 1 4 5 2))
           (.node 1 2
            (.node 1 3 (.node 1 4 (.node 6 8 (.leaf false 0 7 5 6 8) (.node 2 8 (.leaf false 0 5 1 2 8) (.leaf true 0 1 6 8 2))) (.leaf true 0 1 4 5 2)) (.leaf true 0 1 3 5 2))
            (.leaf true 0 1 2 5 3)))))
        (.leaf true 0 1 7 5 2)))
      (.leaf true 0 1 6 5 2)))
    (.node 1 2
     (.node 2 6
      (.node 2 7
       (.node 1 8
        (.leaf false 0 6 2 1 8)
        (.node 2 8
         (.node 3 8
          (.node 3 6
           (.node 3 7
            (.node 4 8
             (.node 3 4 (.leaf false 0 6 3 4 8) (.leaf true 0 1 5 3 4))
             (.node 1 3 (.node 1 6 (.leaf false 0 6 1 2 7) (.node 6 8 (.leaf false 0 6 8 2 7) (.leaf true 0 1 6 8 4))) (.leaf true 0 1 3 5 2)))
            (.node 4 7
             (.node 3 4 (.leaf false 0 6 3 4 7) (.leaf true 0 1 5 3 4))
             (.node 1 3 (.node 1 7 (.leaf false 0 6 2 1 7) (.node 7 8 (.leaf false 0 6 2 7 8) (.leaf true 0 1 8 7 3))) (.leaf true 0 1 3 5 2))))
           (.node 4 6
            (.node 4 7
             (.node 4 8 (.node 1 6 (.leaf false 0 6 1 2 7) (.node 3 4 (.leaf false 0 6 4 3 8) (.leaf true 0 1 5 3 4))) (.node 3 4 (.leaf false 0 6 4 3 8) (.leaf true 0 1 5 3 4)))
             (.node 3 7 (.node 3 4 (.leaf false 0 6 4 3 7) (.leaf true 0 1 5 3 4)) (.node 1 7 (.leaf false 0 6 2 1 7) (.node 3 4 (.leaf false 0 6 4 3 8) (.leaf true 0 1 5 3 4)))))
            (.node 1 3
             (.node 1 6
              (.leaf false 0 6 1 2 7)
              (.node 3 7 (.node 6 8 (.leaf false 0 6 8 2 7) (.leaf true 0 1 8 6 3)) (.node 1 7 (.leaf false 0 6 2 1 7) (.node 5 6 (.leaf false 0 5 6 2 7) (.leaf true 0 1 5 6 3)))))
             (.leaf true 0 1 3 5 2))))
          (.node 4 8
           (.node 4 6
            (.node 4 7
             (.node 1 4 (.node 1 6 (.leaf false 0 6 1 2 7) (.node 6 8 (.leaf false 0 6 8 2 7) (.leaf true 0 1 6 8 3))) (.leaf true 0 1 4 5 2))
             (.node 1 4 (.node 1 7 (.leaf false 0 6 2 1 7) (.node 7 8 (.leaf false 0 6 2 7 8) (.leaf true 0 1 7 8 3))) (.leaf true 0 1 4 5 2)))
            (.node 1 4
             (.node 1 6 (.leaf false 0 6 1 2 7) (.node 3 4 (.node 3 6 (.leaf false 0 6 3 4 8) (.node 5 8 (.leaf false 0 5 8 2 6) (.leaf true 0 1 5 8 3))) (.leaf true 0 1 5 3 4)))
             (.leaf true 0 1 4 5 2)))
           (.node 5 8 (.leaf false 0 5 8 2 6) (.leaf true 0 1 5 8 3))))
         (.node 3 8
          (.node 2 3 (.leaf false 0 6 2 3 8) (.leaf true 0 1 5 2 3))
          (.node 4 8
           (.node 2 4 (.leaf false 0 6 2 4 8) (.leaf true 0 1 5 2 4))
           (.node 1 3
            (.node 3 4
             (.node 2 4
              (.node 1 4
               (.node 2 3 (.node 3 6 (.leaf false 0 6 3 2 7) (.node 4 6 (.leaf false 0 6 4 2 7) (.node 5 6 (.leaf false 0 5 6 2 7) (.leaf true 0 1 5 6 3)))) (.leaf true 0 1 5 2 3))
               (.leaf true 0 1 4 5 2))
              (.leaf true 0 1 5 2 4))
             (.leaf true 0 1 5 3 4))
            (.leaf true 0 1 3 5 2))))))
       (.node 1 7
        (.leaf false 0 6 2 1 7)
        (.node 3 7
         (.node 2 3 (.leaf false 0 6 2 3 7) (.leaf true 0 1 5 2 3))
         (.node 4 7
          (.node 2 4 (.leaf false 0 6 2 4 7) (.leaf true 0 1 5 2 4))
          (.node 1 3
           (.node 3 4
            (.node 2 4
             (.node 1 4
              (.node 2 3
               (.node 3 8
                (.leaf false 0 6 2 3 8)
                (.node 5 8
                 (.node 7 8 (.node 5 7 (.node 4 6 (.leaf false 1 2 6 4 3) (.node 5 6 (.leaf false 0 6 5 7 8) (.leaf true 0 1 5 6 4))) (.leaf true 0 1 5 7 2)) (.leaf true 0 1 7 8 3))
                 (.leaf true 0 1 5 8 3)))
               (.leaf true 0 1 5 2 3))
              (.leaf true 0 1 4 5 2))
             (.leaf true 0 1 5 2 4))
            (.leaf true 0 1 5 3 4))
           (.leaf true 0 1 3 5 2))))))
      (.node 1 6
       (.node 3 6
        (.node 3 7
         (.node 3 8
          (.node 1 7
           (.node 1 8
            (.node 4 6
             (.node 3 4 (.leaf false 0 6 4 3 7) (.leaf true 0 1 5 3 4))
             (.node 2 3 (.node 2 7 (.leaf false 0 6 1 2 7) (.node 6 7 (.leaf false 0 6 7 1 8) (.leaf true 0 2 7 6 4))) (.leaf true 0 1 5 2 3)))
            (.node 2 8
             (.leaf false 0 6 1 2 8)
             (.node 4 8 (.node 1 4 (.leaf false 0 6 1 4 8) (.leaf true 0 1 4 5 2)) (.node 2 3 (.node 6 8 (.leaf false 0 6 8 3 7) (.leaf true 0 1 8 6 2)) (.leaf true 0 1 5 2 3)))))
           (.node 2 7 (.leaf false 0 6 1 2 7) (.node 4 7 (.node 1 4 (.leaf false 0 6 1 4 7) (.leaf true 0 1 4 5 2)) (.node 5 7 (.leaf false 0 5 7 3 6) (.leaf true 0 1 5 7 2)))))
          (.node 1 8
           (.node 4 8
            (.node 3 4 (.leaf false 0 6 3 4 8) (.leaf true 0 1 5 3 4))
            (.node 2 3
             (.node 2 8
              (.leaf false 0 6 1 2 8)
              (.node 7 8
               (.leaf false 0 6 1 8 7)
               (.node 1 7
                (.node 4 6
                 (.node 2 4 (.node 4 7 (.node 1 3 (.leaf false 0 6 1 3 7) (.leaf true 0 1 3 5 2)) (.leaf true 0 2 8 7 4)) (.leaf true 0 1 5 2 4))
                 (.node 5 6 (.leaf false 0 5 6 1 7) (.leaf true 0 1 5 6 2)))
                (.leaf true 0 1 7 8 2))))
             (.leaf true 0 1 5 2 3)))
           (.node 2 8
            (.leaf false 0 6 1 2 8)
            (.node 4 8
             (.node 3 4 (.leaf false 0 6 3 4 8) (.leaf true 0 1 5 3 4))
             (.node 2 3 (.node 1 4 (.node 3 4 (.node 2 4 (.leaf false 1 2 4 3 6) (.leaf true 0 1 5 2 4)) (.leaf true 0 1 5 3 4)) (.leaf true 0 1 4 5 2)) (.leaf true 0 1 5 2 3))))))
         (.node 4 7
          (.node 4 8
           (.node 1 7
            (.node 4 6
             (.node 1 8
              (.node 2 7 (.leaf false 0 6 1 2 7) (.node 3 4 (.leaf false 0 6 3 4 7) (.leaf true 0 1 5 3 4)))
              (.node 2 8
               (.leaf false 0 6 1 2 8)
               (.node 3 8
                (.node 1 3 (.leaf false 0 6 1 3 8) (.leaf true 0 1 3 5 2))
                (.node 2 4 (.node 2 3 (.node 2 7 (.leaf false 0 6 1 2 7) (.node 7 8 (.leaf false 0 6 1 7 8) (.leaf true 0 1 8 7 2))) (.leaf true 0 1 5 2 3)) (.leaf true 0 1 5 2 4)))))
             (.node 3 4 (.leaf false 0 6 3 4 7) (.leaf true 0 1 5 3 4)))
            (.node 2 7 (.leaf false 0 6 1 2 7) (.node 1 4 (.leaf false 0 6 1 4 7) (.leaf true 0 1 4 5 2))))
           (.node 3 8
            (.node 3 4 (.leaf false 0 6 3 4 7) (.leaf true 0 1 5 3 4))
            (.node 2 8 (.leaf false 0 6 1 2 8) (.node 1 8 (.node 3 4 (.leaf false 0 6 3 4 7) (.leaf true 0 1 5 3 4)) (.node 3 4 (.leaf false 0 6 3 4 7) (.leaf true 0 1 5 3 4))))))
          (.node 2 3
           (.node 2 7
            (.leaf false 0 6 1 2 7)
            (.node 1 7
             (.node 2 8 (.leaf false 0 6 1 2 8) (.node 3 8 (.node 7 8 (.leaf false 0 6 1 7 8) (.leaf true 0 2 8 7 3)) (.node 5 7 (.leaf false 0 5 7 1 6) (.leaf true 0 1 5 7 2))))
             (.node 3 4 (.node 1 4 (.node 2 4 (.leaf false 1 2 4 3 6) (.leaf true 0 1 5 2 4)) (.leaf true 0 1 4 5 2)) (.leaf true 0 1 5 3 4))))
           (.leaf true 0 1 5 2 3))))
        (.node 4 6
         (.node 2 4
          (.node 2 7
           (.leaf false 0 6 1 2 7)
           (.node 4 7
            (.node 1 7
             (.node 4 8
              (.node 1 8 (.node 6 7 (.leaf false 0 6 7 1 8) (.leaf true 0 2 7 6 3)) (.node 2 8 (.leaf false 0 6 1 2 8) (.node 6 8 (.leaf false 0 6 8 4 7) (.leaf true 0 1 8 6 2))))
              (.node 2 8
               (.leaf false 0 6 1 2 8)
               (.node 1 8
                (.node 6 8 (.leaf false 0 6 8 1 7) (.leaf true 0 2 6 8 4))
                (.node 1 3 (.node 3 4 (.node 3 8 (.leaf false 0 6 1 3 8) (.node 5 6 (.leaf false 0 5 6 1 7) (.leaf true 0 1 5 6 2))) (.leaf true 0 1 5 3 4)) (.leaf true 0 1 3 5 2)))))
             (.node 1 3 (.node 3 7 (.leaf false 0 6 1 3 7) (.node 2 8 (.leaf false 0 6 1 2 8) (.node 7 8 (.leaf false 0 6 4 7 8) (.leaf true 0 1 7 8 2)))) (.leaf true 0 1 3 5 2)))
            (.node 1 7
             (.node 3 4 (.node 3 7 (.leaf false 0 6 4 3 7) (.node 2 8 (.leaf false 0 6 1 2 8) (.node 7 8 (.leaf false 0 6 1 7 8) (.leaf true 0 2 8 7 3)))) (.leaf true 0 1 5 3 4))
             (.node 1 3 (.node 3 4 (.node 3 7 (.leaf false 0 6 1 3 7) (.node 2 3 (.leaf false 1 2 3 4 6) (.leaf true 0 1 5 2 3))) (.leaf true 0 1 5 3 4)) (.leaf true 0 1 3 5 2)))))
          (.leaf true 0 1 5 2 4))
         (.node 5 6
          (.node 1 3
           (.node 2 7
            (.leaf false 0 6 1 2 7)
            (.node 5 7
             (.node 5 8 (.node 6 7 (.leaf false 0 6 7 5 8) (.leaf true 0 2 7 6 3)) (.node 6 8 (.leaf false 0 7 5 6 8) (.node 3 8 (.leaf false 0 6 1 3 8) (.leaf true 0 1 5 8 3))))
             (.leaf true 0 1 5 7 2)))
           (.leaf true 0 1 3 5 2))
          (.leaf true 0 1 5 6 2))))
       (.node 3 6
        (.node 1 3
         (.node 4 6
          (.node 4 7
           (.node 4 8
            (.node 3 7
             (.node 3 8
              (.node 1 4
               (.node 1 7
                (.leaf false 0 6 3 1 7)
                (.node 2 7
                 (.node 1 8 (.leaf false 0 6 3 1 8) (.node 2 8 (.node 2 3 (.leaf false 0 6 3 2 7) (.leaf true 0 1 5 2 3)) (.node 6 7 (.leaf false 0 6 7 3 8) (.leaf true 0 1 7 6 2))))
                 (.node 1 8 (.leaf false 0 6 3 1 8) (.node 2 8 (.node 6 8 (.leaf false 0 6 8 3 7) (.leaf true 0 1 8 6 2)) (.node 5 6 (.leaf false 0 5 6 3 7) (.leaf true 0 1 5 6 2))))))
               (.leaf true 0 1 4 5 2))
              (.node 1 8
               (.leaf false 0 6 3 1 8)
               (.node 2 8 (.node 2 3 (.leaf false 0 6 3 2 8) (.leaf true 0 1 5 2 3)) (.node 1 4 (.node 6 8 (.leaf false 0 6 8 4 7) (.leaf true 0 1 6 8 2)) (.leaf true 0 1 4 5 2)))))
             (.node 1 7 (.leaf false 0 6 3 1 7) (.node 2 7 (.node 2 3 (.leaf false 0 6 3 2 7) (.leaf true 0 1 5 2 3)) (.node 5 7 (.leaf false 0 5 7 4 6) (.leaf true 0 1 5 7 2)))))
            (.node 3 8
             (.node 1 4
              (.node 1 8
               (.leaf false 0 6 3 1 8)
               (.node 2 8
                (.node 2 4 (.leaf false 0 6 4 2 8) (.leaf true 0 1 5 2 4))
                (.node 7 8 (.leaf false 0 6 3 8 7) (.node 3 7 (.node 5 6 (.leaf false 0 5 6 3 7) (.leaf true 0 1 5 6 2)) (.leaf true 0 1 8 7 3)))))
              (.leaf true 0 1 4 5 2))
             (.node 6 8 (.leaf false 0 7 4 6 8) (.leaf true 0 1 6 8 3))))
           (.node 2 4 (.leaf false 1 2 4 6 3) (.leaf true 0 1 5 2 4)))
          (.node 3 4
           (.node 2 4
            (.node 4 7
             (.leaf false 0 6 3 4 7)
             (.node 2 7
              (.node 3 7 (.node 1 8 (.leaf false 0 6 3 1 8) (.node 6 8 (.leaf false 0 7 3 6 8) (.leaf true 0 1 8 6 2))) (.node 6 7 (.leaf false 1 2 7 6 3) (.leaf true 0 1 6 7 3)))
              (.node 5 6
               (.node 5 7
                (.node 6 7
                 (.node 5 8 (.leaf false 0 6 7 5 8) (.node 1 4 (.node 2 3 (.node 1 8 (.leaf false 0 6 3 1 8) (.leaf true 0 1 8 5 2)) (.leaf true 0 1 5 2 3)) (.leaf true 0 1 4 5 2)))
                 (.leaf true 0 1 6 7 2))
                (.leaf true 0 1 5 7 2))
               (.leaf true 0 1 5 6 2))))
            (.leaf true 0 1 5 2 4))
           (.leaf true 0 1 5 3 4)))
         (.leaf true 0 1 3 5 2))
        (.node 4 6
         (.node 2 4
          (.node 3 4
           (.node 1 3
            (.node 2 7
             (.leaf false 0 6 4 2 7)
             (.node 1 7
              (.node 4 7 (.node 3 8 (.leaf false 0 6 4 3 8) (.node 6 8 (.leaf false 0 7 4 6 8) (.leaf true 0 1 6 8 3))) (.node 6 7 (.leaf false 1 2 4 6 7) (.leaf true 0 1 6 7 2)))
              (.node 5 6
               (.node 5 7
                (.node 6 7
                 (.node 5 8 (.leaf false 0 6 7 5 8) (.node 2 3 (.node 1 4 (.node 3 8 (.leaf false 0 6 4 3 8) (.leaf true 0 1 5 8 3)) (.leaf true 0 1 4 5 2)) (.leaf true 0 1 5 2 3)))
                 (.leaf true 0 1 6 7 2))
                (.leaf true 0 1 5 7 2))
               (.leaf true 0 1 5 6 2))))
            (.leaf true 0 1 3 5 2))
           (.leaf true 0 1 5 3 4))
          (.leaf true 0 1 5 2 4))
         (.node 3 4
          (.node 1 3
           (.node 2 4
            (.node 1 4
             (.node 2 3
              (.node 5 6
               (.node 5 7
                (.node 5 8
                 (.node 6 7 (.leaf false 0 6 7 5 8) (.node 2 7 (.node 3 7 (.leaf false 1 2 7 3 4) (.leaf true 0 1 6 7 3)) (.leaf true 0 1 6 7 2)))
                 (.node 2 8 (.node 3 8 (.leaf false 1 2 8 3 4) (.leaf true 0 1 5 8 3)) (.leaf true 0 1 5 8 2)))
                (.node 2 7 (.node 3 7 (.leaf false 1 2 7 3 4) (.leaf true 0 1 5 7 3)) (.leaf true 0 1 5 7 2)))
               (.leaf true 0 1 5 6 2))
              (.leaf true 0 1 5 2 3))
             (.leaf true 0 1 4 5 2))
            (.leaf true 0 1 5 2 4))
           (.leaf true 0 1 3 5 2))
          (.leaf true 0 1 5 3 4))))))
     (.leaf true 0 1 2 5 3))))))

set_option maxHeartbeats 16000000 in
theorem valid4 : check tree4 blue4 red4 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
def tree5 : Tree :=
  (.node 1 2
 (.node 3 4
  (.node 5 6
   (.node 5 7
    (.node 2 8
     (.node 3 8
      (.node 2 6
       (.node 3 7
        (.node 5 8
         (.node 2 7
          (.node 3 6
           (.node 2 3
            (.leaf false 2 3 6 5 7)
            (.node 1 3
             (.node 2 4
              (.node 2 5
               (.leaf false 1 2 5 6 3)
               (.node 4 5
                (.node 1 5
                 (.node 6 7
                  (.leaf false 1 2 6 7 3)
                  (.node 4 8 (.leaf false 1 2 4 8 3) (.node 6 8 (.leaf false 1 2 6 8 3) (.node 4 7 (.leaf false 1 2 4 7 3) (.node 1 6 (.leaf false 1 2 4 3 6) (.leaf true 0 1 6 7 4))))))
                 (.leaf true 0 1 5 2 3))
                (.leaf true 0 3 2 5 4)))
              (.node 1 5
               (.node 1 6
                (.leaf false 1 2 7 3 6)
                (.node 1 7 (.leaf false 1 2 6 3 7) (.node 6 8 (.leaf false 1 2 6 8 3) (.node 7 8 (.leaf false 1 2 7 8 3) (.node 4 8 (.leaf false 1 2 8 4 3) (.leaf true 0 1 6 8 4))))))
               (.node 2 5 (.leaf false 1 2 5 6 3) (.leaf true 0 1 5 2 3))))
             (.node 2 4
              (.node 4 5
               (.node 4 6
                (.leaf false 2 4 6 3 7)
                (.node 4 7 (.leaf false 2 4 7 3 6) (.node 6 8 (.leaf false 2 4 3 6 8) (.node 7 8 (.leaf false 2 4 3 7 8) (.node 1 8 (.leaf false 1 2 4 3 8) (.leaf true 0 1 8 6 4))))))
               (.node 3 5 (.leaf false 2 4 3 5 6) (.leaf true 0 1 3 5 4)))
              (.leaf true 0 1 3 2 4))))
           (.node 4 6
            (.leaf false 2 6 4 3 7)
            (.node 1 3 (.node 1 5 (.node 2 3 (.leaf false 1 2 3 7 5) (.leaf true 0 2 3 6 4)) (.node 1 6 (.leaf false 1 2 7 5 6) (.leaf true 0 3 6 1 5))) (.leaf true 0 1 3 6 4))))
          (.node 1 7 (.leaf false 1 2 6 5 7) (.node 2 3 (.leaf false 2 3 7 5 6) (.leaf true 0 1 7 2 3))))
         (.node 4 6
          (.leaf false 2 6 4 3 8)
          (.node 3 6
           (.node 1 7
            (.leaf false 1 2 6 3 7)
            (.node 2 7
             (.node 4 5
              (.node 4 8
               (.leaf false 2 6 3 4 8)
               (.node 1 5
                (.node 1 8
                 (.leaf false 1 2 6 3 8)
                 (.node 1 3 (.node 1 6 (.leaf false 1 2 7 3 6) (.node 4 7 (.leaf false 1 2 7 4 3) (.node 6 8 (.leaf false 1 2 6 8 3) (.leaf true 0 1 6 8 4)))) (.leaf true 0 3 1 8 4)))
                (.leaf true 0 1 5 8 4)))
              (.node 1 5 (.node 1 8 (.leaf false 1 2 6 3 8) (.leaf true 0 1 8 5 4)) (.node 6 8 (.leaf false 2 6 8 3 7) (.leaf true 0 4 6 8 5))))
             (.node 7 8 (.leaf false 2 6 3 7 8) (.leaf true 0 1 7 8 5))))
           (.node 6 8 (.leaf false 3 7 5 6 8) (.leaf true 0 3 6 8 5)))))
        (.node 4 7
         (.node 3 5 (.leaf false 2 6 5 3 8) (.node 5 8 (.leaf false 3 4 7 5 8) (.node 7 8 (.leaf false 2 6 5 7 8) (.leaf true 0 3 7 8 5))))
         (.node 3 5 (.leaf false 2 6 5 3 8) (.leaf true 0 4 7 3 5))))
       (.node 1 6
        (.node 2 5
         (.node 3 7
          (.leaf false 2 5 7 3 8)
          (.node 4 7
           (.node 3 6
            (.leaf false 1 2 8 3 6)
            (.node 4 6
             (.node 6 8
              (.node 2 7
               (.leaf false 1 2 7 4 6)
               (.node 1 7
                (.node 2 4
                 (.node 5 8 (.leaf false 1 2 5 8 6) (.node 7 8 (.node 1 8 (.leaf false 1 2 4 3 8) (.node 4 5 (.leaf false 1 2 4 5 6) (.leaf true 0 1 8 5 4))) (.leaf true 0 2 7 8 5)))
                 (.leaf true 0 3 6 2 4))
                (.node 2 4 (.node 3 5 (.node 1 3 (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 2 7 1 4)) (.leaf true 0 1 3 6 2)) (.leaf true 0 1 7 3 5)) (.leaf true 0 1 7 2 4))))
              (.node 7 8
               (.node 1 8 (.leaf false 1 2 5 7 8) (.leaf true 0 1 8 6 2))
               (.node 2 7
                (.leaf false 1 2 7 4 6)
                (.node 1 7
                 (.node 2 4 (.node 5 8 (.leaf false 1 2 8 5 6) (.leaf true 0 2 6 8 5)) (.leaf true 0 3 6 2 4))
                 (.node 1 3 (.node 2 4 (.node 5 8 (.leaf false 1 2 5 8 3) (.leaf true 0 1 7 8 5)) (.leaf true 0 1 7 2 4)) (.leaf true 0 1 3 6 2))))))
             (.node 1 4 (.leaf false 1 2 5 7 4) (.leaf true 0 1 4 6 2))))
           (.node 3 6
            (.leaf false 1 2 8 3 6)
            (.node 4 6
             (.node 2 4
              (.node 6 8
               (.node 3 5 (.node 1 3 (.node 4 5 (.leaf false 1 2 4 5 3) (.leaf true 0 3 7 4 5)) (.leaf true 0 1 3 6 2)) (.leaf true 0 2 6 3 5))
               (.node 3 5 (.node 1 3 (.node 4 8 (.leaf false 1 2 4 8 3) (.leaf true 0 2 6 8 4)) (.leaf true 0 1 3 6 2)) (.leaf true 0 2 6 3 5)))
              (.leaf true 0 2 4 7 3))
             (.node 1 3
              (.node 3 5
               (.node 6 8
                (.node 2 7 (.leaf false 1 2 7 5 3) (.node 2 4 (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 6 2)) (.leaf true 0 2 4 6 3)))
                (.node 7 8
                 (.node 1 7
                  (.node 2 7 (.leaf false 1 2 7 5 3) (.node 2 4 (.node 4 8 (.leaf false 1 2 4 8 3) (.leaf true 0 2 6 8 4)) (.leaf true 0 2 4 6 3)))
                  (.node 1 8 (.leaf false 1 2 5 3 8) (.leaf true 0 1 8 6 2)))
                 (.node 2 4 (.node 1 8 (.leaf false 1 2 4 3 8) (.leaf true 0 1 8 6 2)) (.leaf true 0 2 4 6 3))))
               (.leaf true 0 2 6 3 5))
              (.leaf true 0 1 3 6 2))))))
         (.node 2 7
          (.leaf false 1 2 7 5 6)
          (.node 1 7
           (.node 5 8
            (.leaf false 1 2 8 5 6)
            (.node 6 8
             (.node 7 8
              (.node 3 5
               (.node 4 6
                (.node 4 7 (.node 1 5 (.leaf false 1 2 8 3 5) (.node 1 3 (.node 4 8 (.leaf false 1 2 8 4 3) (.leaf true 0 1 5 8 4)) (.leaf true 0 2 5 1 3))) (.leaf true 0 4 7 2 5))
                (.leaf true 0 4 6 2 5))
               (.node 3 6 (.leaf false 1 2 8 3 6) (.leaf true 0 2 6 3 5)))
              (.leaf true 0 2 7 8 5))
             (.leaf true 0 2 6 8 5)))
           (.leaf true 0 1 7 2 5))))
        (.node 2 5
         (.node 4 7
          (.node 2 4
           (.node 3 5
            (.node 7 8
             (.node 2 7
              (.leaf false 2 4 3 5 7)
              (.node 1 7
               (.node 1 3 (.node 1 5 (.leaf false 1 2 4 3 5) (.leaf true 0 2 6 1 5)) (.leaf true 0 2 6 1 3))
               (.node 4 6
                (.node 3 6 (.leaf false 2 4 3 6 5) (.node 3 7 (.leaf false 2 4 3 7 5) (.node 1 3 (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 2 6 1 4)) (.leaf true 0 1 3 6 2))))
                (.node 1 3 (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 6 2)) (.leaf true 0 2 6 1 3)))))
             (.node 2 7
              (.leaf false 2 4 3 5 7)
              (.node 1 7
               (.node 1 8 (.leaf false 1 2 4 3 8) (.leaf true 0 1 8 7 2))
               (.node 6 8
                (.node 4 6
                 (.node 3 7 (.leaf false 2 4 3 7 5) (.node 3 6 (.leaf false 2 4 3 6 5) (.node 1 3 (.node 1 8 (.leaf false 1 2 4 3 8) (.leaf true 0 1 8 7 2)) (.leaf true 0 1 3 6 2))))
                 (.node 4 8 (.leaf false 2 4 8 3 5) (.leaf true 0 1 7 8 4)))
                (.node 4 8 (.leaf false 2 4 8 3 5) (.leaf true 0 1 6 8 4))))))
            (.node 3 6 (.leaf false 2 4 3 6 5) (.leaf true 0 1 6 3 5)))
           (.leaf true 0 1 6 2 4))
          (.node 3 7
           (.leaf false 2 5 7 3 8)
           (.node 1 3
            (.node 1 7
             (.node 3 6 (.leaf false 1 2 5 6 3) (.node 3 5 (.node 2 4 (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 7 3)) (.leaf true 0 1 6 2 4)) (.leaf true 0 1 6 3 5)))
             (.node 2 4
              (.node 4 6
               (.node 1 5 (.leaf false 1 2 4 6 5) (.leaf true 0 2 6 1 5))
               (.node 3 6 (.leaf false 1 2 5 6 3) (.node 3 5 (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 6 2)) (.leaf true 0 1 6 3 5))))
              (.leaf true 0 1 6 2 4)))
            (.leaf true 0 1 3 7 4))))
         (.leaf true 0 1 6 2 5))))
      (.node 4 8
       (.node 5 8
        (.node 1 6
         (.leaf false 1 2 8 5 6)
         (.node 2 6
          (.node 4 6
           (.node 2 7
            (.node 4 7
             (.node 6 8 (.leaf false 2 6 8 4 7) (.leaf true 0 1 6 8 3))
             (.node 3 7
              (.leaf false 2 6 4 3 7)
              (.node 1 4
               (.node 1 7
                (.leaf false 1 2 6 5 7)
                (.node 1 5 (.node 1 8 (.leaf false 1 2 6 4 8) (.node 3 6 (.leaf false 1 2 6 3 4) (.node 6 7 (.leaf false 1 2 6 7 5) (.leaf true 0 1 6 7 3)))) (.leaf true 0 3 7 1 5)))
               (.leaf true 0 1 4 7 3))))
            (.node 1 7
             (.leaf false 1 2 6 5 7)
             (.node 2 3
              (.node 3 7
               (.leaf false 2 3 7 5 6)
               (.node 3 5 (.node 3 6 (.leaf false 2 3 6 4 8) (.node 1 8 (.leaf false 1 2 3 4 8) (.node 6 7 (.leaf false 2 3 5 7 6) (.leaf true 0 1 6 7 2)))) (.leaf true 0 1 7 3 5)))
              (.leaf true 0 1 7 2 3))))
           (.node 3 6
            (.leaf false 2 6 3 4 8)
            (.node 1 7
             (.leaf false 1 2 6 5 7)
             (.node 4 7
              (.node 2 7
               (.node 1 5 (.node 1 8 (.leaf false 1 2 6 5 8) (.node 1 4 (.node 6 7 (.leaf false 1 2 6 7 4) (.leaf true 0 1 7 6 3)) (.leaf true 0 1 4 6 3))) (.leaf true 0 3 6 1 5))
               (.node 6 7 (.leaf false 2 6 7 4 8) (.leaf true 0 1 6 7 2)))
              (.node 3 7
               (.leaf false 3 4 8 5 7)
               (.node 1 4
                (.node 1 5
                 (.node 2 7
                  (.node 6 8 (.leaf false 1 2 6 8 4) (.leaf true 0 1 6 8 3))
                  (.node 2 3 (.node 3 5 (.node 1 8 (.leaf false 1 2 3 4 8) (.node 6 8 (.leaf false 1 2 6 8 4) (.leaf true 0 1 6 8 3))) (.leaf true 0 1 6 3 5)) (.leaf true 0 1 6 3 2)))
                 (.leaf true 0 3 6 1 5))
                (.leaf true 0 1 4 6 3)))))))
          (.node 2 3
           (.node 3 6
            (.leaf false 2 3 6 5 8)
            (.node 3 7
             (.leaf false 2 3 7 5 8)
             (.node 1 7
              (.leaf false 1 2 8 5 7)
              (.node 2 7
               (.node 4 7
                (.node 3 5 (.node 1 8 (.leaf false 1 2 3 4 8) (.node 6 7 (.leaf false 2 3 5 6 7) (.leaf true 0 1 6 7 3))) (.leaf true 0 1 6 3 5))
                (.node 4 6
                 (.node 6 7 (.leaf false 2 3 4 6 7) (.leaf true 0 1 6 7 3))
                 (.node 1 4 (.node 3 5 (.node 1 8 (.leaf false 1 2 3 4 8) (.node 6 8 (.leaf false 2 3 5 6 8) (.leaf true 0 1 6 8 3))) (.leaf true 0 1 6 3 5)) (.leaf true 0 1 4 6 2))))
               (.node 1 4 (.node 3 5 (.node 1 3 (.leaf false 1 2 8 4 3) (.leaf true 0 1 3 6 2)) (.leaf true 0 1 6 3 5)) (.leaf true 0 2 6 1 4))))))
           (.leaf true 0 1 6 2 3))))
        (.node 6 8
         (.node 7 8
          (.node 2 5
           (.node 4 5
            (.node 1 6
             (.node 1 7
              (.node 1 4
               (.node 4 6
                (.leaf false 1 2 5 4 6)
                (.node 4 7
                 (.leaf false 1 2 5 4 7)
                 (.node 2 6
                  (.leaf false 1 2 6 5 4)
                  (.node 2 7
                   (.leaf false 1 2 7 5 4)
                   (.node 3 6
                    (.node 1 3 (.leaf false 1 2 5 4 3) (.leaf true 0 1 3 8 5))
                    (.node 3 7 (.node 6 7 (.leaf false 1 2 5 6 7) (.leaf true 0 2 6 7 4)) (.node 2 4 (.leaf false 1 2 4 5 6) (.leaf true 0 2 4 6 3))))))))
               (.node 1 8 (.leaf false 1 2 5 4 8) (.leaf true 0 3 8 1 4)))
              (.node 2 7 (.leaf false 1 2 7 5 6) (.node 1 4 (.node 1 5 (.leaf false 1 2 8 4 5) (.leaf true 0 1 5 8 3)) (.leaf true 0 2 7 1 4))))
             (.node 3 6
              (.node 2 6
               (.leaf false 2 5 4 3 6)
               (.node 2 3
                (.node 3 7
                 (.node 2 7
                  (.leaf false 2 3 4 5 7)
                  (.node 1 7
                   (.node 4 7 (.leaf false 1 2 3 4 7) (.node 1 4 (.node 4 6 (.leaf false 1 2 3 6 4) (.node 1 3 (.leaf false 1 2 5 4 3) (.leaf true 0 1 3 8 5))) (.leaf true 0 1 4 7 2)))
                   (.node 4 6 (.leaf false 2 3 4 6 5) (.node 4 7 (.leaf false 2 3 4 7 5) (.node 2 4 (.leaf false 2 3 6 5 4) (.leaf true 0 1 6 2 4))))))
                 (.node 6 7 (.leaf false 2 3 6 7 5) (.leaf true 0 1 6 7 3)))
                (.leaf true 0 1 6 2 3)))
              (.node 1 8
               (.leaf false 1 2 5 4 8)
               (.node 3 7
                (.node 2 3 (.node 3 5 (.leaf false 2 3 5 4 8) (.leaf true 0 1 6 3 5)) (.leaf true 0 1 6 3 2))
                (.node 1 7
                 (.node 1 4 (.node 2 6 (.leaf false 1 2 6 5 4) (.node 1 5 (.leaf false 1 2 8 4 5) (.leaf true 0 1 5 8 3))) (.leaf true 0 3 6 1 4))
                 (.node 2 6
                  (.leaf false 2 5 4 8 6)
                  (.node 2 7 (.leaf false 2 5 4 8 7) (.node 2 3 (.node 1 4 (.node 3 5 (.leaf false 1 2 3 5 4) (.leaf true 0 1 6 3 5)) (.leaf true 0 2 6 1 4)) (.leaf true 0 1 6 2 3)))))))))
            (.leaf true 0 3 8 5 4))
           (.leaf true 0 2 5 8 3))
          (.node 2 7 (.leaf false 2 7 5 6 8) (.leaf true 0 2 7 8 3)))
         (.node 2 6 (.node 4 6 (.node 7 8 (.leaf false 2 6 5 7 8) (.node 1 7 (.leaf false 1 2 6 5 7) (.leaf true 0 1 7 8 3))) (.leaf true 0 3 8 6 4)) (.leaf true 0 2 6 8 3))))
       (.node 2 3
        (.node 1 4
         (.node 3 6
          (.node 3 7
           (.node 1 5
            (.leaf false 1 2 3 6 5)
            (.node 4 5
             (.node 1 6
              (.node 1 7
               (.node 2 5 (.node 2 4 (.leaf false 1 2 4 3 6) (.leaf true 0 2 4 8 3)) (.node 5 8 (.leaf false 1 2 8 5 4) (.leaf true 0 1 5 8 3)))
               (.node 2 5 (.node 4 7 (.leaf false 1 2 3 7 4) (.leaf true 0 4 7 1 5)) (.node 5 8 (.leaf false 1 2 8 5 4) (.leaf true 0 1 5 8 3))))
              (.node 5 8 (.leaf false 1 2 8 5 4) (.leaf true 0 1 5 8 3)))
             (.leaf true 0 3 8 4 5)))
           (.node 4 7
            (.leaf false 3 4 7 5 6)
            (.node 4 5
             (.node 1 7
              (.node 5 8 (.leaf false 1 2 8 5 4) (.node 2 5 (.node 1 3 (.leaf false 1 2 5 4 3) (.leaf true 0 1 3 7 4)) (.leaf true 0 2 5 8 3)))
              (.node 1 6
               (.node 5 8 (.leaf false 1 2 8 5 4) (.node 1 5 (.leaf false 1 2 3 4 5) (.leaf true 0 1 5 8 3)))
               (.node 6 8 (.node 1 8 (.leaf false 1 2 3 6 8) (.node 1 5 (.leaf false 1 2 3 4 5) (.leaf true 0 3 7 1 5))) (.leaf true 0 1 6 8 3))))
             (.leaf true 0 3 7 4 5))))
          (.node 4 6
           (.node 3 5
            (.node 1 7
             (.leaf false 1 2 3 5 7)
             (.node 4 7
              (.node 2 7
               (.node 1 5
                (.node 2 6
                 (.node 1 6 (.leaf false 1 2 3 4 6) (.node 3 7 (.leaf false 1 2 3 7 4) (.node 1 8 (.leaf false 1 4 3 2 8) (.node 6 7 (.leaf false 1 2 6 7 4) (.leaf true 0 1 6 7 3)))))
                 (.node 6 8 (.leaf false 1 2 8 6 4) (.leaf true 0 2 6 8 3)))
                (.node 5 8 (.node 1 8 (.leaf false 1 2 3 5 8) (.leaf true 0 3 8 1 5)) (.leaf true 0 1 5 8 3)))
               (.node 7 8 (.leaf false 1 2 8 7 4) (.leaf true 0 1 7 8 3)))
              (.node 3 7 (.leaf false 3 4 6 5 7) (.node 1 8 (.leaf false 1 4 3 2 8) (.node 1 6 (.leaf false 1 2 3 4 6) (.node 6 8 (.leaf false 1 2 8 6 4) (.leaf true 0 1 6 8 3)))))))
            (.leaf true 0 4 8 3 5))
           (.node 3 5
            (.node 1 6
             (.leaf false 1 2 3 5 6)
             (.node 1 7
              (.leaf false 1 2 3 5 7)
              (.node 4 7 (.node 7 8 (.leaf false 1 2 8 7 4) (.leaf true 0 1 7 8 3)) (.node 1 8 (.leaf false 1 4 3 2 8) (.node 7 8 (.leaf false 2 3 5 7 8) (.leaf true 0 1 7 8 3))))))
            (.leaf true 0 4 6 3 5))))
         (.leaf true 0 1 4 8 3))
        (.leaf true 0 2 3 8 4))))
     (.node 1 8
      (.node 3 8
       (.node 5 8
        (.node 4 6
         (.leaf false 3 4 6 5 8)
         (.node 3 6
          (.node 1 6
           (.node 3 7
            (.node 1 7
             (.node 6 8 (.leaf false 1 6 8 3 7) (.leaf true 0 2 8 6 4))
             (.node 2 7
              (.leaf false 1 2 7 3 6)
              (.node 1 4
               (.node 4 7
                (.leaf false 1 4 7 3 6)
                (.node 4 5 (.node 4 8 (.leaf false 1 4 8 3 6) (.node 2 6 (.leaf false 1 2 6 3 4) (.node 6 7 (.leaf false 1 4 3 7 6) (.leaf true 0 1 7 6 2)))) (.leaf true 0 1 7 4 5)))
               (.leaf true 0 2 7 1 4))))
            (.node 4 7
             (.leaf false 3 4 7 5 6)
             (.node 2 3
              (.node 2 7
               (.leaf false 1 2 7 5 6)
               (.node 2 5 (.node 2 6 (.leaf false 1 2 6 3 8) (.node 4 8 (.leaf false 1 2 3 4 8) (.node 6 7 (.leaf false 1 2 5 7 6) (.leaf true 0 2 6 7 3)))) (.leaf true 0 3 7 2 5)))
              (.leaf true 0 2 3 7 4))))
           (.node 2 6
            (.leaf false 1 2 6 3 8)
            (.node 4 7
             (.leaf false 3 4 7 5 6)
             (.node 1 7
              (.node 3 7
               (.node 4 5
                (.node 4 8 (.leaf false 1 7 3 4 8) (.node 1 4 (.node 2 7 (.leaf false 1 2 7 3 4) (.node 6 7 (.leaf false 1 4 3 6 7) (.leaf true 0 1 6 7 2))) (.leaf true 0 1 4 6 2)))
                (.leaf true 0 1 6 4 5))
               (.node 6 7 (.leaf false 1 7 6 3 8) (.leaf true 0 1 6 7 3)))
              (.node 2 7
               (.leaf false 1 2 7 5 8)
               (.node 1 4
                (.node 4 5
                 (.node 3 7
                  (.node 7 8 (.leaf false 1 4 3 7 8) (.leaf true 0 1 7 8 2))
                  (.node 2 3 (.node 2 5 (.node 4 8 (.leaf false 1 2 3 4 8) (.node 6 8 (.leaf false 1 2 3 6 8) (.leaf true 0 1 6 8 2))) (.leaf true 0 1 6 2 5)) (.leaf true 0 1 6 2 3)))
                 (.leaf true 0 1 6 4 5))
                (.leaf true 0 1 4 6 2)))))))
          (.node 2 3
           (.node 2 6
            (.leaf false 1 2 6 5 8)
            (.node 2 7
             (.leaf false 1 2 7 5 8)
             (.node 4 7
              (.leaf false 3 4 7 5 8)
              (.node 3 7
               (.node 1 7
                (.node 2 5 (.node 4 8 (.leaf false 1 2 3 4 8) (.node 6 7 (.leaf false 1 2 5 6 7) (.leaf true 0 2 6 7 4))) (.leaf true 0 3 6 2 5))
                (.node 1 6
                 (.node 6 7 (.leaf false 1 2 3 7 6) (.leaf true 0 1 7 6 2))
                 (.node 1 4 (.node 2 5 (.node 4 8 (.leaf false 1 2 3 4 8) (.node 6 8 (.leaf false 1 2 5 6 8) (.leaf true 0 1 6 8 2))) (.leaf true 0 1 6 2 5)) (.leaf true 0 1 4 6 2))))
               (.node 1 4 (.node 2 5 (.node 2 4 (.leaf false 1 2 4 3 8) (.leaf true 0 2 4 6 3)) (.leaf true 0 3 6 2 5)) (.leaf true 0 1 4 6 2))))))
           (.leaf true 0 2 3 6 4))))
        (.node 6 8
         (.node 7 8
          (.node 3 5
           (.node 1 5
            (.node 4 6
             (.node 4 7
              (.node 1 4
               (.node 1 6
                (.leaf false 1 4 3 5 6)
                (.node 1 7
                 (.leaf false 1 4 3 5 7)
                 (.node 3 6
                  (.leaf false 1 4 3 6 5)
                  (.node 3 7
                   (.leaf false 1 4 3 7 5)
                   (.node 2 6
                    (.node 2 4 (.leaf false 1 2 4 3 5) (.leaf true 0 4 2 8 5))
                    (.node 2 7 (.node 6 7 (.leaf false 1 2 7 6 4) (.leaf true 0 1 6 7 3)) (.node 1 3 (.leaf false 1 3 4 6 5) (.leaf true 0 1 3 6 2))))))))
               (.node 4 8 (.leaf false 1 5 3 4 8) (.leaf true 0 1 4 8 2)))
              (.node 3 7 (.leaf false 1 5 3 7 8) (.node 1 4 (.node 4 5 (.leaf false 1 4 5 3 8) (.leaf true 0 2 8 5 4)) (.leaf true 0 1 4 7 3))))
             (.node 2 6
              (.node 3 6
               (.leaf false 1 2 6 3 5)
               (.node 2 3
                (.node 2 7
                 (.node 3 7
                  (.leaf false 1 2 3 7 5)
                  (.node 4 7
                   (.node 1 7 (.leaf false 1 2 3 4 7) (.node 1 4 (.node 1 6 (.leaf false 1 2 3 5 6) (.node 2 4 (.leaf false 1 2 4 3 5) (.leaf true 0 1 6 4 2))) (.leaf true 0 1 4 6 3)))
                   (.node 1 6 (.leaf false 1 2 3 5 6) (.node 1 7 (.leaf false 1 2 3 5 7) (.node 1 3 (.leaf false 1 2 6 5 3) (.leaf true 0 1 3 6 4))))))
                 (.node 6 7 (.leaf false 1 2 6 7 5) (.leaf true 0 2 7 6 3)))
                (.leaf true 0 2 3 6 4)))
              (.node 4 8
               (.leaf false 1 5 3 4 8)
               (.node 2 7
                (.node 2 3 (.node 2 5 (.leaf false 1 2 5 3 8) (.leaf true 0 2 5 8 4)) (.leaf true 0 3 2 6 4))
                (.node 4 7
                 (.node 1 4 (.node 3 6 (.leaf false 1 4 3 6 5) (.node 4 5 (.leaf false 1 4 5 3 8) (.leaf true 0 2 6 4 5))) (.leaf true 0 1 4 6 2))
                 (.node 3 6
                  (.leaf false 1 5 3 6 8)
                  (.node 3 7 (.leaf false 1 5 3 7 8) (.node 2 3 (.node 1 4 (.node 2 5 (.leaf false 1 2 5 3 4) (.leaf true 0 2 5 8 4)) (.leaf true 0 1 4 6 2)) (.leaf true 0 2 3 6 4)))))))))
            (.leaf true 0 1 5 8 2))
           (.leaf true 0 2 8 5 3))
          (.node 3 7 (.leaf false 3 7 5 6 8) (.leaf true 0 2 8 7 3)))
         (.node 3 6 (.node 1 6 (.node 7 8 (.leaf false 1 6 5 7 8) (.node 4 7 (.leaf false 3 4 7 5 6) (.leaf true 0 2 8 7 4))) (.leaf true 0 1 6 8 2)) (.leaf true 0 2 8 6 3))))
       (.node 4 8
        (.node 5 8
         (.node 1 3
          (.node 3 6
           (.leaf false 1 3 6 5 8)
           (.node 4 6
            (.node 2 6
             (.leaf false 1 2 6 4 3)
             (.node 1 6
              (.node 3 7 (.leaf false 1 3 7 5 6) (.node 2 7 (.leaf false 1 2 7 5 6) (.node 6 7 (.leaf false 1 6 7 5 8) (.leaf true 0 2 6 7 3))))
              (.node 3 7
               (.leaf false 1 3 7 5 8)
               (.node 2 7 (.leaf false 1 2 7 5 8) (.node 1 7 (.node 6 7 (.leaf false 1 3 4 6 7) (.leaf true 0 1 6 7 2)) (.node 7 8 (.leaf false 4 6 5 7 8) (.leaf true 0 1 7 8 2)))))))
            (.node 2 4
             (.node 2 6
              (.leaf false 1 2 6 5 8)
              (.node 2 7
               (.leaf false 1 2 7 5 8)
               (.node 3 7
                (.leaf false 1 3 7 5 8)
                (.node 4 7 (.node 6 7 (.leaf false 4 7 6 5 8) (.leaf true 0 2 6 7 3)) (.node 2 5 (.node 6 8 (.leaf false 1 2 5 6 8) (.leaf true 0 2 6 8 3)) (.leaf true 0 3 6 2 5))))))
             (.leaf true 0 2 4 6 3))))
          (.leaf true 0 1 3 8 2))
         (.node 6 8
          (.node 7 8
           (.node 4 5
            (.node 1 5
             (.node 2 6
              (.node 2 7
               (.node 2 4
                (.node 4 6
                 (.leaf false 1 2 4 6 5)
                 (.node 4 7
                  (.leaf false 1 2 4 7 5)
                  (.node 1 6
                   (.leaf false 1 2 4 5 6)
                   (.node 1 7
                    (.leaf false 1 2 4 5 7)
                    (.node 3 6
                     (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 2 3 8 5))
                     (.node 3 7 (.node 6 7 (.leaf false 1 2 6 7 5) (.leaf true 0 1 6 7 4)) (.node 1 4 (.leaf false 1 2 6 5 4) (.leaf true 0 1 4 6 3))))))))
                (.leaf true 0 3 8 2 4))
               (.node 3 7
                (.node 1 7
                 (.leaf false 1 2 6 5 7)
                 (.node 1 3 (.node 6 7 (.leaf false 1 2 6 7 3) (.node 3 6 (.node 4 6 (.leaf false 1 2 6 4 3) (.leaf true 0 1 7 6 4)) (.leaf true 0 1 7 6 3))) (.leaf true 0 1 3 8 2)))
                (.node 2 4 (.node 2 5 (.leaf false 1 2 5 4 8) (.leaf true 0 2 5 8 3)) (.leaf true 0 3 7 2 4))))
              (.node 3 6
               (.node 3 7
                (.node 1 6
                 (.leaf false 1 5 4 3 6)
                 (.node 1 3
                  (.node 1 7
                   (.leaf false 1 3 4 5 7)
                   (.node 4 7
                    (.leaf false 1 3 4 7 5)
                    (.node 4 6 (.leaf false 1 3 4 6 5) (.node 2 7 (.node 6 7 (.leaf false 1 2 7 6 3) (.leaf true 0 1 6 7 4)) (.node 1 4 (.leaf false 1 3 6 5 4) (.leaf true 0 1 4 6 2))))))
                  (.leaf true 0 1 3 8 2)))
                (.node 2 7
                 (.node 6 7 (.leaf false 1 2 7 6 5) (.leaf true 0 2 6 7 3))
                 (.node 1 3 (.node 4 7 (.leaf false 1 3 4 7 5) (.node 3 5 (.leaf false 1 3 5 4 8) (.leaf true 0 2 7 3 5))) (.leaf true 0 1 3 7 2))))
               (.node 2 7
                (.node 2 4 (.node 2 5 (.leaf false 1 2 5 4 8) (.leaf true 0 2 5 8 3)) (.leaf true 0 3 6 2 4))
                (.node 3 7
                 (.node 1 3 (.node 4 6 (.leaf false 1 3 4 6 5) (.node 3 5 (.leaf false 1 3 5 4 8) (.leaf true 0 2 6 3 5))) (.leaf true 0 1 3 6 2))
                 (.node 4 6
                  (.leaf false 1 5 4 6 8)
                  (.node 4 7 (.leaf false 1 5 4 7 8) (.node 2 4 (.node 1 3 (.node 2 5 (.leaf false 1 2 5 4 3) (.leaf true 0 2 5 8 3)) (.leaf true 0 1 3 6 2)) (.leaf true 0 2 4 6 3))))))))
             (.leaf true 0 1 5 8 2))
            (.leaf true 0 2 8 5 4))
           (.node 4 7 (.leaf false 4 7 5 6 8) (.leaf true 0 2 8 7 4)))
          (.node 4 6 (.node 1 5 (.leaf false 1 5 6 4 8) (.leaf true 0 1 5 8 2)) (.leaf true 0 2 8 6 4))))
        (.node 2 6
         (.node 2 7
          (.node 1 3 (.node 3 5 (.leaf false 1 2 6 5 3) (.leaf true 0 2 8 3 5)) (.leaf true 0 1 3 8 2))
          (.node 3 7
           (.node 2 3 (.leaf false 2 3 7 5 6) (.leaf true 0 2 3 8 4))
           (.node 4 7
            (.node 2 4 (.leaf false 2 4 7 5 6) (.leaf true 0 2 4 8 3))
            (.node 2 3
             (.node 3 5
              (.node 1 4
               (.node 4 6 (.node 2 5 (.leaf false 1 2 5 3 4) (.leaf true 0 3 7 2 5)) (.node 6 8 (.node 4 5 (.leaf false 1 2 3 5 4) (.leaf true 0 2 7 4 5)) (.leaf true 0 2 8 6 4)))
               (.leaf true 0 1 4 7 2))
              (.leaf true 0 2 7 3 5))
             (.leaf true 0 2 3 7 4)))))
         (.node 3 6
          (.node 2 5
           (.node 2 3
            (.node 1 6
             (.node 4 7
              (.leaf false 2 3 4 7 5)
              (.node 3 7
               (.node 2 7 (.leaf false 1 2 7 3 6) (.node 7 8 (.leaf false 1 2 3 7 8) (.leaf true 0 2 7 8 3)))
               (.node 2 7 (.leaf false 1 2 7 5 6) (.node 2 4 (.leaf false 1 2 4 3 6) (.leaf true 0 2 4 7 3)))))
             (.node 1 4 (.node 4 7 (.leaf false 1 2 5 7 4) (.node 6 8 (.leaf false 1 2 3 6 8) (.leaf true 0 1 6 8 2))) (.leaf true 0 1 4 8 2)))
            (.leaf true 0 2 3 8 4))
           (.leaf true 0 3 8 2 5))
          (.node 4 6
           (.node 2 4
            (.node 2 5
             (.node 1 6
              (.node 2 7
               (.leaf false 1 2 7 5 6)
               (.node 3 7 (.leaf false 2 4 3 7 5) (.node 4 7 (.node 7 8 (.leaf false 1 2 4 7 8) (.leaf true 0 2 7 8 3)) (.node 7 8 (.leaf false 1 2 5 7 8) (.leaf true 0 2 7 8 3)))))
              (.node 6 8 (.leaf false 1 2 4 6 8) (.leaf true 0 1 6 8 2)))
             (.leaf true 0 3 6 2 5))
            (.leaf true 0 2 4 8 3))
           (.node 2 3
            (.node 1 4
             (.node 2 5
              (.node 4 7
               (.leaf false 1 2 5 7 4)
               (.node 3 7 (.node 4 5 (.node 7 8 (.leaf false 1 2 3 7 8) (.leaf true 0 2 8 7 4)) (.leaf true 0 2 6 4 5)) (.node 7 8 (.leaf false 1 2 5 7 8) (.leaf true 0 2 8 7 3))))
              (.leaf true 0 3 6 2 5))
             (.leaf true 0 1 4 6 2))
            (.leaf true 0 2 3 6 4)))))))
      (.node 1 3
       (.node 2 4
        (.node 2 6
         (.node 1 5
          (.node 2 7
           (.node 3 6
            (.node 4 5
             (.node 3 7
              (.node 4 6
               (.leaf false 1 2 4 6 3)
               (.node 1 7
                (.leaf false 1 2 4 3 7)
                (.node 4 7
                 (.leaf false 1 2 4 7 3)
                 (.node 1 6
                  (.leaf false 1 2 4 3 6)
                  (.node 4 8
                   (.node 6 8
                    (.node 3 8 (.leaf false 1 2 4 8 3) (.node 7 8 (.node 5 8 (.leaf false 1 2 4 8 5) (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 8 2 3))) (.leaf true 0 1 7 8 2)))
                    (.leaf true 0 1 6 8 2))
                   (.node 6 7 (.leaf false 1 2 6 7 3) (.leaf true 0 1 6 7 4)))))))
              (.node 1 7 (.leaf false 1 2 4 5 7) (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 7 3 2))))
             (.node 4 7 (.leaf false 1 2 4 7 5) (.node 3 7 (.node 2 5 (.leaf false 1 2 5 6 3) (.leaf true 0 1 8 2 5)) (.leaf true 0 3 7 4 5))))
            (.node 4 6
             (.leaf false 1 2 4 6 5)
             (.node 4 5
              (.node 3 7
               (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 8 2 3))
               (.node 1 7
                (.leaf false 1 2 4 5 7)
                (.node 6 8
                 (.node 3 8
                  (.leaf false 1 2 6 8 3)
                  (.node 4 8
                   (.node 1 6 (.leaf false 1 2 4 5 6) (.node 4 7 (.leaf false 1 2 4 7 5) (.node 7 8 (.node 1 4 (.leaf false 1 2 6 5 4) (.leaf true 0 1 4 6 3)) (.leaf true 0 1 7 8 2))))
                   (.node 4 7 (.leaf false 1 2 4 7 5) (.node 1 6 (.leaf false 1 2 4 5 6) (.node 7 8 (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 6 3 2)) (.leaf true 0 1 7 8 2))))))
                 (.leaf true 0 1 8 6 3))))
              (.leaf true 0 3 6 4 5))))
           (.node 4 7
            (.leaf false 1 2 4 7 5)
            (.node 4 5
             (.node 3 6
              (.node 1 7
               (.leaf false 1 2 4 5 7)
               (.node 4 8
                (.node 3 8 (.leaf false 1 2 4 8 3) (.node 3 7 (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 7 2 3)) (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 7 2 3))))
                (.node 1 4 (.leaf false 1 2 6 3 4) (.leaf true 0 1 4 7 2))))
              (.node 3 7
               (.node 6 7 (.leaf false 1 2 6 7 3) (.leaf true 0 2 7 6 3))
               (.node 3 8 (.node 6 8 (.leaf false 1 2 6 8 3) (.leaf true 0 1 8 6 3)) (.node 1 7 (.leaf false 1 2 4 5 7) (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 7 2 3))))))
             (.leaf true 0 2 7 4 5))))
          (.leaf true 0 2 8 1 5))
         (.node 1 6
          (.node 4 6
           (.node 2 5
            (.node 3 7
             (.leaf false 1 2 5 7 3)
             (.node 1 7
              (.node 4 7
               (.node 3 5
                (.node 3 6
                 (.leaf false 1 2 4 3 6)
                 (.node 2 7
                  (.leaf false 1 2 7 4 3)
                  (.node 3 8
                   (.node 6 8
                    (.node 5 8 (.leaf false 1 2 5 8 3) (.node 7 8 (.node 4 8 (.leaf false 1 2 4 8 3) (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 8 2))) (.leaf true 0 1 8 7 2)))
                    (.leaf true 0 1 8 6 2))
                   (.node 6 7 (.leaf false 1 2 4 6 7) (.leaf true 0 2 6 7 3)))))
                (.node 2 3 (.leaf false 1 2 3 4 6) (.leaf true 0 1 8 2 3)))
               (.node 3 5
                (.node 2 7
                 (.leaf false 1 2 7 5 3)
                 (.node 7 8
                  (.node 4 8
                   (.leaf false 1 2 4 8 7)
                   (.node 3 8
                    (.node 3 6 (.leaf false 1 2 4 3 6) (.node 6 8 (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 7 2)) (.leaf true 0 1 8 6 2)))
                    (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 7 2))))
                  (.leaf true 0 1 8 7 2)))
                (.leaf true 0 4 7 3 5)))
              (.node 3 5
               (.node 2 7
                (.leaf false 1 2 7 5 3)
                (.node 3 8
                 (.node 4 8
                  (.leaf false 1 2 4 8 3)
                  (.node 4 7
                   (.node 7 8 (.node 3 6 (.leaf false 1 2 4 3 6) (.node 6 8 (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 8 2)) (.leaf true 0 1 8 6 2))) (.leaf true 0 1 7 8 2))
                   (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 7 2))))
                 (.node 3 6 (.leaf false 1 2 4 3 6) (.node 6 7 (.leaf false 1 2 5 7 6) (.leaf true 0 1 7 6 2)))))
               (.leaf true 0 1 7 3 5))))
            (.leaf true 0 1 8 2 5))
           (.node 2 5
            (.node 4 7
             (.node 3 6 (.leaf false 1 2 4 3 6) (.node 3 5 (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 6 2)) (.leaf true 0 2 6 3 5)))
             (.node 3 7
              (.leaf false 1 2 5 7 3)
              (.node 4 8
               (.node 7 8 (.leaf false 2 4 8 7 5) (.leaf true 0 1 8 7 3))
               (.node 3 8
                (.node 7 8
                 (.node 1 7
                  (.node 2 7 (.leaf false 1 2 7 5 6) (.node 3 6 (.leaf false 1 2 4 3 6) (.node 6 8 (.node 2 3 (.leaf false 1 2 3 8 6) (.leaf true 0 1 8 2 3)) (.leaf true 0 1 8 6 2))))
                  (.node 2 7 (.leaf false 1 2 7 5 6) (.node 6 8 (.node 2 3 (.leaf false 1 2 3 8 6) (.leaf true 0 1 7 2 3)) (.leaf true 0 1 8 6 2))))
                 (.leaf true 0 1 8 7 3))
                (.node 3 6
                 (.leaf false 1 2 4 3 6)
                 (.node 2 7
                  (.leaf false 1 2 7 5 6)
                  (.node 6 8
                   (.node 7 8
                    (.node 1 7 (.node 3 5 (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 6 2)) (.leaf true 0 1 8 3 5)) (.node 1 4 (.leaf false 1 4 2 5 6) (.leaf true 0 1 4 6 2)))
                    (.leaf true 0 1 8 7 2))
                   (.leaf true 0 1 8 6 2))))))))
            (.leaf true 0 1 8 2 5)))
          (.node 2 5
           (.node 1 7
            (.node 3 6
             (.leaf false 1 2 5 6 3)
             (.node 4 6
              (.node 3 5 (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 2 6 1 4)) (.leaf true 0 1 6 3 5))
              (.node 4 8
               (.node 3 5
                (.node 4 7 (.node 3 8 (.leaf false 1 2 4 8 3) (.node 2 3 (.leaf false 1 2 3 4 7) (.leaf true 0 1 6 2 3))) (.node 7 8 (.leaf false 1 2 4 8 7) (.leaf true 0 1 8 7 4)))
                (.leaf true 0 1 6 3 5))
               (.node 3 8
                (.node 4 7
                 (.node 3 5 (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 6 2)) (.leaf true 0 1 6 3 5))
                 (.node 6 8 (.node 3 7 (.leaf false 1 2 4 3 7) (.node 7 8 (.node 2 3 (.leaf false 1 2 3 8 7) (.leaf true 0 1 6 2 3)) (.leaf true 0 1 8 7 3))) (.leaf true 0 1 6 8 2)))
                (.node 3 5 (.node 4 7 (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 6 2)) (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 6 2))) (.leaf true 0 1 6 3 5))))))
            (.node 2 7
             (.node 3 7
              (.leaf false 1 2 5 7 3)
              (.node 3 6
               (.leaf false 1 2 5 6 3)
               (.node 3 8
                (.node 7 8 (.leaf false 1 2 7 8 3) (.leaf true 0 1 7 8 2))
                (.node 4 6
                 (.leaf false 2 4 6 5 7)
                 (.node 4 8 (.node 6 8 (.leaf false 2 4 8 6 5) (.leaf true 0 1 6 8 2)) (.node 0 6 (.node 0 7 (.leaf false 0 6 5 2 7) (.leaf true 0 1 6 3 7)) (.leaf true 0 1 7 3 6)))))))
             (.node 3 6
              (.leaf false 1 2 5 6 3)
              (.node 3 7
               (.leaf false 1 2 5 7 3)
               (.node 3 8
                (.node 6 8
                 (.node 7 8
                  (.node 4 6
                   (.node 3 5 (.node 4 7 (.node 2 3 (.leaf false 2 3 4 6 5) (.leaf true 0 1 6 2 3)) (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 7 2))) (.leaf true 0 1 6 3 5))
                   (.node 4 7 (.node 3 5 (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 6 2)) (.leaf true 0 1 6 3 5)) (.node 2 3 (.leaf false 2 3 8 6 5) (.leaf true 0 1 6 2 3))))
                  (.leaf true 0 1 7 8 2))
                 (.leaf true 0 1 6 8 2))
                (.node 6 8
                 (.node 7 8 (.node 0 7 (.node 0 6 (.node 0 8 (.leaf false 0 6 5 7 8) (.leaf true 0 1 6 2 8)) (.leaf true 0 1 7 2 6)) (.leaf true 0 1 6 2 7)) (.leaf true 0 1 7 8 2))
                 (.leaf true 0 1 6 8 2)))))))
           (.leaf true 0 1 6 2 5))))
        (.leaf true 0 1 8 2 4))
       (.leaf true 0 2 8 1 3))))
    (.node 5 8
     (.node 2 7
      (.node 2 5
       (.node 6 7
        (.node 7 8
         (.node 3 7
          (.node 3 5
           (.node 4 6
            (.node 4 8
             (.node 2 4
              (.node 2 6
               (.leaf false 2 4 3 5 6)
               (.node 2 8
                (.leaf false 2 4 3 5 8)
                (.node 1 6
                 (.node 3 6 (.leaf false 1 2 4 3 6) (.node 3 8 (.leaf false 2 4 3 8 5) (.node 1 7 (.leaf false 1 2 4 3 7) (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 4 1 7 5)))))
                 (.node 3 8
                  (.leaf false 2 4 3 8 5)
                  (.node 1 8
                   (.node 1 3 (.node 3 6 (.leaf false 1 2 4 6 3) (.node 1 5 (.leaf false 1 2 4 3 5) (.leaf true 0 2 6 1 5))) (.leaf true 0 1 3 8 2))
                   (.node 3 6 (.leaf false 2 4 3 6 5) (.node 2 3 (.leaf false 2 3 4 6 5) (.leaf true 0 1 6 2 3))))))))
              (.node 1 4
               (.leaf false 1 2 5 3 4)
               (.node 2 6
                (.leaf false 2 5 3 4 6)
                (.node 1 6
                 (.node 1 3 (.node 1 8 (.node 4 7 (.leaf false 1 2 7 4 3) (.leaf true 0 1 4 7 5)) (.node 2 8 (.leaf false 1 2 8 4 3) (.leaf true 0 1 8 2 4))) (.leaf true 0 2 4 1 3))
                 (.leaf true 0 1 6 2 4)))))
             (.node 3 8 (.leaf false 2 5 3 8 7) (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 8 3))))
            (.node 1 6
             (.node 3 6
              (.leaf false 1 2 5 3 6)
              (.node 1 3
               (.node 1 8
                (.node 2 8
                 (.leaf false 1 2 8 5 3)
                 (.node 3 8
                  (.leaf false 1 2 5 3 8)
                  (.node 4 8
                   (.node 2 4 (.node 2 6 (.leaf false 1 2 6 5 3) (.node 4 5 (.leaf false 1 2 4 5 3) (.leaf true 0 2 6 4 5))) (.leaf true 0 2 4 6 3))
                   (.node 2 6 (.leaf false 1 2 6 5 3) (.node 2 3 (.leaf false 1 2 3 5 6) (.leaf true 0 2 3 6 4))))))
                (.node 2 8 (.leaf false 1 2 8 5 3) (.node 6 8 (.leaf false 1 2 5 8 6) (.leaf true 0 1 8 6 3))))
               (.leaf true 0 1 3 6 4)))
             (.node 4 8
              (.node 2 4 (.node 4 5 (.leaf false 2 4 5 3 7) (.leaf true 0 1 6 4 5)) (.leaf true 0 1 6 4 2))
              (.node 1 8
               (.node 3 8
                (.leaf false 1 2 5 3 8)
                (.node 1 3
                 (.node 3 6
                  (.leaf false 1 2 5 6 3)
                  (.node 2 6 (.leaf false 1 2 6 5 3) (.node 2 4 (.node 2 8 (.leaf false 1 2 8 5 3) (.node 4 5 (.leaf false 1 2 4 5 3) (.leaf true 0 1 6 4 5))) (.leaf true 0 1 6 2 4))))
                 (.leaf true 0 1 3 8 4)))
               (.node 2 6
                (.leaf false 2 5 3 7 6)
                (.node 2 8 (.leaf false 2 5 3 7 8) (.node 2 4 (.node 1 3 (.node 4 5 (.leaf false 1 2 4 5 3) (.leaf true 0 1 6 4 5)) (.leaf true 0 2 6 1 3)) (.leaf true 0 1 6 2 4))))))))
           (.node 4 5
            (.leaf false 2 5 4 3 7)
            (.node 1 3
             (.node 3 6
              (.leaf false 1 2 5 6 3)
              (.node 4 6
               (.node 1 6
                (.node 3 8
                 (.leaf false 1 2 5 8 3)
                 (.node 4 8 (.node 1 8 (.node 2 4 (.node 1 7 (.leaf false 1 2 4 3 7) (.leaf true 0 1 7 5 3)) (.leaf true 0 2 4 5 3)) (.leaf true 0 1 8 3 5)) (.leaf true 0 3 8 4 5)))
                (.leaf true 0 1 6 3 5))
               (.leaf true 0 3 6 4 5)))
             (.leaf true 0 1 3 5 4))))
          (.node 4 7
           (.node 4 5
            (.node 1 6
             (.node 1 8
              (.node 1 4
               (.node 4 6
                (.leaf false 1 2 5 4 6)
                (.node 4 8
                 (.leaf false 1 2 5 4 8)
                 (.node 2 6
                  (.leaf false 1 2 6 5 4)
                  (.node 2 8
                   (.leaf false 1 2 8 5 4)
                   (.node 3 6
                    (.node 1 3 (.leaf false 1 2 5 4 3) (.leaf true 0 1 3 7 5))
                    (.node 3 8 (.node 6 8 (.leaf false 1 2 5 6 8) (.leaf true 0 2 6 8 4)) (.node 2 4 (.leaf false 1 2 4 5 6) (.leaf true 0 2 4 6 3))))))))
               (.node 1 7 (.leaf false 1 2 5 4 7) (.leaf true 0 3 7 1 4)))
              (.node 2 8 (.leaf false 1 2 8 5 6) (.node 1 4 (.node 1 5 (.leaf false 1 2 7 4 5) (.leaf true 0 1 5 7 3)) (.leaf true 0 2 8 1 4))))
             (.node 3 6
              (.node 2 6
               (.leaf false 2 5 4 3 6)
               (.node 2 3
                (.node 3 8
                 (.node 2 8
                  (.leaf false 2 3 4 5 8)
                  (.node 1 8
                   (.node 4 8 (.leaf false 1 2 3 4 8) (.node 1 4 (.node 4 6 (.leaf false 1 2 3 6 4) (.node 1 3 (.leaf false 1 2 5 4 3) (.leaf true 0 1 3 7 5))) (.leaf true 0 1 4 8 2)))
                   (.node 4 6 (.leaf false 2 3 4 6 5) (.node 4 8 (.leaf false 2 3 4 8 5) (.node 2 4 (.leaf false 2 3 6 5 4) (.leaf true 0 1 6 2 4))))))
                 (.node 6 8 (.leaf false 2 3 6 8 5) (.leaf true 0 1 6 8 3)))
                (.leaf true 0 1 6 2 3)))
              (.node 1 7
               (.leaf false 1 2 5 4 7)
               (.node 3 8
                (.node 2 3 (.node 3 5 (.leaf false 2 3 5 4 7) (.leaf true 0 1 6 3 5)) (.leaf true 0 1 6 3 2))
                (.node 1 8
                 (.node 1 4 (.node 2 6 (.leaf false 1 2 6 5 4) (.node 1 5 (.leaf false 1 2 7 4 5) (.leaf true 0 1 5 7 3))) (.leaf true 0 3 6 1 4))
                 (.node 2 6
                  (.leaf false 2 5 4 7 6)
                  (.node 2 8 (.leaf false 2 5 4 7 8) (.node 2 3 (.node 1 4 (.node 3 5 (.leaf false 1 2 3 5 4) (.leaf true 0 1 6 3 5)) (.leaf true 0 2 6 1 4)) (.leaf true 0 1 6 2 3)))))))))
            (.leaf true 0 3 7 5 4))
           (.node 1 7
            (.leaf false 1 2 5 6 7)
            (.node 1 3
             (.node 3 6
              (.leaf false 1 2 5 6 3)
              (.node 1 6
               (.node 4 6
                (.node 3 8
                 (.leaf false 1 2 5 8 3)
                 (.node 4 8
                  (.node 1 8 (.node 4 5 (.leaf false 1 2 5 4 3) (.leaf true 0 1 7 4 5)) (.node 1 5 (.leaf false 1 2 7 6 5) (.leaf true 0 1 5 7 3)))
                  (.node 1 8 (.node 4 5 (.leaf false 1 2 5 4 3) (.leaf true 0 1 7 4 5)) (.node 4 5 (.leaf false 1 2 5 4 3) (.leaf true 0 1 7 4 5)))))
                (.node 3 8
                 (.leaf false 1 2 5 8 3)
                 (.node 1 8
                  (.node 4 8 (.node 4 5 (.leaf false 1 2 5 4 3) (.leaf true 0 1 7 4 5)) (.node 3 5 (.node 2 3 (.leaf false 1 2 3 5 6) (.leaf true 0 1 7 3 2)) (.leaf true 0 1 7 3 5)))
                  (.node 4 8 (.node 1 4 (.leaf false 1 2 5 8 4) (.leaf true 0 1 4 6 3)) (.node 3 5 (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 6 3)) (.leaf true 0 1 7 3 5))))))
               (.node 4 6 (.node 1 4 (.leaf false 1 2 5 6 4) (.leaf true 0 1 4 7 3)) (.node 4 5 (.leaf false 1 2 5 4 3) (.leaf true 0 1 6 4 5)))))
             (.leaf true 0 1 3 7 4)))))
         (.node 1 8
          (.node 3 8
           (.node 3 7
            (.leaf false 1 2 7 3 8)
            (.node 4 5
             (.node 2 3
              (.node 3 6
               (.node 1 4 (.node 2 8 (.leaf false 1 2 8 3 4) (.leaf true 0 2 8 7 3)) (.node 4 7 (.node 4 8 (.leaf false 1 2 3 4 8) (.leaf true 0 3 7 8 4)) (.leaf true 0 1 4 7 3)))
               (.node 1 4
                (.node 6 8 (.leaf false 1 2 5 6 8) (.node 1 6 (.node 2 8 (.leaf false 1 2 8 3 4) (.leaf true 0 2 8 6 3)) (.node 1 5 (.leaf false 1 2 3 4 5) (.leaf true 0 1 5 7 3))))
                (.node 4 7 (.node 1 7 (.leaf false 1 2 3 4 7) (.leaf true 0 3 7 1 4)) (.leaf true 0 1 4 7 3))))
              (.leaf true 0 2 3 7 5))
             (.leaf true 0 3 7 5 4)))
           (.leaf true 0 3 8 7 5))
          (.leaf true 0 1 8 7 5)))
        (.node 1 6
         (.node 3 6
          (.node 4 5
           (.node 1 8
            (.node 3 8
             (.node 1 4
              (.node 2 6 (.leaf false 1 2 6 3 4) (.leaf true 0 2 6 7 5))
              (.node 1 3 (.leaf false 1 2 5 4 3) (.node 2 3 (.node 4 6 (.leaf false 1 2 3 4 6) (.leaf true 0 4 6 7 5)) (.leaf true 0 2 3 1 4))))
             (.node 4 8 (.leaf false 1 2 5 4 8) (.node 1 4 (.node 2 6 (.leaf false 1 2 6 3 4) (.leaf true 0 2 6 7 5)) (.leaf true 0 1 4 8 3))))
            (.node 1 4
             (.node 3 8
              (.node 2 8 (.leaf false 1 2 8 3 4) (.node 2 3 (.node 2 6 (.leaf false 1 2 6 3 4) (.leaf true 0 2 6 7 5)) (.leaf true 0 1 8 2 3)))
              (.node 3 7 (.leaf false 1 2 7 3 4) (.node 2 3 (.node 1 5 (.leaf false 1 2 3 4 5) (.leaf true 0 1 5 7 3)) (.leaf true 0 1 8 3 2))))
             (.node 4 7 (.node 7 8 (.node 1 7 (.leaf false 1 2 5 4 7) (.leaf true 0 4 1 7 5)) (.leaf true 0 1 8 7 5)) (.leaf true 0 1 4 7 5))))
           (.node 4 8 (.leaf false 3 4 8 5 6) (.node 3 8 (.node 1 8 (.node 3 7 (.leaf false 1 2 7 3 6) (.leaf true 0 3 7 5 4)) (.leaf true 0 1 8 4 5)) (.leaf true 0 3 8 4 5))))
          (.leaf true 0 3 6 7 5))
         (.leaf true 0 1 6 7 5)))
       (.node 1 5
        (.node 2 6
         (.node 2 8 (.node 1 7 (.leaf false 1 5 6 2 7) (.leaf true 0 1 7 5 2)) (.node 7 8 (.leaf false 1 2 7 8 5) (.leaf true 0 2 8 7 5)))
         (.node 6 7 (.leaf false 1 2 7 6 5) (.leaf true 0 2 6 7 5)))
        (.node 3 7
         (.node 2 6
          (.node 1 8 (.leaf false 1 2 6 5 8) (.node 2 8 (.node 4 8 (.leaf false 2 7 3 4 8) (.leaf true 0 4 8 1 5)) (.leaf true 0 1 8 2 5)))
          (.node 1 6
           (.node 6 7 (.node 2 8 (.leaf false 1 2 8 5 6) (.node 1 8 (.node 1 4 (.leaf false 1 2 7 3 4) (.leaf true 0 2 5 1 4)) (.leaf true 0 1 8 2 5))) (.leaf true 0 2 6 7 5))
           (.leaf true 0 1 6 2 5)))
         (.leaf true 0 1 5 7 3))))
      (.node 1 7
       (.node 3 7
        (.node 6 7
         (.node 7 8
          (.node 3 5
           (.node 1 5
            (.node 4 6
             (.node 4 8
              (.node 1 4
               (.node 1 6
                (.leaf false 1 4 3 5 6)
                (.node 1 8
                 (.leaf false 1 4 3 5 8)
                 (.node 3 6
                  (.leaf false 1 4 3 6 5)
                  (.node 3 8
                   (.leaf false 1 4 3 8 5)
                   (.node 2 6
                    (.node 2 4 (.leaf false 1 2 4 3 5) (.leaf true 0 4 2 7 5))
                    (.node 2 8 (.node 6 8 (.leaf false 1 2 8 6 4) (.leaf true 0 1 6 8 3)) (.node 1 3 (.leaf false 1 3 4 6 5) (.leaf true 0 1 3 6 2))))))))
               (.node 4 7 (.leaf false 1 5 3 4 7) (.leaf true 0 1 4 7 2)))
              (.node 3 8 (.leaf false 1 5 3 8 7) (.node 1 4 (.node 4 5 (.leaf false 1 4 5 3 7) (.leaf true 0 2 7 5 4)) (.leaf true 0 1 4 8 3))))
             (.node 2 6
              (.node 3 6
               (.leaf false 1 2 6 3 5)
               (.node 2 3
                (.node 2 8
                 (.node 3 8
                  (.leaf false 1 2 3 8 5)
                  (.node 4 8
                   (.node 1 8 (.leaf false 1 2 3 4 8) (.node 1 4 (.node 1 6 (.leaf false 1 2 3 5 6) (.node 2 4 (.leaf false 1 2 4 3 5) (.leaf true 0 1 6 4 2))) (.leaf true 0 1 4 6 3)))
                   (.node 1 6 (.leaf false 1 2 3 5 6) (.node 1 8 (.leaf false 1 2 3 5 8) (.node 1 3 (.leaf false 1 2 6 5 3) (.leaf true 0 1 3 6 4))))))
                 (.node 6 8 (.leaf false 1 2 6 8 5) (.leaf true 0 2 8 6 3)))
                (.leaf true 0 2 3 6 4)))
              (.node 4 7
               (.leaf false 1 5 3 4 7)
               (.node 2 8
                (.node 2 3 (.node 2 5 (.leaf false 1 2 5 3 7) (.leaf true 0 2 5 7 4)) (.leaf true 0 3 2 6 4))
                (.node 4 8
                 (.node 1 4 (.node 3 6 (.leaf false 1 4 3 6 5) (.node 4 5 (.leaf false 1 4 5 3 7) (.leaf true 0 2 6 4 5))) (.leaf true 0 1 4 6 2))
                 (.node 3 6
                  (.leaf false 1 5 3 6 7)
                  (.node 3 8 (.leaf false 1 5 3 8 7) (.node 2 3 (.node 1 4 (.node 2 5 (.leaf false 1 2 5 3 4) (.leaf true 0 2 5 7 4)) (.leaf true 0 1 4 6 2)) (.leaf true 0 2 3 6 4)))))))))
            (.leaf true 0 1 5 7 2))
           (.leaf true 0 2 7 5 3))
          (.node 3 8 (.leaf false 3 7 6 5 8) (.leaf true 0 2 7 8 3)))
         (.node 3 6 (.node 1 6 (.node 7 8 (.leaf false 1 6 5 8 7) (.node 4 8 (.leaf false 3 4 8 5 6) (.leaf true 0 2 7 8 4))) (.leaf true 0 1 6 7 2)) (.leaf true 0 2 7 6 3)))
        (.node 4 7
         (.node 6 7
          (.node 7 8
           (.node 4 5
            (.node 1 5
             (.node 2 6
              (.node 2 8
               (.node 2 4
                (.node 4 6
                 (.leaf false 1 2 4 6 5)
                 (.node 4 8
                  (.leaf false 1 2 4 8 5)
                  (.node 1 6
                   (.leaf false 1 2 4 5 6)
                   (.node 1 8
                    (.leaf false 1 2 4 5 8)
                    (.node 3 6
                     (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 2 3 7 5))
                     (.node 3 8 (.node 6 8 (.leaf false 1 2 6 8 5) (.leaf true 0 1 6 8 4)) (.node 1 4 (.leaf false 1 2 6 5 4) (.leaf true 0 1 4 6 3))))))))
                (.leaf true 0 3 7 2 4))
               (.node 3 8
                (.node 1 8
                 (.leaf false 1 2 6 5 8)
                 (.node 1 3 (.node 6 8 (.leaf false 1 2 6 8 3) (.node 3 6 (.node 4 6 (.leaf false 1 2 6 4 3) (.leaf true 0 1 8 6 4)) (.leaf true 0 1 8 6 3))) (.leaf true 0 1 3 7 2)))
                (.node 2 4 (.node 2 5 (.leaf false 1 2 5 4 7) (.leaf true 0 2 5 7 3)) (.leaf true 0 3 7 2 4))))
              (.node 3 6
               (.node 3 8
                (.node 1 6
                 (.leaf false 1 5 4 3 6)
                 (.node 1 3
                  (.node 1 8
                   (.leaf false 1 3 4 5 8)
                   (.node 4 8
                    (.leaf false 1 3 4 8 5)
                    (.node 4 6 (.leaf false 1 3 4 6 5) (.node 2 8 (.node 6 8 (.leaf false 1 2 8 6 3) (.leaf true 0 1 6 8 4)) (.node 1 4 (.leaf false 1 3 6 5 4) (.leaf true 0 1 4 6 2))))))
                  (.leaf true 0 1 3 7 2)))
                (.node 2 8
                 (.node 6 8 (.leaf false 1 2 8 6 5) (.leaf true 0 2 6 8 3))
                 (.node 1 3 (.node 4 8 (.leaf false 1 3 4 8 5) (.node 3 5 (.leaf false 1 3 5 4 7) (.leaf true 0 2 7 3 5))) (.leaf true 0 1 3 7 2))))
               (.node 2 8
                (.node 2 4 (.node 2 5 (.leaf false 1 2 5 4 7) (.leaf true 0 2 5 7 3)) (.leaf true 0 3 6 2 4))
                (.node 3 8
                 (.node 1 3 (.node 4 6 (.leaf false 1 3 4 6 5) (.node 3 5 (.leaf false 1 3 5 4 7) (.leaf true 0 2 6 3 5))) (.leaf true 0 1 3 6 2))
                 (.node 4 6
                  (.leaf false 1 5 4 6 7)
                  (.node 4 8 (.leaf false 1 5 4 8 7) (.node 2 4 (.node 1 3 (.node 2 5 (.leaf false 1 2 5 4 3) (.leaf true 0 2 5 7 3)) (.leaf true 0 1 3 6 2)) (.leaf true 0 2 4 6 3))))))))
             (.leaf true 0 1 5 7 2))
            (.leaf true 0 2 7 5 4))
           (.node 4 8 (.leaf false 4 7 6 5 8) (.leaf true 0 2 7 8 4)))
          (.node 4 6 (.node 1 5 (.leaf false 1 5 6 4 7) (.leaf true 0 1 5 7 2)) (.leaf true 0 2 7 6 4)))
         (.node 2 3
          (.node 1 4
           (.node 2 5
            (.node 4 6
             (.leaf false 1 2 5 6 4)
             (.node 3 6
              (.node 4 5
               (.node 3 8
                (.node 1 6
                 (.node 2 8 (.leaf false 1 2 8 3 4) (.node 4 8 (.leaf false 1 2 3 8 4) (.node 2 6 (.leaf false 1 2 6 3 4) (.node 7 8 (.leaf false 1 2 3 8 7) (.leaf true 0 2 7 8 4)))))
                 (.node 2 6 (.leaf false 1 2 6 3 4) (.node 6 7 (.leaf false 1 2 3 6 7) (.leaf true 0 1 6 7 2))))
                (.node 4 8 (.leaf false 1 2 5 8 4) (.node 2 8 (.leaf false 1 2 8 5 4) (.node 6 7 (.leaf false 1 2 3 6 7) (.leaf true 0 2 7 6 4)))))
               (.leaf true 0 2 7 4 5))
              (.node 4 5
               (.node 3 8
                (.node 2 6 (.leaf false 1 2 6 5 4) (.node 2 8 (.leaf false 1 2 8 3 4) (.node 7 8 (.leaf false 1 2 3 8 7) (.leaf true 0 2 8 7 3))))
                (.node 4 8 (.leaf false 1 2 5 8 4) (.node 6 7 (.leaf false 1 2 5 6 7) (.leaf true 0 2 7 6 3))))
               (.leaf true 0 2 7 4 5))))
            (.leaf true 0 2 5 7 3))
           (.leaf true 0 1 4 7 2))
          (.leaf true 0 2 3 7 4))))
       (.node 1 3
        (.node 2 4
         (.node 4 5
          (.node 1 6
           (.leaf false 1 2 4 5 6)
           (.node 2 6
            (.node 3 6
             (.node 1 5
              (.node 2 8
               (.node 3 8
                (.node 4 8
                 (.leaf false 1 2 4 8 3)
                 (.node 4 6
                  (.leaf false 1 2 4 6 3)
                  (.node 1 8
                   (.leaf false 1 2 4 3 8)
                   (.node 4 7
                    (.node 6 7 (.node 7 8 (.node 3 7 (.leaf false 1 2 4 7 3) (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 7 2 3))) (.leaf true 0 1 7 8 4)) (.leaf true 0 1 6 7 2))
                    (.node 1 4 (.leaf false 1 2 6 3 4) (.leaf true 0 1 4 7 2))))))
                (.node 1 8
                 (.leaf false 1 2 4 5 8)
                 (.node 4 8 (.leaf false 1 2 4 8 5) (.node 7 8 (.node 3 7 (.leaf false 1 2 8 7 3) (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 7 2 3))) (.leaf true 0 1 7 8 3)))))
               (.node 1 8
                (.leaf false 1 2 4 5 8)
                (.node 3 8
                 (.node 4 8
                  (.leaf false 1 2 4 8 3)
                  (.node 4 7
                   (.node 7 8 (.node 4 6 (.leaf false 1 2 4 6 3) (.node 6 7 (.node 2 5 (.leaf false 1 2 5 4 3) (.leaf true 0 1 7 2 5)) (.leaf true 0 1 6 7 2))) (.leaf true 0 1 7 8 2))
                   (.node 4 6 (.leaf false 1 2 4 6 3) (.node 6 8 (.leaf false 1 2 6 8 3) (.leaf true 0 1 6 8 2)))))
                 (.node 7 8 (.node 3 7 (.leaf false 1 3 7 8 5) (.node 2 5 (.leaf false 1 2 5 4 3) (.leaf true 0 1 7 2 5))) (.leaf true 0 1 7 8 2)))))
              (.leaf true 0 1 5 7 2))
             (.node 1 5
              (.node 3 8
               (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 6 3 2))
               (.node 1 8
                (.leaf false 1 2 4 5 8)
                (.node 2 8
                 (.node 6 7
                  (.node 3 7
                   (.leaf false 1 2 6 7 3)
                   (.node 4 8
                    (.leaf false 1 2 4 8 5)
                    (.node 7 8
                     (.node 4 7 (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 6 3 2)) (.node 4 6 (.leaf false 1 2 4 6 5) (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 6 3 2))))
                     (.leaf true 0 1 7 8 3))))
                  (.leaf true 0 1 6 7 2))
                 (.node 6 7 (.node 3 7 (.leaf false 1 2 6 7 3) (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 6 3 2))) (.leaf true 0 1 6 7 2)))))
              (.leaf true 0 1 5 7 2)))
            (.node 1 5
             (.node 2 8
              (.node 3 6
               (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 6 2 3))
               (.node 3 8 (.node 3 5 (.leaf false 1 2 4 3 5) (.leaf true 0 1 6 3 5)) (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 6 2 3))))
              (.node 1 8
               (.leaf false 1 2 4 5 8)
               (.node 3 6
                (.node 7 8
                 (.node 6 7
                  (.node 3 8
                   (.node 4 7
                    (.node 4 6 (.leaf false 1 2 4 6 3) (.node 4 8 (.leaf false 1 2 4 8 3) (.node 1 4 (.leaf false 1 3 6 5 4) (.leaf true 0 1 4 6 2))))
                    (.node 4 6 (.leaf false 1 2 4 6 3) (.node 4 8 (.leaf false 1 2 4 8 3) (.node 2 5 (.leaf false 1 2 5 4 3) (.leaf true 0 1 6 2 5)))))
                   (.node 3 7 (.leaf false 1 3 7 6 5) (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 6 2 3))))
                  (.leaf true 0 1 6 7 2))
                 (.leaf true 0 1 7 8 2))
                (.node 6 7
                 (.node 3 8
                  (.node 3 7 (.leaf false 1 3 7 6 5) (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 6 2 3)))
                  (.node 7 8 (.node 3 7 (.leaf false 1 3 7 6 5) (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 6 2 3))) (.leaf true 0 1 7 8 2)))
                 (.leaf true 0 1 6 7 2)))))
             (.leaf true 0 1 5 7 2))))
          (.leaf true 0 1 7 5 4))
         (.leaf true 0 1 7 2 4))
        (.leaf true 0 2 7 1 3))))
     (.node 2 7
      (.node 1 8
       (.node 3 7
        (.node 4 8
         (.node 6 7
          (.node 6 8
           (.leaf false 1 2 7 6 8)
           (.node 4 6
            (.node 1 6
             (.node 1 3
              (.node 2 4
               (.node 4 7 (.leaf false 1 2 4 7 3) (.node 7 8 (.node 2 8 (.leaf false 1 2 8 4 3) (.node 2 3 (.leaf false 1 2 3 4 6) (.leaf true 0 3 2 8 5))) (.leaf true 0 4 7 8 5)))
               (.node 2 8 (.leaf false 1 2 8 4 3) (.leaf true 0 4 2 8 5)))
              (.node 3 8 (.leaf false 1 2 7 3 8) (.leaf true 0 1 3 8 5)))
             (.leaf true 0 1 6 8 5))
            (.leaf true 0 4 6 8 5)))
          (.node 2 6
           (.node 3 6
            (.node 6 8
             (.node 1 3
              (.node 2 4
               (.node 2 8 (.leaf false 1 2 8 4 3) (.node 7 8 (.node 4 7 (.leaf false 1 2 4 7 3) (.node 1 4 (.leaf false 1 2 6 3 4) (.leaf true 0 1 4 7 5))) (.leaf true 0 2 8 7 5)))
               (.node 4 7 (.leaf false 1 2 7 4 3) (.leaf true 0 2 4 7 5)))
              (.node 1 7 (.leaf false 1 2 6 3 7) (.leaf true 0 3 1 7 5)))
             (.node 4 6 (.leaf false 1 2 6 4 8) (.leaf true 0 4 6 7 5)))
            (.leaf true 0 3 6 7 5))
           (.leaf true 0 2 6 7 5)))
         (.node 3 8 (.leaf false 1 2 7 3 8) (.node 1 4 (.leaf false 1 2 7 3 4) (.leaf true 0 1 4 8 3))))
        (.node 4 7
         (.node 3 8
          (.node 2 3
           (.node 6 7
            (.node 6 8
             (.leaf false 1 2 7 6 8)
             (.node 3 6
              (.node 7 8
               (.node 1 6
                (.node 1 4 (.node 2 8 (.leaf false 1 2 8 3 4) (.node 2 4 (.leaf false 1 2 4 3 6) (.leaf true 0 4 2 8 5))) (.node 4 8 (.leaf false 1 2 3 4 8) (.leaf true 0 1 4 8 5)))
                (.leaf true 0 1 6 8 5))
               (.leaf true 0 3 7 8 5))
              (.leaf true 0 3 6 8 5)))
            (.node 4 6
             (.node 6 8
              (.node 2 6 (.node 1 4 (.node 1 3 (.leaf false 1 2 6 4 3) (.leaf true 0 1 3 7 5)) (.node 1 7 (.leaf false 1 2 3 4 7) (.leaf true 0 3 7 1 4))) (.leaf true 0 2 6 7 3))
              (.node 1 6 (.leaf false 1 2 3 4 6) (.leaf true 0 1 6 7 3)))
             (.leaf true 0 3 7 6 4)))
           (.leaf true 0 2 3 7 5))
          (.node 4 8
           (.leaf false 1 2 7 4 8)
           (.node 4 5
            (.node 2 5
             (.node 6 7
              (.node 1 4 (.node 1 5 (.leaf false 1 2 7 4 5) (.leaf true 0 1 5 7 3)) (.leaf true 0 1 4 8 3))
              (.node 6 8 (.leaf false 1 2 5 6 8) (.node 1 6 (.node 4 6 (.leaf false 1 2 5 4 6) (.leaf true 0 3 7 6 4)) (.leaf true 0 1 6 7 3))))
             (.leaf true 0 2 5 7 3))
            (.leaf true 0 3 7 5 4))))
         (.node 3 8
          (.node 2 4 (.leaf false 1 2 4 3 8) (.leaf true 0 2 4 7 3))
          (.node 4 8
           (.node 4 5
            (.node 1 5
             (.node 6 8
              (.node 2 4 (.node 2 5 (.leaf false 1 2 5 4 8) (.leaf true 0 2 5 7 3)) (.leaf true 0 2 4 7 3))
              (.node 6 7 (.leaf false 1 2 7 6 5) (.node 2 6 (.node 4 6 (.leaf false 1 2 6 4 5) (.leaf true 0 3 7 6 4)) (.leaf true 0 2 6 7 3))))
             (.leaf true 0 1 5 7 3))
            (.leaf true 0 3 7 4 5))
           (.node 3 5
            (.node 4 6
             (.node 2 4 (.node 1 5 (.leaf false 1 2 4 3 5) (.leaf true 0 1 5 7 3)) (.leaf true 0 2 4 7 3))
             (.node 6 7 (.node 1 5 (.leaf false 1 2 7 6 5) (.leaf true 0 1 5 7 3)) (.leaf true 0 3 7 6 4)))
            (.leaf true 0 3 5 7 4))))))
       (.node 1 3
        (.node 4 7
         (.leaf false 1 2 7 4 3)
         (.node 4 8
          (.node 7 8
           (.node 3 7
            (.node 2 4
             (.node 6 8
              (.node 1 6 (.leaf false 1 2 4 8 6) (.node 6 7 (.leaf false 2 4 8 6 7) (.leaf true 0 1 6 7 4)))
              (.node 6 7
               (.node 4 6 (.node 1 7 (.leaf false 1 2 4 3 7) (.node 1 6 (.node 1 4 (.leaf false 1 2 7 3 4) (.leaf true 0 1 4 7 5)) (.leaf true 0 1 6 8 5))) (.leaf true 0 1 8 6 4))
               (.node 1 7 (.leaf false 1 2 4 3 7) (.node 4 6 (.node 2 6 (.leaf false 1 2 6 4 3) (.leaf true 0 1 7 6 2)) (.leaf true 0 1 7 6 4)))))
             (.leaf true 0 2 4 7 5))
            (.node 1 7 (.leaf false 1 3 4 8 7) (.node 4 5 (.node 3 8 (.leaf false 1 2 7 8 3) (.node 2 5 (.leaf false 1 2 5 4 3) (.leaf true 0 1 7 5 2))) (.leaf true 0 1 7 4 5))))
           (.leaf true 0 1 8 7 4))
          (.node 1 5
           (.node 2 4
            (.node 4 5
             (.node 6 7 (.leaf false 1 2 7 6 5) (.node 3 6 (.node 2 6 (.node 1 6 (.leaf false 1 2 4 3 6) (.leaf true 0 1 6 7 4)) (.leaf true 0 2 6 7 4)) (.leaf true 0 3 6 7 4)))
             (.leaf true 0 1 8 4 5))
            (.leaf true 0 1 8 4 2))
           (.leaf true 0 1 5 7 4))))
        (.leaf true 0 3 1 8 5)))
      (.node 2 8
       (.node 1 7
        (.node 3 7
         (.node 4 8
          (.node 2 3
           (.node 6 7
            (.node 6 8
             (.leaf false 1 2 8 6 7)
             (.node 2 6
              (.node 7 8
               (.node 4 6
                (.node 1 4 (.node 3 8 (.leaf false 1 2 3 8 4) (.node 1 3 (.leaf false 1 2 6 4 3) (.leaf true 0 1 3 8 5))) (.node 1 8 (.leaf false 1 2 3 4 8) (.leaf true 0 4 1 8 5)))
                (.leaf true 0 4 6 8 5))
               (.leaf true 0 2 7 8 5))
              (.leaf true 0 2 6 8 5)))
            (.node 1 6
             (.node 6 8
              (.node 3 6 (.node 1 4 (.node 2 4 (.leaf false 1 2 4 3 6) (.leaf true 0 4 2 7 5)) (.node 4 7 (.leaf false 1 2 3 4 7) (.leaf true 0 1 4 7 2))) (.leaf true 0 2 7 6 3))
              (.node 4 6 (.leaf false 1 2 3 4 6) (.leaf true 0 2 7 6 4)))
             (.leaf true 0 1 6 7 2)))
           (.leaf true 0 3 2 7 5))
          (.node 2 4 (.leaf false 1 2 4 3 7) (.leaf true 0 2 4 8 5)))
         (.node 4 7
          (.node 3 8
           (.node 7 8
            (.node 6 7
             (.node 1 3
              (.node 2 4
               (.node 2 6
                (.node 3 6
                 (.node 4 8 (.leaf false 1 2 4 8 3) (.node 1 8 (.leaf false 1 2 4 3 8) (.node 1 4 (.leaf false 1 2 6 3 4) (.leaf true 0 1 4 8 5))))
                 (.node 6 8 (.leaf false 1 2 6 8 3) (.leaf true 0 3 6 8 5)))
                (.node 3 6 (.node 6 8 (.leaf false 1 2 8 6 3) (.leaf true 0 2 6 8 5)) (.node 6 8 (.leaf false 1 2 8 6 7) (.leaf true 0 2 6 8 5))))
               (.leaf true 0 3 7 2 4))
              (.leaf true 0 1 3 7 2))
             (.node 4 6
              (.node 1 6
               (.node 6 8
                (.node 1 3 (.node 2 4 (.node 2 3 (.leaf false 1 2 3 4 6) (.leaf true 0 2 3 7 5)) (.leaf true 0 3 7 2 4)) (.leaf true 0 1 3 7 2))
                (.node 2 6 (.leaf false 1 2 6 4 7) (.leaf true 0 2 6 7 3)))
               (.leaf true 0 1 6 7 2))
              (.leaf true 0 2 7 6 4)))
            (.leaf true 0 2 7 8 5))
           (.node 7 8
            (.node 6 7
             (.node 2 4
              (.node 1 3
               (.node 2 6
                (.node 4 8 (.leaf false 1 2 4 8 7) (.node 1 5 (.node 4 5 (.node 2 5 (.leaf false 1 2 5 4 3) (.leaf true 0 2 5 7 3)) (.leaf true 0 2 7 5 4)) (.leaf true 0 1 5 7 2)))
                (.node 6 8 (.leaf false 1 2 8 6 7) (.leaf true 0 2 6 8 3)))
               (.leaf true 0 1 3 7 2))
              (.leaf true 0 3 7 2 4))
             (.node 6 8 (.node 2 3 (.leaf false 1 2 3 4 7) (.leaf true 0 2 3 7 5)) (.node 2 6 (.node 4 6 (.leaf false 1 2 6 4 7) (.leaf true 0 2 7 6 4)) (.leaf true 0 2 6 7 3))))
            (.leaf true 0 2 7 8 3)))
          (.node 2 5
           (.node 3 8
            (.node 3 5 (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 7 2)) (.leaf true 0 2 7 3 5))
            (.node 4 8
             (.node 4 5 (.node 1 3 (.leaf false 1 2 5 4 3) (.leaf true 0 1 3 7 2)) (.leaf true 0 2 7 4 5))
             (.node 7 8
              (.node 3 5
               (.node 4 6
                (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 7 2))
                (.node 3 6 (.node 1 3 (.leaf false 1 2 5 6 3) (.leaf true 0 1 3 7 2)) (.node 6 7 (.leaf false 1 2 5 6 7) (.leaf true 0 2 7 6 3))))
               (.leaf true 0 2 7 3 5))
              (.leaf true 0 2 7 8 3))))
           (.leaf true 0 2 5 7 3))))
        (.node 2 5 (.node 3 5 (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 2 7 1 4)) (.leaf true 0 1 7 5 3)) (.leaf true 0 1 7 2 5)))
       (.node 1 7
        (.node 3 7
         (.node 4 8
          (.node 1 8
           (.leaf false 1 7 3 4 8)
           (.node 1 5
            (.node 3 5
             (.node 6 7
              (.node 1 4 (.node 4 5 (.leaf false 1 4 5 3 7) (.leaf true 0 1 8 5 4)) (.leaf true 0 2 8 1 4))
              (.node 6 8 (.leaf false 3 4 8 6 5) (.node 4 6 (.node 1 6 (.leaf false 1 5 3 4 6) (.leaf true 0 1 6 7 2)) (.leaf true 0 1 8 6 4))))
             (.leaf true 0 1 8 5 3))
            (.leaf true 0 1 5 7 2)))
          (.node 2 4 (.leaf false 1 2 4 3 7) (.leaf true 0 2 4 8 5)))
         (.node 3 8
          (.node 4 7
           (.node 7 8
            (.node 6 7
             (.node 1 3
              (.node 2 4
               (.node 3 6
                (.node 4 8 (.leaf false 1 2 4 8 3) (.node 1 5 (.node 4 5 (.node 3 5 (.leaf false 1 2 4 3 5) (.leaf true 0 2 7 3 5)) (.leaf true 0 2 7 5 4)) (.leaf true 0 1 5 7 2)))
                (.node 6 8 (.leaf false 1 3 8 6 7) (.leaf true 0 2 8 6 3)))
               (.leaf true 0 3 7 2 4))
              (.leaf true 0 1 3 7 2))
             (.node 6 8 (.node 2 3 (.leaf false 1 2 3 4 7) (.leaf true 0 2 3 7 5)) (.node 3 6 (.node 1 6 (.leaf false 1 6 3 4 7) (.leaf true 0 1 6 7 2)) (.leaf true 0 2 7 6 3))))
            (.leaf true 0 2 7 8 5))
           (.node 2 4
            (.node 3 5
             (.node 4 8
              (.node 1 8 (.leaf false 1 2 4 3 8) (.node 7 8 (.leaf false 1 2 4 8 7) (.leaf true 0 1 8 7 2)))
              (.node 2 5
               (.node 4 6
                (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 7 2))
                (.node 6 8
                 (.node 1 8
                  (.leaf false 1 2 4 3 8)
                  (.node 7 8
                   (.node 1 3
                    (.node 2 6 (.leaf false 1 2 6 5 3) (.node 1 6 (.node 4 5 (.leaf false 1 2 4 5 3) (.leaf true 0 1 8 4 5)) (.node 6 7 (.leaf false 1 2 5 6 7) (.leaf true 0 1 6 7 2))))
                    (.leaf true 0 1 3 7 2))
                   (.leaf true 0 1 8 7 2)))
                 (.leaf true 0 2 8 6 4)))
               (.leaf true 0 2 5 7 3)))
             (.leaf true 0 2 7 3 5))
            (.leaf true 0 2 4 7 3)))
          (.node 2 3
           (.node 4 7
            (.leaf false 1 2 3 4 7)
            (.node 4 8
             (.node 4 5
              (.node 2 5
               (.node 3 6
                (.node 1 3 (.leaf false 1 2 5 4 3) (.leaf true 0 1 3 7 2))
                (.node 6 8
                 (.node 1 8
                  (.leaf false 1 2 3 4 8)
                  (.node 7 8
                   (.node 1 4
                    (.node 2 6 (.leaf false 1 2 6 5 4) (.node 1 6 (.node 3 5 (.leaf false 1 2 3 5 4) (.leaf true 0 1 8 3 5)) (.node 6 7 (.leaf false 1 2 5 6 7) (.leaf true 0 1 6 7 2))))
                    (.leaf true 0 1 4 7 2))
                   (.leaf true 0 1 8 7 2)))
                 (.leaf true 0 2 8 6 3)))
               (.leaf true 0 2 5 7 3))
              (.leaf true 0 2 7 4 5))
             (.node 4 5
              (.node 2 5
               (.node 1 4 (.node 3 6 (.node 3 5 (.leaf false 1 2 3 5 4) (.leaf true 0 2 7 3 5)) (.node 3 5 (.leaf false 1 2 3 5 4) (.leaf true 0 2 7 3 5))) (.leaf true 0 1 4 7 2))
               (.leaf true 0 2 5 7 3))
              (.leaf true 0 2 7 4 5))))
           (.leaf true 0 2 3 7 5))))
        (.node 1 8
         (.node 7 8 (.node 1 5 (.node 3 5 (.node 2 4 (.leaf false 1 2 4 3 5) (.leaf true 0 1 7 2 4)) (.leaf true 0 1 7 5 3)) (.leaf true 0 1 5 7 2)) (.leaf true 0 1 7 8 2))
         (.node 2 5 (.node 1 3 (.node 4 5 (.leaf false 1 2 5 4 3) (.leaf true 0 1 7 5 4)) (.leaf true 0 2 7 1 3)) (.leaf true 0 1 7 2 5))))))))
   (.node 2 6
    (.node 3 6
     (.node 4 7
      (.node 1 8
       (.node 2 7
        (.leaf false 2 6 3 4 7)
        (.node 1 7
         (.node 2 4
          (.node 6 7
           (.node 3 8
            (.leaf false 1 2 4 3 8)
            (.node 4 8
             (.node 6 8
              (.node 1 3
               (.node 2 8
                (.leaf false 1 2 8 4 3)
                (.node 3 7
                 (.leaf false 1 2 4 3 7)
                 (.node 5 7
                  (.node 2 5
                   (.node 5 8 (.node 4 6 (.leaf false 1 2 4 6 3) (.node 1 5 (.leaf false 1 2 4 7 5) (.leaf true 0 1 5 6 4))) (.node 7 8 (.leaf false 1 2 4 7 8) (.leaf true 0 2 7 8 3)))
                   (.leaf true 0 3 7 2 5))
                  (.node 5 8 (.node 7 8 (.leaf false 1 2 4 7 8) (.leaf true 0 2 7 8 3)) (.node 2 3 (.leaf false 1 2 3 4 7) (.leaf true 0 2 3 7 5))))))
               (.node 3 7 (.leaf false 1 2 4 3 7) (.leaf true 0 1 3 7 2)))
              (.leaf true 0 3 8 6 5))
             (.node 1 3
              (.node 2 8
               (.leaf false 1 3 4 2 8)
               (.node 2 5
                (.node 5 7
                 (.node 3 5 (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 8 2)) (.leaf true 0 2 8 3 5))
                 (.node 3 5 (.node 4 5 (.leaf false 1 2 4 5 3) (.leaf true 0 2 7 5 4)) (.leaf true 0 2 7 5 3)))
                (.leaf true 0 3 8 2 5)))
              (.leaf true 0 1 3 8 4))))
           (.leaf true 0 2 7 6 5))
          (.node 6 7 (.node 4 8 (.node 4 6 (.leaf false 1 2 6 4 7) (.leaf true 0 2 4 6 5)) (.node 3 8 (.leaf false 1 2 6 3 8) (.leaf true 0 2 4 8 3))) (.leaf true 0 2 7 6 5)))
         (.node 1 4 (.leaf false 1 2 6 3 4) (.leaf true 0 2 7 1 4))))
       (.node 2 8
        (.node 4 8
         (.leaf false 2 6 3 4 8)
         (.node 3 8
          (.node 7 8
           (.node 4 6
            (.leaf false 2 6 4 3 8)
            (.node 1 6
             (.leaf false 1 2 8 3 6)
             (.node 5 8
              (.node 4 5
               (.node 2 4 (.node 6 7 (.node 3 5 (.leaf false 2 4 3 5 8) (.leaf true 0 1 6 5 3)) (.node 3 7 (.leaf false 2 4 3 7 8) (.leaf true 0 1 6 7 3))) (.leaf true 0 1 6 4 2))
               (.leaf true 0 1 6 4 5))
              (.node 1 4 (.leaf false 1 2 6 3 4) (.leaf true 0 1 4 6 5)))))
           (.node 5 8
            (.node 5 7 (.leaf false 3 4 7 5 8) (.leaf true 0 1 8 7 5))
            (.node 1 7
             (.node 4 6
              (.leaf false 1 2 6 4 7)
              (.node 1 6
               (.leaf false 1 2 8 3 6)
               (.node 6 7
                (.node 1 4 (.leaf false 1 2 6 3 4) (.leaf true 0 1 4 6 5))
                (.node 4 5 (.node 1 5 (.node 1 3 (.node 2 7 (.leaf false 1 2 7 4 3) (.leaf true 0 1 6 7 2)) (.leaf true 0 3 1 6 4)) (.leaf true 0 1 5 6 4)) (.leaf true 0 1 6 4 5)))))
             (.leaf true 0 1 7 8 4))))
          (.node 3 5 (.node 5 8 (.leaf false 2 6 3 5 8) (.node 1 4 (.leaf false 1 2 6 3 4) (.leaf true 0 1 4 8 3))) (.leaf true 0 1 8 3 5))))
        (.node 2 5
         (.node 5 8
          (.node 6 8
           (.node 3 5
            (.node 2 7
             (.leaf false 2 5 3 4 7)
             (.node 1 7
              (.node 2 4
               (.node 5 7
                (.node 6 7 (.node 1 3 (.node 1 5 (.leaf false 1 2 4 3 5) (.leaf true 0 2 8 1 5)) (.leaf true 0 2 8 1 3)) (.leaf true 0 2 7 6 5))
                (.node 1 5 (.leaf false 1 2 4 3 5) (.leaf true 0 1 5 7 2)))
               (.leaf true 0 1 8 2 4))
              (.node 2 4
               (.node 5 7
                (.node 6 7
                 (.node 4 8
                  (.node 3 7 (.leaf false 2 4 3 7 5) (.node 3 8 (.leaf false 2 4 3 8 5) (.node 2 3 (.leaf false 2 3 4 7 5) (.leaf true 0 1 7 2 3))))
                  (.node 3 8 (.leaf false 2 4 3 8 5) (.node 1 3 (.node 3 7 (.leaf false 1 2 4 7 3) (.node 1 5 (.leaf false 1 2 4 3 5) (.leaf true 0 2 7 1 5))) (.leaf true 0 1 3 8 2))))
                 (.leaf true 0 1 7 6 5))
                (.node 4 8
                 (.node 1 3
                  (.node 1 6
                   (.leaf false 1 2 4 3 6)
                   (.node 6 7 (.node 3 7 (.leaf false 1 2 4 7 3) (.node 3 8 (.leaf false 1 2 4 8 3) (.node 1 5 (.leaf false 1 2 4 3 5) (.leaf true 0 1 5 7 2)))) (.leaf true 0 1 6 7 2)))
                  (.leaf true 0 2 7 1 3))
                 (.node 7 8 (.leaf false 2 4 7 8 5) (.leaf true 0 1 7 8 2))))
               (.leaf true 0 1 7 2 4))))
            (.node 3 8 (.leaf false 2 5 8 3 6) (.leaf true 0 1 8 3 5)))
           (.leaf true 0 1 8 6 5))
          (.node 3 5 (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 2 8 1 4)) (.leaf true 0 1 8 5 3)))
         (.leaf true 0 1 8 2 5))))
      (.node 4 8
       (.node 3 7
        (.node 1 7
         (.leaf false 1 2 6 3 7)
         (.node 2 7
          (.node 7 8
           (.node 4 6
            (.leaf false 2 6 4 3 7)
            (.node 1 6
             (.leaf false 1 2 7 3 6)
             (.node 5 7
              (.node 4 5
               (.node 2 4 (.node 6 8 (.node 3 5 (.leaf false 2 4 3 5 7) (.leaf true 0 1 6 5 3)) (.node 3 8 (.leaf false 2 4 3 8 7) (.leaf true 0 1 6 8 3))) (.leaf true 0 1 6 4 2))
               (.leaf true 0 1 6 4 5))
              (.node 1 4 (.leaf false 1 2 6 3 4) (.leaf true 0 1 4 6 5)))))
           (.node 5 7
            (.node 5 8 (.leaf false 3 4 8 5 7) (.leaf true 0 1 7 8 5))
            (.node 1 8
             (.node 4 6
              (.leaf false 1 2 6 4 8)
              (.node 1 6
               (.leaf false 1 2 7 3 6)
               (.node 6 8
                (.node 1 4 (.leaf false 1 2 6 3 4) (.leaf true 0 1 4 6 5))
                (.node 4 5 (.node 1 5 (.node 1 3 (.node 2 8 (.leaf false 1 2 8 4 3) (.leaf true 0 1 6 8 2)) (.leaf true 0 3 1 6 4)) (.leaf true 0 1 5 6 4)) (.leaf true 0 1 6 4 5)))))
             (.leaf true 0 1 8 7 4))))
          (.node 2 5 (.node 5 7 (.leaf false 2 5 7 3 6) (.node 1 4 (.leaf false 1 2 6 3 4) (.leaf true 0 1 4 7 2))) (.leaf true 0 1 7 2 5))))
        (.node 3 5 (.node 1 4 (.leaf false 1 2 6 3 4) (.leaf true 0 1 4 7 3)) (.leaf true 0 4 7 3 5)))
       (.node 5 7
        (.node 4 5
         (.node 5 8
          (.node 3 7
           (.node 6 8 (.leaf false 3 4 5 8 6) (.leaf true 0 4 8 6 5))
           (.node 3 8 (.node 6 7 (.leaf false 3 4 5 7 6) (.leaf true 0 3 7 6 5)) (.node 6 7 (.leaf false 3 4 5 7 6) (.leaf true 0 3 7 6 5))))
          (.node 1 4 (.leaf false 1 2 6 3 4) (.leaf true 0 1 4 8 5)))
         (.node 1 8 (.node 3 8 (.leaf false 1 2 6 3 8) (.leaf true 0 3 8 4 5)) (.leaf true 0 1 8 4 5)))
        (.node 5 8
         (.node 4 5 (.node 1 4 (.leaf false 1 2 6 3 4) (.leaf true 0 1 4 7 5)) (.node 1 7 (.node 3 7 (.leaf false 1 2 6 3 7) (.leaf true 0 3 7 4 5)) (.leaf true 0 1 7 4 5)))
         (.node 7 8 (.node 1 4 (.leaf false 1 2 6 3 4) (.leaf true 0 1 4 7 5)) (.leaf true 0 4 7 8 5))))))
     (.node 4 6
      (.node 3 7
       (.node 6 7
        (.node 2 3
         (.node 1 8
          (.node 3 8
           (.node 6 8
            (.node 1 7
             (.node 1 4
              (.node 2 7
               (.leaf false 1 2 7 3 4)
               (.node 4 7
                (.leaf false 1 2 3 4 7)
                (.node 2 8
                 (.leaf false 1 2 8 3 4)
                 (.node 4 8
                  (.leaf false 1 2 3 4 8)
                  (.node 5 7
                   (.node 2 5 (.node 1 5 (.leaf false 1 2 3 7 5) (.leaf true 0 1 5 6 3)) (.leaf true 0 2 5 6 3))
                   (.node 5 8 (.node 7 8 (.leaf false 1 2 3 7 8) (.leaf true 0 2 7 8 4)) (.node 2 4 (.leaf false 1 2 4 3 7) (.leaf true 0 2 4 7 5))))))))
              (.node 1 6 (.leaf false 1 2 3 4 6) (.leaf true 0 3 6 1 4)))
             (.node 1 4
              (.node 2 7
               (.leaf false 1 2 7 3 4)
               (.node 1 6
                (.leaf false 1 2 3 4 6)
                (.node 5 7
                 (.node 2 5 (.node 1 5 (.leaf false 1 2 3 7 5) (.leaf true 0 1 5 6 3)) (.leaf true 0 1 6 5 2))
                 (.node 4 7 (.leaf false 1 2 3 7 4) (.node 2 5 (.node 4 5 (.node 3 5 (.leaf false 1 2 3 5 4) (.leaf true 0 1 6 3 5)) (.leaf true 0 1 6 5 4)) (.leaf true 0 1 6 5 2))))))
              (.node 1 6 (.leaf false 1 2 3 4 6) (.leaf true 0 3 6 1 4))))
            (.node 4 8 (.leaf false 1 2 3 4 8) (.leaf true 0 3 6 8 4)))
           (.node 4 8
            (.leaf false 1 2 3 4 8)
            (.node 1 4
             (.node 7 8
              (.leaf false 1 2 3 7 8)
              (.node 1 7
               (.node 4 5 (.node 5 7 (.node 2 5 (.node 1 3 (.leaf false 1 2 5 4 3) (.leaf true 0 1 3 6 5)) (.leaf true 0 2 5 6 3)) (.leaf true 0 3 8 7 5)) (.leaf true 0 3 6 5 4))
               (.leaf true 0 1 7 8 3)))
             (.leaf true 0 1 4 8 3))))
          (.node 3 8
           (.node 6 8
            (.node 2 8
             (.leaf false 2 3 4 6 8)
             (.node 1 4
              (.node 1 7
               (.node 1 6
                (.leaf false 1 2 3 4 6)
                (.node 5 8
                 (.node 2 5 (.node 1 5 (.leaf false 1 2 3 8 5) (.leaf true 0 1 5 6 3)) (.leaf true 0 1 6 5 2))
                 (.node 4 8 (.leaf false 1 2 3 8 4) (.node 2 5 (.node 4 5 (.node 3 5 (.leaf false 1 2 3 5 4) (.leaf true 0 1 6 3 5)) (.leaf true 0 1 6 5 4)) (.leaf true 0 1 6 5 2)))))
               (.node 2 7
                (.leaf false 1 2 7 3 4)
                (.node 5 7
                 (.node 2 5
                  (.node 5 8
                   (.node 4 7 (.leaf false 1 2 3 7 4) (.node 4 8 (.leaf false 1 2 3 8 4) (.node 1 5 (.leaf false 1 2 3 7 5) (.leaf true 0 1 5 6 3))))
                   (.node 4 5 (.node 1 3 (.leaf false 1 2 5 4 3) (.leaf true 0 1 3 6 5)) (.leaf true 0 1 8 5 4)))
                  (.leaf true 0 1 7 2 5))
                 (.node 5 8
                  (.node 2 5 (.node 4 5 (.node 1 3 (.leaf false 1 2 5 4 3) (.leaf true 0 1 3 6 5)) (.leaf true 0 1 7 5 4)) (.leaf true 0 1 7 2 5))
                  (.node 4 7
                   (.leaf false 1 2 3 7 4)
                   (.node 4 8 (.leaf false 1 2 3 8 4) (.node 2 5 (.node 4 5 (.node 1 3 (.leaf false 1 2 5 4 3) (.leaf true 0 1 3 6 5)) (.leaf true 0 1 7 4 5)) (.leaf true 0 1 7 2 5))))))))
              (.leaf true 0 2 8 1 4)))
            (.leaf true 0 1 8 6 3))
           (.node 1 5
            (.node 1 6
             (.leaf false 1 2 3 4 6)
             (.node 5 8
              (.node 4 5 (.leaf false 1 2 3 4 5) (.leaf true 0 1 6 5 4))
              (.node 1 4
               (.node 1 7
                (.node 3 5 (.node 2 5 (.leaf false 1 2 5 3 4) (.leaf true 0 1 6 5 2)) (.leaf true 0 1 6 3 5))
                (.node 5 7
                 (.leaf false 1 2 3 7 5)
                 (.node 3 5
                  (.node 7 8
                   (.node 2 8
                    (.node 4 8 (.node 1 3 (.leaf false 1 2 6 4 3) (.leaf true 0 1 3 6 5)) (.node 4 5 (.leaf false 1 2 3 4 5) (.leaf true 0 1 6 5 4)))
                    (.node 2 5 (.leaf false 1 2 5 3 4) (.leaf true 0 1 6 5 2)))
                   (.leaf true 0 1 7 8 3))
                  (.leaf true 0 1 6 3 5))))
               (.leaf true 0 3 6 1 4))))
            (.leaf true 0 1 5 6 3))))
         (.leaf true 0 2 3 6 5))
        (.node 2 7 (.leaf false 2 6 4 3 7) (.leaf true 0 2 7 6 3)))
       (.node 5 7
        (.node 5 8
         (.node 4 7
          (.node 6 8
           (.leaf false 4 6 8 5 7)
           (.node 2 8
            (.node 1 7 (.leaf false 1 2 6 4 7) (.node 1 5 (.node 1 6 (.leaf false 1 5 7 4 6) (.node 3 8 (.leaf false 2 6 4 3 8) (.leaf true 0 1 6 8 3))) (.leaf true 0 1 5 6 3)))
            (.leaf true 0 2 8 6 3)))
          (.node 4 5
           (.node 6 7
            (.node 1 7
             (.node 6 8
              (.node 2 5
               (.node 1 4
                (.node 1 8
                 (.node 2 8
                  (.leaf false 1 2 8 5 4)
                  (.node 4 8
                   (.leaf false 1 2 5 4 8)
                   (.node 2 7 (.leaf false 1 2 7 5 4) (.node 3 8 (.node 7 8 (.leaf false 1 2 5 7 8) (.leaf true 0 2 7 8 4)) (.node 2 4 (.leaf false 1 2 4 5 7) (.leaf true 0 2 4 7 3))))))
                 (.node 7 8 (.leaf false 1 2 5 8 7) (.leaf true 0 1 8 7 3)))
                (.leaf true 0 1 4 7 3))
               (.leaf true 0 2 5 6 3))
              (.node 2 8 (.leaf false 1 2 8 5 7) (.leaf true 0 2 8 6 3)))
             (.node 1 5 (.leaf false 1 2 6 4 5) (.leaf true 0 1 5 6 3)))
            (.leaf true 0 3 6 7 4))
           (.leaf true 0 3 6 5 4)))
         (.node 3 8
          (.node 7 8
           (.node 3 5
            (.node 2 3
             (.node 1 8
              (.node 4 7
               (.node 2 7
                (.node 4 8
                 (.leaf false 1 2 3 4 8)
                 (.node 1 4
                  (.node 6 8 (.node 1 7 (.leaf false 1 2 3 4 7) (.node 1 6 (.leaf false 1 2 3 4 6) (.node 6 7 (.leaf false 1 2 6 7 4) (.leaf true 0 1 6 7 3)))) (.leaf true 0 3 6 8 4))
                  (.leaf true 0 1 4 8 5)))
                (.node 1 7 (.leaf false 1 2 3 4 7) (.node 1 5 (.node 1 6 (.leaf false 1 2 3 4 6) (.node 2 5 (.leaf false 1 2 5 3 8) (.leaf true 0 1 6 5 2))) (.leaf true 0 1 5 6 3))))
               (.node 6 7 (.leaf false 1 2 6 7 8) (.leaf true 0 3 6 7 4)))
              (.node 1 7 (.leaf false 1 2 3 5 7) (.node 6 7 (.leaf false 2 3 5 7 6) (.leaf true 0 1 7 6 3))))
             (.leaf true 0 2 3 6 5))
            (.node 1 6 (.node 1 3 (.leaf false 1 2 6 4 3) (.leaf true 0 1 3 6 5)) (.leaf true 0 1 6 3 5)))
           (.leaf true 0 3 7 8 5))
          (.node 1 8
           (.node 4 8
            (.leaf false 1 2 6 4 8)
            (.node 4 7
             (.node 2 5 (.leaf false 2 5 7 4 6) (.leaf true 0 2 5 6 3))
             (.node 4 5 (.node 6 7 (.node 1 5 (.leaf false 1 2 6 4 5) (.leaf true 0 1 5 6 3)) (.leaf true 0 3 6 7 4)) (.leaf true 0 3 6 5 4))))
           (.node 3 5 (.node 1 3 (.leaf false 1 2 6 4 3) (.leaf true 0 1 3 6 5)) (.leaf true 0 1 8 3 5)))))
        (.node 1 7
         (.node 4 7
          (.leaf false 1 2 6 4 7)
          (.node 3 8
           (.node 2 3
            (.node 1 4
             (.node 6 8
              (.node 7 8
               (.leaf false 1 2 3 8 7)
               (.node 1 8
                (.node 4 5 (.node 2 5 (.node 5 8 (.node 1 3 (.leaf false 1 2 5 4 3) (.leaf true 0 1 3 6 5)) (.leaf true 0 3 7 8 5)) (.leaf true 0 2 5 6 3)) (.leaf true 0 3 6 5 4))
                (.leaf true 0 1 8 7 3)))
              (.node 7 8 (.leaf false 1 2 3 8 7) (.node 1 8 (.node 4 8 (.leaf false 1 2 3 4 8) (.leaf true 0 3 6 8 4)) (.leaf true 0 1 8 6 3))))
             (.leaf true 0 1 4 7 3))
            (.leaf true 0 2 3 6 5))
           (.node 5 8
            (.node 4 8
             (.node 2 5 (.leaf false 2 5 8 4 6) (.leaf true 0 2 5 6 3))
             (.node 4 5 (.node 6 8 (.node 1 5 (.leaf false 1 2 6 4 5) (.leaf true 0 1 5 6 3)) (.leaf true 0 3 6 8 4)) (.leaf true 0 3 6 5 4)))
            (.node 7 8
             (.node 4 8
              (.node 6 7
               (.node 2 8
                (.node 1 4 (.node 2 3 (.node 1 6 (.leaf false 1 2 3 4 6) (.node 1 3 (.leaf false 1 2 6 4 3) (.leaf true 0 1 3 6 5))) (.leaf true 0 2 3 6 5)) (.leaf true 0 1 4 7 3))
                (.node 1 8 (.leaf false 1 2 6 4 8) (.node 1 3 (.leaf false 1 2 6 4 3) (.leaf true 0 1 3 6 5))))
               (.leaf true 0 3 6 7 4))
              (.node 4 5 (.node 6 8 (.leaf false 1 2 6 8 7) (.leaf true 0 3 6 8 4)) (.leaf true 0 3 6 5 4)))
             (.leaf true 0 3 7 8 5)))))
         (.node 1 3 (.leaf false 1 2 6 4 3) (.leaf true 0 1 3 6 5)))))
      (.node 5 7
       (.node 5 8
        (.node 1 5
         (.node 2 3
          (.node 3 7
           (.leaf false 1 2 3 7 5)
           (.node 4 7
            (.node 3 8
             (.leaf false 1 2 3 8 5)
             (.node 4 8
              (.node 3 5
               (.node 1 4
                (.node 2 7
                 (.node 2 8
                  (.node 1 7 (.leaf false 1 2 3 4 7) (.node 1 8 (.leaf false 1 2 3 4 8) (.node 1 6 (.leaf false 1 4 3 2 6) (.node 7 8 (.leaf false 1 2 7 8 4) (.leaf true 0 1 7 8 3)))))
                  (.node 6 8 (.leaf false 1 2 6 8 4) (.leaf true 0 2 8 6 3)))
                 (.node 2 8 (.node 6 7 (.leaf false 1 2 6 7 4) (.leaf true 0 2 7 6 3)) (.node 6 7 (.leaf false 1 2 6 7 4) (.leaf true 0 2 7 6 3))))
                (.leaf true 0 1 4 6 3))
               (.leaf true 0 3 5 6 4))
              (.node 3 5
               (.node 1 4
                (.node 2 7
                 (.node 1 8 (.leaf false 1 2 3 5 8) (.node 1 6 (.leaf false 1 4 3 2 6) (.node 1 7 (.leaf false 1 2 3 4 7) (.node 6 8 (.leaf false 1 2 6 8 5) (.leaf true 0 1 6 8 3)))))
                 (.node 6 7 (.leaf false 1 2 6 7 4) (.leaf true 0 2 7 6 3)))
                (.leaf true 0 1 4 6 3))
               (.leaf true 0 3 5 6 4))))
            (.node 3 8
             (.leaf false 1 2 3 8 5)
             (.node 4 8
              (.node 3 5
               (.node 1 4
                (.node 2 8
                 (.node 1 7 (.leaf false 1 2 3 5 7) (.node 1 6 (.leaf false 1 4 3 2 6) (.node 1 8 (.leaf false 1 2 3 4 8) (.node 6 7 (.leaf false 1 2 6 7 5) (.leaf true 0 1 6 7 3)))))
                 (.node 6 8 (.leaf false 1 2 6 8 4) (.leaf true 0 2 8 6 3)))
                (.leaf true 0 1 4 6 3))
               (.leaf true 0 3 5 6 4))
              (.node 6 7 (.leaf false 1 2 6 7 5) (.leaf true 0 3 6 7 4))))))
          (.leaf true 0 2 3 6 4))
         (.leaf true 0 1 5 6 3))
        (.node 3 8
         (.node 1 4 (.node 3 5 (.node 2 5 (.leaf false 1 2 5 3 4) (.leaf true 0 2 5 6 3)) (.leaf true 0 3 5 6 4)) (.leaf true 0 1 4 6 3))
         (.node 4 8
          (.node 6 8
           (.node 1 5
            (.node 4 5
             (.node 1 8
              (.node 6 7
               (.leaf false 1 2 6 7 5)
               (.node 7 8
                (.node 2 7
                 (.node 2 4 (.node 1 3 (.node 3 7 (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 2 3 6 4)) (.leaf true 0 3 7 6 4)) (.leaf true 0 1 3 6 4)) (.leaf true 0 2 4 6 3))
                 (.leaf true 0 2 7 6 3))
                (.node 2 7 (.node 4 7 (.leaf false 1 2 7 4 5) (.leaf true 0 3 6 7 4)) (.leaf true 0 2 7 6 3))))
              (.node 1 6 (.leaf false 1 5 4 8 6) (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 6 3 2))))
             (.leaf true 0 3 6 4 5))
            (.leaf true 0 1 5 6 3))
           (.leaf true 0 3 6 8 5))
          (.node 3 5 (.node 1 4 (.node 2 5 (.leaf false 1 2 5 3 4) (.leaf true 0 2 5 6 3)) (.leaf true 0 1 4 6 3)) (.leaf true 0 3 5 6 4)))))
       (.node 3 7
        (.node 6 7
         (.node 4 8
          (.node 6 8 (.leaf false 3 4 8 6 7) (.node 1 8 (.node 2 4 (.leaf false 2 4 3 7 6) (.leaf true 0 2 4 6 3)) (.leaf true 0 1 8 6 3)))
          (.node 3 8
           (.node 6 8 (.node 2 4 (.leaf false 2 4 3 7 6) (.leaf true 0 2 4 6 3)) (.leaf true 0 3 6 8 4))
           (.node 5 8
            (.node 3 5
             (.node 7 8
              (.node 1 8
               (.leaf false 1 2 6 7 8)
               (.node 1 5
                (.node 1 6
                 (.leaf false 1 5 3 7 6)
                 (.node 1 4
                  (.node 2 3
                   (.node 1 7 (.node 2 5 (.leaf false 1 2 5 3 4) (.leaf true 0 1 6 5 2)) (.node 4 7 (.leaf false 1 2 3 7 4) (.node 6 8 (.leaf false 1 2 6 8 5) (.leaf true 0 1 6 8 3))))
                   (.leaf true 0 1 6 3 2))
                  (.leaf true 0 1 4 6 3)))
                (.leaf true 0 1 5 6 3)))
              (.leaf true 0 3 8 7 5))
             (.leaf true 0 3 5 6 4))
            (.node 1 8
             (.node 3 5 (.node 7 8 (.leaf false 1 2 6 7 8) (.leaf true 0 3 8 7 5)) (.leaf true 0 3 5 6 4))
             (.node 1 4
              (.node 3 5
               (.node 1 5
                (.node 2 3
                 (.node 4 7
                  (.leaf false 1 2 3 7 4)
                  (.node 1 7
                   (.node 2 4 (.leaf false 1 2 4 3 5) (.leaf true 0 1 8 4 2))
                   (.node 1 6 (.leaf false 1 2 3 7 6) (.node 7 8 (.node 4 5 (.leaf false 1 2 3 4 5) (.leaf true 0 1 6 4 5)) (.leaf true 0 1 7 8 3)))))
                 (.leaf true 0 1 8 3 2))
                (.leaf true 0 1 5 6 3))
               (.leaf true 0 1 8 3 5))
              (.leaf true 0 1 4 6 3))))))
         (.leaf true 0 3 6 7 5))
        (.node 4 7
         (.node 6 7
          (.node 3 8
           (.node 1 3
            (.node 6 8
             (.leaf false 1 2 6 8 3)
             (.node 7 8
              (.node 2 8
               (.node 1 7 (.node 2 4 (.node 1 8 (.leaf false 1 2 4 3 8) (.leaf true 0 1 8 6 3)) (.leaf true 0 2 4 6 3)) (.node 1 4 (.leaf false 1 2 6 7 4) (.leaf true 0 1 4 6 3)))
               (.leaf true 0 2 8 6 3))
              (.node 2 8 (.node 4 8 (.leaf false 1 2 8 4 3) (.leaf true 0 3 6 8 4)) (.leaf true 0 2 8 6 3))))
            (.leaf true 0 1 3 6 4))
           (.node 5 8
            (.node 4 8
             (.node 1 7
              (.node 6 8 (.node 1 5 (.leaf false 1 2 6 8 5) (.leaf true 0 1 5 6 3)) (.leaf true 0 3 8 6 4))
              (.node 1 6
               (.node 1 4 (.leaf false 1 2 6 7 4) (.leaf true 0 1 4 6 3))
               (.node 3 5 (.node 1 5 (.node 2 3 (.leaf false 2 3 4 7 6) (.leaf true 0 1 6 3 2)) (.leaf true 0 1 5 6 3)) (.leaf true 0 1 6 3 5))))
             (.node 4 5
              (.node 7 8
               (.node 1 8
                (.leaf false 1 2 6 7 8)
                (.node 1 5
                 (.node 1 6 (.leaf false 1 5 4 7 6) (.node 1 7 (.node 6 8 (.leaf false 1 2 6 8 5) (.leaf true 0 1 6 8 3)) (.node 6 8 (.leaf false 1 2 6 8 5) (.leaf true 0 1 6 8 3))))
                 (.leaf true 0 1 5 6 3)))
               (.leaf true 0 3 7 8 4))
              (.leaf true 0 3 6 4 5)))
            (.node 4 8
             (.node 6 8
              (.node 1 7
               (.node 1 8
                (.node 2 4 (.node 1 3 (.node 2 7 (.leaf false 1 2 7 4 3) (.node 2 3 (.leaf false 1 2 3 4 7) (.leaf true 0 2 3 6 4))) (.leaf true 0 1 3 6 4)) (.leaf true 0 2 4 6 3))
                (.node 2 8 (.leaf false 1 2 8 4 7) (.node 2 3 (.leaf false 1 2 3 4 7) (.leaf true 0 1 8 2 3))))
               (.node 1 8
                (.node 2 7 (.leaf false 1 2 7 4 8) (.node 2 3 (.leaf false 1 2 3 4 8) (.leaf true 0 1 7 2 3)))
                (.node 1 3
                 (.node 1 6
                  (.leaf false 1 3 4 7 6)
                  (.node 0 7
                   (.node 0 8 (.node 3 5 (.node 2 5 (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 6 3)) (.leaf true 0 1 6 5 2)) (.leaf true 0 1 6 3 5)) (.leaf true 0 1 6 3 8))
                   (.leaf true 0 1 6 3 7)))
                 (.leaf true 0 1 3 6 4))))
              (.leaf true 0 3 6 8 5))
             (.node 4 5
              (.node 7 8
               (.node 1 8 (.leaf false 1 2 6 7 8) (.node 1 3 (.node 1 5 (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 8 3 2)) (.leaf true 0 1 5 6 3)) (.leaf true 0 1 3 6 4)))
               (.leaf true 0 3 7 8 4))
              (.leaf true 0 3 6 4 5)))))
          (.leaf true 0 3 6 7 5))
         (.node 3 5
          (.node 1 4
           (.node 5 8
            (.node 2 5 (.leaf false 1 2 5 3 4) (.leaf true 0 2 5 6 3))
            (.node 3 8
             (.node 6 8 (.node 2 5 (.leaf false 1 2 5 3 4) (.leaf true 0 2 5 6 3)) (.leaf true 0 3 6 8 5))
             (.node 7 8
              (.node 4 8
               (.node 6 8 (.leaf false 1 2 6 8 4) (.leaf true 0 3 6 8 5))
               (.node 0 6
                (.node 0 7
                 (.node 6 8
                  (.node 4 5
                   (.node 0 8 (.node 6 7 (.node 1 3 (.node 2 5 (.leaf false 1 2 5 3 4) (.leaf true 0 2 5 6 3)) (.leaf true 0 1 3 6 4)) (.leaf true 0 3 6 7 4)) (.leaf true 0 3 6 4 8))
                   (.leaf true 0 3 6 4 5))
                  (.leaf true 0 3 6 8 4))
                 (.leaf true 0 3 6 4 7))
                (.leaf true 0 3 7 4 6)))
              (.leaf true 0 3 7 8 5))))
           (.leaf true 0 1 4 6 3))
          (.leaf true 0 3 5 6 4)))))))
    (.node 1 6
     (.node 3 6
      (.node 2 7
       (.node 6 7
        (.node 2 3
         (.node 4 8
          (.node 2 8
           (.node 6 8
            (.node 4 7
             (.node 1 4
              (.node 3 7
               (.leaf false 1 2 3 7 4)
               (.node 1 7
                (.leaf false 1 2 3 4 7)
                (.node 3 8
                 (.leaf false 1 2 3 8 4)
                 (.node 1 8
                  (.leaf false 1 2 3 4 8)
                  (.node 5 7
                   (.node 3 5 (.node 4 5 (.leaf false 1 2 3 5 4) (.leaf true 0 2 6 5 4)) (.leaf true 0 1 7 3 5))
                   (.node 5 8 (.node 7 8 (.leaf false 1 2 7 8 4) (.leaf true 0 1 7 8 3)) (.node 1 3 (.leaf false 1 2 7 4 3) (.leaf true 0 1 3 7 5))))))))
              (.node 4 6 (.leaf false 1 2 3 4 6) (.leaf true 0 1 4 6 2)))
             (.node 1 4
              (.node 3 7
               (.leaf false 1 2 3 7 6)
               (.node 4 6
                (.leaf false 1 2 3 4 6)
                (.node 5 7
                 (.node 3 5 (.node 4 5 (.leaf false 1 2 3 5 4) (.leaf true 0 2 6 4 5)) (.leaf true 0 2 6 5 3))
                 (.node 1 7 (.leaf false 1 2 3 6 7) (.node 3 5 (.node 1 5 (.node 2 5 (.leaf false 1 2 5 3 4) (.leaf true 0 1 7 5 2)) (.leaf true 0 1 5 6 2)) (.leaf true 0 1 7 3 5))))))
              (.node 4 6 (.leaf false 1 2 3 4 6) (.leaf true 0 1 4 6 2))))
            (.node 1 8 (.leaf false 1 2 3 4 8) (.leaf true 0 1 8 6 2)))
           (.node 1 8
            (.leaf false 1 2 3 4 8)
            (.node 1 4
             (.node 7 8
              (.leaf false 1 2 7 8 4)
              (.node 4 7
               (.node 1 5 (.node 5 7 (.node 3 5 (.node 2 4 (.leaf false 1 2 4 3 5) (.leaf true 0 1 8 2 4)) (.leaf true 0 2 6 5 3)) (.leaf true 0 1 8 7 5)) (.leaf true 0 1 5 6 2))
               (.leaf true 0 1 8 7 4)))
             (.leaf true 0 2 8 1 4))))
          (.node 2 8
           (.node 6 8
            (.node 3 8
             (.leaf false 1 2 3 8 6)
             (.node 1 4
              (.node 4 7
               (.node 4 6
                (.leaf false 1 2 3 4 6)
                (.node 5 8
                 (.node 3 5 (.node 4 5 (.leaf false 1 2 3 5 4) (.leaf true 0 2 6 4 5)) (.leaf true 0 2 6 5 3))
                 (.node 1 8 (.leaf false 1 2 3 6 8) (.node 3 5 (.node 1 5 (.node 2 5 (.leaf false 1 2 5 3 4) (.leaf true 0 1 8 5 2)) (.leaf true 0 1 5 6 2)) (.leaf true 0 1 8 3 5)))))
               (.node 3 7
                (.leaf false 1 2 3 7 6)
                (.node 5 7
                 (.node 3 5
                  (.node 5 8
                   (.node 1 7 (.leaf false 1 2 3 5 7) (.node 1 8 (.leaf false 1 2 3 5 8) (.node 4 5 (.leaf false 1 2 3 5 4) (.leaf true 0 1 7 4 5))))
                   (.node 1 5 (.node 2 4 (.leaf false 1 2 4 3 5) (.leaf true 0 2 4 7 3)) (.leaf true 0 1 5 6 2)))
                  (.leaf true 0 2 6 5 3))
                 (.node 5 8
                  (.node 3 5 (.node 1 5 (.node 2 4 (.leaf false 1 2 4 3 5) (.leaf true 0 2 4 7 3)) (.leaf true 0 1 5 6 2)) (.leaf true 0 2 6 5 3))
                  (.node 1 7
                   (.leaf false 1 2 3 6 7)
                   (.node 1 8 (.leaf false 1 2 3 6 8) (.node 3 5 (.node 1 5 (.node 2 4 (.leaf false 1 2 4 3 5) (.leaf true 0 1 7 4 2)) (.leaf true 0 1 5 6 2)) (.leaf true 0 1 7 3 5))))))))
              (.leaf true 0 1 4 8 3)))
            (.leaf true 0 2 6 8 4))
           (.node 4 5
            (.node 4 6
             (.leaf false 1 2 3 4 6)
             (.node 5 8
              (.node 1 5 (.leaf false 1 2 3 4 5) (.leaf true 0 1 5 6 2))
              (.node 1 4
               (.node 4 7
                (.node 2 5 (.node 3 5 (.leaf false 1 2 3 5 4) (.leaf true 0 2 6 5 3)) (.leaf true 0 2 5 6 4))
                (.node 5 7
                 (.leaf false 1 2 7 5 4)
                 (.node 2 5
                  (.node 7 8
                   (.node 3 8
                    (.node 1 8 (.node 2 4 (.leaf false 1 2 4 3 6) (.leaf true 0 2 4 6 5)) (.node 1 5 (.leaf false 1 2 3 4 5) (.leaf true 0 1 5 6 2)))
                    (.node 3 5 (.leaf false 1 2 3 5 4) (.leaf true 0 2 6 5 3)))
                   (.leaf true 0 2 8 7 4))
                  (.leaf true 0 2 5 6 4))))
               (.leaf true 0 1 4 6 2))))
            (.leaf true 0 2 6 5 4))))
         (.leaf true 0 3 2 6 5))
        (.node 3 7 (.leaf false 1 2 7 3 6) (.leaf true 0 2 6 7 3)))
       (.node 5 7
        (.node 5 8
         (.node 1 7
          (.node 6 8
           (.leaf false 1 6 8 5 7)
           (.node 3 8
            (.node 4 7 (.leaf false 1 6 3 4 7) (.node 4 5 (.node 4 6 (.leaf false 1 6 4 5 7) (.node 2 8 (.leaf false 1 2 8 3 6) (.leaf true 0 2 8 6 4))) (.leaf true 0 2 6 5 4)))
            (.leaf true 0 2 6 8 3)))
          (.node 1 5
           (.node 6 7
            (.node 4 7
             (.node 6 8
              (.node 3 5
               (.node 1 4
                (.node 4 8
                 (.node 3 8
                  (.leaf false 1 4 3 8 5)
                  (.node 1 8
                   (.leaf false 1 4 3 5 8)
                   (.node 3 7 (.leaf false 1 4 3 7 5) (.node 2 8 (.node 7 8 (.leaf false 1 2 8 7 4) (.leaf true 0 1 7 8 3)) (.node 1 3 (.leaf false 1 3 4 7 5) (.leaf true 0 1 3 7 2))))))
                 (.node 7 8 (.leaf false 1 4 7 8 5) (.leaf true 0 1 7 8 4)))
                (.leaf true 0 2 7 1 4))
               (.leaf true 0 2 6 5 3))
              (.node 3 8 (.leaf false 1 5 8 3 6) (.leaf true 0 2 6 8 3)))
             (.node 4 5 (.leaf false 1 5 4 3 6) (.leaf true 0 1 7 4 5)))
            (.leaf true 0 1 7 6 2))
           (.leaf true 0 1 5 6 2)))
         (.node 2 8
          (.node 7 8
           (.node 2 5
            (.node 2 3
             (.node 4 8
              (.node 1 7
               (.node 3 7
                (.node 1 8
                 (.leaf false 1 2 3 4 8)
                 (.node 1 4
                  (.node 6 8 (.node 4 7 (.leaf false 1 2 3 4 7) (.node 4 6 (.leaf false 1 2 3 4 6) (.node 6 7 (.leaf false 1 2 3 6 7) (.leaf true 0 2 6 7 4)))) (.leaf true 0 1 8 6 2))
                  (.leaf true 0 4 1 8 5)))
                (.node 4 7 (.leaf false 1 2 3 4 7) (.node 4 5 (.node 4 6 (.leaf false 1 2 3 4 6) (.node 3 5 (.leaf false 1 2 3 5 7) (.leaf true 0 2 6 5 3))) (.leaf true 0 2 6 5 4))))
               (.node 6 7 (.leaf false 1 2 5 7 6) (.leaf true 0 1 7 6 2)))
              (.node 4 7 (.leaf false 2 3 4 7 5) (.node 6 7 (.leaf false 1 2 5 7 6) (.leaf true 0 2 6 7 4))))
             (.leaf true 0 3 2 6 5))
            (.node 4 6 (.node 2 3 (.leaf false 1 2 3 4 6) (.leaf true 0 3 2 6 5)) (.leaf true 0 2 5 6 4)))
           (.leaf true 0 2 7 8 5))
          (.node 4 8
           (.node 1 8
            (.leaf false 1 6 3 4 8)
            (.node 1 7
             (.node 3 5 (.leaf false 1 6 3 5 7) (.leaf true 0 1 8 5 3))
             (.node 1 5 (.node 6 7 (.node 4 5 (.leaf false 1 5 4 3 6) (.leaf true 0 1 8 5 4)) (.leaf true 0 1 7 6 2)) (.leaf true 0 1 5 6 2))))
           (.node 2 5 (.node 2 4 (.leaf false 1 2 4 3 6) (.leaf true 0 2 4 8 5)) (.leaf true 0 2 5 8 4)))))
        (.node 4 7
         (.node 1 7
          (.leaf false 1 6 3 4 7)
          (.node 2 8
           (.node 2 3
            (.node 1 4
             (.node 6 8
              (.node 7 8
               (.leaf false 1 2 8 7 4)
               (.node 4 8
                (.node 1 5 (.node 3 5 (.node 5 8 (.node 2 4 (.leaf false 1 2 4 3 5) (.leaf true 0 1 7 2 4)) (.leaf true 0 1 7 8 5)) (.leaf true 0 1 7 5 3)) (.leaf true 0 1 5 6 2))
                (.leaf true 0 1 7 8 4)))
              (.node 7 8 (.leaf false 1 2 8 7 4) (.node 4 8 (.node 1 8 (.leaf false 1 2 3 4 8) (.leaf true 0 1 8 6 2)) (.leaf true 0 1 7 8 4))))
             (.leaf true 0 2 7 1 4))
            (.leaf true 0 1 7 2 3))
           (.node 5 8
            (.node 1 8
             (.node 3 5 (.leaf false 1 6 3 5 8) (.leaf true 0 1 7 5 3))
             (.node 1 5 (.node 6 8 (.node 4 5 (.leaf false 1 5 4 3 6) (.leaf true 0 1 7 5 4)) (.leaf true 0 1 8 6 2)) (.leaf true 0 1 5 6 2)))
            (.node 7 8
             (.node 1 8
              (.node 6 7
               (.node 3 8
                (.node 1 4 (.node 2 3 (.node 4 6 (.leaf false 1 2 3 4 6) (.node 2 4 (.leaf false 1 2 4 3 6) (.leaf true 0 1 7 2 4))) (.leaf true 0 1 7 2 3)) (.leaf true 0 2 7 1 4))
                (.node 4 8 (.leaf false 1 6 3 4 8) (.node 2 4 (.leaf false 1 2 4 3 6) (.leaf true 0 1 7 2 4))))
               (.leaf true 0 1 7 6 2))
              (.node 1 5 (.node 6 8 (.leaf false 3 4 7 8 6) (.leaf true 0 1 8 6 2)) (.leaf true 0 1 5 6 2)))
             (.leaf true 0 1 7 8 2)))))
         (.node 2 4 (.leaf false 1 2 4 3 6) (.leaf true 0 2 4 7 5)))))
      (.node 4 6
       (.node 2 7
        (.node 3 8
         (.node 6 7
          (.node 6 8
           (.node 1 3
            (.node 2 4
             (.node 3 7
              (.node 2 8
               (.node 4 7
                (.leaf false 1 2 4 7 3)
                (.node 1 7 (.leaf false 1 2 4 3 7) (.node 4 8 (.leaf false 1 2 4 8 3) (.node 1 8 (.leaf false 1 2 4 3 8) (.node 7 8 (.leaf false 1 2 7 8 3) (.leaf true 0 1 7 8 4))))))
               (.node 4 8
                (.leaf false 1 2 4 8 3)
                (.node 5 8
                 (.node 4 5 (.node 2 5 (.leaf false 1 2 5 4 3) (.leaf true 0 2 5 6 3)) (.leaf true 0 2 6 5 4))
                 (.node 1 8 (.leaf false 1 2 4 3 8) (.node 4 5 (.node 1 5 (.node 3 5 (.leaf false 1 2 4 3 5) (.leaf true 0 1 8 5 3)) (.leaf true 0 1 5 6 2)) (.leaf true 0 1 8 4 5))))))
              (.node 2 8
               (.node 4 7
                (.leaf false 1 2 4 7 6)
                (.node 5 7
                 (.node 4 5 (.node 3 5 (.leaf false 1 2 4 5 3) (.leaf true 0 2 6 3 5)) (.leaf true 0 2 6 5 4))
                 (.node 1 7 (.leaf false 1 2 4 6 7) (.node 4 5 (.node 1 5 (.node 2 5 (.leaf false 1 2 5 4 3) (.leaf true 0 1 7 5 2)) (.leaf true 0 1 5 6 2)) (.leaf true 0 1 7 4 5)))))
               (.node 7 8 (.leaf false 1 2 7 8 3) (.leaf true 0 2 8 7 3))))
             (.leaf true 0 3 6 2 4))
            (.leaf true 0 1 3 6 2))
           (.node 1 8 (.leaf false 1 6 4 3 8) (.leaf true 0 1 8 6 2)))
          (.node 4 7 (.leaf false 1 2 7 4 6) (.leaf true 0 2 6 7 4)))
         (.node 5 8
          (.node 2 8
           (.node 6 8
            (.node 6 7
             (.node 2 4
              (.node 1 5
               (.node 5 7
                (.node 4 8
                 (.leaf false 1 2 4 8 5)
                 (.node 4 5
                  (.node 4 7
                   (.leaf false 1 2 4 7 5)
                   (.node 1 7
                    (.leaf false 1 2 4 5 7)
                    (.node 1 8 (.leaf false 1 2 4 5 8) (.node 3 7 (.node 7 8 (.leaf false 1 2 7 8 5) (.leaf true 0 1 7 8 3)) (.node 1 4 (.leaf false 1 2 7 5 4) (.leaf true 0 1 4 7 3))))))
                  (.leaf true 0 2 6 5 4)))
                (.node 3 7
                 (.node 7 8 (.leaf false 1 2 7 8 5) (.leaf true 0 3 8 7 5))
                 (.node 4 5 (.node 1 7 (.leaf false 1 2 4 6 7) (.node 2 5 (.leaf false 1 2 5 4 6) (.leaf true 0 1 7 5 2))) (.leaf true 0 2 6 5 4))))
               (.leaf true 0 1 5 6 2))
              (.leaf true 0 3 6 2 4))
             (.node 4 7 (.leaf false 1 2 7 4 6) (.leaf true 0 2 6 7 4)))
            (.leaf true 0 2 6 8 3))
           (.node 2 5
            (.node 6 7
             (.node 4 5 (.leaf false 1 2 5 4 6) (.leaf true 0 2 6 5 4))
             (.node 7 8
              (.node 1 8 (.node 4 7 (.leaf false 1 2 7 4 6) (.leaf true 0 2 6 7 4)) (.node 6 8 (.leaf false 1 2 5 8 6) (.leaf true 0 1 8 6 2)))
              (.node 4 7 (.leaf false 1 2 7 4 6) (.leaf true 0 2 6 7 4))))
            (.leaf true 0 2 5 6 3)))
          (.node 2 8
           (.node 6 8
            (.node 6 7
             (.node 4 8
              (.leaf false 1 2 8 4 6)
              (.node 2 4
               (.node 1 3
                (.node 3 7
                 (.node 1 8 (.leaf false 1 2 4 6 8) (.node 4 5 (.node 1 5 (.node 2 5 (.leaf false 1 2 5 4 3) (.leaf true 0 1 8 5 2)) (.leaf true 0 1 5 6 2)) (.leaf true 0 1 8 4 5)))
                 (.node 5 7
                  (.node 1 5 (.node 4 7 (.leaf false 1 2 4 7 5) (.node 4 5 (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 2 3 6 5)) (.leaf true 0 2 6 5 4))) (.leaf true 0 1 5 6 2))
                  (.node 4 7 (.leaf false 1 2 4 7 6) (.node 4 5 (.node 1 5 (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 2 3 6 5)) (.leaf true 0 1 5 6 2)) (.leaf true 0 2 6 5 4)))))
                (.leaf true 0 1 3 6 2))
               (.leaf true 0 2 4 8 3)))
             (.node 4 7 (.leaf false 1 2 7 4 6) (.leaf true 0 2 6 7 4)))
            (.leaf true 0 2 6 8 3))
           (.node 2 3 (.leaf false 1 2 3 4 6) (.leaf true 0 2 3 6 5)))))
        (.node 5 7
         (.node 3 7
          (.node 5 8
           (.node 6 7
            (.node 6 8
             (.node 4 5
              (.node 1 5
               (.node 3 8
                (.node 1 7
                 (.leaf false 1 5 4 3 7)
                 (.node 1 3
                  (.node 1 8
                   (.leaf false 1 3 4 5 8)
                   (.node 4 8
                    (.leaf false 1 3 4 8 5)
                    (.node 4 7 (.leaf false 1 3 4 7 5) (.node 2 8 (.node 7 8 (.leaf false 1 2 8 7 3) (.leaf true 0 1 7 8 4)) (.node 1 4 (.leaf false 1 3 7 5 4) (.leaf true 0 1 4 7 2))))))
                  (.leaf true 0 1 3 6 2)))
                (.node 2 8
                 (.node 7 8 (.leaf false 1 2 8 7 5) (.leaf true 0 2 7 8 3))
                 (.node 1 3 (.node 4 8 (.leaf false 1 3 4 8 5) (.node 3 5 (.leaf false 1 3 5 4 6) (.leaf true 0 2 6 3 5))) (.leaf true 0 1 3 6 2))))
               (.leaf true 0 1 5 6 2))
              (.leaf true 0 2 6 5 4))
             (.node 4 8 (.leaf false 3 4 8 5 7) (.leaf true 0 2 6 8 4)))
            (.leaf true 0 2 7 6 3))
           (.node 2 8
            (.node 2 5 (.node 7 8 (.node 1 3 (.leaf false 1 2 5 7 3) (.leaf true 0 1 3 6 2)) (.leaf true 0 2 7 8 5)) (.leaf true 0 2 5 6 3))
            (.node 3 8
             (.node 6 7
              (.node 1 8
               (.leaf false 1 6 4 3 8)
               (.node 6 8
                (.node 1 3
                 (.node 4 5
                  (.node 1 5 (.node 4 8 (.leaf false 1 3 4 8 6) (.node 2 4 (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 8 2 3)) (.leaf true 0 1 8 2 4))) (.leaf true 0 1 5 6 2))
                  (.leaf true 0 1 8 5 4))
                 (.leaf true 0 1 3 6 2))
                (.leaf true 0 1 8 6 2)))
              (.leaf true 0 2 7 6 3))
             (.node 2 5 (.node 2 3 (.leaf false 1 2 3 4 6) (.leaf true 0 2 3 6 5)) (.leaf true 0 2 5 6 3)))))
          (.node 2 5
           (.node 2 8
            (.node 6 8
             (.node 4 5 (.leaf false 1 2 5 4 6) (.leaf true 0 2 6 5 4))
             (.node 7 8
              (.node 1 7 (.node 4 8 (.leaf false 1 2 8 4 6) (.leaf true 0 2 6 8 4)) (.node 6 7 (.leaf false 1 2 5 7 6) (.leaf true 0 1 7 6 2)))
              (.node 4 8 (.leaf false 1 2 8 4 6) (.leaf true 0 2 6 8 4))))
            (.node 3 8
             (.node 5 8
              (.node 6 8 (.leaf false 1 2 5 8 6) (.leaf true 0 2 8 6 3))
              (.node 7 8
               (.node 3 5
                (.node 1 8
                 (.leaf false 1 2 5 3 8)
                 (.node 1 3 (.node 1 7 (.node 4 5 (.leaf false 1 2 5 4 3) (.leaf true 0 1 8 5 4)) (.node 6 7 (.leaf false 1 2 5 7 6) (.leaf true 0 1 7 6 2))) (.leaf true 0 1 3 6 2)))
                (.leaf true 0 2 6 3 5))
               (.leaf true 0 2 7 8 5)))
             (.node 5 8
              (.node 6 7 (.leaf false 1 2 5 7 6) (.leaf true 0 2 6 7 3))
              (.node 7 8 (.node 3 5 (.node 6 7 (.leaf false 1 2 5 7 6) (.leaf true 0 2 6 7 3)) (.leaf true 0 2 6 3 5)) (.leaf true 0 2 7 8 3)))))
           (.leaf true 0 2 5 6 3)))
         (.node 3 7
          (.node 6 7
           (.node 2 8
            (.node 2 3 (.leaf false 1 2 3 4 6) (.leaf true 0 2 3 6 5))
            (.node 5 8
             (.node 6 8
              (.node 3 8
               (.node 1 7
                (.leaf false 1 6 4 3 7)
                (.node 1 3
                 (.node 4 5
                  (.node 1 5 (.node 4 7 (.leaf false 1 3 4 7 6) (.node 2 4 (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 7 2 3)) (.leaf true 0 1 7 2 4))) (.leaf true 0 1 5 6 2))
                  (.leaf true 0 1 7 5 4))
                 (.leaf true 0 1 3 6 2)))
               (.node 3 5 (.leaf false 3 4 6 8 5) (.leaf true 0 2 6 3 5)))
              (.leaf true 0 2 8 6 3))
             (.node 3 8
              (.node 6 8
               (.node 1 7
                (.leaf false 1 6 4 3 7)
                (.node 1 8
                 (.leaf false 1 6 4 3 8)
                 (.node 1 3
                  (.node 2 4 (.node 1 5 (.node 4 5 (.node 2 3 (.leaf false 1 2 3 4 5) (.leaf true 0 1 7 2 3)) (.leaf true 0 1 7 5 4)) (.leaf true 0 1 5 6 2)) (.leaf true 0 1 7 2 4))
                  (.leaf true 0 1 3 6 2))))
               (.leaf true 0 2 6 8 5))
              (.node 2 3 (.leaf false 1 2 3 4 6) (.leaf true 0 2 3 6 5)))))
           (.leaf true 0 2 6 7 5))
          (.node 2 3 (.leaf false 1 2 3 4 6) (.leaf true 0 2 3 6 5)))))
       (.node 2 5
        (.node 3 5
         (.node 4 7
          (.node 2 8
           (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 6 2))
           (.node 5 8
            (.node 4 8
             (.node 2 4
              (.node 1 3
               (.node 5 7
                (.node 1 8
                 (.node 3 7 (.leaf false 1 2 4 7 3) (.node 2 7 (.leaf false 1 2 7 4 3) (.node 3 8 (.leaf false 1 2 4 3 8) (.node 6 7 (.leaf false 1 2 4 7 6) (.leaf true 0 2 6 7 3)))))
                 (.node 3 8 (.leaf false 1 2 4 8 3) (.node 6 8 (.leaf false 1 2 4 8 6) (.leaf true 0 1 8 6 2))))
                (.node 2 7 (.leaf false 1 2 7 4 3) (.node 3 7 (.leaf false 1 2 4 7 3) (.node 6 8 (.leaf false 1 2 4 8 6) (.leaf true 0 2 8 6 3)))))
               (.leaf true 0 1 3 6 2))
              (.leaf true 0 2 4 6 3))
             (.node 3 8
              (.node 1 8 (.leaf false 1 2 5 3 8) (.node 6 8 (.leaf false 1 2 5 8 6) (.leaf true 0 1 8 6 2)))
              (.node 2 4 (.node 1 3 (.node 2 7 (.leaf false 1 2 7 4 3) (.node 7 8 (.leaf false 2 4 7 8 5) (.leaf true 0 2 7 8 3))) (.leaf true 0 1 3 6 2)) (.leaf true 0 2 4 6 3))))
            (.node 2 4
             (.node 5 7
              (.node 1 3
               (.node 4 8
                (.node 3 8 (.leaf false 1 2 4 8 3) (.node 2 7 (.leaf false 1 2 7 4 3) (.node 6 7 (.leaf false 1 2 4 7 6) (.leaf true 0 2 7 6 3))))
                (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 6 2)))
               (.leaf true 0 1 3 6 2))
              (.node 3 8
               (.node 2 7 (.leaf false 2 5 3 4 7) (.node 6 7 (.leaf false 1 2 4 7 6) (.leaf true 0 2 6 7 5)))
               (.node 3 7 (.leaf false 2 4 7 3 5) (.node 6 7 (.leaf false 1 2 4 7 6) (.leaf true 0 2 6 7 3)))))
             (.leaf true 0 2 4 6 3))))
          (.node 3 7
           (.node 2 7
            (.node 5 8
             (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 6 2))
             (.node 4 8
              (.node 2 8
               (.leaf false 2 5 3 4 8)
               (.node 2 4
                (.node 7 8 (.node 1 8 (.node 1 5 (.leaf false 1 2 4 3 5) (.leaf true 0 1 5 6 2)) (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 6 2))) (.leaf true 0 2 8 7 4))
                (.leaf true 0 2 4 6 3)))
              (.node 3 8
               (.node 2 8
                (.node 1 5 (.leaf false 1 2 7 3 5) (.leaf true 0 1 5 6 2))
                (.node 2 4 (.node 1 8 (.leaf false 1 2 4 3 8) (.node 6 8 (.node 1 5 (.leaf false 1 2 4 3 5) (.leaf true 0 1 5 6 2)) (.leaf true 0 1 8 6 2))) (.leaf true 0 2 4 6 3)))
               (.node 2 4 (.node 1 5 (.leaf false 1 2 4 3 5) (.leaf true 0 1 5 6 2)) (.leaf true 0 2 4 6 3)))))
            (.node 4 8
             (.node 5 7
              (.node 1 7 (.leaf false 1 2 5 3 7) (.node 6 7 (.leaf false 1 2 5 7 6) (.leaf true 0 1 7 6 2)))
              (.node 2 4
               (.node 5 8
                (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 6 2))
                (.node 7 8
                 (.node 1 7
                  (.leaf false 1 2 4 3 7)
                  (.node 6 7
                   (.node 1 3
                    (.node 2 8 (.leaf false 1 2 8 4 3) (.node 1 8 (.node 4 5 (.leaf false 1 2 4 5 3) (.leaf true 0 1 7 4 5)) (.node 6 8 (.leaf false 1 2 4 8 6) (.leaf true 0 1 8 6 2))))
                    (.leaf true 0 1 3 6 2))
                   (.leaf true 0 1 7 6 2)))
                 (.leaf true 0 2 7 8 5)))
               (.leaf true 0 2 4 6 3)))
             (.node 2 8
              (.node 5 7 (.node 3 8 (.leaf false 2 5 7 3 8) (.node 7 8 (.leaf false 2 5 3 7 8) (.leaf true 0 2 7 8 3))) (.node 7 8 (.leaf false 2 5 3 7 8) (.leaf true 0 2 7 8 4)))
              (.node 6 7
               (.node 6 8
                (.node 5 8
                 (.leaf false 1 2 5 8 6)
                 (.node 2 4
                  (.node 5 7
                   (.leaf false 1 2 5 7 6)
                   (.node 0 7
                    (.node 0 8 (.node 0 6 (.node 4 5 (.node 2 3 (.leaf false 1 2 3 7 6) (.leaf true 0 2 3 6 4)) (.leaf true 0 2 6 4 5)) (.leaf true 0 2 7 4 6)) (.leaf true 0 2 6 4 8))
                    (.leaf true 0 2 6 4 7)))
                  (.leaf true 0 2 4 6 3)))
                (.leaf true 0 2 6 8 4))
               (.leaf true 0 2 6 7 4)))))
           (.node 2 4
            (.node 4 8
             (.node 1 3
              (.node 5 8
               (.node 5 7
                (.node 2 7 (.leaf false 1 2 7 5 3) (.node 2 8 (.leaf false 1 2 8 4 3) (.node 6 8 (.leaf false 1 2 4 8 6) (.leaf true 0 2 8 6 3))))
                (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 1 4 6 2)))
               (.node 7 8 (.node 5 7 (.leaf false 2 4 8 7 5) (.node 3 8 (.leaf false 1 2 4 8 3) (.node 6 8 (.leaf false 1 2 4 8 6) (.leaf true 0 2 6 8 3)))) (.leaf true 0 3 7 8 5)))
              (.leaf true 0 1 3 6 2))
             (.node 3 8
              (.node 5 7
               (.node 2 8
                (.node 1 3
                 (.node 7 8
                  (.node 1 7 (.node 2 7 (.leaf false 1 2 7 5 3) (.node 4 5 (.leaf false 1 2 4 5 3) (.leaf true 0 2 6 4 5))) (.node 1 5 (.leaf false 1 2 4 3 5) (.leaf true 0 1 5 6 2)))
                  (.leaf true 0 3 7 8 4))
                 (.leaf true 0 1 3 6 2))
                (.node 7 8 (.node 2 7 (.leaf false 2 4 3 5 7) (.node 6 7 (.leaf false 1 2 5 7 6) (.leaf true 0 2 6 7 3))) (.leaf true 0 2 8 7 3)))
               (.node 7 8
                (.node 1 3
                 (.node 2 7 (.leaf false 1 2 7 8 3) (.node 2 8 (.node 4 5 (.leaf false 1 2 4 5 3) (.leaf true 0 2 6 4 5)) (.node 4 5 (.leaf false 1 2 4 5 3) (.leaf true 0 2 6 4 5))))
                 (.leaf true 0 1 3 6 2))
                (.leaf true 0 3 7 8 4)))
              (.node 6 7
               (.node 6 8
                (.node 1 3 (.node 5 7 (.leaf false 1 2 5 7 6) (.node 5 8 (.leaf false 1 2 5 8 6) (.node 4 5 (.leaf false 1 2 4 5 3) (.leaf true 0 2 6 4 5)))) (.leaf true 0 1 3 6 2))
                (.leaf true 0 2 6 8 3))
               (.leaf true 0 2 6 7 3))))
            (.leaf true 0 2 4 6 3))))
         (.leaf true 0 2 6 3 5))
        (.leaf true 0 2 5 6 3))))
     (.node 2 5
      (.node 5 7
       (.node 1 3 (.node 4 5 (.leaf false 1 2 5 4 3) (.leaf true 0 1 6 5 4)) (.leaf true 0 2 6 1 3))
       (.node 1 7
        (.node 5 8
         (.node 3 5
          (.node 2 4
           (.node 3 7
            (.leaf false 1 2 4 3 7)
            (.node 1 3
             (.node 7 8 (.leaf false 1 2 5 8 7) (.node 1 8 (.node 4 8 (.node 2 3 (.leaf false 1 2 3 4 8) (.leaf true 0 1 6 2 3)) (.leaf true 0 3 7 8 4)) (.leaf true 0 1 8 7 3)))
             (.leaf true 0 1 3 7 5)))
           (.leaf true 0 1 6 2 4))
          (.leaf true 0 1 6 5 3))
         (.node 2 8
          (.node 3 8
           (.node 4 7
            (.node 1 3
             (.node 2 7
              (.leaf false 1 2 7 4 3)
              (.node 2 4 (.node 7 8 (.node 3 5 (.node 1 5 (.leaf false 1 2 4 3 5) (.leaf true 0 1 5 6 2)) (.leaf true 0 1 6 5 3)) (.leaf true 0 2 7 8 5)) (.leaf true 0 1 6 2 4)))
             (.leaf true 0 2 6 1 3))
            (.node 1 4 (.leaf false 1 2 8 3 4) (.leaf true 0 1 4 7 5)))
           (.node 6 8
            (.node 3 6
             (.node 4 8 (.node 1 3 (.leaf false 1 2 8 4 3) (.leaf true 0 1 3 8 5)) (.node 1 3 (.leaf false 1 2 8 6 3) (.leaf true 0 1 3 8 4)))
             (.node 3 7 (.node 3 5 (.leaf false 1 2 5 3 7) (.leaf true 0 1 6 3 5)) (.node 6 7 (.leaf false 1 2 8 6 7) (.leaf true 0 1 6 7 3))))
            (.leaf true 0 1 6 8 3)))
          (.node 1 8
           (.node 6 8
            (.node 6 7
             (.node 2 3 (.node 2 7 (.leaf false 1 2 7 6 8) (.node 4 5 (.node 1 5 (.leaf false 1 2 3 4 5) (.leaf true 0 1 5 6 2)) (.leaf true 0 1 6 5 4))) (.leaf true 0 1 6 2 3))
             (.leaf true 0 1 6 7 5))
            (.leaf true 0 1 6 8 2))
           (.node 6 8 (.node 1 5 (.node 3 5 (.node 2 4 (.leaf false 1 2 4 3 5) (.leaf true 0 1 6 2 4)) (.leaf true 0 1 6 5 3)) (.leaf true 0 1 5 6 2)) (.leaf true 0 1 6 8 2)))))
        (.node 2 7
         (.node 6 7
          (.node 5 8
           (.node 3 5 (.node 1 4 (.leaf false 1 2 5 3 4) (.leaf true 0 2 6 1 4)) (.leaf true 0 1 6 5 3))
           (.node 1 8
            (.node 1 3
             (.node 4 8
              (.node 3 7
               (.node 2 8
                (.leaf false 1 2 8 4 3)
                (.node 7 8
                 (.node 2 4
                  (.node 4 6
                   (.node 3 6 (.leaf false 1 2 4 6 3) (.node 3 5 (.node 3 8 (.leaf false 1 2 4 3 8) (.node 1 5 (.leaf false 1 2 4 3 5) (.leaf true 0 1 5 6 2))) (.leaf true 0 1 6 3 5)))
                   (.node 4 5 (.leaf false 1 2 5 4 3) (.leaf true 0 1 6 4 5)))
                  (.leaf true 0 1 6 2 4))
                 (.leaf true 0 1 7 8 2)))
               (.node 3 6 (.leaf false 1 2 7 6 3) (.node 4 5 (.leaf false 1 2 5 4 3) (.leaf true 0 1 6 5 4))))
              (.node 6 8 (.leaf false 1 2 7 6 8) (.leaf true 0 1 6 8 4)))
             (.leaf true 0 2 6 1 3))
            (.node 6 8 (.node 1 3 (.node 4 5 (.leaf false 1 2 5 4 3) (.leaf true 0 1 6 5 4)) (.leaf true 0 2 6 1 3)) (.leaf true 0 1 6 8 5))))
          (.leaf true 0 1 6 7 5))
         (.node 6 7 (.node 1 3 (.node 4 5 (.leaf false 1 2 5 4 3) (.leaf true 0 1 6 5 4)) (.leaf true 0 2 6 1 3)) (.leaf true 0 1 6 7 2)))))
      (.leaf true 0 1 6 2 5)))))
  (.node 4 5
   (.node 3 5
    (.node 4 6
     (.node 3 6
      (.node 4 7
       (.node 3 7
        (.node 4 8
         (.node 3 8
          (.node 2 6
           (.node 2 7
            (.node 2 8
             (.node 2 5
              (.node 5 6
               (.leaf false 2 5 6 3 7)
               (.node 7 8 (.leaf false 2 5 3 7 8) (.node 6 7 (.leaf false 2 5 3 6 7) (.node 5 8 (.leaf false 2 5 8 3 6) (.node 1 7 (.leaf false 1 2 5 3 7) (.leaf true 0 1 7 6 5))))))
              (.node 2 3 (.leaf false 2 3 5 4 6) (.leaf true 0 4 3 2 5)))
             (.node 1 8 (.leaf false 1 2 6 3 8) (.node 2 5 (.node 2 3 (.leaf false 2 3 5 4 6) (.leaf true 0 1 8 2 3)) (.leaf true 0 1 8 2 5))))
            (.node 1 7
             (.leaf false 1 2 6 3 7)
             (.node 2 5
              (.node 2 8 (.node 2 3 (.leaf false 2 3 5 4 6) (.leaf true 0 1 7 2 3)) (.node 1 8 (.leaf false 1 2 5 3 8) (.node 2 3 (.leaf false 2 3 5 4 6) (.leaf true 0 1 7 2 3))))
              (.leaf true 0 1 7 2 5))))
           (.node 1 6
            (.node 1 7
             (.node 1 8
              (.node 5 6
               (.leaf false 1 6 5 3 7)
               (.node 1 5
                (.node 5 7
                 (.leaf false 1 5 7 3 6)
                 (.node 7 8 (.leaf false 1 5 3 7 8) (.node 6 8 (.leaf false 1 5 3 6 8) (.node 2 7 (.leaf false 1 2 7 3 5) (.node 5 8 (.leaf false 1 5 8 3 6) (.leaf true 0 2 6 8 5))))))
                (.leaf true 0 1 5 6 2)))
              (.node 2 8
               (.leaf false 1 2 8 3 6)
               (.node 1 5 (.node 5 8 (.leaf false 1 5 8 3 6) (.node 5 6 (.leaf false 1 5 6 3 7) (.node 1 3 (.leaf false 1 3 5 4 6) (.leaf true 0 2 8 1 3)))) (.leaf true 0 2 8 1 5))))
             (.node 2 7
              (.leaf false 1 2 7 3 6)
              (.node 1 5
               (.node 1 8
                (.node 5 7 (.leaf false 1 5 7 3 6) (.node 5 6 (.leaf false 1 5 6 3 8) (.node 1 3 (.leaf false 1 3 5 4 6) (.leaf true 0 2 7 1 3))))
                (.node 2 8 (.leaf false 1 2 8 3 5) (.node 5 7 (.leaf false 1 5 7 3 6) (.node 5 8 (.leaf false 1 5 8 3 6) (.node 6 7 (.leaf false 1 5 3 7 6) (.leaf true 0 1 7 6 2))))))
               (.leaf true 0 2 7 1 5))))
            (.node 1 3
             (.node 1 4
              (.node 1 7
               (.leaf false 1 3 5 4 7)
               (.node 2 7
                (.node 5 7
                 (.leaf false 1 2 7 5 3)
                 (.node 2 5
                  (.node 5 6
                   (.leaf false 1 2 5 6 3)
                   (.node 5 8
                    (.leaf false 1 2 5 8 3)
                    (.node 1 8 (.leaf false 1 2 5 3 8) (.node 2 8 (.node 6 7 (.leaf false 1 2 7 6 3) (.leaf true 0 1 6 7 5)) (.node 6 7 (.leaf false 1 2 7 6 3) (.leaf true 0 1 6 7 5))))))
                  (.leaf true 0 1 6 2 5)))
                (.node 5 6
                 (.leaf false 1 3 5 6 4)
                 (.node 5 7
                  (.leaf false 1 3 5 7 4)
                  (.node 5 8
                   (.leaf false 1 3 5 8 4)
                   (.node 1 8 (.leaf false 1 3 5 4 8) (.node 2 8 (.node 6 8 (.leaf false 1 2 8 6 3) (.leaf true 0 1 6 8 5)) (.node 6 7 (.leaf false 1 3 6 7 4) (.leaf true 0 1 6 7 2)))))))))
              (.leaf true 0 2 6 1 4))
             (.leaf true 0 2 6 1 3))))
          (.node 5 8 (.leaf false 3 5 8 4 6) (.leaf true 0 4 3 8 5)))
         (.node 2 4
          (.node 2 3
           (.node 1 5
            (.node 1 6
             (.node 1 7
              (.node 2 6
               (.leaf false 1 2 6 3 5)
               (.node 5 7
                (.leaf false 1 2 3 5 7)
                (.node 2 7
                 (.leaf false 1 2 7 3 5)
                 (.node 5 6 (.leaf false 1 2 3 5 6) (.node 2 8 (.node 6 8 (.node 1 8 (.leaf false 1 2 3 6 8) (.leaf true 0 1 8 4 3)) (.leaf true 0 2 6 8 4)) (.leaf true 0 2 8 4 3))))))
              (.node 1 4 (.leaf false 1 2 3 5 4) (.node 7 8 (.node 1 8 (.leaf false 1 2 3 7 8) (.leaf true 0 1 8 4 3)) (.leaf true 0 1 7 8 4))))
             (.node 1 7
              (.node 1 4 (.leaf false 1 2 3 5 4) (.node 6 8 (.node 1 8 (.leaf false 1 2 3 6 8) (.leaf true 0 1 8 4 3)) (.leaf true 0 1 6 8 4)))
              (.node 6 8 (.node 7 8 (.node 1 8 (.leaf false 1 2 3 6 8) (.leaf true 0 1 8 4 3)) (.leaf true 0 1 7 8 4)) (.leaf true 0 1 6 8 4))))
            (.node 5 8 (.node 1 8 (.leaf false 1 2 3 5 8) (.leaf true 0 1 8 4 3)) (.leaf true 0 1 5 8 4)))
           (.node 1 3
            (.leaf false 1 2 4 5 3)
            (.node 2 8
             (.node 5 8
              (.node 2 6
               (.leaf false 2 4 5 3 6)
               (.node 1 6
                (.node 6 8 (.node 2 7 (.leaf false 1 2 7 3 6) (.node 1 7 (.node 1 8 (.leaf false 1 2 4 5 8) (.leaf true 0 1 8 4 3)) (.leaf true 0 1 7 2 3))) (.leaf true 0 2 6 8 4))
                (.leaf true 0 1 6 2 3)))
              (.leaf true 0 3 4 8 5))
             (.leaf true 0 2 8 4 3))))
          (.node 1 4
           (.node 1 3
            (.node 5 8
             (.node 1 8
              (.node 6 8
               (.node 7 8
                (.node 1 6
                 (.leaf false 1 3 5 4 6)
                 (.node 1 7
                  (.leaf false 1 3 5 4 7)
                  (.node 5 6
                   (.leaf false 1 3 5 6 4)
                   (.node 5 7 (.leaf false 1 3 5 7 4) (.node 2 6 (.node 2 3 (.leaf false 1 2 3 5 4) (.node 2 8 (.leaf false 1 2 8 5 3) (.leaf true 0 2 8 4 3))) (.leaf true 0 1 6 2 4))))))
                (.node 2 7 (.node 2 8 (.leaf false 1 2 8 5 3) (.leaf true 0 2 8 4 3)) (.leaf true 0 2 7 8 4)))
               (.node 2 6
                (.node 2 7 (.node 5 6 (.leaf false 1 2 6 5 3) (.leaf true 0 4 8 6 5)) (.node 7 8 (.node 6 7 (.leaf false 1 2 6 7 3) (.leaf true 2 4 8 6 7)) (.leaf true 0 2 7 8 4)))
                (.leaf true 0 2 6 8 4)))
              (.leaf true 0 1 8 4 2))
             (.leaf true 0 2 4 8 5))
            (.leaf true 0 1 3 4 2))
           (.node 5 8
            (.node 2 8
             (.node 2 6
              (.leaf false 2 6 3 5 8)
              (.node 1 6
               (.node 6 8
                (.node 2 7 (.leaf false 1 2 7 3 6) (.node 1 7 (.node 7 8 (.node 1 3 (.leaf false 1 2 8 5 3) (.leaf true 0 1 3 4 2)) (.leaf true 0 2 7 8 4)) (.leaf true 0 1 7 2 4)))
                (.leaf true 0 2 6 8 4))
               (.leaf true 0 1 6 2 4)))
             (.leaf true 0 1 4 8 2))
            (.leaf true 0 1 4 8 5)))))
        (.node 2 7
         (.node 2 3
          (.leaf false 2 3 5 4 7)
          (.node 2 8
           (.node 2 5
            (.node 4 8
             (.node 2 6 (.node 5 7 (.leaf false 2 5 7 4 6) (.leaf true 0 2 3 7 5)) (.node 1 6 (.leaf false 1 2 5 3 6) (.leaf true 0 1 6 2 3)))
             (.node 1 4 (.node 2 6 (.node 1 8 (.leaf false 1 4 5 2 8) (.leaf true 0 1 8 4 3)) (.node 6 8 (.leaf false 1 2 8 6 4) (.leaf true 0 2 6 8 4))) (.leaf true 0 1 4 3 2)))
            (.leaf true 0 4 3 2 5))
           (.node 1 8 (.node 4 8 (.leaf false 1 2 7 4 8) (.leaf true 0 2 8 4 3)) (.leaf true 0 1 8 2 3))))
         (.leaf true 0 2 7 3 4)))
       (.node 4 8
        (.node 3 8
         (.node 2 4
          (.node 2 3
           (.node 1 5
            (.node 1 6
             (.node 1 8
              (.node 2 6
               (.leaf false 1 2 6 3 5)
               (.node 5 8
                (.leaf false 1 2 3 5 8)
                (.node 2 8
                 (.leaf false 1 2 8 3 5)
                 (.node 5 6 (.leaf false 1 2 3 5 6) (.node 2 7 (.node 6 7 (.node 1 7 (.leaf false 1 2 3 6 7) (.leaf true 0 1 7 4 3)) (.leaf true 0 2 6 7 4)) (.leaf true 0 2 7 4 3))))))
              (.node 1 4 (.leaf false 1 2 3 5 4) (.node 7 8 (.node 1 7 (.leaf false 1 2 3 8 7) (.leaf true 0 1 7 4 3)) (.leaf true 0 1 8 7 4))))
             (.node 1 8
              (.node 1 4 (.leaf false 1 2 3 5 4) (.node 6 7 (.node 1 7 (.leaf false 1 2 3 6 7) (.leaf true 0 1 7 4 3)) (.leaf true 0 1 6 7 4)))
              (.node 6 7 (.node 7 8 (.node 1 7 (.leaf false 1 2 3 6 7) (.leaf true 0 1 7 4 3)) (.leaf true 0 1 8 7 4)) (.leaf true 0 1 6 7 4))))
            (.node 5 7 (.node 1 7 (.leaf false 1 2 3 5 7) (.leaf true 0 1 7 4 3)) (.leaf true 0 1 5 7 4)))
           (.node 1 3
            (.leaf false 1 2 4 5 3)
            (.node 2 7
             (.node 5 7
              (.node 2 6
               (.leaf false 2 4 5 3 6)
               (.node 1 6
                (.node 6 7 (.node 2 8 (.leaf false 1 2 8 3 6) (.node 1 8 (.node 1 7 (.leaf false 1 2 4 5 7) (.leaf true 0 1 7 4 3)) (.leaf true 0 1 8 2 3))) (.leaf true 0 2 6 7 4))
                (.leaf true 0 1 6 2 3)))
              (.leaf true 0 3 4 7 5))
             (.leaf true 0 2 7 4 3))))
          (.node 1 4
           (.node 1 3
            (.node 5 7
             (.node 1 7
              (.node 6 7
               (.node 7 8
                (.node 1 6
                 (.leaf false 1 3 5 4 6)
                 (.node 1 8
                  (.leaf false 1 3 5 4 8)
                  (.node 5 6
                   (.leaf false 1 3 5 6 4)
                   (.node 5 8 (.leaf false 1 3 5 8 4) (.node 2 6 (.node 2 3 (.leaf false 1 2 3 5 4) (.node 2 7 (.leaf false 1 2 7 5 3) (.leaf true 0 2 7 4 3))) (.leaf true 0 1 6 2 4))))))
                (.node 2 8 (.node 2 7 (.leaf false 1 2 7 5 3) (.leaf true 0 2 7 4 3)) (.leaf true 0 2 8 7 4)))
               (.node 2 6
                (.node 2 8 (.node 5 6 (.leaf false 1 2 6 5 3) (.leaf true 0 4 7 6 5)) (.node 7 8 (.node 6 8 (.leaf false 1 2 6 8 3) (.leaf true 2 4 7 6 8)) (.leaf true 0 2 8 7 4)))
                (.leaf true 0 2 6 7 4)))
              (.leaf true 0 1 7 4 2))
             (.leaf true 0 2 4 7 5))
            (.leaf true 0 1 3 4 2))
           (.node 5 7
            (.node 2 7
             (.node 2 6
              (.leaf false 2 6 3 5 7)
              (.node 1 6
               (.node 6 7
                (.node 2 8 (.leaf false 1 2 8 3 6) (.node 1 8 (.node 7 8 (.node 1 3 (.leaf false 1 2 7 5 3) (.leaf true 0 1 3 4 2)) (.leaf true 0 2 8 7 4)) (.leaf true 0 1 8 2 4)))
                (.leaf true 0 2 6 7 4))
               (.leaf true 0 1 6 2 4)))
             (.leaf true 0 1 4 7 2))
            (.leaf true 0 1 4 7 5))))
         (.node 7 8
          (.node 5 7
           (.node 2 7
            (.node 2 4
             (.node 1 8 (.node 6 7 (.node 5 8 (.leaf false 1 2 4 5 8) (.leaf true 0 4 3 8 5)) (.node 6 8 (.leaf false 1 2 4 6 8) (.leaf true 3 4 7 6 8))) (.leaf true 0 1 8 3 4))
             (.node 1 4 (.leaf false 1 2 7 5 4) (.node 1 8 (.node 1 3 (.leaf false 1 2 7 5 3) (.leaf true 0 1 3 4 2)) (.leaf true 0 1 8 3 4))))
            (.leaf true 0 2 7 4 3))
           (.leaf true 0 3 4 7 5))
          (.leaf true 0 3 8 7 4)))
        (.node 2 7
         (.node 5 7
          (.node 1 3
           (.leaf false 1 2 7 5 3)
           (.node 1 8
            (.node 3 8 (.node 2 3 (.node 1 7 (.leaf false 1 2 3 5 7) (.leaf true 0 1 7 4 3)) (.node 2 8 (.leaf false 2 7 5 3 8) (.leaf true 0 2 8 4 3))) (.leaf true 0 1 3 8 4))
            (.leaf true 0 1 8 4 3)))
          (.leaf true 0 3 4 7 5))
         (.leaf true 0 2 7 4 3))))
      (.node 4 7
       (.node 2 6
        (.node 1 8
         (.node 4 8
          (.leaf false 1 2 6 4 8)
          (.node 1 4
           (.node 5 8
            (.node 6 8
             (.node 7 8 (.node 5 6 (.leaf false 1 2 6 5 4) (.leaf true 0 4 3 6 5)) (.node 2 7 (.node 5 7 (.leaf false 1 2 7 5 4) (.leaf true 0 4 8 7 5)) (.leaf true 0 2 7 8 4)))
             (.leaf true 0 3 6 8 4))
            (.leaf true 0 3 4 8 5))
           (.node 1 7 (.leaf false 1 2 6 4 7) (.node 7 8 (.node 1 5 (.leaf false 1 2 6 4 5) (.leaf true 0 3 4 1 5)) (.leaf true 0 1 7 8 4)))))
         (.node 2 8 (.node 4 8 (.node 5 6 (.leaf false 2 6 5 4 8) (.leaf true 0 4 3 6 5)) (.leaf true 0 1 8 4 3)) (.node 2 3 (.leaf false 2 3 5 4 6) (.leaf true 0 1 8 2 3))))
        (.leaf true 0 2 6 3 4))
       (.node 6 7
        (.node 4 8
         (.node 5 7
          (.node 2 7
           (.node 2 4
            (.node 1 6
             (.node 7 8 (.node 5 6 (.leaf false 1 2 4 5 6) (.leaf true 0 4 3 6 5)) (.node 1 8 (.node 5 8 (.leaf false 1 2 4 5 8) (.leaf true 0 4 7 8 5)) (.leaf true 0 1 8 7 4)))
             (.leaf true 0 1 6 3 4))
            (.node 2 8 (.leaf false 2 7 5 4 8) (.node 1 8 (.node 7 8 (.node 2 6 (.leaf false 1 2 6 4 8) (.leaf true 0 2 6 3 4)) (.leaf true 0 2 8 7 4)) (.leaf true 0 1 8 2 4))))
           (.leaf true 0 2 7 4 3))
          (.leaf true 0 3 4 7 5))
         (.node 3 7
          (.leaf false 3 5 4 6 7)
          (.node 5 7 (.node 2 7 (.node 1 8 (.node 6 8 (.leaf false 1 2 7 6 8) (.leaf true 0 3 6 8 4)) (.leaf true 0 1 8 4 3)) (.leaf true 0 2 7 3 4)) (.leaf true 0 3 4 7 5))))
        (.leaf true 0 3 6 7 4))))
     (.node 3 7
      (.node 3 8
       (.node 5 6
        (.node 2 6
         (.node 1 3
          (.leaf false 1 2 6 5 3)
          (.node 2 3
           (.node 1 7
            (.node 1 8
             (.node 1 6 (.leaf false 1 2 3 5 6) (.leaf true 0 1 6 4 3))
             (.node 4 8 (.node 6 8 (.node 1 6 (.leaf false 1 2 3 5 6) (.leaf true 0 1 6 4 3)) (.leaf true 0 1 8 6 4)) (.leaf true 0 1 8 4 3)))
            (.node 4 7
             (.node 6 7
              (.node 4 8
               (.node 2 4 (.node 6 8 (.node 2 7 (.leaf false 2 3 5 4 7) (.leaf true 0 2 7 1 3)) (.node 5 8 (.leaf false 2 3 5 8 4) (.leaf true 0 4 6 8 5))) (.leaf true 0 1 3 4 2))
               (.node 1 8 (.node 7 8 (.leaf false 1 2 3 7 8) (.leaf true 0 1 7 8 4)) (.leaf true 0 1 8 4 3)))
              (.leaf true 0 1 7 6 4))
             (.leaf true 0 1 7 4 3)))
           (.node 2 7
            (.leaf false 2 6 5 3 7)
            (.node 1 7
             (.node 2 8
              (.leaf false 1 2 8 3 7)
              (.node 1 8 (.node 4 7 (.node 4 8 (.node 1 6 (.leaf false 1 6 5 3 7) (.leaf true 0 1 6 4 3)) (.leaf true 0 2 8 4 3)) (.leaf true 0 2 7 4 3)) (.leaf true 0 1 8 2 3)))
             (.leaf true 0 1 7 2 3)))))
         (.leaf true 0 2 6 4 3))
        (.leaf true 0 3 4 6 5))
       (.node 6 8
        (.node 3 6
         (.node 5 8
          (.node 2 8
           (.node 2 3
            (.node 1 6
             (.node 7 8 (.node 5 6 (.leaf false 1 2 3 5 6) (.leaf true 0 3 4 6 5)) (.node 1 7 (.node 5 7 (.leaf false 1 2 3 5 7) (.leaf true 0 3 8 7 5)) (.leaf true 0 1 7 8 3)))
             (.leaf true 0 1 6 4 3))
            (.node 2 7 (.leaf false 2 7 3 5 8) (.node 1 7 (.node 7 8 (.node 2 6 (.leaf false 1 2 6 3 7) (.leaf true 0 2 6 4 3)) (.leaf true 0 2 7 8 3)) (.leaf true 0 1 7 2 3))))
           (.leaf true 0 2 8 3 4))
          (.leaf true 0 4 3 8 5))
         (.node 5 6
          (.node 2 6
           (.node 1 8 (.node 6 7 (.node 1 3 (.leaf false 1 2 6 5 3) (.leaf true 0 1 3 6 4)) (.node 7 8 (.leaf false 3 5 6 8 7) (.leaf true 3 4 6 7 8))) (.leaf true 0 1 8 3 4))
           (.leaf true 0 2 6 3 4))
          (.leaf true 0 3 4 6 5)))
        (.leaf true 0 3 8 6 4)))
      (.node 6 7
       (.node 4 7
        (.node 4 8
         (.node 5 6
          (.node 2 6
           (.node 2 4
            (.node 1 7
             (.node 6 8 (.node 5 7 (.leaf false 1 2 4 5 7) (.leaf true 0 4 3 7 5)) (.node 1 8 (.node 5 8 (.leaf false 1 2 4 5 8) (.leaf true 0 4 6 8 5)) (.leaf true 0 1 8 6 4)))
             (.leaf true 0 1 7 3 4))
            (.node 2 8 (.leaf false 2 6 5 4 8) (.node 1 8 (.node 6 8 (.node 2 7 (.leaf false 1 2 7 4 8) (.leaf true 0 2 7 3 4)) (.leaf true 0 2 8 6 4)) (.leaf true 0 1 8 2 4))))
           (.leaf true 0 2 6 4 3))
          (.leaf true 0 3 4 6 5))
         (.node 3 6
          (.leaf false 3 5 4 7 6)
          (.node 5 6 (.node 2 6 (.node 1 8 (.node 7 8 (.leaf false 1 2 6 7 8) (.leaf true 0 3 7 8 4)) (.leaf true 0 1 8 4 3)) (.leaf true 0 2 6 3 4)) (.leaf true 0 3 4 6 5))))
        (.node 3 8
         (.node 5 7
          (.node 3 6
           (.node 2 7
            (.node 2 3
             (.node 7 8
              (.node 1 6 (.node 1 8 (.node 5 6 (.leaf false 1 2 3 5 6) (.leaf true 0 3 4 6 5)) (.node 1 7 (.leaf false 1 2 3 5 7) (.leaf true 0 1 7 3 4))) (.leaf true 0 1 6 4 3))
              (.node 1 8 (.node 1 7 (.leaf false 1 2 3 5 7) (.leaf true 0 1 7 3 4)) (.leaf true 0 1 8 7 3)))
             (.leaf true 0 2 3 7 4))
            (.leaf true 0 2 7 3 4))
           (.node 1 3 (.node 2 7 (.leaf false 1 2 7 5 3) (.leaf true 0 2 7 3 4)) (.leaf true 0 1 3 6 4)))
          (.leaf true 0 3 4 7 5))
         (.node 4 8
          (.node 5 7 (.node 6 8 (.leaf false 4 5 7 6 8) (.leaf true 0 3 8 6 4)) (.leaf true 0 3 4 7 5))
          (.node 7 8
           (.node 3 6
            (.node 1 3 (.node 5 8 (.leaf false 3 5 8 7 6) (.leaf true 0 3 4 8 5)) (.leaf true 0 1 3 7 4))
            (.node 2 6 (.node 1 8 (.leaf false 1 2 6 7 8) (.leaf true 0 1 8 3 4)) (.leaf true 0 2 6 3 4)))
           (.leaf true 0 3 7 8 4)))))
       (.leaf true 0 3 7 6 4))))
    (.node 4 6
     (.node 5 7
      (.node 4 8
       (.node 2 5
        (.node 1 4
         (.node 1 7
          (.node 2 6
           (.node 2 8
            (.node 6 7
             (.node 5 8 (.leaf false 1 2 5 8 4) (.node 7 8 (.node 1 8 (.leaf false 1 2 5 4 8) (.leaf true 0 1 8 5 3)) (.node 4 7 (.leaf false 1 2 5 4 7) (.leaf true 0 4 7 8 5))))
             (.node 5 6
              (.leaf false 1 2 5 6 4)
              (.node 7 8 (.node 4 7 (.leaf false 1 2 5 4 7) (.leaf true 0 4 7 6 5)) (.node 5 8 (.leaf false 1 2 5 8 4) (.node 4 7 (.leaf false 1 2 5 4 7) (.leaf true 0 4 7 6 5))))))
            (.node 5 8 (.leaf false 1 2 5 8 4) (.leaf true 0 2 8 5 3)))
           (.node 2 8 (.node 5 6 (.leaf false 1 2 5 6 4) (.leaf true 0 2 6 5 3)) (.node 5 6 (.leaf false 1 2 5 6 4) (.leaf true 0 2 6 5 3))))
          (.node 2 6
           (.node 7 8
            (.node 1 8
             (.leaf false 1 2 5 4 8)
             (.node 2 8
              (.node 6 7 (.node 4 7 (.leaf false 1 2 5 7 4) (.leaf true 0 1 7 4 3)) (.node 5 6 (.leaf false 1 2 5 6 4) (.leaf true 0 1 7 6 5)))
              (.node 2 7 (.leaf false 1 2 7 5 4) (.node 3 8 (.node 2 3 (.leaf false 1 2 3 8 4) (.leaf true 0 1 7 2 3)) (.leaf true 0 1 8 3 4)))))
            (.node 5 8 (.leaf false 1 2 5 8 4) (.leaf true 0 1 7 8 5)))
           (.node 1 6 (.leaf false 1 2 5 4 6) (.node 3 6 (.node 1 3 (.node 3 7 (.leaf false 1 2 5 7 3) (.leaf true 0 1 7 3 4)) (.leaf true 0 2 6 1 3)) (.leaf true 0 1 6 3 4)))))
         (.leaf true 0 1 4 3 5))
        (.leaf true 0 2 5 3 4))
       (.node 5 8
        (.node 2 4
         (.node 2 8
          (.node 1 7
           (.leaf false 1 2 4 5 7)
           (.node 1 5
            (.node 6 8
             (.node 4 7 (.leaf false 1 2 4 7 5) (.leaf true 0 1 7 4 3))
             (.node 1 6 (.node 6 7 (.node 7 8 (.leaf false 1 2 8 7 5) (.leaf true 0 1 7 8 4)) (.node 4 7 (.leaf false 1 2 4 7 5) (.leaf true 0 1 7 4 3))) (.leaf true 0 1 6 8 4)))
            (.leaf true 0 1 5 3 4)))
          (.leaf true 0 2 8 4 3))
         (.leaf true 0 2 4 3 5))
        (.leaf true 0 3 4 8 5)))
      (.node 4 7
       (.node 5 8
        (.node 2 5
         (.node 2 7
          (.node 1 6
           (.leaf false 1 2 5 4 6)
           (.node 1 4
            (.node 7 8
             (.node 5 6 (.leaf false 1 2 5 6 4) (.leaf true 0 1 6 5 3))
             (.node 1 8 (.node 6 8 (.node 6 7 (.leaf false 1 2 7 6 4) (.leaf true 0 1 6 7 5)) (.node 5 6 (.leaf false 1 2 5 6 4) (.leaf true 0 1 6 5 3))) (.leaf true 0 1 8 7 5)))
            (.leaf true 0 1 4 3 5)))
          (.leaf true 0 2 7 5 3))
         (.leaf true 0 2 5 3 4))
        (.node 2 8 (.node 4 8 (.node 1 7 (.leaf false 1 2 8 4 7) (.leaf true 0 1 7 5 3)) (.leaf true 0 3 4 8 5)) (.leaf true 0 2 8 5 3)))
       (.leaf true 0 3 4 7 5)))
     (.node 5 6
      (.node 4 7
       (.node 4 8
        (.node 2 4
         (.node 2 6
          (.node 1 5
           (.node 6 7
            (.node 1 8
             (.node 6 8
              (.node 1 7 (.node 2 7 (.leaf false 1 2 7 4 5) (.node 5 7 (.leaf false 1 2 4 5 7) (.leaf true 0 2 7 5 3))) (.node 5 7 (.leaf false 1 2 4 7 5) (.leaf true 0 1 7 5 3)))
              (.node 5 8 (.leaf false 1 2 4 5 8) (.leaf true 0 4 6 8 5)))
             (.node 5 8 (.leaf false 1 2 4 8 5) (.leaf true 0 1 8 5 3)))
            (.node 6 8 (.node 5 7 (.leaf false 1 2 4 7 5) (.leaf true 0 4 6 7 5)) (.node 1 7 (.node 5 8 (.leaf false 1 2 4 8 5) (.leaf true 0 4 6 8 5)) (.leaf true 0 1 7 6 4))))
           (.leaf true 0 1 5 3 4))
          (.leaf true 0 2 6 4 3))
         (.leaf true 0 2 4 3 5))
        (.node 5 8 (.node 2 6 (.node 1 8 (.leaf false 1 2 6 5 8) (.leaf true 0 1 8 4 3)) (.leaf true 0 2 6 4 3)) (.leaf true 0 3 4 8 5)))
       (.node 5 7
        (.node 3 6
         (.node 3 7
          (.node 3 8
           (.node 1 3
            (.node 2 6
             (.node 5 8
              (.node 2 7
               (.node 1 5
                (.node 2 8 (.node 1 6 (.leaf false 1 2 7 3 6) (.leaf true 0 1 6 4 3)) (.node 1 8 (.leaf false 1 2 6 3 8) (.node 6 8 (.leaf false 1 2 6 8 3) (.leaf true 0 1 8 6 4))))
                (.leaf true 0 1 5 3 4))
               (.leaf true 0 2 7 4 3))
              (.node 2 8 (.node 7 8 (.leaf false 1 2 8 7 3) (.leaf true 0 4 7 8 5)) (.leaf true 0 2 8 5 3)))
             (.leaf true 0 2 6 4 3))
            (.node 2 3
             (.node 1 6
              (.node 1 8
               (.node 1 7
                (.node 2 5 (.node 5 8 (.node 2 6 (.leaf false 1 2 6 3 7) (.leaf true 0 2 6 4 3)) (.node 6 8 (.leaf false 1 2 3 6 8) (.leaf true 0 4 6 8 5))) (.leaf true 0 1 3 5 2))
                (.leaf true 0 1 7 4 3))
               (.node 5 8 (.node 1 7 (.node 2 8 (.leaf false 1 2 8 3 6) (.leaf true 0 2 8 1 3)) (.leaf true 0 1 7 4 3)) (.leaf true 0 1 8 5 3)))
              (.leaf true 0 1 6 4 3))
             (.node 2 6 (.node 1 7 (.leaf false 1 2 6 3 7) (.leaf true 0 1 7 4 3)) (.leaf true 0 2 6 4 3))))
           (.node 2 8 (.node 6 8 (.node 7 8 (.node 1 5 (.leaf false 1 2 8 6 5) (.leaf true 0 1 5 3 4)) (.leaf true 0 3 8 7 4)) (.leaf true 0 3 8 6 4)) (.leaf true 0 2 8 3 4)))
          (.leaf true 0 4 7 3 5))
         (.leaf true 0 4 6 3 5))
        (.leaf true 0 3 4 7 5)))
      (.leaf true 0 3 4 6 5))))
   (.node 3 5
    (.node 3 6
     (.node 5 7
      (.node 3 8
       (.node 2 5
        (.node 1 3
         (.node 1 7
          (.node 2 6
           (.node 2 8
            (.node 6 7
             (.node 5 8 (.leaf false 1 2 5 8 3) (.node 7 8 (.node 1 8 (.leaf false 1 2 5 3 8) (.leaf true 0 1 8 5 4)) (.node 3 7 (.leaf false 1 2 5 3 7) (.leaf true 0 3 7 8 5))))
             (.node 5 6
              (.leaf false 1 2 5 6 3)
              (.node 7 8 (.node 3 7 (.leaf false 1 2 5 3 7) (.leaf true 0 3 7 6 5)) (.node 5 8 (.leaf false 1 2 5 8 3) (.node 3 7 (.leaf false 1 2 5 3 7) (.leaf true 0 3 7 6 5))))))
            (.node 5 8 (.leaf false 1 2 5 8 3) (.leaf true 0 2 8 5 4)))
           (.node 2 8 (.node 5 6 (.leaf false 1 2 5 6 3) (.leaf true 0 2 6 5 4)) (.node 5 6 (.leaf false 1 2 5 6 3) (.leaf true 0 2 6 5 4))))
          (.node 2 6
           (.node 7 8
            (.node 1 8
             (.leaf false 1 2 5 3 8)
             (.node 2 8
              (.node 6 7 (.node 3 7 (.leaf false 1 2 5 7 3) (.leaf true 0 1 7 3 4)) (.node 5 6 (.leaf false 1 2 5 6 3) (.leaf true 0 1 7 6 5)))
              (.node 2 7 (.leaf false 1 2 7 5 3) (.node 4 8 (.node 2 4 (.leaf false 1 2 4 8 3) (.leaf true 0 1 7 2 4)) (.leaf true 0 1 8 4 3)))))
            (.node 5 8 (.leaf false 1 2 5 8 3) (.leaf true 0 1 7 8 5)))
           (.node 1 6 (.leaf false 1 2 5 3 6) (.node 4 6 (.node 1 4 (.node 4 7 (.leaf false 1 2 5 7 4) (.leaf true 0 1 7 4 3)) (.leaf true 0 2 6 1 4)) (.leaf true 0 1 6 4 3)))))
         (.leaf true 0 1 3 4 5))
        (.leaf true 0 2 5 4 3))
       (.node 5 8
        (.node 1 3
         (.node 1 8
          (.node 2 7
           (.leaf false 1 2 7 5 3)
           (.node 2 5
            (.node 6 8
             (.node 3 7 (.leaf false 1 2 5 7 3) (.leaf true 0 2 7 3 4))
             (.node 2 6 (.node 6 7 (.node 7 8 (.leaf false 1 2 5 7 8) (.leaf true 0 2 7 8 3)) (.node 3 7 (.leaf false 1 2 5 7 3) (.leaf true 0 2 7 3 4))) (.leaf true 0 2 6 8 3)))
            (.leaf true 0 2 5 4 3)))
          (.leaf true 0 1 8 3 4))
         (.leaf true 0 1 3 4 5))
        (.leaf true 0 3 8 5 4)))
      (.node 3 7
       (.node 5 8
        (.node 2 5
         (.node 2 7
          (.node 1 6
           (.leaf false 1 2 5 3 6)
           (.node 1 3
            (.node 7 8
             (.node 5 6 (.leaf false 1 2 5 6 3) (.leaf true 0 1 6 5 4))
             (.node 1 8 (.node 6 8 (.node 6 7 (.leaf false 1 2 7 6 3) (.leaf true 0 1 6 7 5)) (.node 5 6 (.leaf false 1 2 5 6 3) (.leaf true 0 1 6 5 4))) (.leaf true 0 1 8 7 5)))
            (.leaf true 0 1 3 4 5)))
          (.leaf true 0 2 7 5 4))
         (.leaf true 0 2 5 4 3))
        (.node 2 8 (.node 3 8 (.node 1 7 (.leaf false 1 2 8 3 7) (.leaf true 0 1 7 5 4)) (.leaf true 0 3 8 5 4)) (.leaf true 0 2 8 5 4)))
       (.leaf true 0 3 7 5 4)))
     (.node 5 6
      (.node 3 7
       (.node 3 8
        (.node 1 3
         (.node 1 6
          (.node 2 5
           (.node 6 7
            (.node 2 8
             (.node 6 8
              (.node 2 7 (.node 1 7 (.leaf false 1 2 5 3 7) (.node 5 7 (.leaf false 1 2 5 7 3) (.leaf true 0 1 7 5 4))) (.node 5 7 (.leaf false 1 2 5 7 3) (.leaf true 0 2 7 5 4)))
              (.node 5 8 (.leaf false 1 2 5 8 3) (.leaf true 0 3 6 8 5)))
             (.node 5 8 (.leaf false 1 2 5 8 3) (.leaf true 0 2 8 5 4)))
            (.node 6 8 (.node 5 7 (.leaf false 1 2 5 7 3) (.leaf true 0 3 6 7 5)) (.node 2 7 (.node 5 8 (.leaf false 1 2 5 8 3) (.leaf true 0 3 6 8 5)) (.leaf true 0 2 7 6 3))))
           (.leaf true 0 2 5 4 3))
          (.leaf true 0 1 6 3 4))
         (.leaf true 0 1 3 4 5))
        (.node 5 8 (.node 2 6 (.node 1 8 (.leaf false 1 2 6 5 8) (.leaf true 0 1 8 3 4)) (.leaf true 0 2 6 3 4)) (.leaf true 0 3 8 5 4)))
       (.node 5 7
        (.node 4 6
         (.node 4 7
          (.node 4 8
           (.node 2 4
            (.node 1 6
             (.node 5 8
              (.node 1 7
               (.node 2 5
                (.node 1 8 (.node 2 6 (.leaf false 1 2 6 4 7) (.leaf true 0 2 6 3 4)) (.node 2 8 (.leaf false 1 2 8 4 6) (.node 6 8 (.leaf false 1 2 4 8 6) (.leaf true 0 1 8 6 3))))
                (.leaf true 0 2 5 4 3))
               (.leaf true 0 1 7 3 4))
              (.node 1 8 (.node 7 8 (.leaf false 1 2 4 7 8) (.leaf true 0 3 7 8 5)) (.leaf true 0 1 8 5 4)))
             (.leaf true 0 1 6 3 4))
            (.node 1 4
             (.node 2 6
              (.node 2 8
               (.node 2 7
                (.node 1 5 (.node 5 8 (.node 1 6 (.leaf false 1 2 7 4 6) (.leaf true 0 1 6 3 4)) (.node 6 8 (.leaf false 1 2 6 8 4) (.leaf true 0 3 6 8 5))) (.leaf true 0 1 5 4 2))
                (.leaf true 0 2 7 3 4))
               (.node 5 8 (.node 2 7 (.node 1 8 (.leaf false 1 2 6 4 8) (.leaf true 0 1 8 2 4)) (.leaf true 0 2 7 3 4)) (.leaf true 0 2 8 5 4)))
              (.leaf true 0 2 6 3 4))
             (.node 2 6 (.node 1 7 (.leaf false 1 2 6 4 7) (.leaf true 0 1 7 3 4)) (.leaf true 0 2 6 3 4))))
           (.node 2 8 (.node 6 8 (.node 7 8 (.node 1 5 (.leaf false 1 2 8 6 5) (.leaf true 0 1 5 4 3)) (.leaf true 0 3 7 8 4)) (.leaf true 0 3 6 8 4)) (.leaf true 0 2 8 4 3)))
          (.leaf true 0 3 7 4 5))
         (.leaf true 0 3 6 4 5))
        (.leaf true 0 3 7 5 4)))
      (.leaf true 0 3 6 5 4)))
    (.node 4 6
     (.node 4 7
      (.node 4 8
       (.node 2 4
        (.node 1 6
         (.node 1 7
          (.node 1 8
           (.node 2 6
            (.leaf false 1 2 6 4 7)
            (.node 2 3
             (.node 3 6
              (.node 3 7
               (.node 3 8 (.node 1 3 (.leaf false 1 2 4 6 3) (.leaf true 0 1 3 4 5)) (.node 2 8 (.leaf false 1 2 8 4 6) (.leaf true 0 2 8 3 4)))
               (.node 2 7 (.leaf false 1 2 7 4 6) (.leaf true 0 2 7 3 4)))
              (.leaf true 0 2 6 3 4))
             (.leaf true 0 2 3 4 5)))
           (.node 5 8 (.node 1 5 (.leaf false 1 2 4 8 5) (.leaf true 0 1 5 3 4)) (.leaf true 0 1 8 5 3)))
          (.node 5 7 (.node 1 5 (.leaf false 1 2 4 7 5) (.leaf true 0 1 5 3 4)) (.leaf true 0 1 7 5 3)))
         (.node 5 6 (.node 1 5 (.leaf false 1 2 4 6 5) (.leaf true 0 1 5 3 4)) (.leaf true 0 1 6 5 3)))
        (.leaf true 0 2 4 3 5))
       (.node 5 8
        (.node 2 4
         (.node 1 5
          (.node 5 6
           (.leaf false 1 2 4 6 5)
           (.node 6 8
            (.node 5 7
             (.leaf false 1 2 4 7 5)
             (.node 7 8
              (.node 1 6 (.node 2 8 (.node 1 7 (.node 2 6 (.leaf false 1 2 6 4 7) (.leaf true 0 2 6 5 3)) (.leaf true 0 1 7 5 3)) (.leaf true 0 2 8 4 3)) (.leaf true 0 1 6 5 3))
              (.leaf true 0 4 8 7 5)))
            (.leaf true 0 4 8 6 5)))
          (.leaf true 0 1 5 3 4))
         (.leaf true 0 2 4 3 5))
        (.leaf true 0 3 4 8 5)))
      (.node 5 7
       (.node 5 8
        (.node 2 5
         (.node 1 7
          (.node 5 6
           (.node 1 8
            (.node 6 7
             (.leaf false 1 2 5 6 7)
             (.node 3 6
              (.node 3 7
               (.node 2 3 (.node 3 8 (.node 1 3 (.leaf false 1 2 5 6 3) (.leaf true 0 1 3 4 5)) (.node 1 3 (.leaf false 1 2 5 6 3) (.leaf true 0 1 3 4 5))) (.leaf true 0 2 3 4 5))
               (.leaf true 0 3 7 4 5))
              (.leaf true 0 3 6 7 4)))
            (.node 4 8 (.node 1 4 (.leaf false 1 2 5 6 4) (.leaf true 0 1 4 3 5)) (.leaf true 0 1 8 4 3)))
           (.node 6 7
            (.node 2 6
             (.node 1 8
              (.node 6 8 (.node 1 4 (.node 2 7 (.leaf false 1 2 7 5 8) (.leaf true 0 2 7 4 3)) (.leaf true 0 1 4 3 5)) (.node 4 8 (.leaf false 1 2 6 4 8) (.leaf true 0 4 8 6 5)))
              (.node 4 8 (.leaf false 2 5 8 4 6) (.leaf true 0 1 8 4 3)))
             (.leaf true 0 2 6 5 3))
            (.leaf true 0 4 7 6 5)))
          (.leaf true 0 1 7 4 3))
         (.leaf true 0 2 5 3 4))
        (.node 4 8
         (.node 7 8
          (.node 2 4
           (.node 1 4
            (.node 5 6 (.leaf false 4 6 5 7 8) (.node 6 7 (.node 1 3 (.node 3 6 (.leaf false 1 2 4 6 3) (.leaf true 0 3 6 5 4)) (.leaf true 0 1 3 4 5)) (.leaf true 0 4 7 6 5)))
            (.leaf true 0 1 4 3 5))
           (.leaf true 0 2 4 3 5))
          (.leaf true 0 4 7 8 5))
         (.leaf true 0 3 4 8 5)))
       (.leaf true 0 3 4 7 5)))
     (.node 5 6
      (.node 5 7
       (.node 5 8
        (.node 3 6
         (.node 2 5
          (.node 3 7
           (.node 3 8 (.node 1 3 (.leaf false 1 2 5 6 3) (.leaf true 0 1 3 4 5)) (.node 1 8 (.node 1 3 (.leaf false 1 2 5 6 3) (.leaf true 0 1 3 4 5)) (.leaf true 0 1 8 3 4)))
           (.node 1 7
            (.node 3 8 (.node 1 3 (.leaf false 1 2 5 6 3) (.leaf true 0 1 3 4 5)) (.node 1 8 (.node 6 7 (.leaf false 1 2 5 6 7) (.leaf true 0 3 7 6 4)) (.leaf true 0 1 8 3 4)))
            (.leaf true 0 1 7 3 4)))
          (.leaf true 0 2 5 3 4))
         (.leaf true 0 3 6 4 5))
        (.node 3 8
         (.node 3 6
          (.node 2 5 (.node 3 7 (.node 1 3 (.leaf false 1 2 5 6 3) (.leaf true 0 1 3 4 5)) (.node 7 8 (.leaf false 3 6 5 7 8) (.leaf true 0 3 7 8 5))) (.leaf true 0 2 5 3 4))
          (.leaf true 0 3 6 4 5))
         (.leaf true 0 3 8 5 4)))
       (.node 3 7
        (.node 3 6
         (.node 3 8
          (.node 1 3
           (.node 2 7
            (.node 5 8 (.node 2 5 (.leaf false 1 2 5 6 3) (.leaf true 0 2 5 3 4)) (.node 2 8 (.node 6 7 (.leaf false 1 2 7 6 3) (.leaf true 0 4 6 7 5)) (.leaf true 0 2 8 5 3)))
            (.leaf true 0 2 7 5 3))
           (.leaf true 0 1 3 4 5))
          (.node 5 8 (.node 7 8 (.leaf false 3 6 5 8 7) (.leaf true 0 3 8 7 5)) (.leaf true 0 3 8 5 4)))
         (.leaf true 0 3 6 4 5))
        (.leaf true 0 3 7 5 4)))
      (.leaf true 0 3 4 6 5))))))
 (.node 2 3
  (.node 2 4
   (.node 1 3
    (.node 1 4
     (.node 2 6
      (.node 1 6
       (.node 2 7
        (.node 1 7
         (.node 3 8
          (.node 4 8
           (.node 6 8
            (.node 3 7
             (.leaf false 1 3 7 2 4)
             (.node 7 8
              (.node 4 7
               (.leaf false 1 3 2 4 7)
               (.node 3 6
                (.leaf false 1 3 6 2 4)
                (.node 4 6
                 (.leaf false 1 3 2 4 6)
                 (.node 5 6
                  (.node 3 5
                   (.node 2 5 (.leaf false 1 3 2 5 6) (.node 5 7 (.node 5 8 (.leaf false 1 3 5 8 4) (.node 1 8 (.leaf false 1 3 2 4 8) (.leaf true 0 1 8 5 2))) (.leaf true 0 2 5 7 3)))
                   (.leaf true 0 4 6 3 5))
                  (.node 5 7 (.node 3 5 (.node 2 5 (.leaf false 1 3 2 5 7) (.leaf true 0 2 5 6 3)) (.leaf true 0 3 5 6 4)) (.node 3 4 (.leaf false 1 3 4 2 6) (.leaf true 0 3 4 6 5)))))))
              (.node 2 8 (.leaf false 1 3 2 8 4) (.leaf true 0 2 8 7 3))))
            (.node 7 8
             (.node 3 6 (.leaf false 1 3 6 2 4) (.node 2 8 (.leaf false 1 3 2 8 4) (.leaf true 0 2 8 6 3)))
             (.node 3 6
              (.leaf false 1 3 6 2 4)
              (.node 3 7
               (.leaf false 1 3 7 2 4)
               (.node 5 8 (.node 5 6 (.leaf false 1 3 8 5 6) (.node 5 7 (.leaf false 1 3 8 5 7) (.node 2 8 (.leaf false 1 3 2 8 4) (.leaf true 0 2 8 6 3)))) (.leaf true 0 3 6 8 5))))))
           (.node 2 8 (.leaf false 1 3 8 2 4) (.leaf true 0 1 2 8 4)))
          (.node 3 5
           (.node 4 5
            (.node 5 6
             (.node 5 7
              (.node 4 6
               (.leaf false 1 3 2 4 6)
               (.node 3 6
                (.leaf false 1 3 6 2 4)
                (.node 4 7
                 (.leaf false 1 3 2 4 7)
                 (.node 3 7
                  (.leaf false 1 3 7 2 4)
                  (.node 4 8 (.node 6 8 (.node 2 8 (.leaf false 1 3 2 8 4) (.leaf true 0 1 2 8 3)) (.leaf true 0 3 8 6 4)) (.node 6 7 (.leaf false 1 3 2 6 7) (.leaf true 0 3 6 7 4)))))))
              (.node 3 7
               (.leaf false 1 3 7 2 4)
               (.node 5 8
                (.node 2 8
                 (.node 1 8
                  (.node 4 6
                   (.leaf false 1 3 2 4 6)
                   (.node 4 7 (.leaf false 1 3 2 4 7) (.node 4 8 (.leaf false 1 3 2 4 8) (.node 3 6 (.leaf false 1 3 6 2 4) (.node 6 7 (.leaf false 1 3 2 6 7) (.leaf true 0 3 6 7 4))))))
                  (.leaf true 0 2 1 8 3))
                 (.leaf true 0 1 2 8 3))
                (.node 4 7 (.leaf false 1 3 2 4 7) (.node 4 8 (.node 2 5 (.leaf false 1 3 2 5 4) (.leaf true 0 2 5 7 3)) (.node 2 5 (.leaf false 1 3 2 5 4) (.leaf true 0 2 5 7 3)))))))
             (.node 3 6
              (.leaf false 1 3 6 2 4)
              (.node 5 8
               (.node 5 7
                (.node 2 8
                 (.node 1 8
                  (.node 4 7
                   (.leaf false 1 3 2 4 7)
                   (.node 4 6 (.leaf false 1 3 2 4 6) (.node 4 8 (.leaf false 1 3 2 4 8) (.node 3 7 (.leaf false 1 3 7 2 4) (.node 6 7 (.leaf false 1 3 2 6 7) (.leaf true 0 3 6 7 4))))))
                  (.leaf true 0 2 1 8 3))
                 (.leaf true 0 1 2 8 3))
                (.node 7 8 (.leaf false 1 3 5 8 7) (.leaf true 0 3 8 7 5)))
               (.node 5 7
                (.node 4 6 (.leaf false 1 3 2 4 6) (.node 4 8 (.node 2 5 (.leaf false 1 3 2 5 4) (.leaf true 0 2 5 6 3)) (.node 2 5 (.leaf false 1 3 2 5 4) (.leaf true 0 2 5 6 3))))
                (.node 3 7
                 (.leaf false 1 3 7 2 4)
                 (.node 6 8
                  (.node 4 8
                   (.node 2 8 (.leaf false 1 3 2 8 4) (.leaf true 0 1 2 8 3))
                   (.node 4 6 (.leaf false 1 3 2 4 6) (.node 4 7 (.leaf false 1 3 2 4 7) (.node 7 8 (.node 3 4 (.leaf false 1 3 4 2 6) (.leaf true 0 3 4 6 5)) (.leaf true 0 3 7 8 4)))))
                  (.leaf true 0 3 6 8 5)))))))
            (.node 5 8 (.node 4 8 (.leaf false 1 3 5 8 4) (.leaf true 0 3 8 4 5)) (.leaf true 0 3 8 5 4)))
           (.node 4 8 (.node 2 8 (.leaf false 1 3 2 8 4) (.leaf true 0 1 2 8 3)) (.leaf true 0 4 8 3 5))))
         (.node 1 8
          (.node 2 8 (.node 3 7 (.leaf false 1 3 7 2 4) (.leaf true 0 2 1 7 3)) (.node 7 8 (.leaf false 1 3 2 7 8) (.leaf true 0 1 7 8 2)))
          (.node 3 8 (.node 4 8 (.node 5 8 (.node 5 7 (.leaf false 2 3 8 5 7) (.leaf true 0 2 1 7 5)) (.leaf true 0 2 1 8 5)) (.leaf true 0 2 1 8 4)) (.leaf true 0 2 1 8 3))))
        (.node 2 8
         (.node 1 8
          (.node 3 7
           (.node 4 7
            (.node 6 7
             (.node 7 8
              (.node 3 6
               (.leaf false 1 3 6 2 4)
               (.node 4 6
                (.leaf false 1 3 2 4 6)
                (.node 3 8
                 (.leaf false 1 3 8 2 4)
                 (.node 4 8
                  (.leaf false 1 3 2 4 8)
                  (.node 5 6
                   (.node 3 5 (.node 5 7 (.leaf false 1 3 5 7 4) (.leaf true 0 1 2 7 5)) (.leaf true 0 4 6 3 5))
                   (.node 5 8 (.node 3 5 (.node 1 5 (.leaf false 1 3 2 8 5) (.leaf true 0 1 5 6 3)) (.leaf true 0 3 5 6 4)) (.node 3 4 (.leaf false 1 3 4 2 6) (.leaf true 0 3 4 6 5))))))))
              (.node 3 8 (.leaf false 1 3 8 2 4) (.leaf true 0 2 7 8 3)))
             (.node 7 8
              (.node 3 6 (.leaf false 1 3 6 2 4) (.leaf true 0 2 7 6 3))
              (.node 5 6 (.node 5 8 (.node 5 7 (.leaf false 1 3 7 5 6) (.leaf true 0 1 2 7 5)) (.leaf true 0 2 7 8 5)) (.leaf true 0 2 7 6 5))))
            (.leaf true 0 1 2 7 4))
           (.leaf true 0 1 2 7 3))
          (.node 7 8
           (.node 3 7
            (.node 4 7 (.node 6 7 (.node 3 8 (.leaf false 1 3 8 2 4) (.leaf true 0 2 1 8 3)) (.node 6 8 (.leaf false 1 3 2 8 6) (.leaf true 1 2 7 6 8))) (.leaf true 0 1 2 7 4))
            (.leaf true 0 1 2 7 3))
           (.leaf true 0 1 8 7 2)))
         (.node 2 5
          (.node 1 5
           (.node 3 7
            (.node 4 7
             (.node 5 7
              (.node 6 7
               (.node 3 6 (.leaf false 1 3 6 2 4) (.node 4 6 (.leaf false 1 3 2 4 6) (.node 3 5 (.leaf false 1 3 5 2 4) (.leaf true 0 4 6 3 5))))
               (.node 3 6 (.leaf false 1 3 6 2 4) (.leaf true 0 2 7 6 3)))
              (.leaf true 0 1 2 7 5))
             (.leaf true 0 1 2 7 4))
            (.leaf true 0 1 2 7 3))
           (.node 5 7
            (.node 5 8 (.node 3 7 (.node 4 7 (.node 1 8 (.leaf false 1 3 2 5 8) (.leaf true 0 2 8 1 5)) (.leaf true 0 1 2 7 4)) (.leaf true 0 1 2 7 3)) (.leaf true 0 1 2 8 5))
            (.leaf true 0 1 2 7 5)))
          (.node 3 7
           (.node 4 7
            (.node 1 8
             (.node 6 7 (.node 3 8 (.leaf false 1 4 2 3 8) (.leaf true 0 1 2 8 3)) (.node 5 6 (.node 5 7 (.leaf false 1 3 7 5 6) (.leaf true 0 1 2 7 5)) (.leaf true 0 2 7 6 5)))
             (.leaf true 0 1 8 2 5))
            (.leaf true 0 1 2 7 4))
           (.leaf true 0 1 2 7 3)))))
       (.node 5 6
        (.node 1 5
         (.leaf false 1 3 2 6 5)
         (.node 5 7
          (.node 5 8
           (.node 3 5 (.node 4 6 (.leaf false 1 3 2 6 4) (.leaf true 0 2 1 6 4)) (.leaf true 0 2 1 5 3))
           (.node 3 5
            (.node 4 5
             (.node 2 7
              (.node 6 8
               (.node 3 8
                (.node 4 8 (.node 7 8 (.node 3 6 (.leaf false 1 3 6 2 4) (.leaf true 0 2 1 6 3)) (.node 2 8 (.leaf false 1 3 2 8 4) (.leaf true 0 1 2 8 5))) (.leaf true 0 1 5 8 4))
                (.leaf true 0 1 5 8 3))
               (.leaf true 0 1 6 8 5))
              (.node 7 8 (.node 2 8 (.leaf false 2 3 5 7 8) (.leaf true 0 1 2 8 5)) (.leaf true 0 2 7 8 5)))
             (.leaf true 0 2 1 5 4))
            (.leaf true 0 2 1 5 3)))
          (.node 5 8
           (.node 3 5
            (.node 4 5
             (.node 2 8
              (.node 6 7
               (.node 3 7
                (.node 4 7 (.node 7 8 (.node 3 6 (.leaf false 1 3 6 2 4) (.leaf true 0 2 1 6 3)) (.node 2 7 (.leaf false 1 3 2 7 4) (.leaf true 0 1 2 7 5))) (.leaf true 0 1 5 7 4))
                (.leaf true 0 1 5 7 3))
               (.leaf true 0 1 6 7 5))
              (.node 7 8 (.node 2 7 (.leaf false 2 3 5 8 7) (.leaf true 0 1 2 7 5)) (.leaf true 0 2 8 7 5)))
             (.leaf true 0 2 1 5 4))
            (.leaf true 0 2 1 5 3))
           (.node 1 7 (.node 6 7 (.leaf false 1 3 2 6 7) (.leaf true 0 1 6 7 5)) (.leaf true 0 2 1 7 5)))))
        (.leaf true 0 2 1 6 5)))
      (.node 5 6
       (.node 2 5
        (.node 3 6
         (.node 4 6
          (.node 1 5
           (.node 1 7
            (.node 2 7
             (.node 6 7
              (.node 3 7
               (.leaf false 1 3 7 2 4)
               (.node 4 7
                (.leaf false 1 3 2 4 7)
                (.node 3 8
                 (.node 1 8 (.leaf false 1 4 2 3 8) (.node 7 8 (.node 6 8 (.leaf false 1 3 6 8 7) (.leaf true 0 1 8 6 2)) (.leaf true 0 1 8 7 3)))
                 (.node 4 8
                  (.node 5 8 (.node 1 8 (.leaf false 1 3 2 4 8) (.leaf true 0 2 1 8 3)) (.node 4 5 (.leaf false 1 3 2 4 5) (.leaf true 0 3 7 4 5)))
                  (.node 3 5 (.leaf false 1 3 5 2 4) (.leaf true 0 4 7 3 5))))))
              (.node 3 7 (.leaf false 1 3 7 2 4) (.leaf true 0 2 6 7 3)))
             (.node 1 8
              (.node 2 8
               (.node 6 8 (.node 3 8 (.leaf false 1 3 8 2 4) (.node 4 7 (.leaf false 1 3 2 4 7) (.leaf true 0 1 2 7 4))) (.node 3 7 (.leaf false 1 4 2 3 7) (.leaf true 0 1 2 7 3)))
               (.node 3 7 (.leaf false 1 4 2 3 7) (.leaf true 0 1 2 7 3)))
              (.node 7 8 (.node 3 7 (.leaf false 1 4 2 3 7) (.leaf true 0 1 2 7 3)) (.leaf true 0 1 8 7 2))))
            (.node 1 8
             (.node 2 8
              (.node 6 8
               (.node 3 8 (.leaf false 1 3 8 2 4) (.node 4 8 (.leaf false 1 3 2 4 8) (.node 3 5 (.leaf false 1 3 5 2 4) (.leaf true 0 4 8 3 5))))
               (.node 3 8 (.leaf false 1 3 8 2 4) (.leaf true 0 2 6 8 3)))
              (.node 7 8 (.node 3 8 (.leaf false 1 4 2 3 8) (.leaf true 0 1 2 8 3)) (.leaf true 0 1 7 8 2)))
             (.node 2 7
              (.node 6 7 (.node 3 7 (.leaf false 1 3 7 2 4) (.leaf true 0 2 1 7 3)) (.leaf true 0 1 7 6 2))
              (.node 2 8
               (.node 6 8 (.node 3 8 (.leaf false 1 3 8 2 4) (.leaf true 0 2 1 8 3)) (.leaf true 0 1 8 6 2))
               (.node 7 8
                (.node 3 7
                 (.node 4 7
                  (.node 5 7 (.node 1 6 (.leaf false 1 3 2 4 6) (.node 6 8 (.node 3 8 (.leaf false 1 3 8 6 4) (.leaf true 0 1 2 8 3)) (.leaf true 0 1 6 8 2))) (.leaf true 0 1 2 7 5))
                  (.leaf true 0 1 2 7 4))
                 (.leaf true 0 1 2 7 3))
                (.leaf true 0 1 7 8 2))))))
           (.node 5 7
            (.node 1 7
             (.leaf false 1 3 2 5 7)
             (.node 2 8
              (.node 3 7
               (.node 4 7
                (.node 6 8
                 (.node 7 8 (.node 3 5 (.leaf false 1 3 5 2 4) (.leaf true 0 2 1 5 3)) (.node 5 8 (.leaf false 2 3 6 5 8) (.leaf true 0 1 7 8 5)))
                 (.node 5 8 (.leaf false 2 3 6 5 8) (.leaf true 0 2 6 8 5)))
                (.leaf true 0 2 1 7 4))
               (.leaf true 0 2 1 7 3))
              (.node 5 8 (.node 1 8 (.leaf false 1 3 2 5 8) (.leaf true 0 2 8 1 5)) (.leaf true 0 1 2 8 5))))
            (.node 2 7
             (.node 6 7
              (.node 2 8
               (.node 1 8 (.node 3 7 (.leaf false 1 3 7 2 4) (.leaf true 0 1 5 7 3)) (.node 3 8 (.leaf false 1 3 8 2 4) (.leaf true 0 2 1 8 3)))
               (.node 5 8 (.node 7 8 (.node 1 8 (.leaf false 1 3 2 5 8) (.leaf true 0 2 8 1 5)) (.leaf true 0 2 8 7 5)) (.leaf true 0 1 2 8 5)))
              (.leaf true 0 2 6 7 5))
             (.leaf true 0 1 2 7 5))))
          (.leaf true 0 1 2 6 4))
         (.leaf true 0 1 2 6 3))
        (.node 5 7
         (.node 1 8
          (.node 3 6
           (.node 4 6
            (.node 1 7
             (.leaf false 1 3 6 5 7)
             (.node 7 8
              (.node 1 5
               (.node 3 7
                (.node 4 7 (.node 6 8 (.node 3 5 (.leaf false 1 3 5 6 4) (.leaf true 0 1 2 5 3)) (.node 5 8 (.leaf false 1 3 6 5 8) (.leaf true 0 2 6 8 5))) (.leaf true 0 2 1 7 4))
                (.leaf true 0 2 1 7 3))
               (.node 3 7
                (.node 4 7
                 (.node 5 8 (.leaf false 1 3 6 5 8) (.node 6 8 (.node 2 8 (.node 2 7 (.leaf false 1 3 2 7 4) (.leaf true 0 1 7 2 5)) (.leaf true 0 1 2 8 5)) (.leaf true 0 2 6 8 5)))
                 (.leaf true 0 2 1 7 4))
                (.leaf true 0 2 1 7 3)))
              (.node 5 8 (.leaf false 1 3 6 5 8) (.leaf true 0 1 7 8 5))))
            (.leaf true 0 1 2 6 4))
           (.leaf true 0 1 2 6 3))
          (.node 5 8
           (.node 3 6 (.node 4 6 (.node 1 7 (.leaf false 1 3 6 5 7) (.node 2 7 (.leaf false 2 3 6 5 7) (.leaf true 0 1 7 2 5))) (.leaf true 0 1 2 6 4)) (.leaf true 0 1 2 6 3))
           (.leaf true 0 1 8 5 2)))
         (.node 1 7
          (.node 2 7
           (.node 6 7
            (.node 2 8
             (.node 1 8
              (.node 3 6
               (.node 4 6 (.node 6 8 (.node 3 7 (.leaf false 1 3 7 2 4) (.leaf true 0 2 5 7 3)) (.node 5 8 (.leaf false 1 3 6 5 8) (.leaf true 0 2 6 8 5))) (.leaf true 0 1 2 6 4))
               (.leaf true 0 1 2 6 3))
              (.node 5 8 (.leaf false 2 7 6 5 8) (.leaf true 0 1 8 5 2)))
             (.node 3 8
              (.node 4 8
               (.node 7 8 (.node 3 6 (.node 4 6 (.node 1 8 (.leaf false 1 3 2 4 8) (.leaf true 0 1 8 2 5)) (.leaf true 0 1 2 6 4)) (.leaf true 0 1 2 6 3)) (.leaf true 0 2 8 7 5))
               (.leaf true 0 1 2 8 4))
              (.leaf true 0 1 2 8 3)))
            (.leaf true 0 2 6 7 5))
           (.leaf true 0 1 2 7 5))
          (.leaf true 0 1 7 5 2))))
       (.leaf true 0 1 2 6 5)))
     (.node 4 5
      (.node 1 5
       (.leaf false 1 3 2 4 5)
       (.node 5 6
        (.node 5 7
         (.node 4 8
          (.node 2 6
           (.node 3 5
            (.node 2 7
             (.node 3 8
              (.node 6 8
               (.node 7 8 (.node 3 4 (.leaf false 2 3 4 5 6) (.leaf true 0 2 1 4 3)) (.node 4 7 (.leaf false 2 3 5 4 7) (.node 5 8 (.leaf false 2 3 5 8 4) (.leaf true 0 4 7 8 5))))
               (.node 4 6 (.leaf false 2 3 5 4 6) (.node 5 8 (.leaf false 2 3 5 8 4) (.leaf true 0 4 6 8 5))))
              (.node 3 4 (.leaf false 2 3 4 5 6) (.leaf true 0 2 1 4 3)))
             (.node 4 7 (.leaf false 2 3 5 7 4) (.leaf true 0 1 2 7 4)))
            (.leaf true 0 2 1 5 3))
           (.node 3 6 (.leaf false 2 3 6 5 4) (.leaf true 0 1 2 6 3)))
          (.node 2 8
           (.node 5 8
            (.node 2 6
             (.node 3 7 (.leaf false 2 3 7 5 4) (.node 3 5 (.node 2 7 (.node 3 8 (.leaf false 2 3 8 5 4) (.leaf true 0 1 4 8 3)) (.leaf true 0 1 2 7 3)) (.leaf true 0 2 1 5 3)))
             (.node 4 6 (.leaf false 2 4 6 5 8) (.leaf true 0 1 2 6 4)))
            (.leaf true 0 1 4 8 5))
           (.leaf true 0 1 2 8 4)))
         (.node 4 7
          (.node 5 8
           (.node 3 5
            (.node 2 6
             (.node 2 8
              (.node 3 7
               (.node 6 7
                (.node 7 8 (.node 2 7 (.leaf false 2 3 5 4 7) (.leaf true 0 1 2 7 5)) (.node 4 8 (.leaf false 2 3 5 4 8) (.leaf true 0 4 8 7 5)))
                (.node 4 6 (.leaf false 2 3 5 4 6) (.leaf true 0 4 6 7 5)))
               (.leaf true 0 1 5 7 3))
              (.node 7 8 (.node 2 7 (.leaf false 2 3 5 4 7) (.leaf true 0 1 2 7 5)) (.leaf true 0 2 8 7 5)))
             (.node 6 7 (.node 2 7 (.leaf false 2 3 5 4 7) (.leaf true 0 1 2 7 5)) (.leaf true 0 2 6 7 5)))
            (.leaf true 0 2 1 5 3))
           (.node 2 8
            (.node 6 8
             (.leaf false 2 4 5 6 8)
             (.node 1 8 (.node 1 6 (.node 2 6 (.node 4 8 (.leaf false 1 3 2 4 8) (.leaf true 0 1 4 8 5)) (.leaf true 0 2 6 8 5)) (.leaf true 0 1 6 8 5)) (.leaf true 0 2 1 8 5)))
            (.leaf true 0 1 2 8 5)))
          (.leaf true 0 1 4 7 5)))
        (.node 4 6
         (.node 5 7
          (.node 5 8
           (.node 3 5
            (.node 2 7
             (.node 2 8
              (.node 3 6
               (.node 6 7
                (.node 6 8 (.node 2 6 (.leaf false 2 3 5 4 6) (.leaf true 0 1 2 6 5)) (.node 4 8 (.leaf false 2 3 5 4 8) (.leaf true 0 4 8 6 5)))
                (.node 4 7 (.leaf false 2 3 5 4 7) (.leaf true 0 4 7 6 5)))
               (.leaf true 0 1 5 6 3))
              (.node 6 8 (.node 2 6 (.leaf false 2 3 5 4 6) (.leaf true 0 1 2 6 5)) (.leaf true 0 2 8 6 5)))
             (.node 6 7 (.node 2 6 (.leaf false 2 3 5 4 6) (.leaf true 0 1 2 6 5)) (.leaf true 0 2 7 6 5)))
            (.leaf true 0 2 1 5 3))
           (.node 2 8
            (.node 7 8
             (.leaf false 2 4 5 7 8)
             (.node 1 8 (.node 1 7 (.node 2 7 (.node 4 8 (.leaf false 1 3 2 4 8) (.leaf true 0 1 4 8 5)) (.leaf true 0 2 7 8 5)) (.leaf true 0 1 7 8 5)) (.leaf true 0 2 1 8 5)))
            (.leaf true 0 1 2 8 5)))
          (.node 2 7 (.node 1 6 (.leaf false 1 3 2 4 6) (.leaf true 0 2 1 6 5)) (.leaf true 0 1 2 7 5)))
         (.leaf true 0 1 4 6 5))))
      (.leaf true 0 2 1 4 5)))
    (.node 3 5
     (.node 2 6
      (.node 3 7
       (.node 5 8
        (.node 4 7
         (.node 2 8
          (.node 5 6
           (.node 4 5
            (.node 6 7
             (.node 3 8 (.leaf false 2 3 8 5 4) (.node 7 8 (.node 4 8 (.leaf false 2 3 5 4 8) (.leaf true 0 1 3 8 4)) (.node 2 7 (.leaf false 2 3 5 4 7) (.leaf true 0 2 7 8 3))))
             (.node 3 6
              (.leaf false 2 3 6 5 4)
              (.node 7 8 (.node 2 7 (.leaf false 2 3 5 4 7) (.leaf true 0 2 7 6 3)) (.node 3 8 (.leaf false 2 3 8 5 4) (.node 2 7 (.leaf false 2 3 5 4 7) (.leaf true 0 2 7 6 3))))))
            (.node 5 7
             (.leaf false 2 3 5 7 4)
             (.node 6 7
              (.node 4 8 (.leaf false 2 3 5 8 4) (.node 7 8 (.node 3 4 (.leaf false 2 3 4 7 6) (.leaf true 0 1 3 4 5)) (.leaf true 0 4 8 7 5)))
              (.node 4 6 (.leaf false 2 3 5 6 4) (.leaf true 0 4 6 7 5)))))
           (.node 3 6 (.leaf false 2 4 7 3 6) (.leaf true 0 1 3 6 5)))
          (.node 4 8 (.leaf false 2 3 5 8 4) (.leaf true 0 1 2 8 4)))
         (.node 2 7 (.node 5 6 (.leaf false 2 6 5 3 7) (.node 6 8 (.leaf false 2 3 5 8 6) (.node 4 8 (.leaf false 2 3 5 8 4) (.leaf true 0 4 8 6 5)))) (.leaf true 0 1 2 7 4)))
        (.node 3 8
         (.node 4 8
          (.node 4 5
           (.node 5 6
            (.node 2 7
             (.leaf false 2 4 5 3 7)
             (.node 4 7
              (.node 6 7
               (.node 2 8 (.leaf false 2 3 5 4 8) (.leaf true 0 1 2 8 5))
               (.node 6 8 (.node 5 7 (.leaf false 2 3 5 7 4) (.leaf true 0 1 2 7 5)) (.node 2 8 (.leaf false 2 3 5 4 8) (.leaf true 0 1 2 8 5))))
              (.leaf true 0 1 2 7 4)))
            (.node 6 7
             (.node 4 6
              (.leaf false 2 3 5 4 6)
              (.node 4 7
               (.node 6 8 (.node 3 6 (.leaf false 2 3 6 7 4) (.leaf true 0 1 3 6 4)) (.leaf true 0 4 6 8 5))
               (.node 5 7 (.leaf false 2 3 5 7 6) (.node 1 7 (.node 1 4 (.leaf false 1 4 2 3 7) (.leaf true 0 1 4 6 5)) (.leaf true 0 2 1 7 4)))))
             (.node 2 7 (.leaf false 2 4 5 3 7) (.leaf true 0 2 7 6 5))))
           (.node 4 7
            (.node 6 8
             (.node 5 6 (.node 5 7 (.leaf false 2 3 5 7 4) (.node 2 7 (.leaf false 2 3 8 4 7) (.leaf true 0 1 2 7 5))) (.node 3 6 (.leaf false 2 3 6 8 4) (.leaf true 0 1 3 6 5)))
             (.node 4 6 (.leaf false 2 3 7 4 6) (.leaf true 0 4 6 8 5)))
            (.node 1 7 (.node 1 4 (.leaf false 1 4 2 3 7) (.leaf true 0 2 1 4 5)) (.leaf true 0 1 7 4 5))))
          (.node 1 8 (.node 1 4 (.leaf false 1 4 2 3 8) (.leaf true 0 1 4 8 5)) (.leaf true 0 2 1 8 4)))
         (.leaf true 0 1 3 8 5)))
       (.node 5 7
        (.node 2 7
         (.node 3 8
          (.node 7 8
           (.node 5 6
            (.node 4 8
             (.node 4 6 (.leaf false 2 3 5 6 4) (.node 4 5 (.node 3 6 (.leaf false 2 3 6 5 4) (.leaf true 0 1 3 6 4)) (.node 3 4 (.leaf false 2 3 4 8 7) (.leaf true 0 1 3 4 5))))
             (.node 3 4 (.leaf false 2 4 3 5 6) (.leaf true 0 2 1 3 4)))
            (.node 3 6 (.leaf false 2 6 3 5 7) (.leaf true 0 1 3 6 5)))
           (.node 4 8 (.node 4 7 (.leaf false 2 3 5 7 4) (.leaf true 0 1 3 7 4)) (.leaf true 0 3 7 8 4)))
          (.node 4 8 (.node 5 8 (.leaf false 2 3 5 8 4) (.leaf true 0 1 3 8 5)) (.leaf true 0 1 3 8 4)))
         (.leaf true 0 1 2 7 3))
        (.leaf true 0 1 3 7 5)))
      (.node 3 6
       (.node 4 6
        (.node 2 7
         (.node 2 8
          (.node 6 7
           (.node 5 8
            (.node 4 5
             (.node 6 8
              (.node 5 7 (.node 4 7 (.leaf false 2 3 5 4 7) (.node 3 7 (.leaf false 2 3 7 5 4) (.leaf true 0 1 3 7 4))) (.node 3 7 (.leaf false 2 3 7 6 4) (.leaf true 0 1 3 7 5)))
              (.node 3 8 (.leaf false 2 3 8 5 4) (.leaf true 0 2 6 8 3)))
             (.node 5 7
              (.node 4 8 (.leaf false 2 3 5 8 4) (.node 6 8 (.node 2 5 (.leaf false 2 3 6 7 5) (.leaf true 0 1 2 5 4)) (.leaf true 0 2 6 8 4)))
              (.node 5 6 (.leaf false 2 3 5 6 4) (.leaf true 0 1 2 6 5))))
            (.node 3 8 (.leaf false 2 4 6 3 8) (.leaf true 0 1 3 8 5)))
           (.node 5 7 (.node 6 8 (.node 4 7 (.leaf false 2 3 5 7 4) (.leaf true 0 2 6 7 4)) (.node 3 8 (.leaf false 2 4 6 3 8) (.leaf true 0 2 6 8 3))) (.leaf true 0 2 6 7 5)))
          (.node 3 8
           (.node 4 8
            (.node 6 7
             (.node 5 8 (.leaf false 2 3 5 8 4) (.leaf true 0 1 2 8 5))
             (.node 7 8
              (.node 5 7 (.node 5 6 (.leaf false 2 3 5 6 4) (.leaf true 0 1 2 6 5)) (.leaf true 0 2 6 7 5))
              (.node 1 7 (.node 1 6 (.leaf false 1 6 3 2 7) (.leaf true 0 2 6 1 3)) (.leaf true 0 1 7 6 2))))
            (.leaf true 0 1 2 8 4))
           (.leaf true 0 1 2 8 3)))
         (.node 2 8
          (.node 3 7
           (.node 4 7
            (.node 6 8
             (.node 5 7 (.leaf false 2 3 5 7 4) (.leaf true 0 1 2 7 5))
             (.node 7 8
              (.node 5 8 (.node 5 6 (.leaf false 2 3 5 6 4) (.leaf true 0 1 2 6 5)) (.leaf true 0 2 6 8 5))
              (.node 1 8 (.node 1 6 (.leaf false 1 6 3 2 8) (.leaf true 0 2 6 1 3)) (.leaf true 0 1 8 6 2))))
            (.leaf true 0 1 2 7 4))
           (.leaf true 0 1 2 7 3))
          (.node 5 7 (.node 3 8 (.node 4 7 (.leaf false 2 3 5 7 4) (.leaf true 0 1 2 7 4)) (.leaf true 0 1 2 8 3)) (.leaf true 0 1 2 7 5))))
        (.leaf true 0 1 2 6 4))
       (.leaf true 0 1 2 6 3)))
     (.leaf true 0 2 1 3 5)))
   (.node 2 5
    (.node 3 4
     (.node 4 5
      (.node 2 6
       (.node 4 6
        (.node 2 7
         (.node 4 7
          (.node 2 8
           (.node 4 8
            (.node 5 6
             (.leaf false 2 3 4 5 6)
             (.node 3 6
              (.leaf false 2 3 6 4 5)
              (.node 5 7
               (.leaf false 2 3 4 5 7)
               (.node 3 7
                (.leaf false 2 3 7 4 5)
                (.node 1 6
                 (.node 1 3 (.node 3 8 (.leaf false 1 3 8 2 6) (.node 5 8 (.leaf false 2 3 4 5 8) (.node 7 8 (.leaf false 2 3 4 7 8) (.leaf true 0 3 7 8 5)))) (.leaf true 0 1 3 6 5))
                 (.leaf true 0 2 1 6 3))))))
            (.node 5 8 (.leaf false 2 3 4 5 8) (.leaf true 0 2 4 8 5)))
           (.node 3 8
            (.node 5 8
             (.node 6 8
              (.node 7 8
               (.node 5 6
                (.leaf false 2 3 4 5 6)
                (.node 3 6 (.leaf false 2 3 6 4 5) (.node 5 7 (.leaf false 2 3 4 5 7) (.node 3 7 (.leaf false 2 3 7 4 5) (.node 6 7 (.leaf false 2 3 4 6 7) (.leaf true 0 3 6 7 5))))))
               (.node 5 7 (.leaf false 2 3 4 5 7) (.leaf true 0 2 8 7 5)))
              (.node 7 8
               (.node 5 6 (.leaf false 2 3 4 5 6) (.leaf true 0 2 8 6 5))
               (.node 1 6 (.node 1 7 (.node 1 8 (.leaf false 1 6 2 3 8) (.leaf true 0 1 8 2 4)) (.leaf true 0 1 7 8 2)) (.leaf true 0 1 6 8 2))))
             (.leaf true 0 1 2 8 5))
            (.leaf true 0 1 2 8 3)))
          (.node 1 7
           (.node 2 8
            (.node 4 8
             (.node 5 7 (.leaf false 2 3 4 5 7) (.leaf true 0 2 4 7 5))
             (.node 1 8
              (.node 1 3
               (.node 1 5 (.node 1 6 (.node 3 7 (.leaf false 1 3 7 2 5) (.leaf true 0 2 4 7 3)) (.node 6 7 (.leaf false 1 3 2 6 7) (.leaf true 0 1 6 7 4))) (.leaf true 0 4 2 1 5))
               (.leaf true 0 3 1 2 4))
              (.leaf true 0 1 8 4 2)))
            (.node 3 8
             (.node 5 8
              (.node 7 8
               (.node 6 8 (.node 5 7 (.leaf false 2 3 4 5 7) (.leaf true 0 2 4 7 5)) (.node 1 6 (.node 4 8 (.leaf false 1 6 4 8 7) (.leaf true 0 1 2 8 4)) (.leaf true 0 1 6 8 2)))
               (.leaf true 0 2 8 7 4))
              (.leaf true 0 1 2 8 5))
             (.leaf true 0 1 2 8 3)))
           (.leaf true 0 1 7 4 2)))
         (.node 2 8
          (.node 4 8
           (.node 3 7
            (.node 5 7
             (.node 6 7
              (.node 7 8
               (.node 5 6
                (.leaf false 2 3 4 5 6)
                (.node 3 6 (.leaf false 2 3 6 4 5) (.node 5 8 (.leaf false 2 3 4 5 8) (.node 3 8 (.leaf false 2 3 8 4 5) (.node 6 8 (.leaf false 2 3 4 6 8) (.leaf true 0 3 6 8 5))))))
               (.node 5 8 (.leaf false 2 3 4 5 8) (.leaf true 0 2 7 8 5)))
              (.node 7 8
               (.node 5 6 (.leaf false 2 3 4 5 6) (.leaf true 0 2 7 6 5))
               (.node 1 6 (.node 1 8 (.node 1 7 (.leaf false 1 6 2 3 7) (.leaf true 0 1 7 2 4)) (.leaf true 0 1 8 7 2)) (.leaf true 0 1 6 7 2))))
             (.leaf true 0 1 2 7 5))
            (.leaf true 0 1 2 7 3))
           (.node 7 8 (.node 4 7 (.leaf false 2 3 4 7 8) (.leaf true 0 1 2 7 4)) (.leaf true 0 2 7 8 4)))
          (.node 3 7
           (.node 5 7
            (.node 4 8
             (.node 6 7 (.node 3 8 (.leaf false 2 3 8 4 5) (.leaf true 0 1 2 8 3)) (.node 1 6 (.node 1 7 (.leaf false 1 6 2 3 7) (.leaf true 0 1 7 2 4)) (.leaf true 0 1 6 7 2)))
             (.leaf true 0 1 2 8 4))
            (.leaf true 0 1 2 7 5))
           (.leaf true 0 1 2 7 3))))
        (.node 1 6
         (.node 2 7
          (.node 4 7
           (.node 2 8
            (.node 4 8
             (.node 5 6 (.leaf false 2 3 4 5 6) (.leaf true 0 2 4 6 5))
             (.node 1 8
              (.node 1 3
               (.node 1 5 (.node 1 7 (.node 3 6 (.leaf false 1 3 6 2 5) (.leaf true 0 2 4 6 3)) (.node 6 7 (.leaf false 1 3 2 7 6) (.leaf true 0 1 7 6 4))) (.leaf true 0 4 2 1 5))
               (.leaf true 0 3 1 2 4))
              (.leaf true 0 1 8 4 2)))
            (.node 3 8
             (.node 5 8
              (.node 6 8
               (.node 7 8 (.node 5 6 (.leaf false 2 3 4 5 6) (.leaf true 0 2 4 6 5)) (.node 1 7 (.node 4 8 (.leaf false 1 6 8 4 7) (.leaf true 0 1 2 8 4)) (.leaf true 0 1 7 8 2)))
               (.leaf true 0 2 8 6 4))
              (.leaf true 0 1 2 8 5))
             (.leaf true 0 1 2 8 3)))
           (.node 1 7
            (.node 2 8
             (.node 1 8
              (.node 5 6 (.leaf false 1 6 5 2 7) (.leaf true 0 2 4 6 5))
              (.node 4 8 (.node 1 4 (.leaf false 1 4 3 2 6) (.node 6 8 (.leaf false 1 6 8 2 7) (.leaf true 0 1 8 6 4))) (.leaf true 0 1 8 4 2)))
             (.node 1 4
              (.leaf false 1 4 3 2 6)
              (.node 1 3
               (.node 1 5
                (.node 6 8 (.node 7 8 (.node 3 8 (.node 5 6 (.leaf false 1 3 2 5 6) (.leaf true 0 1 4 6 5)) (.leaf true 0 1 2 8 3)) (.leaf true 0 2 8 7 4)) (.leaf true 0 2 8 6 4))
                (.leaf true 0 2 4 1 5))
               (.leaf true 0 2 4 1 3))))
            (.leaf true 0 1 7 4 2)))
          (.node 2 8
           (.node 4 8
            (.node 3 7
             (.node 5 7
              (.node 6 7
               (.node 7 8 (.node 5 6 (.leaf false 2 3 4 5 6) (.leaf true 0 2 4 6 5)) (.node 1 8 (.node 4 7 (.leaf false 1 6 7 4 8) (.leaf true 0 1 2 7 4)) (.leaf true 0 1 8 7 2)))
               (.leaf true 0 2 7 6 4))
              (.leaf true 0 1 2 7 5))
             (.leaf true 0 1 2 7 3))
            (.node 1 8
             (.node 1 4
              (.leaf false 1 4 3 2 6)
              (.node 1 3
               (.node 1 5
                (.node 6 7 (.node 7 8 (.node 3 7 (.node 5 6 (.leaf false 1 3 2 5 6) (.leaf true 0 1 4 6 5)) (.leaf true 0 1 2 7 3)) (.leaf true 0 2 7 8 4)) (.leaf true 0 2 7 6 4))
                (.leaf true 0 2 4 1 5))
               (.leaf true 0 2 4 1 3)))
             (.leaf true 0 1 8 4 2)))
           (.node 1 4
            (.leaf false 1 4 3 2 6)
            (.node 1 7 (.node 1 8 (.node 1 3 (.node 5 7 (.leaf false 1 3 2 5 7) (.leaf true 0 1 2 7 5)) (.leaf true 0 2 4 1 3)) (.leaf true 0 1 8 2 4)) (.leaf true 0 1 7 2 4)))))
         (.leaf true 0 1 6 4 2)))
       (.node 2 7
        (.node 2 8
         (.node 4 7
          (.node 4 8
           (.node 3 6
            (.node 5 6
             (.node 6 7
              (.node 6 8
               (.node 5 7
                (.leaf false 2 3 4 5 7)
                (.node 3 7 (.leaf false 2 3 7 4 5) (.node 5 8 (.leaf false 2 3 4 5 8) (.node 3 8 (.leaf false 2 3 8 4 5) (.node 7 8 (.leaf false 2 3 4 7 8) (.leaf true 0 3 7 8 5))))))
               (.node 5 8 (.leaf false 2 3 4 5 8) (.leaf true 0 2 6 8 5)))
              (.node 6 8
               (.node 5 7 (.leaf false 2 3 4 5 7) (.leaf true 0 2 6 7 5))
               (.node 1 7 (.node 1 8 (.node 1 6 (.leaf false 1 6 3 2 7) (.leaf true 0 1 6 2 4)) (.leaf true 0 1 8 6 2)) (.leaf true 0 1 7 6 2))))
             (.leaf true 0 1 2 6 5))
            (.leaf true 0 1 2 6 3))
           (.node 6 8 (.node 4 6 (.leaf false 2 3 4 6 8) (.leaf true 0 1 2 6 4)) (.leaf true 0 2 6 8 4)))
          (.node 1 7
           (.node 4 8
            (.node 3 6
             (.node 5 6
              (.node 6 7
               (.node 6 8 (.node 5 7 (.leaf false 2 3 4 5 7) (.leaf true 0 2 4 7 5)) (.node 1 8 (.node 4 6 (.leaf false 1 7 6 4 8) (.leaf true 0 1 2 6 4)) (.leaf true 0 1 8 6 2)))
               (.leaf true 0 2 6 7 4))
              (.leaf true 0 1 2 6 5))
             (.leaf true 0 1 2 6 3))
            (.node 1 8
             (.node 1 4
              (.leaf false 1 4 3 2 7)
              (.node 1 3
               (.node 1 5
                (.node 6 7 (.node 6 8 (.node 3 6 (.node 5 7 (.leaf false 1 3 2 5 7) (.leaf true 0 1 4 7 5)) (.leaf true 0 1 2 6 3)) (.leaf true 0 2 6 8 4)) (.leaf true 0 2 6 7 4))
                (.leaf true 0 2 4 1 5))
               (.leaf true 0 2 4 1 3)))
             (.leaf true 0 1 8 4 2)))
           (.leaf true 0 1 7 4 2)))
         (.node 1 6
          (.node 4 7
           (.node 3 6
            (.node 5 6
             (.node 1 7
              (.leaf false 1 6 3 2 7)
              (.node 6 7
               (.node 3 8 (.node 5 8 (.node 7 8 (.node 4 8 (.leaf false 2 3 4 8 5) (.leaf true 0 1 2 8 4)) (.leaf true 0 1 7 8 2)) (.leaf true 0 1 2 8 5)) (.leaf true 0 1 2 8 3))
               (.leaf true 0 1 7 6 2)))
             (.leaf true 0 1 2 6 5))
            (.leaf true 0 1 2 6 3))
           (.node 1 7 (.node 3 6 (.leaf false 1 6 3 2 7) (.leaf true 0 1 2 6 3)) (.leaf true 0 1 7 4 2)))
          (.leaf true 0 1 6 2 4)))
        (.node 1 6
         (.node 1 8
          (.node 3 6 (.node 1 5 (.leaf false 1 5 2 3 6) (.leaf true 0 4 2 1 5)) (.leaf true 0 1 2 6 3))
          (.node 4 8
           (.node 6 8
            (.node 3 7
             (.node 5 7
              (.node 7 8 (.node 3 6 (.node 5 6 (.node 4 7 (.leaf false 2 3 4 7 5) (.leaf true 0 1 2 7 4)) (.leaf true 0 1 2 6 5)) (.leaf true 0 1 2 6 3)) (.leaf true 0 1 8 7 2))
              (.leaf true 0 1 2 7 5))
             (.leaf true 0 1 2 7 3))
            (.leaf true 0 1 8 6 2))
           (.leaf true 0 1 8 4 2)))
         (.leaf true 0 1 6 2 4))))
      (.leaf true 0 1 2 4 5))
     (.leaf true 0 1 2 4 3))
    (.node 4 5
     (.node 1 3
      (.node 1 6
       (.node 4 7
        (.node 5 8
         (.node 3 4
          (.node 1 8
           (.leaf false 1 3 4 5 8)
           (.node 1 5
            (.node 1 7
             (.node 4 6
              (.node 3 8
               (.node 6 8
                (.node 7 8 (.node 4 8 (.leaf false 1 3 4 8 5) (.leaf true 0 1 8 4 2)) (.node 5 7 (.leaf false 1 3 4 5 7) (.leaf true 0 1 8 7 5)))
                (.node 5 6 (.leaf false 1 3 4 5 6) (.leaf true 0 1 8 6 5)))
               (.leaf true 0 2 1 8 3))
              (.node 6 8 (.node 4 8 (.leaf false 1 3 4 8 5) (.leaf true 0 1 8 4 2)) (.leaf true 0 1 8 6 4)))
             (.node 6 7
              (.leaf false 1 3 4 7 6)
              (.node 4 6
               (.node 6 8 (.node 5 7 (.leaf false 1 3 4 7 5) (.leaf true 0 1 7 5 2)) (.node 2 6 (.node 2 8 (.leaf false 1 3 2 8 5) (.leaf true 0 1 8 2 4)) (.leaf true 0 1 7 6 2)))
               (.leaf true 0 1 7 6 4))))
            (.leaf true 0 1 5 2 4)))
          (.leaf true 0 1 2 4 3))
         (.node 4 8 (.node 1 8 (.node 3 5 (.leaf false 1 3 5 4 8) (.leaf true 0 1 2 5 3)) (.leaf true 0 1 8 5 2)) (.leaf true 0 2 4 8 5)))
        (.node 5 7
         (.node 1 7
          (.node 5 8
           (.node 3 4 (.leaf false 1 3 4 5 7) (.leaf true 0 1 2 4 3))
           (.node 4 8 (.node 7 8 (.node 3 4 (.leaf false 1 3 4 5 7) (.leaf true 0 1 2 4 3)) (.leaf true 0 4 7 8 5)) (.leaf true 0 2 4 8 5)))
          (.leaf true 0 1 7 4 2))
         (.leaf true 0 2 4 7 5)))
       (.node 4 6
        (.node 1 7
         (.node 1 8
          (.node 1 4
           (.node 3 6
            (.node 6 7
             (.node 5 8
              (.node 3 5
               (.node 5 7
                (.node 6 8 (.node 5 6 (.leaf false 1 3 5 6 4) (.leaf true 0 1 6 5 2)) (.node 4 8 (.leaf false 1 3 5 4 8) (.leaf true 0 1 6 8 4)))
                (.node 5 6 (.leaf false 1 3 5 6 4) (.leaf true 0 1 6 5 2)))
               (.leaf true 0 1 2 5 3))
              (.node 4 8 (.leaf false 1 3 6 4 8) (.leaf true 0 2 4 8 5)))
             (.node 5 7 (.node 5 6 (.leaf false 1 3 6 5 4) (.leaf true 0 1 6 5 2)) (.leaf true 0 1 6 7 5)))
            (.leaf true 0 2 1 6 3))
           (.leaf true 0 1 4 2 5))
          (.node 5 8 (.node 1 4 (.node 3 8 (.leaf false 1 3 8 5 4) (.leaf true 0 2 1 8 3)) (.leaf true 0 1 4 2 5)) (.leaf true 0 1 8 5 2)))
         (.node 5 7 (.node 2 6 (.node 2 7 (.leaf false 2 6 4 5 7) (.leaf true 0 1 7 2 4)) (.leaf true 0 1 6 2 4)) (.leaf true 0 1 7 5 2)))
        (.leaf true 0 1 6 4 2)))
      (.leaf true 0 3 1 2 4))
     (.leaf true 0 1 2 4 5))))
  (.node 3 4
   (.node 1 5
    (.node 3 6
     (.node 1 7
      (.node 3 8
       (.node 1 4
        (.node 3 5
         (.node 1 6
          (.node 3 7
           (.node 1 8
            (.node 4 6
             (.leaf false 1 4 6 3 5)
             (.node 5 6
              (.leaf false 1 4 3 5 6)
              (.node 4 7
               (.leaf false 1 4 7 3 5)
               (.node 5 7
                (.leaf false 1 4 3 5 7)
                (.node 4 8 (.leaf false 1 4 8 3 5) (.node 5 8 (.leaf false 1 4 3 5 8) (.node 2 6 (.node 7 8 (.leaf false 1 4 3 7 8) (.leaf true 0 4 7 8 5)) (.leaf true 0 1 2 6 4))))))))
            (.node 4 8 (.leaf false 1 4 8 3 5) (.leaf true 0 2 1 8 4)))
           (.node 7 8 (.leaf false 1 4 3 8 7) (.node 1 8 (.node 4 7 (.leaf false 1 5 3 4 7) (.leaf true 0 2 3 7 4)) (.leaf true 0 1 8 7 3))))
          (.node 1 8
           (.node 6 7 (.leaf false 1 4 3 6 7) (.node 3 7 (.node 4 6 (.leaf false 1 4 6 3 5) (.leaf true 0 2 1 6 4)) (.leaf true 0 1 6 7 3)))
           (.node 6 7
            (.leaf false 1 4 3 6 7)
            (.node 7 8
             (.leaf false 1 4 3 8 7)
             (.node 2 7
              (.node 3 7
               (.node 2 6
                (.node 2 4
                 (.node 2 5 (.node 2 8 (.node 4 6 (.leaf false 1 4 6 2 5) (.leaf true 0 2 1 6 4)) (.leaf true 0 1 8 2 3)) (.node 5 6 (.leaf false 1 4 2 6 5) (.leaf true 0 1 6 5 2)))
                 (.node 4 6 (.leaf false 1 4 6 2 7) (.leaf true 0 1 6 4 2)))
                (.leaf true 0 1 6 2 3))
               (.leaf true 0 1 6 7 3))
              (.leaf true 0 1 6 7 2))))))
         (.leaf true 0 1 2 3 5))
        (.leaf true 0 3 2 1 4))
       (.node 4 8 (.node 1 8 (.node 3 5 (.leaf false 1 5 3 4 8) (.leaf true 0 1 2 3 5)) (.leaf true 0 1 8 3 2)) (.leaf true 0 2 3 8 4)))
      (.node 5 7
       (.node 3 7
        (.node 1 8 (.node 1 4 (.leaf false 1 4 3 7 5) (.leaf true 0 3 2 1 4)) (.node 4 8 (.node 5 8 (.leaf false 3 4 8 5 7) (.leaf true 0 2 1 8 5)) (.leaf true 0 2 1 8 4)))
        (.leaf true 0 1 7 3 2))
       (.leaf true 0 2 1 7 5)))
     (.node 1 6
      (.node 4 6
       (.node 3 7
        (.node 3 8
         (.node 1 3
          (.node 6 7
           (.node 5 8
            (.node 4 5
             (.node 6 8
              (.node 5 7 (.node 4 7 (.leaf false 1 3 4 7 5) (.node 1 7 (.leaf false 1 3 4 5 7) (.leaf true 0 2 1 7 4))) (.node 1 7 (.leaf false 1 3 4 6 7) (.leaf true 0 2 1 7 5)))
              (.node 1 8 (.leaf false 1 3 4 5 8) (.leaf true 0 1 8 6 3)))
             (.node 5 7
              (.node 4 8 (.leaf false 1 3 4 8 5) (.node 6 8 (.node 3 5 (.leaf false 1 3 5 7 6) (.leaf true 0 1 2 3 5)) (.leaf true 0 3 6 8 4)))
              (.node 5 6 (.leaf false 1 3 4 6 5) (.leaf true 0 2 3 6 5))))
            (.node 1 8 (.leaf false 1 6 4 3 8) (.leaf true 0 2 1 8 5)))
           (.node 5 7 (.node 6 8 (.node 4 7 (.leaf false 1 3 4 7 5) (.leaf true 0 3 6 7 4)) (.node 1 8 (.leaf false 1 5 7 3 8) (.leaf true 0 1 8 6 3))) (.leaf true 0 3 6 7 5)))
          (.node 3 5 (.leaf false 1 5 3 4 6) (.leaf true 0 1 2 3 5)))
         (.node 1 8
          (.node 4 8
           (.node 1 3
            (.node 6 7
             (.node 5 8 (.leaf false 1 3 4 8 5) (.leaf true 0 2 3 8 5))
             (.node 7 8
              (.node 5 7 (.node 5 6 (.leaf false 1 3 4 6 5) (.leaf true 0 2 3 6 5)) (.leaf true 0 3 6 7 5))
              (.node 2 7 (.node 2 6 (.leaf false 1 3 7 2 6) (.leaf true 0 1 2 6 3)) (.leaf true 0 2 7 6 3))))
            (.node 1 7
             (.leaf false 1 6 4 3 7)
             (.node 5 7
              (.node 6 7 (.node 7 8 (.node 2 5 (.node 2 4 (.leaf false 1 5 2 4 6) (.leaf true 0 1 3 2 4)) (.leaf true 0 1 3 2 5)) (.leaf true 0 1 7 8 3)) (.leaf true 0 1 7 6 3))
              (.leaf true 0 2 1 7 5))))
           (.leaf true 0 2 3 8 4))
          (.leaf true 0 1 8 3 2)))
        (.node 1 7
         (.node 2 5
          (.node 2 7
           (.node 2 4
            (.leaf false 1 5 2 4 6)
            (.node 4 7
             (.node 2 6
              (.node 2 8
               (.node 1 8
                (.node 4 5 (.node 4 8 (.node 5 6 (.leaf false 1 5 6 2 7) (.leaf true 0 2 3 6 5)) (.node 6 8 (.leaf false 1 5 2 6 8) (.leaf true 0 3 6 8 4))) (.leaf true 0 1 2 4 5))
                (.node 4 8 (.node 5 8 (.leaf false 1 5 8 2 6) (.leaf true 0 2 1 8 5)) (.leaf true 0 1 8 4 2)))
               (.node 5 8 (.node 4 8 (.leaf false 1 5 8 4 6) (.leaf true 0 1 2 8 4)) (.leaf true 0 1 2 8 5)))
              (.leaf true 0 1 2 6 3))
             (.leaf true 0 2 3 7 4)))
           (.leaf true 0 1 2 7 3))
          (.node 5 8
           (.node 4 7 (.node 5 6 (.leaf false 1 5 6 4 7) (.leaf true 0 2 3 6 5)) (.leaf true 0 2 3 7 4))
           (.node 3 8 (.node 3 5 (.leaf false 1 5 3 4 6) (.leaf true 0 1 2 3 5)) (.leaf true 0 2 3 8 5))))
         (.leaf true 0 1 7 3 2)))
       (.leaf true 0 2 3 6 4))
      (.leaf true 0 1 6 3 2)))
    (.leaf true 0 3 2 1 5))
   (.leaf true 0 1 2 3 4))))

set_option maxHeartbeats 16000000 in
theorem valid5 : check tree5 0 (mark red4 0 5) = true := by decide +kernel

end Witness
end NineCycle

namespace NineCycle

open Witness

def HasFive (r : Fin 9 → Fin 9 → Bool) : Prop :=
  ∃ (b : Bool) (f : Fin 5 ↪ Fin 9), ∀ i : Fin 5, r (f i) (f (i + 1)) = b

lemma from_star (c : Fin 9 → Fin 9 → Bool) (sym : ∀ i j, c i j = c j i)
    (red : ∀ i : Fin 9, 1 ≤ i.val → i.val ≤ 4 → c 0 i = true)
    (rest : c 0 5 = true ∨ ∀ i : Fin 9, 5 ≤ i.val → c 0 i = false) :
    HasFive c := by
  have t := Fits.empty c true
  have hr : Fits c true red4 :=
    ((((t.step sym (red 1 (by decide) (by decide))).step sym
      (red 2 (by decide) (by decide))).step sym
      (red 3 (by decide) (by decide))).step sym (red 4 (by decide) (by decide)))
  have s := Fits.empty c false
  rcases rest with r | b
  · exact sound c sym tree5 _ _ s (hr.step sym r) valid5
  · have hb : Fits c false blue4 :=
      ((((s.step sym (b 5 (by decide))).step sym (b 6 (by decide))).step sym
        (b 7 (by decide))).step sym (b 8 (by decide)))
    exact sound c sym tree4 _ _ hb hr valid4

/-- Two-color Ramsey bound R(C₅,C₅) ≤ 9. -/
theorem nine (r : Fin 9 → Fin 9 → Bool) (symm : ∀ i j, r i j = r j i) :
    HasFive r := by
  let key : Fin 9 → ℕ := fun i => if i = 0 then 0 else if r 0 i then 1 else 2
  let σ := Tuple.sort key
  have hs : Monotone (key ∘ σ) := Tuple.monotone_sort key
  have f0 : σ 0 = 0 := by
    have le : key (σ 0) ≤ key (σ (σ.symm 0)) := hs (Fin.zero_le _)
    rw [σ.apply_symm_apply] at le
    unfold key at le
    split_ifs at le <;> first | assumption | omega
  have order (i j : Fin 9) (pos : 1 ≤ i.val) (le : i ≤ j) :
      r 0 (σ j) = true → r 0 (σ i) = true := by
    have h : key (σ i) ≤ key (σ j) := hs le
    have ii : σ i ≠ 0 := fun h' => (show i ≠ 0 by omega) (σ.injective (h'.trans f0.symm))
    have jj : σ j ≠ 0 := fun h' => (show j ≠ 0 by omega) (σ.injective (h'.trans f0.symm))
    intro t
    by_contra ht
    simp [key, ii, jj, t, ht] at h
  by_cases h : r 0 (σ 4) = true
  · let c i j := r (σ i) (σ j)
    have red (i : Fin 9) (one : 1 ≤ i.val) (four : i.val ≤ 4) : c 0 i = true := by
      unfold c
      rw [f0]
      exact order i 4 one (by omega) h
    have rest : c 0 5 = true ∨ ∀ i : Fin 9, 5 ≤ i.val → c 0 i = false := by
      unfold c
      rw [f0]
      by_cases h5 : r 0 (σ 5) = true
      · exact Or.inl h5
      · exact Or.inr fun i hi => Bool.eq_false_iff.mpr (fun hr =>
          h5 (order 5 i (by decide) (by omega) hr))
    obtain ⟨b, f, hf⟩ := from_star c (fun _ _ => symm _ _) red rest
    exact ⟨b, f.trans σ.toEmbedding, hf⟩
  · let τ : Fin 9 → Fin 9 := ![0,8,7,6,5,4,3,2,1]
    have inj : Function.Injective τ := by
      have t : ∀ i j, τ i = τ j → i = j := by decide +revert
      exact fun _ _ => t _ _
    let e : Fin 9 ↪ Fin 9 := ⟨σ ∘ τ, σ.injective.comp inj⟩
    let c i j := !(r (e i) (e j))
    have sym (i j) : c i j = c j i := congrArg Bool.not (symm _ _)
    have red (i : Fin 9) (one : 1 ≤ i.val) (five : i.val ≤ 5) : c 0 i = true := by
      have le : 4 ≤ τ i := by
        revert one five; fin_cases i <;> decide
      change (!r (σ 0) (σ (τ i))) = true
      have hno : r 0 (σ (τ i)) = false := Bool.eq_false_iff.mpr (fun hr => h (order 4 (τ i) (by decide) le hr))
      rw [f0, hno]; rfl
    obtain ⟨b, f, hf⟩ := from_star c sym (fun i a b => red i a (by omega))
      (Or.inl (red 5 (by decide) (by decide)))
    exact ⟨!b, f.trans e, fun i => by
      change r (e (f i)) (e (f (i+1))) = !b
      rw [← hf i]
      exact (Bool.not_not _).symm⟩

end NineCycle

namespace NineCycle

open scoped SimpleGraph
open SimpleGraph

/-- On the selected vertices, give the first graph priority whenever both
graphs contain the same edge. Every edge receiving the other color then
belongs to the second graph by the cover hypothesis. -/
theorem bridge
    (ram : ∀ (r : Fin 9 → Fin 9 → Bool), (∀ i j, r i j = r j i) →
      ∃ (b : Bool) (f : Fin 5 ↪ Fin 9), ∀ i : Fin 5, r (f i) (f (i + 1)) = b)
    (G H : SimpleGraph (Fin 17)) (S : Finset (Fin 17)) (hc : S.card = 9)
    (cover : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y ∨ H.Adj x y) :
    cycleGraph 5 ⊑ G ∨ cycleGraph 5 ⊑ H := by
  classical
  let e : Fin 9 ≃ S := (Finset.equivFinOfCardEq hc).symm
  let r (i j : Fin 9) := decide (G.Adj (e i).val (e j).val)
  have sym (i j : Fin 9) : r i j = r j i := by
    unfold r
    rw [adj_comm]
  obtain ⟨b, f, hf⟩ := ram r sym
  let g : Fin 5 → Fin 17 := fun i => (e (f i)).val
  have inj : Function.Injective g := Subtype.val_injective.comp (e.injective.comp f.injective)
  have mono {i j : Fin 5} (h : (cycleGraph 5).Adj i j) : r (f i) (f j) = b := by
    change i - j = 1 ∨ j - i = 1 at h
    rcases h with h | h
    · rw [sym, sub_eq_iff_eq_add.mp h, add_comm]
      exact hf j
    · rw [sub_eq_iff_eq_add.mp h, add_comm]
      exact hf i
  cases b with
  | true =>
    left
    refine ⟨⟨⟨g, ?_⟩, inj⟩⟩
    intro i j h
    exact of_decide_eq_true (mono h)
  | false =>
    right
    refine ⟨⟨⟨g, ?_⟩, inj⟩⟩
    intro i j h
    exact (cover (g i) (e (f i)).property (g j) (e (f j)).property
      (fun he => h.ne (inj he))).resolve_left (of_decide_eq_false (mono h))

/-- The other two colors cover a set missing one color. -/
theorem missing (c : Fin 3 → SimpleGraph (Fin 17))
    (hc : (⊤ : SimpleGraph (Fin 17)).IsEdgeColouring c) (i : Fin 3)
    (s : Finset (Fin 17)) (hs : s.card = 9)
    (hmiss : ∀ x ∈ s, ∀ y ∈ s, ¬ (c i).Adj x y) :
    ∃ j : Fin 3, j ≠ i ∧ cycleGraph 5 ⊑ c j := by
  obtain ⟨j, k, dj, dk, split⟩ :
      ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ ∀ a, a = i ∨ a = j ∨ a = k := by
    fin_cases i <;> decide
  have cov (x : Fin 17) (hx : x ∈ s) (y : Fin 17) (hy : y ∈ s) (hne : x ≠ y) :
      (c j).Adj x y ∨ (c k).Adj x y := by
    have e : (⨆ a, c a).Adj x y := by
      rw [← hc.1]
      exact (top_adj x y).mpr hne
    obtain ⟨a, ha⟩ := iSup_adj.mp e
    rcases split a with rfl | rfl | rfl
    · exact (hmiss x hx y hy ha).elim
    · exact Or.inl ha
    · exact Or.inr ha
  rcases bridge nine (c j) (c k) s hs cov with left | right
  · exact ⟨j, dj, left⟩
  · exact ⟨k, dk, right⟩

end NineCycle

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H2_R1_H1_R1.H1 :=
  NineCycle.missing
