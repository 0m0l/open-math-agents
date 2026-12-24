import OMAReductions.R_Erdos556_erdos_556_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos556.erdos_556.R1.H2.R1.H2.R1.H1
-- Credit: @lastguru-net

namespace CyclePairs

/- On thirteen vertices a vertex has six neighbours of one colour. Work on
eight vertices, with 1 the centre, 2 through 7 these neighbours, and 0 an
extra vertex. Branch only on uncoloured edges until a 5-cycle is witnessed.
A node records its chosen edge, with the false branch before the true one.
Each leaf records the colour and the five vertices in cyclic order. -/
namespace Start

inductive Tree where
  | leaf (b : Bool) (x y z u v : Fin 8)
  | node (i j : Fin 8) (lo hi : Tree)

def mark (m : ℕ) (i j : Fin 8) : ℕ :=
  (m ||| 2 ^ (8*i.val + j.val)) ||| 2 ^ (8*j.val + i.val)

def Fits (c : Fin 8 → Fin 8 → Bool) (b : Bool) (m : ℕ) : Prop :=
  ∀ i j : Fin 8, m.testBit (8*i.val + j.val) = true → c i j = b

lemma Fits.empty (c : Fin 8 → Fin 8 → Bool) (b : Bool) : Fits c b 0 := by
  intro i j h
  simp at h

lemma Fits.step {c : Fin 8 → Fin 8 → Bool} {b : Bool} {m : ℕ} (h : Fits c b m)
    (sym : ∀ i j, c i j = c j i) {i j : Fin 8} (hij : c i j = b) : Fits c b (mark m i j) := by
  intro u v huv
  simp only [mark, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq] at huv
  rcases huv with (huv | huv) | huv
  · exact h u v huv
  · rw [show u = i by omega, show v = j by omega]
    exact hij
  · rw [show u = j by omega, show v = i by omega, sym]
    exact hij

def win (m : ℕ) (x y z u v : Fin 8) : Bool :=
  decide (x ≠ y ∧ x ≠ z ∧ x ≠ u ∧ x ≠ v ∧ y ≠ z ∧ y ≠ u ∧ y ≠ v ∧
    z ≠ u ∧ z ≠ v ∧ u ≠ v) &&
  m.testBit (8*x.val + y.val) && m.testBit (8*y.val + z.val) &&
  m.testBit (8*z.val + u.val) && m.testBit (8*u.val + v.val) &&
  m.testBit (8*v.val + x.val)

def check : Tree → ℕ → ℕ → Bool
  | .leaf b x y z u v, s, t => win (if b then t else s) x y z u v
  | .node i j lo hi, s, t => check lo (mark s i j) t && check hi s (mark t i j)

lemma sound (c : Fin 8 → Fin 8 → Bool) (sym : ∀ i j, c i j = c j i) (T : Tree)
    (s t : ℕ) (hs : Fits c false s) (ht : Fits c true t) (h : check T s t = true) :
    ∃ (b : Bool) (f : Fin 5 ↪ Fin 8), ∀ i : Fin 5, c (f i) (f (i + 1)) = b := by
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

def star : ℕ := mark (mark (mark (mark (mark (mark 0 1 2) 1 3) 1 4) 1 5) 1 6) 1 7

set_option maxHeartbeats 4000000 in
def certificate : Tree :=
  (.node 2 3
  (.node 4 5
   (.node 6 7
    (.node 4 0
     (.node 3 6
      (.node 2 7
       (.node 3 0
        (.node 4 7
         (.leaf false 2 3 0 4 7)
         (.node 5 7
          (.node 7 0
           (.node 2 4
            (.node 4 6
             (.node 3 5
              (.node 5 0
               (.leaf false 2 3 5 0 4)
               (.node 6 0 (.leaf false 2 3 6 0 4) (.node 2 0 (.leaf false 2 3 5 4 0) (.node 2 5 (.leaf false 2 3 6 4 5) (.leaf true 1 2 5 0 6)))))
              (.node 3 4 (.leaf false 2 3 4 5 7) (.leaf true 1 5 3 4 7)))
             (.node 5 6 (.leaf false 2 3 6 5 4) (.leaf true 1 5 6 4 7)))
            (.node 2 5 (.leaf false 2 3 6 7 5) (.leaf true 1 5 2 4 7)))
           (.node 5 0 (.leaf false 2 3 0 5 7) (.leaf true 1 4 7 0 5)))
          (.node 2 4
           (.node 4 6
            (.node 7 0
             (.node 3 5 (.node 2 5 (.leaf false 2 3 6 4 5) (.leaf true 1 2 5 7 4)) (.leaf true 1 3 5 7 4))
             (.node 6 0 (.leaf false 2 3 6 0 4) (.leaf true 1 4 7 0 6)))
            (.leaf true 1 5 7 4 6))
           (.leaf true 1 2 4 7 5))))
        (.node 6 0
         (.node 2 0
          (.node 3 4
           (.node 5 7
            (.leaf false 2 3 4 5 7)
            (.node 4 7
             (.node 5 0 (.leaf false 2 3 4 5 0) (.leaf true 1 3 0 5 7))
             (.node 5 6 (.node 2 5 (.node 7 0 (.leaf false 2 3 4 0 7) (.leaf true 1 3 0 7 4)) (.leaf true 1 2 5 7 4)) (.leaf true 1 4 7 5 6))))
           (.node 3 5
            (.leaf false 2 3 5 4 0)
            (.node 5 6
             (.node 2 5 (.node 4 7 (.node 7 0 (.leaf false 2 3 6 7 0) (.leaf true 1 4 3 0 7)) (.leaf true 1 5 3 4 7)) (.leaf true 1 2 5 3 4))
             (.leaf true 1 4 3 5 6))))
          (.node 2 4 (.leaf false 2 3 6 0 4) (.leaf true 1 3 0 2 4)))
         (.node 7 0
          (.node 3 4 (.leaf false 2 3 4 0 7) (.leaf true 1 4 3 0 6))
          (.node 2 0
           (.node 4 6 (.leaf false 2 3 6 4 0) (.leaf true 1 3 0 6 4))
           (.node 3 5
            (.node 5 7
             (.node 2 4 (.node 4 6 (.node 2 6 (.leaf false 2 3 5 4 6) (.leaf true 1 2 6 0 3)) (.leaf true 1 2 0 6 4)) (.leaf true 1 3 0 2 4))
             (.leaf true 1 2 0 7 5))
            (.leaf true 1 2 0 3 5))))))
       (.node 5 7
        (.node 2 5
         (.leaf false 2 3 6 7 5)
         (.node 3 5
          (.node 7 0
           (.node 4 6
            (.node 3 0 (.node 3 7 (.leaf false 3 5 4 6 7) (.leaf true 1 3 7 2 5)) (.node 2 0 (.leaf false 2 3 5 4 0) (.leaf true 1 3 0 2 5)))
            (.node 2 4 (.node 2 6 (.leaf false 2 3 5 7 6) (.leaf true 1 4 6 2 5)) (.leaf true 1 5 2 4 6)))
           (.node 6 0 (.leaf false 3 5 4 0 6) (.leaf true 1 2 7 0 6)))
          (.leaf true 1 3 5 2 7)))
        (.node 5 6
         (.node 4 7
          (.node 3 0 (.leaf false 3 6 5 4 0) (.node 2 0 (.node 7 0 (.leaf false 2 3 6 7 0) (.leaf true 1 2 7 0 3)) (.leaf true 1 3 0 2 7)))
          (.node 3 4
           (.node 2 5
            (.node 2 0 (.node 2 6 (.leaf false 2 3 4 5 6) (.leaf true 1 4 7 2 6)) (.node 5 0 (.leaf false 2 3 4 0 5) (.leaf true 1 2 0 5 7)))
            (.leaf true 1 2 5 7 4))
           (.leaf true 1 2 7 4 3)))
         (.leaf true 1 2 7 5 6))))
      (.node 3 7
       (.node 2 6
        (.node 3 0
         (.node 6 0
          (.node 3 5
           (.node 5 6
            (.node 2 4
             (.node 4 7
              (.node 5 0
               (.leaf false 2 3 5 0 4)
               (.node 7 0 (.leaf false 2 3 7 0 4) (.node 2 0 (.leaf false 2 3 5 4 0) (.node 2 5 (.leaf false 2 3 7 4 5) (.leaf true 1 2 5 0 7)))))
              (.node 3 4 (.leaf false 2 3 4 5 6) (.leaf true 1 6 3 4 7)))
             (.node 4 7 (.node 3 4 (.leaf false 2 3 4 5 6) (.leaf true 1 2 4 3 6)) (.node 5 7 (.leaf false 2 3 5 7 6) (.leaf true 1 2 4 7 5))))
            (.node 4 6
             (.leaf false 2 3 5 4 6)
             (.node 2 4 (.node 4 7 (.node 2 5 (.leaf false 2 3 7 4 5) (.leaf true 1 2 5 6 3)) (.leaf true 1 3 6 4 7)) (.leaf true 1 2 4 6 3))))
           (.node 3 4
            (.leaf false 2 3 4 0 6)
            (.node 2 4
             (.node 4 7 (.node 5 6 (.node 2 5 (.leaf false 2 3 7 4 5) (.leaf true 1 2 5 3 4)) (.leaf true 1 4 3 5 6)) (.leaf true 1 5 3 4 7))
             (.leaf true 1 2 4 3 5))))
          (.node 4 6 (.leaf false 2 3 0 4 6) (.node 2 4 (.node 7 0 (.leaf false 2 3 7 0 4) (.leaf true 1 3 6 0 7)) (.leaf true 1 2 4 6 3))))
         (.node 7 0
          (.node 2 0
           (.node 5 6
            (.leaf false 2 6 5 4 0)
            (.node 3 4
             (.node 4 6
              (.node 5 0 (.leaf false 2 3 4 5 0) (.leaf true 1 3 0 5 6))
              (.node 5 7 (.node 2 5 (.node 5 0 (.leaf false 2 3 4 5 0) (.leaf true 1 3 0 5 6)) (.leaf true 1 2 5 6 3)) (.leaf true 1 3 6 5 7)))
             (.leaf true 1 4 3 6 5)))
           (.leaf true 1 2 0 3 6))
          (.leaf true 1 6 3 0 7)))
        (.node 3 5
         (.node 2 4
          (.node 7 0
           (.leaf false 2 3 7 0 4)
           (.node 3 0 (.node 6 0 (.node 2 7 (.leaf false 2 3 0 6 7) (.leaf true 1 3 6 2 7)) (.leaf true 1 2 6 0 7)) (.leaf true 1 6 3 0 7)))
          (.leaf true 1 3 6 2 4))
         (.leaf true 1 2 6 3 5)))
       (.node 2 6
        (.node 5 6
         (.node 4 7
          (.node 2 0
           (.leaf false 2 6 5 4 0)
           (.node 6 0 (.node 3 0 (.node 2 7 (.leaf false 2 3 0 4 7) (.leaf true 1 2 7 3 6)) (.leaf true 1 2 0 3 6)) (.leaf true 1 2 0 6 3)))
          (.leaf true 1 4 7 3 6))
         (.leaf true 1 5 6 3 7))
        (.leaf true 1 2 6 3 7))))
     (.node 5 0
      (.node 3 0
       (.node 3 4
        (.node 6 0
         (.node 4 6
          (.node 5 7
           (.node 2 7
            (.leaf false 2 3 4 5 7)
            (.node 3 7
             (.node 2 0 (.leaf false 2 3 4 5 0) (.leaf true 1 4 0 2 7))
             (.node 2 5 (.node 2 6 (.node 7 0 (.leaf false 2 3 0 7 5) (.leaf true 1 2 7 0 4)) (.leaf true 1 3 7 2 6)) (.leaf true 1 3 7 2 5))))
           (.node 2 5
            (.node 2 7 (.leaf false 2 3 4 6 7) (.node 2 6 (.node 2 4 (.leaf false 2 3 0 5 4) (.leaf true 1 4 2 7 5)) (.leaf true 1 5 7 2 6)))
            (.node 2 4 (.leaf false 2 3 0 5 4) (.leaf true 1 4 2 5 7))))
          (.node 4 7 (.leaf false 3 4 7 6 0) (.node 5 7 (.node 2 7 (.leaf false 2 3 4 5 7) (.leaf true 1 2 7 4 6)) (.leaf true 1 5 7 4 6))))
         (.node 7 0
          (.node 4 7
           (.node 2 0
            (.leaf false 2 3 4 5 0)
            (.node 5 6
             (.node 3 6
              (.node 2 5 (.node 2 7 (.node 2 4 (.leaf false 2 3 6 5 4) (.leaf true 1 2 4 0 6)) (.leaf true 1 4 0 2 7)) (.leaf true 1 4 0 2 5))
              (.leaf true 1 2 0 6 3))
             (.leaf true 1 2 0 6 5)))
           (.leaf true 1 6 0 4 7))
          (.node 5 6 (.node 2 6 (.leaf false 2 3 4 5 6) (.leaf true 1 2 6 0 4)) (.leaf true 1 4 0 6 5))))
        (.node 2 4
         (.leaf false 2 3 0 5 4)
         (.node 2 5
          (.node 3 6
           (.node 7 0 (.node 2 7 (.node 3 5 (.leaf false 2 3 5 0 7) (.leaf true 1 2 4 3 5)) (.leaf true 1 3 4 2 7)) (.leaf true 1 2 4 0 7))
           (.leaf true 1 2 4 3 6))
          (.leaf true 1 3 4 2 5))))
       (.node 2 0
        (.node 6 0
         (.node 3 6
          (.node 3 5
           (.node 7 0
            (.leaf false 2 3 6 7 0)
            (.node 2 4
             (.node 4 6
              (.node 5 7 (.node 2 7 (.node 3 4 (.leaf false 2 3 4 5 7) (.leaf true 1 3 4 0 7)) (.leaf true 1 2 7 0 3)) (.leaf true 1 3 0 7 5))
              (.leaf true 1 3 0 4 6))
             (.leaf true 1 2 4 0 3)))
           (.leaf true 1 4 0 3 5))
          (.leaf true 1 4 0 3 6))
         (.node 7 0
          (.node 2 4
           (.node 3 7
            (.node 3 5
             (.node 4 7
              (.node 5 6 (.node 2 6 (.node 3 4 (.leaf false 2 3 4 5 6) (.leaf true 1 3 4 0 6)) (.leaf true 1 2 6 0 3)) (.leaf true 1 3 0 6 5))
              (.leaf true 1 3 0 4 7))
             (.leaf true 1 4 0 3 5))
            (.leaf true 1 4 0 3 7))
           (.leaf true 1 2 4 0 3))
          (.node 3 4 (.leaf false 2 3 4 5 0) (.leaf true 1 3 4 0 6))))
        (.node 6 0
         (.node 3 5 (.node 2 6 (.leaf false 2 3 5 0 6) (.leaf true 1 3 0 2 6)) (.leaf true 1 2 0 3 5))
         (.node 7 0
          (.node 4 6 (.leaf false 4 5 0 7 6) (.leaf true 1 2 0 4 6))
          (.node 3 6
           (.node 2 7
            (.node 2 4
             (.node 4 6
              (.node 3 5 (.node 5 7 (.node 2 6 (.leaf false 2 3 5 4 6) (.leaf true 1 2 6 0 3)) (.leaf true 1 2 0 7 5)) (.leaf true 1 2 0 3 5))
              (.leaf true 1 2 0 4 6))
             (.leaf true 1 2 4 0 3))
            (.leaf true 1 2 7 0 3))
           (.leaf true 1 2 0 3 6))))))
      (.node 3 0
       (.node 6 0
        (.node 3 4 (.node 5 6 (.leaf false 3 4 5 6 0) (.leaf true 1 4 0 5 6)) (.leaf true 1 3 4 0 5))
        (.node 7 0
         (.node 4 7 (.node 3 5 (.leaf false 3 5 4 7 0) (.leaf true 1 3 5 0 4)) (.leaf true 1 5 0 4 7))
         (.node 4 6
          (.node 5 7
           (.node 2 4
            (.node 2 7
             (.node 3 5 (.node 3 6 (.node 4 7 (.leaf false 2 3 5 4 7) (.leaf true 1 4 7 0 5)) (.leaf true 1 3 6 0 4)) (.leaf true 1 3 5 0 4))
             (.leaf true 1 2 7 0 4))
            (.leaf true 1 2 4 0 5))
           (.leaf true 1 4 0 5 7))
          (.leaf true 1 4 6 0 5))))
       (.node 2 0
        (.node 6 0
         (.node 2 4 (.node 5 6 (.leaf false 2 4 5 6 0) (.leaf true 1 3 0 5 6)) (.leaf true 1 2 4 0 3))
         (.node 7 0
          (.node 3 6 (.leaf false 2 3 6 7 0) (.leaf true 1 3 6 0 4))
          (.node 4 6
           (.node 5 7
            (.node 3 4
             (.node 3 7
              (.node 2 5 (.node 2 6 (.node 3 5 (.leaf false 2 3 5 4 6) (.leaf true 1 3 5 0 4)) (.leaf true 1 2 6 0 3)) (.leaf true 1 2 5 0 3))
              (.leaf true 1 3 7 0 4))
             (.leaf true 1 3 4 0 5))
            (.leaf true 1 3 0 5 7))
           (.leaf true 1 3 0 4 6))))
        (.node 2 4
         (.node 3 5 (.node 5 6 (.node 2 7 (.leaf false 2 3 5 6 7) (.leaf true 1 3 0 2 7)) (.leaf true 1 2 0 5 6)) (.leaf true 1 2 0 3 5))
         (.leaf true 1 2 4 0 3))))))
    (.node 6 0
     (.node 3 6
      (.node 4 6
       (.node 2 5
        (.leaf false 2 3 6 4 5)
        (.node 2 4
         (.node 3 5
          (.node 5 0
           (.node 2 0
            (.node 5 6 (.leaf false 2 3 5 6 4) (.leaf true 1 2 5 6 7))
            (.node 7 0 (.node 2 7 (.leaf false 2 3 5 0 7) (.leaf true 1 5 2 7 6)) (.leaf true 1 2 0 7 6)))
           (.node 7 0 (.node 5 7 (.leaf false 3 5 7 0 6) (.leaf true 1 2 5 7 6)) (.leaf true 1 2 5 0 7)))
          (.node 3 7
           (.node 7 0
            (.node 5 7 (.leaf false 2 3 7 5 4) (.leaf true 1 2 5 7 6))
            (.node 5 0 (.node 5 7 (.leaf false 2 3 7 5 4) (.leaf true 1 2 5 7 6)) (.leaf true 1 2 5 0 7)))
           (.leaf true 1 2 5 3 7)))
         (.node 4 7 (.node 2 7 (.leaf false 2 3 6 4 7) (.leaf true 1 4 2 7 6)) (.leaf true 1 2 4 7 6))))
       (.node 5 6
        (.node 2 4 (.leaf false 2 3 6 5 4) (.leaf true 1 2 4 6 7))
        (.node 2 4
         (.node 3 5
          (.node 4 0
           (.leaf false 2 3 6 0 4)
           (.node 5 0 (.node 2 7 (.node 7 0 (.leaf false 2 3 5 0 7) (.leaf true 1 4 0 7 6)) (.leaf true 1 2 7 6 4)) (.leaf true 1 4 0 5 6)))
          (.leaf true 1 3 5 6 4))
         (.leaf true 1 2 4 6 5))))
      (.node 2 6
       (.node 3 4
        (.node 5 6
         (.leaf false 2 3 4 5 6)
         (.node 4 6
          (.node 2 5
           (.node 3 0
            (.node 3 5 (.leaf false 2 3 5 4 6) (.leaf true 1 3 5 6 7))
            (.node 5 0 (.node 7 0 (.node 3 7 (.leaf false 2 3 7 0 5) (.leaf true 1 3 7 6 5)) (.leaf true 1 3 0 7 6)) (.leaf true 1 3 0 5 6)))
           (.leaf true 1 2 5 6 3))
          (.node 5 7
           (.node 3 7
            (.node 2 5 (.node 4 0 (.leaf false 2 3 4 0 6) (.node 7 0 (.leaf false 2 3 7 0 6) (.leaf true 1 4 0 7 6))) (.leaf true 1 2 5 6 3))
            (.leaf true 1 3 7 6 4))
           (.leaf true 1 3 6 5 7))))
        (.leaf true 1 4 3 6 7))
       (.node 3 7 (.node 2 4 (.node 5 7 (.leaf false 2 3 7 5 4) (.leaf true 1 2 6 7 5)) (.leaf true 1 3 6 2 4)) (.leaf true 1 2 6 3 7))))
     (.node 7 0
      (.node 3 7
       (.node 4 0
        (.node 5 7
         (.node 2 0
          (.node 3 4
           (.node 2 5
            (.node 4 7 (.leaf false 2 3 4 7 5) (.node 2 4 (.leaf false 2 3 7 5 4) (.leaf true 1 2 4 7 6)))
            (.node 2 7 (.leaf false 2 3 4 5 7) (.leaf true 1 5 2 7 6)))
           (.node 2 4 (.leaf false 2 3 7 5 4) (.node 2 5 (.node 4 7 (.leaf false 2 3 7 4 5) (.leaf true 1 2 4 7 6)) (.leaf true 1 3 4 2 5))))
          (.leaf true 1 2 0 6 7))
         (.node 2 5 (.node 5 0 (.leaf false 2 3 7 0 5) (.leaf true 1 5 0 6 7)) (.leaf true 1 2 5 7 6)))
        (.leaf true 1 4 0 6 7))
       (.node 3 0
        (.node 2 7
         (.node 4 7
          (.node 3 5 (.leaf false 2 3 5 4 7) (.leaf true 1 5 3 7 6))
          (.node 5 7
           (.node 3 4 (.leaf false 2 3 4 5 7) (.leaf true 1 3 4 7 6))
           (.node 3 6
            (.node 4 6 (.node 4 0 (.node 2 5 (.leaf false 2 3 6 4 5) (.leaf true 1 2 5 7 3)) (.leaf true 1 4 0 6 7)) (.leaf true 1 3 7 4 6))
            (.leaf true 1 3 6 7 4))))
         (.node 3 6 (.node 2 4 (.node 5 6 (.leaf false 2 3 6 5 4) (.leaf true 1 2 7 6 5)) (.leaf true 1 3 7 2 4)) (.leaf true 1 2 7 3 6)))
        (.leaf true 1 3 0 6 7)))
      (.node 4 0
       (.node 3 0
        (.node 5 0
         (.node 2 4 (.leaf false 2 3 0 5 4) (.node 4 6 (.node 2 6 (.leaf false 2 3 0 4 6) (.leaf true 1 2 6 0 7)) (.leaf true 1 2 4 6 7)))
         (.leaf true 1 5 0 6 7))
        (.leaf true 1 3 0 6 7))
       (.leaf true 1 4 0 6 7)))))
   (.node 5 6
    (.node 5 7
     (.node 4 6
      (.node 4 7
       (.node 4 0
        (.node 5 0
         (.node 2 4
          (.node 2 5
           (.node 3 6
            (.node 3 7
             (.node 3 0
              (.node 6 0
               (.leaf false 2 3 6 0 4)
               (.node 7 0 (.leaf false 2 3 7 0 4) (.node 2 0 (.leaf false 2 3 6 4 0) (.node 2 6 (.leaf false 2 3 7 4 6) (.leaf true 1 2 6 0 7)))))
              (.node 6 0 (.leaf false 2 3 6 0 4) (.node 7 0 (.leaf false 2 3 7 0 4) (.node 3 4 (.leaf false 2 3 4 6 5) (.leaf true 1 4 3 0 6)))))
             (.node 3 0 (.node 3 4 (.leaf false 2 3 4 6 5) (.leaf true 1 5 4 3 7)) (.node 6 0 (.leaf false 2 3 6 0 4) (.leaf true 1 6 0 3 7))))
            (.node 3 7
             (.node 3 0 (.node 3 4 (.leaf false 2 3 4 6 5) (.leaf true 1 5 4 3 6)) (.node 7 0 (.leaf false 2 3 7 0 4) (.leaf true 1 6 3 0 7)))
             (.node 2 6 (.leaf false 2 4 7 5 6) (.leaf true 1 2 6 3 7))))
           (.node 3 5
            (.leaf false 2 3 5 6 4)
            (.node 3 6
             (.node 3 7
              (.node 3 0 (.node 2 6 (.leaf false 2 3 7 4 6) (.leaf true 1 3 5 2 6)) (.node 2 0 (.leaf false 2 3 6 4 0) (.leaf true 1 2 0 3 5)))
              (.leaf true 1 2 5 3 7))
             (.leaf true 1 2 5 3 6))))
          (.node 3 4
           (.node 3 5
            (.node 2 6
             (.node 2 7
              (.node 2 0
               (.node 6 0
                (.leaf false 2 3 4 6 0)
                (.node 7 0 (.leaf false 2 3 4 7 0) (.node 3 0 (.leaf false 2 3 0 4 6) (.node 3 6 (.leaf false 2 3 6 4 7) (.leaf true 1 3 6 0 7)))))
               (.node 3 0 (.leaf false 2 3 0 4 6) (.leaf true 1 3 0 2 4)))
              (.leaf true 1 5 4 2 7))
             (.leaf true 1 5 4 2 6))
            (.leaf true 1 2 4 5 3))
           (.node 3 6
            (.node 3 7
             (.node 3 0
              (.node 2 5 (.node 2 6 (.leaf false 2 3 7 4 6) (.leaf true 1 3 4 2 6)) (.leaf true 1 2 5 4 3))
              (.node 2 0 (.leaf false 2 3 6 4 0) (.leaf true 1 2 0 3 4)))
             (.leaf true 1 2 4 3 7))
            (.leaf true 1 2 4 3 6))))
         (.node 3 0
          (.node 3 5 (.leaf false 3 5 6 4 0) (.node 3 6 (.node 7 0 (.leaf false 3 6 4 7 0) (.leaf true 1 3 5 0 7)) (.leaf true 1 4 5 3 6)))
          (.leaf true 1 3 0 5 4)))
        (.node 6 0
         (.node 7 0
          (.node 3 0
           (.node 2 5
            (.leaf false 2 3 0 6 5)
            (.node 3 4
             (.node 3 5
              (.node 2 0 (.leaf false 2 3 4 6 0) (.leaf true 1 2 0 4 5))
              (.node 2 6 (.node 2 7 (.node 2 0 (.leaf false 2 3 4 6 0) (.leaf true 1 2 0 4 5)) (.leaf true 1 3 5 2 7)) (.leaf true 1 3 5 2 6)))
             (.leaf true 1 2 5 4 3)))
           (.leaf true 1 3 0 4 5))
          (.leaf true 1 5 4 0 7))
         (.leaf true 1 5 4 0 6)))
       (.node 7 0
        (.node 3 5
         (.node 2 7
          (.node 4 0
           (.leaf false 4 6 5 7 0)
           (.node 6 0 (.node 3 0 (.node 6 7 (.leaf false 2 3 5 6 7) (.leaf true 1 5 4 7 6)) (.leaf true 1 3 0 4 5)) (.leaf true 1 5 4 0 6)))
          (.leaf true 1 2 7 4 5))
         (.leaf true 1 3 5 4 7))
        (.node 5 0
         (.node 4 0
          (.node 2 4
           (.node 2 5
            (.node 3 0
             (.node 3 6
              (.node 3 7 (.node 6 7 (.leaf false 2 3 6 7 5) (.leaf true 1 5 4 7 6)) (.leaf true 1 3 7 4 5))
              (.node 3 4 (.leaf false 2 3 4 6 5) (.leaf true 1 5 4 3 6)))
             (.leaf true 1 3 0 7 4))
            (.leaf true 1 2 5 4 7))
           (.node 3 4
            (.node 3 7 (.leaf false 3 4 6 5 7) (.leaf true 1 2 4 7 3))
            (.node 3 7 (.node 3 0 (.node 2 6 (.leaf false 2 3 7 5 6) (.leaf true 1 3 4 2 6)) (.leaf true 1 3 0 7 4)) (.leaf true 1 2 4 3 7))))
          (.leaf true 1 5 4 0 7))
         (.leaf true 1 4 5 0 7))))
      (.node 3 6
       (.node 2 5
        (.node 6 0
         (.node 3 7
          (.node 7 0
           (.node 2 0 (.node 6 7 (.leaf false 2 3 6 7 5) (.leaf true 1 5 4 6 7)) (.node 2 6 (.leaf false 2 3 7 5 6) (.leaf true 1 2 6 4 5)))
           (.node 5 0 (.leaf false 2 3 6 0 5) (.leaf true 1 4 5 0 7)))
          (.node 6 7 (.leaf false 2 3 6 7 5) (.leaf true 1 3 7 6 4)))
         (.node 5 0 (.node 3 0 (.node 6 7 (.leaf false 2 3 6 7 5) (.leaf true 1 5 4 6 7)) (.leaf true 1 3 0 6 4)) (.leaf true 1 4 5 0 6)))
        (.leaf true 1 2 5 4 6))
       (.leaf true 1 3 6 4 5)))
     (.node 4 6
      (.node 2 4
       (.node 5 0
        (.node 3 5
         (.leaf false 2 3 5 6 4)
         (.node 2 5
          (.node 3 6
           (.node 3 0
            (.node 3 4 (.leaf false 2 3 4 6 5) (.leaf true 1 3 4 5 7))
            (.node 4 0 (.node 7 0 (.node 3 7 (.leaf false 2 3 7 0 4) (.leaf true 1 3 7 5 4)) (.leaf true 1 3 0 7 5)) (.leaf true 1 3 0 4 5)))
           (.leaf true 1 4 5 3 6))
          (.node 3 7
           (.node 4 7
            (.node 3 6 (.node 7 0 (.leaf false 3 6 5 0 7) (.node 2 0 (.leaf false 2 3 6 5 0) (.leaf true 1 2 0 7 5))) (.leaf true 1 2 5 3 6))
            (.leaf true 1 2 5 4 7))
           (.leaf true 1 2 5 3 7))))
        (.node 3 0 (.node 6 0 (.leaf false 2 3 0 6 4) (.leaf true 1 4 5 0 6)) (.leaf true 1 3 0 5 4)))
       (.leaf true 1 2 4 5 7))
      (.leaf true 1 6 4 5 7)))
    (.node 6 7
     (.node 3 6 (.node 2 4 (.node 4 7 (.leaf false 2 3 6 7 4) (.leaf true 1 6 5 4 7)) (.leaf true 1 2 4 5 6)) (.leaf true 1 3 6 5 4))
     (.leaf true 1 4 5 6 7))))
  (.node 3 4
   (.node 3 5
    (.node 2 4
     (.node 2 5
      (.node 3 0
       (.node 2 0
        (.node 3 6
         (.node 2 6
          (.node 4 7
           (.node 5 7
            (.node 6 7
             (.node 7 0
              (.node 5 0
               (.leaf false 2 4 3 5 0)
               (.node 6 0 (.leaf false 2 4 3 6 0) (.node 4 0 (.leaf false 2 4 0 3 5) (.node 4 5 (.leaf false 2 4 5 3 6) (.leaf true 1 4 5 0 6)))))
              (.node 4 0 (.leaf false 2 4 0 3 5) (.node 5 0 (.leaf false 2 4 3 5 0) (.node 2 7 (.leaf false 2 4 3 5 7) (.leaf true 1 2 7 0 4)))))
             (.node 7 0 (.node 3 7 (.leaf false 2 4 3 7 5) (.leaf true 1 2 3 7 6)) (.node 4 0 (.leaf false 2 4 0 3 5) (.leaf true 1 4 0 7 6))))
            (.node 6 7
             (.node 7 0 (.node 3 7 (.leaf false 2 4 3 7 6) (.leaf true 1 2 3 7 5)) (.node 4 0 (.leaf false 2 4 0 3 5) (.leaf true 1 4 0 7 5)))
             (.node 4 5 (.leaf false 2 4 5 3 6) (.leaf true 1 4 5 7 6))))
           (.node 5 6 (.leaf false 2 4 3 5 6) (.node 4 5 (.leaf false 2 4 5 3 6) (.leaf true 1 6 5 4 7))))
          (.node 2 7 (.node 6 7 (.leaf false 2 4 3 6 7) (.leaf true 1 3 2 6 7)) (.node 4 6 (.leaf false 2 4 6 3 5) (.leaf true 1 3 2 6 4))))
         (.node 3 7
          (.node 2 7
           (.node 4 5
            (.leaf false 2 4 5 3 7)
            (.node 4 6
             (.node 5 6
              (.node 4 0 (.leaf false 2 4 0 3 5) (.node 6 0 (.node 7 0 (.leaf false 2 4 3 7 0) (.leaf true 1 5 4 0 7)) (.leaf true 1 3 6 0 4)))
              (.leaf true 1 2 3 6 5))
             (.leaf true 1 2 3 6 4)))
           (.leaf true 1 6 3 2 7))
          (.node 4 6 (.node 5 6 (.node 2 6 (.leaf false 2 4 3 5 6) (.leaf true 1 2 6 3 7)) (.leaf true 1 2 3 6 5)) (.leaf true 1 2 3 6 4))))
        (.node 6 0
         (.node 2 6
          (.leaf false 2 4 3 0 6)
          (.node 6 7 (.node 4 6 (.node 5 0 (.leaf false 2 4 3 0 5) (.leaf true 1 3 2 0 5)) (.leaf true 1 3 2 6 4)) (.leaf true 1 3 2 6 7)))
         (.leaf true 1 3 2 0 6)))
       (.node 6 0
        (.node 3 6
         (.node 4 0
          (.node 5 0
           (.node 2 6
            (.node 7 0
             (.node 4 7
              (.leaf false 2 4 7 0 5)
              (.node 3 7
               (.node 2 7 (.node 4 5 (.leaf false 2 4 5 3 6) (.node 5 6 (.leaf false 2 4 3 5 6) (.leaf true 1 6 5 4 7))) (.leaf true 1 3 2 7 4))
               (.leaf true 1 2 3 7 4)))
             (.leaf true 1 2 3 0 7))
            (.node 6 7
             (.node 2 7
              (.leaf false 2 4 3 6 7)
              (.node 4 7 (.node 5 7 (.node 7 0 (.leaf false 2 4 7 0 5) (.leaf true 1 2 3 0 7)) (.leaf true 1 3 2 7 5)) (.leaf true 1 3 2 7 4)))
             (.leaf true 1 3 2 6 7)))
           (.leaf true 1 2 3 0 5))
          (.leaf true 1 2 3 0 4))
         (.node 3 7
          (.node 7 0
           (.node 2 7 (.node 4 0 (.node 5 6 (.leaf false 2 4 0 6 5) (.leaf true 1 2 3 6 5)) (.leaf true 1 2 3 0 4)) (.leaf true 1 6 3 2 7))
           (.leaf true 1 2 3 0 7))
          (.node 4 0 (.node 5 6 (.leaf false 2 4 0 6 5) (.leaf true 1 2 3 6 5)) (.leaf true 1 2 3 0 4))))
        (.leaf true 1 2 3 0 6)))
      (.node 5 6
       (.node 2 6
        (.leaf false 2 4 3 5 6)
        (.node 6 7
         (.node 3 7
          (.node 4 6
           (.node 5 0
            (.node 7 0 (.node 4 5 (.leaf false 3 4 5 6 7) (.leaf true 1 3 2 5 4)) (.node 2 0 (.leaf false 2 4 3 5 0) (.leaf true 1 3 2 0 7)))
            (.node 3 0 (.node 6 0 (.node 7 0 (.leaf false 3 4 6 7 0) (.leaf true 1 2 5 0 7)) (.leaf true 1 2 5 0 6)) (.leaf true 1 2 3 0 5)))
           (.leaf true 1 3 2 6 4))
          (.leaf true 1 5 2 3 7))
         (.leaf true 1 3 2 6 7)))
       (.leaf true 1 3 2 5 6)))
     (.node 4 6
      (.node 3 7
       (.node 5 6
        (.node 4 0
         (.node 6 7
          (.node 5 0
           (.node 7 0 (.node 4 5 (.leaf false 3 4 5 6 7) (.leaf true 1 3 2 4 5)) (.node 4 7 (.leaf false 3 4 7 6 5) (.leaf true 1 3 2 4 7)))
           (.node 3 0 (.leaf false 3 5 6 4 0) (.leaf true 1 2 3 0 5)))
          (.node 4 7 (.leaf false 3 5 6 4 7) (.leaf true 1 2 4 7 6)))
         (.node 3 0 (.node 6 0 (.node 4 7 (.leaf false 3 5 6 4 7) (.leaf true 1 3 2 4 7)) (.leaf true 1 2 4 0 6)) (.leaf true 1 2 3 0 4)))
        (.node 4 5
         (.node 6 0
          (.node 5 0 (.leaf false 3 4 6 0 5) (.node 2 5 (.node 2 0 (.leaf false 2 5 4 6 0) (.leaf true 1 2 0 5 6)) (.leaf true 1 3 2 5 6)))
          (.node 2 0 (.node 2 5 (.node 2 6 (.leaf false 2 5 3 4 6) (.leaf true 1 3 2 6 5)) (.leaf true 1 3 2 5 6)) (.leaf true 1 2 0 6 5)))
         (.leaf true 1 2 4 5 6)))
       (.leaf true 1 4 2 3 7))
      (.leaf true 1 3 2 4 6)))
    (.node 3 6
     (.node 3 7
      (.node 4 5
       (.node 5 6
        (.node 5 7
         (.node 3 0
          (.node 5 0
           (.node 4 6
            (.leaf false 3 4 6 5 7)
            (.node 2 4
             (.node 2 6
              (.node 4 0 (.leaf false 2 4 0 3 6) (.node 2 0 (.node 7 0 (.leaf false 2 4 3 7 0) (.leaf true 1 6 4 0 7)) (.leaf true 1 2 0 4 6)))
              (.leaf true 1 3 2 6 4))
             (.leaf true 1 3 2 4 6)))
           (.node 2 0 (.node 2 4 (.node 6 0 (.leaf false 2 4 3 6 0) (.leaf true 1 3 5 0 6)) (.leaf true 1 4 2 3 5)) (.leaf true 1 2 0 5 3)))
          (.node 4 0
           (.node 6 0
            (.node 7 0
             (.node 2 4
              (.node 2 6 (.node 2 7 (.node 5 0 (.leaf false 2 4 5 0 6) (.leaf true 1 2 3 0 5)) (.leaf true 1 5 3 2 7)) (.leaf true 1 5 3 2 6))
              (.leaf true 1 4 2 3 5))
             (.leaf true 1 2 3 0 7))
            (.leaf true 1 2 3 0 6))
           (.leaf true 1 2 3 0 4)))
         (.leaf true 1 2 3 5 7))
        (.leaf true 1 2 3 5 6))
       (.leaf true 1 2 3 5 4))
      (.node 4 5
       (.node 5 6
        (.node 3 0
         (.node 5 0
          (.node 4 7 (.node 6 7 (.node 5 7 (.leaf false 3 4 5 7 6) (.leaf true 1 2 3 5 7)) (.leaf true 1 2 3 7 6)) (.leaf true 1 2 3 7 4))
          (.node 7 0 (.node 5 7 (.leaf false 3 4 5 7 0) (.leaf true 1 2 3 5 7)) (.leaf true 1 3 5 0 7)))
         (.node 7 0 (.node 4 0 (.node 6 7 (.leaf false 3 4 0 7 6) (.leaf true 1 2 3 7 6)) (.leaf true 1 2 3 0 4)) (.leaf true 1 2 3 0 7)))
        (.leaf true 1 2 3 5 6))
       (.leaf true 1 2 3 5 4)))
     (.node 3 7
      (.node 4 5
       (.node 5 7
        (.node 3 0
         (.node 5 0
          (.node 4 6 (.node 6 7 (.node 5 6 (.leaf false 3 4 5 6 7) (.leaf true 1 2 3 5 6)) (.leaf true 1 2 3 6 7)) (.leaf true 1 2 3 6 4))
          (.node 6 0 (.node 5 6 (.leaf false 3 4 5 6 0) (.leaf true 1 2 3 5 6)) (.leaf true 1 3 5 0 6)))
         (.node 6 0 (.node 4 0 (.node 6 7 (.leaf false 3 4 0 6 7) (.leaf true 1 2 3 6 7)) (.leaf true 1 2 3 0 4)) (.leaf true 1 2 3 0 6)))
        (.leaf true 1 2 3 5 7))
       (.leaf true 1 2 3 5 4))
      (.node 5 6
       (.node 2 7
        (.node 4 5
         (.node 6 7
          (.node 2 5
           (.node 4 7
            (.node 6 0
             (.node 2 0 (.node 4 6 (.leaf false 2 5 4 6 7) (.leaf true 1 2 3 6 4)) (.node 5 0 (.leaf false 2 5 0 6 7) (.leaf true 1 2 0 5 3)))
             (.node 2 0 (.node 5 0 (.leaf false 2 7 4 5 0) (.leaf true 1 3 5 0 6)) (.leaf true 1 2 0 6 3)))
            (.leaf true 1 2 3 7 4))
           (.leaf true 1 2 5 3 6))
          (.leaf true 1 2 3 6 7))
         (.leaf true 1 2 3 5 4))
        (.leaf true 1 2 7 3 5))
       (.leaf true 1 2 3 5 6)))))
   (.node 4 5
    (.node 2 6
     (.node 4 7
      (.node 2 5
       (.node 4 6
        (.node 2 7
         (.node 4 0
          (.node 2 0
           (.node 5 6
            (.leaf false 2 5 6 4 7)
            (.node 5 7
             (.leaf false 2 5 7 4 6)
             (.node 3 5
              (.node 3 6
               (.node 3 7
                (.node 3 0
                 (.node 6 0 (.leaf false 2 5 3 6 0) (.node 7 0 (.leaf false 2 5 3 7 0) (.leaf true 1 5 6 0 7)))
                 (.node 5 0 (.leaf false 2 5 0 4 6) (.leaf true 1 2 3 0 5)))
                (.leaf true 1 2 3 7 5))
               (.leaf true 1 2 3 6 5))
              (.leaf true 1 2 3 5 6))))
           (.node 5 0 (.leaf false 2 5 0 4 6) (.leaf true 1 3 2 0 5)))
          (.node 5 0
           (.node 6 0 (.node 7 0 (.node 2 0 (.leaf false 2 5 4 6 0) (.leaf true 1 2 0 4 3)) (.leaf true 1 3 4 0 7)) (.leaf true 1 3 4 0 6))
           (.leaf true 1 3 4 0 5)))
         (.leaf true 1 4 3 2 7))
        (.leaf true 1 2 3 4 6))
       (.leaf true 1 4 3 2 5))
      (.leaf true 1 2 3 4 7))
     (.leaf true 1 4 3 2 6))
    (.leaf true 1 2 3 4 5))))

set_option maxHeartbeats 4000000 in
lemma verified : check certificate 0 star = true := by decide +kernel

end Start

open Start

theorem start5 (r : Fin 13 → Fin 13 → Bool) (symm : ∀ i j, r i j = r j i) :
    ∃ (b : Bool) (f : Fin 5 ↪ Fin 13), ∀ i : Fin 5, r (f i) (f (i + 1)) = b := by
  let S := Finset.univ.erase (0 : Fin 13)
  obtain ⟨b, hb⟩ : ∃ b : Bool, 6 ≤ (S.filter fun i => r 0 i = b).card := by
    have hc : S.card = 12 := by decide
    have h := Finset.card_filter_add_card_filter_not (s := S) (fun i => r 0 i = true)
    simp only [Bool.not_eq_true] at h
    by_cases h' : 6 ≤ (S.filter fun i => r 0 i = true).card
    · exact ⟨true,h'⟩
    · exact ⟨false, by omega⟩
  let P := S.filter fun i => r 0 i = b
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 6) ≤ Fintype.card ↥P by simpa only [Fintype.card_fin,
      Fintype.card_coe] using hb)
  let u : Fin 7 → Fin 13 := Fin.cons 0 (fun i : Fin 6 => (w i).val)
  have hu : Function.Injective u := by
    refine Fin.cons_injective_iff.mpr ⟨?_, fun i j h => w.injective (Subtype.ext h)⟩
    rintro ⟨i,hi⟩
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp (w i).property).1).1 hi
  obtain ⟨q,hq⟩ : ∃ q, q ∉ Set.range u := by
    by_contra! h
    have lt := Fintype.card_le_of_surjective u h
    simp at lt
  let t : Fin 8 ↪ Fin 13 := ⟨Fin.cons q u, Fin.cons_injective_iff.mpr ⟨hq, hu⟩⟩
  let c := fun i j : Fin 8 => decide (r (t i) (t j) = b)
  have sym : ∀ i j, c i j = c j i := by
    intro i j
    simp only [c, symm (t i) (t j)]
  have red (i : Fin 6) : c 1 i.succ.succ = true := by
    exact decide_eq_true (show r 0 (w i).val = b from (Finset.mem_filter.mp (w i).property).2)
  have ht : Fits c true star := by
    have h := Fits.empty c true
    exact ((((((h.step sym (red 0)).step sym (red 1)).step sym (red 2)).step sym
      (red 3)).step sym (red 4)).step sym (red 5))
  obtain ⟨d,f,hf⟩ := sound c sym certificate 0 star (Fits.empty c false) ht verified
  cases d
  · exact ⟨!b, f.trans t, fun i => Bool.eq_not_iff.mpr (of_decide_eq_false (hf i))⟩
  · exact ⟨b, f.trans t, fun i => of_decide_eq_true (hf i)⟩

end CyclePairs

namespace CyclePairs

def HasSeven (r : Fin 13 → Fin 13 → Bool) : Prop :=
  ∃ (b : Bool) (f : Fin 7 ↪ Fin 13), ∀ i : Fin 7, r (f i) (f (i + 1)) = b

/-- Send the first five labels to a monochromatic pentagon. Swapping the
colors if necessary makes its edges true and preserves monochromaticity. -/
theorem normalize
    (start : ∀ (r : Fin 13 → Fin 13 → Bool), (∀ i j, r i j = r j i) →
      ∃ (b : Bool) (f : Fin 5 ↪ Fin 13), ∀ i : Fin 5, r (f i) (f (i + 1)) = b)
    (finish : ∀ (r : Fin 13 → Fin 13 → Bool), (∀ i j, r i j = r j i) →
      (∀ i : Fin 5, r (Fin.castLE (by decide : 5 ≤ 13) i)
        (Fin.castLE (by decide : 5 ≤ 13) (i+1)) = true) → HasSeven r)
    (r : Fin 13 → Fin 13 → Bool) (symm : ∀ i j, r i j = r j i) : HasSeven r := by
  obtain ⟨b, f, hf⟩ := start r symm
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castLEEmb (by decide : 5 ≤ 13)) f (Fin.castLEEmb _).injective f.injective
  change ∀ i : Fin 5, σ (Fin.castLE (by decide : 5 ≤ 13) i) = f i at hσ
  let paint : Bool → Bool := fun c => c == b
  have inv : Function.Involutive paint := by
    intro c
    cases b <;> cases c <;> rfl
  let s := fun i j => paint (r (σ i) (σ j))
  have hs : ∀ i j, s i j = s j i := fun i j => congrArg paint (symm _ _)
  have hc : ∀ i : Fin 5, s (Fin.castLE (by decide : 5 ≤ 13) i)
      (Fin.castLE (by decide : 5 ≤ 13) (i+1)) = true := by
    intro i
    dsimp only [s]
    rw [hσ, hσ, hf]
    exact beq_self_eq_true b
  obtain ⟨c, g, hg⟩ := finish s hs hc
  refine ⟨paint c, g.trans σ.toEmbedding, fun i => ?_⟩
  exact (inv _).symm.trans (congrArg paint (hg i))

end CyclePairs

namespace CyclePairs

def High (r : Fin 13 → Fin 13 → Bool) (x : Fin 13) : Prop :=
  ∃ i : Fin 5, r x (Fin.castLE (by decide : 5 ≤ 13) i) = true ∧
    r x (Fin.castLE (by decide : 5 ≤ 13) (i+1)) = true

def Pentagon (r : Fin 13 → Fin 13 → Bool) : Prop :=
  ∀ i : Fin 5, r (Fin.castLE (by decide : 5 ≤ 13) i)
    (Fin.castLE (by decide : 5 ≤ 13) (i+1)) = true

/-- Order the other vertices by whether they see consecutive red neighbors.
Truncating the sort key at five shows that the pentagon stays fixed. -/
theorem sortedOutside
    (finish : ∀ (r : Fin 13 → Fin 13 → Bool), (∀ i j, r i j = r j i) → Pentagon r →
      (∀ u v : Fin 13, 5 ≤ u.val → u < v → High r v → High r u) → HasSeven r)
    (r : Fin 13 → Fin 13 → Bool) (symm : ∀ i j, r i j = r j i)
    (pent : Pentagon r) : HasSeven r := by
  classical
  let key := fun i : Fin 13 => if i.val < 5 then i.val else if High r i then 5 else 6
  let σ := Tuple.sort key
  have hs : Monotone (key ∘ σ) := Tuple.monotone_sort key
  let tag := fun i : Fin 13 => min 5 i.val
  have trunc (i : Fin 13) : tag i = min 5 (key i) := by
    unfold tag key
    split_ifs <;> omega
  have ht : Monotone (tag ∘ σ) := by
    intro i j hij
    change tag (σ i) ≤ tag (σ j)
    rw [trunc, trunc]
    exact min_le_min le_rfl (hs hij)
  have he : Monotone (tag ∘ Equiv.refl (Fin 13)) :=
    fun _ _ hij => min_le_min le_rfl hij
  have fixTag (i : Fin 13) : min 5 (σ i).val = min 5 i.val :=
    congrFun (Tuple.unique_monotone ht he) i
  have fixed (i : Fin 5) : σ (Fin.castLE (by decide : 5 ≤ 13) i) =
      Fin.castLE (by decide : 5 ≤ 13) i := by
    have := fixTag (Fin.castLE (by decide : 5 ≤ 13) i)
    have hi : (Fin.castLE (by decide : 5 ≤ 13) i).val < 5 := i.isLt
    omega
  let s := fun i j => r (σ i) (σ j)
  have hP : Pentagon s := by
    intro i
    dsimp only [s]
    rw [fixed, fixed]
    exact pent i
  have hh (i : Fin 13) : High s i ↔ High r (σ i) := by
    simp only [High, s, fixed]
  have ho : ∀ u v : Fin 13, 5 ≤ u.val → u < v → High s v → High s u := by
    intro u v hu huv
    rw [hh, hh]
    intro hv
    have hu' := fixTag u
    have hv' := fixTag v
    have h : key (σ u) ≤ key (σ v) := hs huv.le
    by_contra hn
    simp only [key, if_neg (show ¬ (σ u).val < 5 by omega),
      if_neg (show ¬ (σ v).val < 5 by omega), if_neg hn, if_pos hv] at h
    omega
  obtain ⟨b, f, hf⟩ := finish s (fun _ _ => symm _ _) hP ho
  exact ⟨b, f.trans σ.toEmbedding, hf⟩

end CyclePairs

namespace CyclePairs

lemma of_cycle {r : Fin 13 → Fin 13 → Bool} {z : Bool} (a b c d e f g : Fin 13)
    (hn : [a,b,c,d,e,f,g].Nodup)
    (hab : r a b = z) (hbc : r b c = z) (hcd : r c d = z) (hde : r d e = z)
    (hef : r e f = z) (hfg : r f g = z) (hga : r g a = z) : HasSeven r := by
  refine ⟨z, ⟨[a,b,c,d,e,f,g].get, List.nodup_iff_injective_get.mp hn⟩, ?_⟩
  intro i
  fin_cases i
  · exact hab
  · exact hbc
  · exact hcd
  · exact hde
  · exact hef
  · exact hfg
  · exact hga

def point5 (i : Fin 5) : Fin 13 := Fin.castLE (by decide : 5 ≤ 13) i

lemma point5_lt (i : Fin 5) : (point5 i).val < 5 := i.isLt

def slot (r : Fin 13 → Fin 13 → Bool) (x : Fin 13) (i : Fin 5) : Prop :=
  r x (point5 i) = true ∧ r x (point5 (i+1)) = true

set_option maxHeartbeats 800000 in
/-- Two distinct vertices cannot subdivide distinct pentagon edges.
Even on a common edge they cannot be joined by another red edge. -/
lemma shared_slot {r : Fin 13 → Fin 13 → Bool}
    (symm : ∀ i j, r i j = r j i) (pent : Pentagon r) (no : ¬ HasSeven r)
    {a b : Fin 13} (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hne : a ≠ b)
    {i j : Fin 5} (hia : slot r a i) (hjb : slot r b j) :
    i = j ∧ r a b = false := by
  obtain ⟨k, rfl⟩ : ∃ k : Fin 5, i + k = j := ⟨j-i, by abel⟩
  let p := fun t : Fin 5 => point5 (i+t)
  have he (t : Fin 5) : r (p t) (p (t+1)) = true := by
    simpa only [p, point5, add_assoc] using pent (i+t)
  have pa (t : Fin 5) : p t ≠ a := by
    have : (p t).val < 5 := point5_lt _
    omega
  have pb (t : Fin 5) : p t ≠ b := by
    have : (p t).val < 5 := point5_lt _
    omega
  have ap (t : Fin 5) : a ≠ p t := (pa t).symm
  have bp (t : Fin 5) : b ≠ p t := (pb t).symm
  have pp (s t : Fin 5) : p s = p t ↔ s = t := by
    simp [p, point5]
  have h0 : r (p 0) a = true := by
    rw [symm]
    simpa only [p, add_zero] using hia.1
  have h1 : r a (p 1) = true := hia.2
  have h2 : r (p k) b = true := (symm _ _).trans hjb.1
  have h3 : r b (p (k+1)) = true := by
    simpa only [p, add_assoc] using hjb.2
  fin_cases k
  · refine ⟨(add_zero i).symm, ?_⟩
    by_contra h
    have h' : r a b = true := Bool.eq_true_of_not_eq_false h
    exact no (of_cycle (p 0) a b (p 1) (p 2) (p 3) (p 4)
      (by simp [pa, pb, ap, bp, hne, pp])
      h0 h' h3 (he 1) (he 2) (he 3) (he 4))
  · exact (no (of_cycle (p 0) a (p 1) b (p 2) (p 3) (p 4)
      (by simp [pa, pb, ap, bp, hne, pp])
      h0 h1 h2 h3 (he 2) (he 3) (he 4))).elim
  · exact (no (of_cycle (p 0) a (p 1) (p 2) b (p 3) (p 4)
      (by simp [pa, pb, ap, bp, hne, pp])
      h0 h1 (he 1) h2 h3 (he 3) (he 4))).elim
  · exact (no (of_cycle (p 0) a (p 1) (p 2) (p 3) b (p 4)
      (by simp [pa, pb, ap, bp, hne, pp])
      h0 h1 (he 1) (he 2) h2 h3 (he 4))).elim
  · exact (no (of_cycle (p 0) a (p 1) (p 2) (p 3) (p 4) b
      (by simp [pa, pb, ap, hne, pp])
      h0 h1 (he 1) (he 2) (he 3) h2 h3)).elim

/-- If five high vertices occur, three of them see the same two pentagon
vertices in blue. Inserting these in the blue clique yields a seven-cycle. -/
theorem highs (r : Fin 13 → Fin 13 → Bool) (symm : ∀ i j, r i j = r j i)
    (pent : Pentagon r) (no : ¬ HasSeven r)
    (ord : ∀ u v : Fin 13, 5 ≤ u.val → u < v → High r v → High r u) :
    (¬ High r 9) ∧ (∀ a b : Fin 13, 5 ≤ a.val → 5 ≤ b.val → a ≠ b →
      High r a → High r b → r a b = false ∧
        ∃ x : Fin 13, x.val < 5 ∧ r a x = true ∧ r b x = true) := by
  have pair (a b : Fin 13) (ha : 5 ≤ a.val) (hb : 5 ≤ b.val) (hne : a ≠ b)
      (ha' : High r a) (hb' : High r b) :
      r a b = false ∧ ∃ x : Fin 13, x.val < 5 ∧ r a x = true ∧ r b x = true := by
    obtain ⟨i, hi⟩ := ha'
    obtain ⟨j, hj⟩ := hb'
    obtain ⟨rfl, blue⟩ := shared_slot symm pent no ha hb hne (i := i) (j := j) hi hj
    exact ⟨blue, point5 i, point5_lt _, hi.1, hj.1⟩
  refine ⟨?_, pair⟩
  intro h9
  have upper (a : Fin 13) (ha : 5 ≤ a.val) (hb : a.val < 9) : High r a :=
    ord a 9 ha (by omega) h9
  have h8 := upper 8 (by decide) (by decide)
  obtain ⟨i, hi⟩ := h8
  have outside (a : Fin 13) (ha : 5 ≤ a.val) (hb : a.val < 8) :
      r a (point5 (i+2)) = false ∧ r a (point5 (i+4)) = false := by
    have unique (j : Fin 5) (hj : slot r a j) : j = i :=
      (shared_slot symm pent no ha (b := 8) (by decide) (by omega)
        (i := j) (j := i) hj hi).1
    obtain ⟨j, hj⟩ := upper a ha (by omega)
    have h : slot r a i := (unique j hj) ▸ (show slot r a j from hj)
    constructor
    · by_contra hn
      have eq := unique (i+1) ⟨h.2, by rw [add_assoc]; exact Bool.eq_true_of_not_eq_false hn⟩
      exact (by decide : ∀ t : Fin 5, t+1 ≠ t) i eq
    · by_contra hn
      have eq := unique (i+4) ⟨Bool.eq_true_of_not_eq_false hn, by
        rw [add_assoc, show (4 : Fin 5) + 1 = 0 by decide, add_zero]
        exact h.1⟩
      exact (by decide : ∀ t : Fin 5, t+4 ≠ t) i eq
  have u := outside 5 (by decide) (by decide)
  have v := outside 6 (by decide) (by decide)
  have w := outside 7 (by decide) (by decide)
  have h7 := upper 7 (by decide) (by decide)
  have h5 := upper 5 (by decide) (by decide)
  apply no
  refine of_cycle 5 (point5 (i+2)) 6 (point5 (i+4)) 7 8 9 ?_
    u.1 ((symm _ _).trans v.1) v.2 ((symm _ _).trans w.2)
    (pair 7 8 (by decide) (by decide) (by decide) h7 ⟨i, hi⟩).1
    (pair 8 9 (by decide) (by decide) (by decide) ⟨i, hi⟩ h9).1
    (pair 9 5 (by decide) (by decide) (by decide) h9 h5).1
  have hp := point5_lt (i+2)
  have hq := point5_lt (i+4)
  have hne : point5 (i+2) ≠ point5 (i+4) := by simp [point5]
  simp [hne]
  omega

end CyclePairs

namespace CyclePairs

/- Four low vertices have three common blue neighbours on the pentagon. The
certificate below only queries edges joining these two sets. If two low vertices
see consecutive pentagon vertices in red, their edge must be blue, since otherwise
we could insert them in the pentagon. A blue alternating path of length six
between them then also gives a monochromatic seven-cycle. -/
namespace LowTree

def g : Fin 5 ↪ Fin 13 := Fin.castLEEmb (by decide)

def distinct3 (i j k : Fin 5) := i ≠ j ∧ i ≠ k ∧ j ≠ k

def distinct4 (a b c d : Fin 4) :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

instance (i j k : Fin 5) : Decidable (distinct3 i j k) := by
  unfold distinct3
  infer_instance

instance (a b c d : Fin 4) : Decidable (distinct4 a b c d) := by
  unfold distinct4
  infer_instance

set_option maxHeartbeats 600000 in
lemma bluePath (r : Fin 13 → Fin 13 → Bool) (symm : ∀ i j, r i j = r j i)
    (no : ¬ HasSeven r) (f : Fin 4 ↪ Fin 13) (outside : ∀ i, 5 ≤ (f i).val)
    {a b c d : Fin 4} {i j k : Fin 5} (h4 : distinct4 a b c d) (h3 : distinct3 i j k)
    (hai : r (f a) (g i) = false) (hbi : r (f b) (g i) = false)
    (hbj : r (f b) (g j) = false) (hcj : r (f c) (g j) = false)
    (hck : r (f c) (g k) = false) (hdk : r (f d) (g k) = false) :
    r (f a) (f d) = true := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := h4
  obtain ⟨hij,hik,hjk⟩ := h3
  have fg (x y) : f x ≠ g y := by
    intro h
    have := outside x
    rw [h] at this
    exact (show (g y).val < 5 from y.isLt).not_ge this
  have gf (x y) : g x ≠ f y := (fg y x).symm
  have inj : Function.Injective ![f a, g i, f b, g j, f c, g k, f d] := by
    intro x y
    fin_cases x <;> fin_cases y <;>
      simp [fg, gf, f.injective.eq_iff, g.injective.eq_iff, hab, hac, had, hbc, hbd,
        hcd, hij, hik, hjk, ne_comm]
  cases e : r (f a) (f d) with
  | true => rfl
  | false =>
    apply False.elim
    apply no
    refine ⟨false, ⟨_, inj⟩, ?_⟩
    intro x
    fin_cases x
    · exact hai
    · exact (symm _ _).trans hbi
    · exact hbj
    · exact (symm _ _).trans hcj
    · exact hck
    · exact (symm _ _).trans hdk
    · exact (symm _ _).trans e

set_option maxHeartbeats 600000 in
lemma redInsert (r : Fin 13 → Fin 13 → Bool) (symm : ∀ i j, r i j = r j i)
    (pent : Pentagon r) (no : ¬ HasSeven r) (f : Fin 4 ↪ Fin 13)
    (outside : ∀ i, 5 ≤ (f i).val) {a d : Fin 4} (had : a ≠ d) (u : Fin 5)
    (h₁ : r (f a) (g u) = true) (h₂ : r (f d) (g (u+1)) = true)
    (e : r (f a) (f d) = true) : False := by
  let p : Fin 5 ↪ Fin 13 := ⟨fun i => g (u+i), fun _ _ h => add_left_cancel (g.injective h)⟩
  have fg (x y) : f x ≠ p y := by
    intro h
    have := outside x
    rw [h] at this
    exact (show (p y).val < 5 from (u+y).isLt).not_ge this
  have gf (x y) : p x ≠ f y := (fg y x).symm
  have inj : Function.Injective ![p 0, f a, f d, p 1, p 2, p 3, p 4] := by
    intro x y
    fin_cases x <;> fin_cases y <;>
      simp [fg, gf, f.injective.eq_iff, p.injective.eq_iff, had, ne_comm]
  have pc (i : Fin 5) : r (p i) (p (i+1)) = true := by
    change r (g (u+i)) (g (u+(i+1))) = true
    rw [← add_assoc]
    exact pent (u+i)
  have p0 : p 0 = g u := by change g (u+0) = g u; rw [add_zero]
  apply no
  refine ⟨true, ⟨_,inj⟩, ?_⟩
  intro x
  fin_cases x
  · exact (symm (p 0) (f a)).trans (p0.symm ▸ h₁ : r (f a) (p 0) = true)
  · exact e
  · exact h₂
  · exact pc 1
  · exact pc 2
  · exact pc 3
  · exact pc 4

inductive Tree where
  | common (i j k : Fin 5)
  | touch (a b c d : Fin 4) (u i j k : Fin 5)
  | node (a : Fin 4) (i : Fin 5) (lo hi : Tree)

def bit (m : ℕ) (a : Fin 4) (i : Fin 5) : Bool := m.testBit (5*a.val+i.val)

def mark (m : ℕ) (a : Fin 4) (i : Fin 5) : ℕ := m ||| 2 ^ (5*a.val+i.val)

def paired (m : ℕ) (a : Fin 4) (i : Fin 5) : ℕ :=
  mark (mark m a (i-1)) a (i+1)

def allFour (m : ℕ) (i : Fin 5) : Bool :=
  bit m 0 i && bit m 1 i && bit m 2 i && bit m 3 i

def check : Tree → ℕ → ℕ → Bool
  | .common i j k, s, _ =>
      decide (distinct3 i j k) && allFour s i && allFour s j && allFour s k
  | .touch a b c d u i j k, s, t =>
      decide (distinct4 a b c d) && decide (distinct3 i j k) &&
      bit t a u && bit t d (u+1) && bit s a i && bit s b i &&
      bit s b j && bit s c j && bit s c k && bit s d k
  | .node a i lo hi, s, t =>
      check lo (mark s a i) t && check hi (paired s a i) (mark t a i)

def Fits (r : Fin 13 → Fin 13 → Bool) (f : Fin 4 ↪ Fin 13) (b : Bool) (m : ℕ) : Prop :=
  ∀ a i, bit m a i = true → r (f a) (g i) = b

lemma Fits.empty (r : Fin 13 → Fin 13 → Bool) (f : Fin 4 ↪ Fin 13) (b : Bool) :
    Fits r f b 0 := by
  intro a i h
  simp [bit] at h

lemma Fits.step {r : Fin 13 → Fin 13 → Bool} {f : Fin 4 ↪ Fin 13} {b : Bool}
    {m : ℕ} (h : Fits r f b m) {a : Fin 4} {i : Fin 5} (e : r (f a) (g i) = b) :
    Fits r f b (mark m a i) := by
  intro x y he
  simp only [bit, mark, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq] at he
  rcases he with he | he
  · exact h x y he
  · rw [show x = a by omega, show y = i by omega]
    exact e

lemma Fits.four {r : Fin 13 → Fin 13 → Bool} {f : Fin 4 ↪ Fin 13} {m : ℕ}
    (h : Fits r f false m) {i : Fin 5} (he : allFour m i = true) (a : Fin 4) :
    r (f a) (g i) = false := by
  simp only [allFour, Bool.and_eq_true] at he
  apply h
  fin_cases a
  · exact he.1.1.1
  · exact he.1.1.2
  · exact he.1.2
  · exact he.2

lemma sound (r : Fin 13 → Fin 13 → Bool) (symm : ∀ i j, r i j = r j i)
    (pent : Pentagon r) (no : ¬ HasSeven r) (f : Fin 4 ↪ Fin 13)
    (outside : ∀ i, 5 ≤ (f i).val) (lo : ∀ i, ¬ High r (f i))
    (T : Tree) (s t : ℕ) (hs : Fits r f false s) (ht : Fits r f true t)
    (h : check T s t = true) :
    ∃ i j k, distinct3 i j k ∧ (∀ a, r (f a) (g i) = false) ∧
        (∀ a, r (f a) (g j) = false) ∧ (∀ a, r (f a) (g k) = false) := by
  induction T generalizing s t with
  | node a i _ _ il ih =>
    rw [check, Bool.and_eq_true] at h
    cases e : r (f a) (g i) with
    | false => exact il _ _ (hs.step e) ht h.1
    | true =>
      have hm : r (f a) (g (i-1)) = false := by
        apply (Bool.not_eq_true _).mp
        intro he
        apply lo a
        exact ⟨i-1, he, by rw [sub_add_cancel]; exact e⟩
      have hp : r (f a) (g (i+1)) = false :=
        (Bool.not_eq_true _).mp fun he => lo a ⟨i,e,he⟩
      exact ih _ _ ((hs.step hm).step hp) (ht.step e) h.2
  | common i j k =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hd,hi⟩,hj⟩,hk⟩ := h
    exact ⟨i,j,k,hd,hs.four hi,hs.four hj,hs.four hk⟩
  | touch a b c d u i j k =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h4,h3⟩,ha⟩,hd⟩,hai⟩,hbi⟩,hbj⟩,hcj⟩,hck⟩,hdk⟩ := h
    have e := bluePath r symm no f outside h4 h3
      (hs _ _ hai) (hs _ _ hbi) (hs _ _ hbj) (hs _ _ hcj) (hs _ _ hck) (hs _ _ hdk)
    exact False.elim (redInsert r symm pent no f outside h4.2.2.1 u (ht _ _ ha) (ht _ _ hd) e)

set_option maxHeartbeats 4000000 in
def certificate : Tree :=
  (.node 0 0
  (.node 1 0
   (.node 2 2
    (.node 3 2
     (.node 0 2
      (.node 2 0
       (.node 1 2
        (.node 3 0
         (.node 0 3
          (.node 1 3
           (.node 2 3
            (.node 3 3
             (.common 0 2 3)
             (.node 2 4 (.node 1 4 (.node 0 4 (.common 0 2 4) (.touch 3 1 2 0 3 0 2 3)) (.touch 3 0 2 1 3 0 2 3)) (.touch 3 0 1 2 3 0 2 3)))
            (.node 1 4 (.node 0 4 (.node 3 4 (.common 0 2 4) (.touch 2 0 1 3 3 0 2 3)) (.touch 2 1 3 0 3 4 0 2)) (.touch 2 3 0 1 3 0 2 3)))
           (.node 0 4
            (.node 3 4 (.node 2 4 (.common 0 2 4) (.touch 1 0 3 2 3 0 4 2)) (.touch 1 0 2 3 3 4 0 2))
            (.node 3 4 (.touch 1 3 2 0 3 4 0 2) (.touch 1 2 0 3 3 0 2 3))))
          (.node 3 4
           (.node 2 4 (.node 1 4 (.common 0 2 4) (.touch 0 2 3 1 3 0 4 2)) (.touch 0 3 1 2 3 4 0 2))
           (.node 2 3 (.touch 0 1 2 3 3 0 2 3) (.touch 0 2 1 3 3 4 0 2))))
         (.node 0 4
          (.node 2 4
           (.node 1 4
            (.node 0 1 (.node 2 1 (.node 1 1 (.common 1 2 4) (.touch 3 0 2 1 0 1 0 2)) (.touch 3 0 1 2 0 1 0 2)) (.touch 3 1 2 0 0 2 0 4))
            (.touch 1 0 2 3 4 0 2 4))
           (.touch 2 1 0 3 4 0 2 4))
          (.node 2 4 (.touch 0 1 2 3 4 0 2 4) (.touch 0 2 1 3 4 3 0 2))))
        (.node 3 3
         (.node 0 3
          (.node 2 3
           (.node 3 0
            (.node 2 1 (.node 3 1 (.node 0 1 (.common 0 1 3) (.touch 0 2 3 1 1 0 1 3)) (.touch 3 0 2 1 1 0 2 1)) (.touch 2 0 3 1 1 0 2 3))
            (.node 2 1
             (.node 0 1
              (.node 1 4 (.node 0 4 (.node 2 4 (.common 1 3 4) (.touch 2 0 1 3 4 0 1 3)) (.touch 0 1 2 3 4 0 1 2)) (.touch 1 0 2 3 4 0 1 2))
              (.touch 0 2 3 1 1 0 1 3))
             (.touch 2 0 3 1 1 0 2 1)))
           (.touch 1 0 3 2 2 0 3 2))
          (.touch 1 3 2 0 2 3 2 0))
         (.node 1 4
          (.node 0 4 (.touch 1 0 2 3 2 4 0 2) (.touch 1 0 2 3 2 3 0 2))
          (.node 3 0 (.node 0 3 (.touch 1 0 2 3 2 3 0 2) (.touch 0 3 2 1 3 4 2 0)) (.node 0 4 (.touch 1 2 0 3 2 0 2 4) (.touch 0 1 2 3 4 3 0 2))))))
       (.node 1 4
        (.node 3 4
         (.node 0 4
          (.node 1 2
           (.node 0 1 (.node 1 1 (.node 3 1 (.common 1 2 4) (.touch 2 0 1 3 0 1 0 2)) (.touch 2 0 3 1 0 1 2 4)) (.touch 2 3 1 0 0 2 4 0))
           (.node 0 1
            (.node 3 1
             (.node 2 3 (.node 3 3 (.node 0 3 (.common 1 3 4) (.touch 1 2 3 0 2 1 2 4)) (.touch 1 0 2 3 2 0 1 2)) (.touch 1 0 3 2 2 0 1 2))
             (.touch 2 0 1 3 0 1 0 4))
            (.touch 0 3 2 1 1 2 4 1)))
          (.touch 0 1 3 2 4 0 4 2))
         (.touch 3 0 1 2 4 2 0 4))
        (.node 3 0
         (.node 2 3
          (.node 0 3 (.touch 1 0 3 2 4 3 0 2) (.touch 0 2 3 1 3 4 2 0))
          (.node 1 2 (.node 3 4 (.touch 1 0 3 2 4 0 2 4) (.touch 1 3 0 2 4 3 0 2)) (.node 0 3 (.touch 1 0 3 2 2 3 0 2) (.touch 0 2 3 1 3 4 2 0))))
         (.touch 1 0 2 3 4 0 2 1))))
      (.node 3 3
       (.node 2 3
        (.node 1 3
         (.node 3 0
          (.node 2 0
           (.node 2 1 (.node 3 1 (.node 1 1 (.common 0 1 3) (.touch 1 2 3 0 1 0 1 3)) (.touch 3 1 2 0 1 0 3 1)) (.touch 2 3 1 0 1 2 0 3))
           (.node 3 1
            (.node 1 1
             (.node 0 4 (.node 1 4 (.node 3 4 (.common 1 3 4) (.touch 3 0 1 2 4 0 1 3)) (.touch 1 0 3 2 4 0 1 2)) (.touch 0 1 3 2 4 0 1 2))
             (.touch 1 2 3 0 1 2 1 0))
            (.touch 2 0 1 3 0 1 0 3)))
          (.node 2 1
           (.node 1 1
            (.node 0 4 (.node 1 4 (.node 2 4 (.common 1 3 4) (.touch 2 0 1 3 4 0 1 3)) (.touch 1 0 2 3 4 0 1 2)) (.touch 0 1 2 3 4 0 1 2))
            (.touch 1 2 3 0 1 2 1 3))
           (.touch 2 1 3 0 1 0 3 1)))
         (.node 3 0 (.touch 0 2 3 1 2 3 2 0) (.touch 0 2 3 1 2 3 2 4)))
        (.node 1 2
         (.node 2 0
          (.touch 0 3 1 2 2 3 2 0)
          (.node 0 4 (.node 3 4 (.touch 0 1 3 2 2 0 2 4) (.touch 0 3 1 2 2 3 0 2)) (.node 3 4 (.touch 0 1 3 2 2 0 2 4) (.touch 0 3 1 2 2 3 0 2))))
         (.touch 0 1 3 2 2 0 3 2)))
       (.node 1 2
        (.node 0 4
         (.node 2 4 (.touch 0 1 2 3 2 0 2 4) (.touch 0 2 1 3 2 3 0 2))
         (.node 3 0 (.node 2 3 (.touch 0 2 1 3 2 3 2 0) (.touch 0 1 2 3 2 0 2 4)) (.node 2 4 (.touch 0 1 2 3 2 0 2 4) (.touch 0 2 1 3 2 3 0 2))))
        (.node 2 3
         (.touch 0 1 2 3 2 0 3 2)
         (.node 1 4 (.touch 0 1 2 3 2 0 4 2) (.node 0 4 (.touch 1 0 2 3 2 0 4 2) (.node 2 1 (.touch 0 1 2 3 2 0 1 2) (.touch 0 1 2 3 2 1 0 2))))))))
     (.node 2 3
      (.node 3 0
       (.node 1 3
        (.node 0 3
         (.node 2 0
          (.node 2 1
           (.node 1 1 (.node 0 1 (.common 0 1 3) (.touch 0 1 2 3 1 0 1 3)) (.touch 1 0 2 3 1 0 3 1))
           (.node 1 2 (.touch 2 1 0 3 1 2 0 3) (.touch 2 0 1 3 1 0 3 1)))
          (.node 1 1
           (.node 0 1
            (.node 3 4 (.node 0 4 (.node 1 4 (.common 1 3 4) (.touch 1 0 3 2 4 0 1 3)) (.touch 0 1 3 2 4 0 1 3)) (.touch 3 0 1 2 4 0 1 3))
            (.touch 0 1 2 3 1 0 1 3))
           (.touch 1 0 2 3 1 0 3 1)))
         (.touch 3 1 2 0 2 0 3 2))
        (.node 0 2 (.touch 3 2 0 1 2 3 2 0) (.touch 0 3 2 1 2 0 3 2)))
       (.node 1 1
        (.node 0 1
         (.node 2 1
          (.node 1 3
           (.node 0 3
            (.node 0 4 (.node 1 4 (.node 2 4 (.common 1 3 4) (.touch 2 0 1 3 4 0 1 3)) (.touch 1 0 2 3 4 0 1 3)) (.touch 0 1 2 3 4 0 1 3))
            (.touch 3 1 2 0 2 1 3 2))
           (.touch 3 2 0 1 2 3 1 0))
          (.node 1 3 (.touch 2 0 1 3 1 0 1 3) (.touch 2 0 1 3 1 0 1 4)))
         (.node 2 1 (.touch 0 1 2 3 1 0 1 3) (.touch 0 2 1 3 1 2 0 1)))
        (.node 0 1 (.node 2 1 (.touch 1 0 2 3 1 0 1 3) (.touch 1 2 0 3 1 2 0 1)) (.touch 0 1 2 3 1 0 2 3))))
      (.node 2 1
       (.node 3 4
        (.node 1 1 (.node 0 4 (.touch 3 0 1 2 2 4 0 1) (.touch 2 3 1 0 3 4 1 0)) (.node 0 2 (.touch 1 0 2 3 1 0 2 1) (.touch 1 0 2 3 1 0 1 4)))
        (.node 0 3
         (.node 1 3
          (.node 2 0 (.node 0 1 (.touch 2 0 1 3 3 1 0 3) (.touch 0 1 2 3 1 3 0 1)) (.node 1 4 (.touch 2 1 0 3 3 4 0 3) (.touch 1 0 3 2 4 0 3 1)))
          (.touch 2 1 0 3 3 2 0 3))
         (.node 1 2 (.touch 0 1 2 3 3 0 2 1) (.touch 0 2 1 3 3 2 1 0))))
       (.node 1 2
        (.node 0 2
         (.node 3 0
          (.node 3 4 (.node 1 4 (.touch 2 0 1 3 1 0 2 4) (.touch 2 0 1 3 1 0 2 3)) (.node 0 3 (.touch 2 1 0 3 1 0 2 3) (.touch 0 2 1 3 3 4 2 0)))
          (.node 0 1 (.touch 2 1 0 3 1 0 2 1) (.touch 0 1 2 3 1 0 2 4)))
         (.touch 2 1 0 3 1 2 0 1))
        (.node 0 3 (.touch 1 3 0 2 2 1 3 0) (.touch 2 0 1 3 1 2 0 1))))))
    (.node 3 3
     (.node 1 3
      (.node 0 1
       (.node 0 3
        (.node 1 1
         (.node 3 1
          (.node 2 0
           (.node 3 0
            (.common 0 1 3)
            (.node 2 4 (.node 0 4 (.node 1 4 (.common 1 3 4) (.touch 1 0 2 3 4 0 1 3)) (.touch 0 1 2 3 4 0 1 3)) (.touch 2 0 1 3 4 0 1 3)))
           (.node 0 4 (.node 1 4 (.node 3 4 (.common 1 3 4) (.touch 3 0 1 2 4 0 1 3)) (.touch 1 0 3 2 4 0 1 3)) (.touch 0 1 3 2 4 0 1 3)))
          (.touch 3 0 1 2 1 0 1 3))
         (.node 2 0 (.node 3 0 (.touch 1 3 0 2 1 0 3 1) (.touch 1 0 3 2 1 0 1 3)) (.node 3 1 (.touch 1 0 3 2 1 0 1 3) (.touch 1 3 0 2 1 0 3 1))))
        (.node 3 1 (.touch 2 3 1 0 2 1 3 0) (.touch 2 1 3 0 2 3 0 2)))
       (.node 2 0
        (.node 0 3
         (.node 3 0 (.node 1 1 (.touch 0 3 1 2 1 0 3 1) (.touch 0 1 3 2 1 2 0 3)) (.touch 0 1 3 2 1 0 3 1))
         (.node 3 2 (.touch 0 3 1 2 1 2 3 0) (.touch 0 1 2 3 1 0 3 1)))
        (.node 3 1 (.touch 0 1 3 2 1 0 3 1) (.touch 0 3 1 2 1 2 0 3))))
      (.node 0 3
       (.node 1 1
        (.node 3 1 (.touch 2 3 0 1 2 1 3 0) (.touch 2 0 3 1 2 3 0 2))
        (.node 2 0 (.node 3 2 (.touch 1 3 0 2 1 2 3 0) (.touch 1 0 2 3 1 0 3 1)) (.node 3 1 (.touch 1 0 3 2 1 0 3 1) (.touch 1 3 0 2 1 2 0 3))))
       (.node 3 2
        (.touch 2 3 0 1 2 3 2 0)
        (.node 1 1 (.touch 2 3 1 0 2 3 1 0) (.node 0 1 (.touch 1 0 2 3 1 0 1 3) (.node 2 4 (.touch 0 1 2 3 1 0 4 1) (.touch 0 1 2 3 1 2 0 1)))))))
     (.node 2 4
      (.node 3 1
       (.node 1 1 (.node 0 4 (.touch 2 0 1 3 2 4 0 1) (.touch 2 0 1 3 2 3 0 1)) (.node 0 2 (.touch 1 0 3 2 1 0 2 1) (.touch 1 0 3 2 1 0 1 4)))
       (.node 0 2
        (.node 1 2
         (.node 2 0 (.node 1 4 (.touch 2 0 1 3 2 0 2 4) (.touch 2 1 0 3 2 3 0 2)) (.node 0 1 (.touch 2 0 1 3 0 1 0 2) (.touch 0 1 3 2 1 0 2 4)))
         (.touch 2 1 0 3 2 1 0 2))
        (.node 1 3 (.touch 0 1 2 3 2 0 3 4) (.touch 0 2 1 3 2 1 4 0))))
      (.node 1 3
       (.node 0 3
        (.node 3 0
         (.node 3 1 (.node 0 1 (.touch 2 0 1 3 2 1 3 0) (.touch 0 1 3 2 1 3 0 1)) (.node 0 2 (.touch 2 1 0 3 2 0 3 2) (.touch 0 2 1 3 2 1 3 0)))
         (.node 0 4 (.touch 2 1 0 3 2 0 3 4) (.touch 0 1 2 3 4 0 3 1)))
        (.touch 2 1 0 3 2 3 0 2))
       (.node 0 2 (.touch 1 3 0 2 3 4 2 0) (.touch 0 2 1 3 2 1 0 2))))))
   (.node 2 4
    (.node 0 1
     (.node 3 4
      (.node 2 1
       (.node 0 4
        (.node 3 1
         (.node 1 2
          (.node 1 3
           (.node 2 2
            (.node 3 2
             (.node 0 2 (.common 1 2 4) (.node 3 3 (.node 2 3 (.common 1 3 4) (.touch 0 1 3 2 2 1 2 4)) (.touch 0 1 2 3 2 1 2 4)))
             (.node 2 3 (.node 0 3 (.common 1 3 4) (.touch 3 1 2 0 2 1 2 4)) (.touch 3 0 1 2 2 1 4 2)))
            (.node 3 3 (.node 0 3 (.common 1 3 4) (.touch 2 1 3 0 2 1 3 4)) (.touch 2 0 1 3 2 1 4 2)))
           (.node 2 2
            (.node 3 2 (.node 0 2 (.common 1 2 4) (.touch 0 2 3 1 2 1 2 4)) (.touch 3 0 2 1 2 1 4 2))
            (.node 3 2 (.touch 2 0 3 1 2 1 4 2) (.touch 2 3 0 1 2 3 1 4))))
          (.node 2 3
           (.node 3 3 (.node 0 3 (.common 1 3 4) (.touch 1 2 3 0 2 1 3 4)) (.touch 1 2 0 3 2 3 1 4))
           (.node 3 3 (.touch 1 3 0 2 2 3 1 4) (.touch 1 0 2 3 2 1 4 2))))
         (.touch 1 2 0 3 0 1 4 0))
        (.node 1 3
         (.node 3 1 (.node 3 3 (.touch 0 2 3 1 4 1 4 3) (.touch 3 2 1 0 3 1 4 3)) (.touch 0 3 2 1 4 0 4 1))
         (.node 3 1
          (.node 0 2 (.node 2 2 (.touch 0 2 3 1 4 2 1 4) (.touch 0 2 3 1 4 3 1 4)) (.node 3 3 (.touch 0 3 2 1 2 3 1 4) (.touch 0 2 1 3 2 1 4 2)))
          (.touch 0 2 3 1 4 1 4 2))))
       (.node 1 2
        (.node 3 2 (.node 0 2 (.touch 1 0 3 2 0 1 2 4) (.touch 2 3 1 0 1 2 4 1)) (.touch 1 3 0 2 0 4 1 0))
        (.node 3 1 (.touch 1 3 0 2 0 4 1 0) (.touch 1 0 2 3 0 1 0 2))))
      (.node 1 3
       (.node 2 3
        (.node 3 1 (.node 0 3 (.touch 3 0 2 1 4 0 3 4) (.touch 0 1 2 3 3 1 4 3)) (.node 2 0 (.touch 1 0 2 3 0 1 0 3) (.touch 1 2 0 3 0 3 1 0)))
        (.touch 2 1 0 3 3 4 1 0))
       (.node 0 4 (.node 2 2 (.touch 1 2 0 3 3 2 4 0) (.touch 1 0 2 3 3 1 4 3)) (.node 2 3 (.touch 0 3 2 1 4 0 3 4) (.touch 2 1 0 3 3 2 1 0)))))
     (.node 1 2
      (.node 0 4
       (.node 3 2
        (.node 3 4
         (.node 2 2 (.node 2 0 (.touch 1 3 2 0 0 2 4 0) (.touch 1 2 3 0 0 1 2 4)) (.touch 0 3 1 2 1 2 4 1))
         (.node 2 0 (.touch 1 2 3 0 0 4 0 2) (.touch 2 1 3 0 0 1 2 0)))
        (.node 2 1 (.touch 0 1 2 3 1 2 4 1) (.touch 0 2 1 3 1 0 2 1)))
       (.node 3 0
        (.node 2 0 (.node 3 2 (.touch 0 3 2 1 4 2 0 4) (.touch 0 1 2 3 1 2 4 0)) (.node 3 4 (.touch 0 3 1 2 4 0 4 1) (.touch 3 0 1 2 4 0 2 1)))
        (.node 2 1 (.touch 0 1 2 3 4 2 1 4) (.touch 0 2 1 3 4 0 2 1))))
      (.node 3 1
       (.node 2 1
        (.node 0 4
         (.node 3 4
          (.node 0 3 (.node 2 3 (.touch 0 2 3 1 1 3 1 4) (.touch 0 2 3 1 1 2 1 4)) (.node 3 2 (.touch 0 3 2 1 1 2 1 4) (.touch 0 2 1 3 1 4 1 3)))
          (.touch 0 2 3 1 1 4 1 3))
         (.node 3 0 (.touch 0 3 2 1 1 0 1 4) (.touch 0 1 2 3 4 3 1 4)))
        (.node 3 2 (.touch 0 2 3 1 1 0 2 1) (.touch 0 2 1 3 1 0 4 1)))
       (.node 2 0 (.touch 0 3 2 1 1 2 0 4) (.node 2 2 (.touch 0 3 2 1 1 0 2 1) (.node 0 3 (.touch 1 2 0 3 0 1 3 0) (.touch 1 2 0 3 0 1 4 0)))))))
    (.node 1 3
     (.node 3 0
      (.node 3 3
       (.node 2 1
        (.node 0 3 (.node 0 1 (.touch 2 0 3 1 4 1 0 3) (.touch 1 2 3 0 0 1 0 3)) (.touch 0 1 3 2 3 4 3 0))
        (.node 0 3
         (.node 1 2 (.node 3 2 (.touch 1 0 3 2 0 3 0 2) (.touch 1 3 0 2 0 1 0 3)) (.node 0 1 (.touch 1 0 3 2 0 1 0 3) (.touch 0 2 3 1 1 2 0 3)))
         (.touch 0 1 3 2 3 4 3 0)))
       (.node 0 3 (.touch 2 0 3 1 4 3 0 4) (.touch 0 3 1 2 3 0 4 3)))
      (.node 2 1
       (.node 3 3 (.node 0 1 (.touch 2 0 1 3 4 0 1 3) (.touch 1 3 2 0 0 1 3 0)) (.node 0 4 (.touch 2 0 1 3 4 0 4 1) (.touch 0 2 1 3 4 0 1 4)))
       (.node 0 1 (.touch 1 3 0 2 0 4 1 0) (.touch 3 1 2 0 0 1 3 0))))
     (.node 3 4
      (.node 0 4
       (.node 2 2 (.node 3 2 (.touch 1 3 0 2 3 2 4 0) (.touch 1 3 0 2 3 1 4 0)) (.node 3 1 (.touch 1 3 0 2 3 1 4 0) (.touch 1 2 0 3 0 1 0 4)))
       (.node 3 0 (.touch 0 2 3 1 4 3 0 4) (.node 3 3 (.touch 0 2 3 1 4 0 3 1) (.node 0 1 (.touch 1 3 0 2 3 2 1 0) (.touch 1 3 0 2 3 1 2 0)))))
      (.node 0 3 (.node 2 2 (.touch 1 2 0 3 3 2 0 3) (.touch 1 2 0 3 3 1 0 3)) (.touch 1 0 2 3 3 2 0 3))))))
  (.node 1 1
   (.node 2 4
    (.node 3 1
     (.node 3 4
      (.node 1 4
       (.node 2 1
        (.node 0 2
         (.node 0 3
          (.node 2 2
           (.node 1 2
            (.node 3 2 (.common 1 2 4) (.node 2 3 (.node 1 3 (.common 1 3 4) (.touch 3 0 2 1 2 1 2 4)) (.touch 3 0 1 2 2 1 2 4)))
            (.node 2 3 (.node 3 3 (.common 1 3 4) (.touch 1 0 2 3 2 1 2 4)) (.touch 1 0 3 2 2 3 1 4)))
           (.node 3 3 (.node 1 3 (.common 1 3 4) (.touch 2 0 3 1 2 1 3 4)) (.touch 2 0 1 3 2 3 1 4)))
          (.node 2 2
           (.node 1 2 (.node 3 2 (.common 1 2 4) (.touch 3 1 2 0 2 1 2 4)) (.touch 1 3 2 0 2 1 4 2))
           (.node 1 2 (.touch 2 3 1 0 2 1 4 2) (.touch 1 2 3 0 2 3 1 4))))
         (.node 3 3
          (.node 2 3 (.node 1 3 (.common 1 3 4) (.touch 0 2 3 1 2 1 3 4)) (.touch 0 3 1 2 2 3 1 4))
          (.node 1 3 (.touch 0 1 2 3 2 3 1 4) (.touch 0 2 1 3 2 1 4 2))))
        (.node 0 2
         (.node 3 2 (.touch 0 1 3 2 0 1 4 2) (.touch 2 0 1 3 1 2 1 4))
         (.node 2 3 (.node 3 3 (.touch 0 1 3 2 0 1 4 3) (.touch 0 1 2 3 2 1 4 2)) (.node 3 2 (.touch 0 1 3 2 0 1 4 2) (.touch 0 3 1 2 0 3 1 4)))))
       (.node 0 3
        (.node 2 1 (.node 3 3 (.touch 1 2 3 0 4 1 4 3) (.touch 3 2 0 1 3 1 4 3)) (.touch 0 1 3 2 0 3 1 4))
        (.node 2 1
         (.node 1 2 (.node 3 2 (.touch 0 2 3 1 3 1 4 2) (.touch 0 2 3 1 3 1 4 3)) (.node 3 3 (.touch 0 2 3 1 3 1 4 3) (.touch 0 3 2 1 3 2 4 1)))
         (.touch 0 2 3 1 3 2 4 1))))
      (.node 0 3
       (.node 2 3 (.node 1 3 (.touch 3 1 2 0 4 1 3 4) (.touch 1 0 2 3 3 1 4 3)) (.node 1 4 (.touch 2 1 0 3 3 4 1 3) (.touch 2 0 1 3 3 4 1 0)))
       (.node 1 4
        (.node 2 1
         (.node 3 2 (.node 2 2 (.touch 0 1 2 3 3 1 4 2) (.touch 0 1 2 3 3 1 4 3)) (.node 2 3 (.touch 0 1 2 3 3 1 4 3) (.touch 0 2 1 3 3 2 4 1)))
         (.touch 0 1 2 3 3 1 4 0))
        (.node 2 3 (.touch 0 2 1 3 3 4 3 0) (.touch 2 0 1 3 3 2 1 0)))))
     (.node 3 4
      (.node 0 2
       (.node 1 2 (.node 2 2 (.touch 0 1 2 3 0 1 2 4) (.touch 0 1 2 3 0 2 1 4)) (.node 2 1 (.touch 3 0 2 1 1 2 4 1) (.touch 2 3 0 1 1 0 2 1)))
       (.node 2 1
        (.node 1 4
         (.node 3 3 (.node 2 3 (.touch 0 1 2 3 0 1 4 3) (.touch 0 1 2 3 0 1 4 2)) (.node 2 2 (.touch 0 1 2 3 0 1 4 2) (.touch 0 2 1 3 0 3 1 4)))
         (.touch 0 1 2 3 0 3 1 4))
        (.node 1 2 (.touch 0 1 2 3 0 1 2 0) (.touch 2 3 0 1 1 0 4 1))))
      (.node 1 0
       (.node 2 0 (.node 2 3 (.touch 0 1 2 3 0 1 0 3) (.touch 0 1 2 3 0 1 0 2)) (.touch 0 2 1 3 0 4 1 0))
       (.node 2 1 (.node 1 2 (.touch 0 2 1 3 0 1 4 2) (.touch 0 2 1 3 0 1 4 3)) (.touch 0 1 2 3 0 1 4 0)))))
    (.node 0 3
     (.node 2 1
      (.node 3 3
       (.node 3 1
        (.node 1 3 (.node 3 0 (.touch 2 3 1 0 4 0 1 3) (.touch 2 1 0 3 4 1 3 4)) (.touch 1 0 3 2 3 4 1 3))
        (.node 1 0 (.touch 0 1 2 3 0 1 0 3) (.touch 0 1 2 3 0 4 1 0)))
       (.node 1 4 (.touch 3 1 0 2 3 4 1 3) (.touch 3 0 1 2 3 4 1 0)))
      (.node 3 0
       (.node 1 0 (.node 3 3 (.touch 0 1 3 2 0 1 0 3) (.touch 0 1 3 2 0 1 0 2)) (.node 3 1 (.touch 0 1 3 2 0 4 1 0) (.touch 1 0 2 3 0 1 3 0)))
       (.node 1 4 (.touch 2 0 1 3 4 3 1 4) (.touch 0 3 1 2 0 4 1 0))))
     (.node 3 4
      (.node 1 4
       (.node 2 1
        (.node 3 1
         (.node 2 2 (.node 3 2 (.touch 0 1 3 2 3 1 4 2) (.touch 0 1 3 2 3 1 4 3)) (.node 3 3 (.touch 0 1 3 2 3 1 4 3) (.touch 0 3 1 2 3 2 4 1)))
         (.touch 0 1 2 3 0 4 1 0))
        (.node 3 0 (.touch 0 1 3 2 0 1 4 0) (.touch 2 0 1 3 4 2 1 4)))
       (.node 3 3 (.touch 0 3 1 2 3 4 3 0) (.touch 3 0 1 2 3 2 1 0)))
      (.node 1 0 (.touch 0 1 2 3 3 1 0 3) (.node 1 3 (.touch 0 1 2 3 3 1 3 0) (.node 2 2 (.touch 0 1 2 3 3 1 2 0) (.touch 0 1 2 3 3 2 1 0)))))))
   (.node 0 2
    (.node 1 4
     (.node 2 4
      (.node 3 2
       (.node 3 4
        (.node 2 2 (.node 2 0 (.touch 0 3 2 1 0 2 4 0) (.touch 0 2 3 1 0 1 2 4)) (.touch 0 2 3 1 0 1 4 2))
        (.node 2 0 (.touch 0 2 3 1 0 4 0 2) (.touch 2 0 3 1 0 1 2 0)))
       (.node 2 1 (.touch 1 0 2 3 1 2 4 1) (.touch 1 2 0 3 1 0 2 1)))
      (.node 3 0
       (.node 2 2
        (.node 3 4 (.touch 0 2 3 1 0 2 0 4) (.touch 0 2 3 1 0 2 3 0))
        (.node 1 3 (.node 3 1 (.touch 0 3 2 1 0 1 0 3) (.touch 0 1 2 3 0 2 3 0)) (.node 3 2 (.touch 0 2 3 1 0 1 0 2) (.touch 0 2 3 1 0 1 3 0))))
       (.touch 2 1 0 3 4 0 2 1)))
     (.node 2 0
      (.node 3 0
       (.node 0 3
        (.node 2 3
         (.node 3 3 (.node 2 2 (.touch 0 2 3 1 0 2 0 3) (.touch 0 2 3 1 0 1 0 3)) (.touch 0 2 3 1 0 3 0 2))
         (.node 3 2 (.touch 0 2 3 1 0 4 0 2) (.touch 0 2 3 1 0 2 0 3)))
        (.node 2 4 (.node 3 2 (.touch 0 2 3 1 0 4 0 2) (.touch 0 2 3 1 0 4 0 3)) (.node 3 3 (.touch 0 1 3 2 3 2 0 3) (.touch 0 3 1 2 3 2 0 3))))
       (.node 2 4 (.touch 0 3 2 1 0 1 4 0) (.touch 2 1 0 3 4 0 2 1)))
      (.node 3 4 (.node 3 1 (.touch 1 0 3 2 4 2 1 4) (.touch 0 2 3 1 0 1 4 0)) (.touch 3 1 0 2 4 0 2 1))))
    (.node 2 1
     (.node 3 1
      (.node 1 3
       (.node 1 4
        (.node 3 3
         (.node 2 3 (.node 3 4 (.touch 0 2 3 1 0 1 3 4) (.touch 0 2 3 1 0 1 3 0)) (.touch 0 1 3 2 2 4 3 1))
         (.node 2 4 (.touch 0 1 2 3 2 3 4 1) (.touch 0 1 2 3 2 3 0 1)))
        (.node 2 0 (.node 3 3 (.touch 0 3 2 1 0 3 1 0) (.touch 0 1 2 3 2 3 0 1)) (.node 3 4 (.touch 1 0 3 2 4 3 1 4) (.touch 0 2 3 1 0 4 1 0))))
       (.node 2 2 (.node 3 4 (.touch 0 3 2 1 0 4 1 2) (.touch 0 3 2 1 0 3 1 2)) (.node 3 3 (.touch 1 0 3 2 1 4 1 3) (.touch 0 2 3 1 0 3 1 2))))
      (.node 2 0 (.touch 0 2 1 3 0 1 0 2) (.node 2 2 (.touch 0 2 1 3 0 1 2 0) (.node 1 3 (.touch 0 2 1 3 0 1 3 0) (.touch 0 2 1 3 0 1 4 0)))))
     (.node 3 2
      (.node 3 0 (.node 1 3 (.touch 0 1 3 2 0 3 0 2) (.touch 0 1 3 2 0 4 0 2)) (.touch 0 3 1 2 0 1 2 0))
      (.node 3 0 (.touch 0 3 1 2 0 1 0 2) (.node 1 3 (.touch 0 3 1 2 0 1 3 0) (.touch 0 3 1 2 0 1 4 0))))))))

set_option maxHeartbeats 4000000 in
lemma verified : check certificate 0 0 = true := by decide +kernel

end LowTree

open LowTree in
theorem lows (r : Fin 13 → Fin 13 → Bool) (symm : ∀ i j, r i j = r j i)
    (pent : Pentagon r) (no : ¬ HasSeven r) (f : Fin 4 ↪ Fin 13)
    (outside : ∀ i, 5 ≤ (f i).val) (lo : ∀ i, ¬ High r (f i)) :
    r (f 0) (f 1) = true ∧ ∃ x y : Fin 13, x.val < 5 ∧ y.val < 5 ∧ x ≠ y ∧
      r (f 0) x = false ∧ r (f 1) x = false ∧ r (f 1) y = false ∧ r (f 2) y = false := by
  obtain ⟨i,j,k,h3,hi,hj,hk⟩ := LowTree.sound r symm pent no f outside lo
    LowTree.certificate 0 0 (LowTree.Fits.empty _ _ _) (LowTree.Fits.empty _ _ _) LowTree.verified
  exact ⟨bluePath r symm no f outside (show distinct4 0 2 3 1 by decide) h3
      (hi 0) (hi 2) (hj 2) (hj 3) (hk 3) (hk 1),
    g i, g j, i.isLt, j.isLt, fun e => h3.1 (g.injective e), hi 0, hi 1, hj 1, hj 2⟩

end CyclePairs

namespace CyclePairs

/-- After sorting, the last four vertices are low. Between two high vertices
and these four low ones, a matching of size two in either color closes
a seven-cycle. Thus the two rows have to be constant and opposite. -/
theorem finish
    (r : Fin 13 → Fin 13 → Bool) (symm : ∀ i j, r i j = r j i) (pent : Pentagon r)
    (ord : ∀ u v : Fin 13, 5 ≤ u.val → u < v → High r v → High r u) :
    HasSeven r := by
  by_contra no
  obtain ⟨low9, hh⟩ := highs r symm pent no ord
  have above (x y : Fin 13) (h : 5 ≤ x.val) (le : x ≤ y) (lo : ¬ High r x) :
      ¬ High r y := by
    rcases le.eq_or_lt with rfl | lt
    · exact lo
    · exact fun hy => lo (ord x y h lt hy)
  have four (a b c d : Fin 13) (hd : [a,b,c,d].Nodup)
      (hl : ∀ v ∈ [a,b,c,d], 5 ≤ v.val ∧ ¬ High r v) :
      r a b = true ∧ ∃ x y : Fin 13, x.val < 5 ∧ y.val < 5 ∧ x ≠ y ∧
        r a x = false ∧ r b x = false ∧ r b y = false ∧ r c y = false := by
    simp at hd
    obtain ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩ := hd
    have inj : Function.Injective ![a,b,c,d] := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [ab, ac, ad, bc, bd, cd, ne_comm]
    let f : Fin 4 ↪ Fin 13 := ⟨![a,b,c,d], inj⟩
    have hf (i : Fin 4) : f i ∈ [a,b,c,d] := by fin_cases i <;> simp [f]
    exact lows r symm pent no f (fun i => (hl _ (hf i)).1) (fun i => (hl _ (hf i)).2)
  have edge (k a b c d : Fin 13) (hk : 5 ≤ k.val) (lo : ¬ High r k)
      (hd : [a,b,c,d].Nodup) (hs : k ≤ a ∧ k ≤ b ∧ k ≤ c ∧ k ≤ d) :
      r a b = true := by
    refine (four a b c d hd ?_).1
    intro v hv
    have kv : k ≤ v := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl <;> omega
    exact ⟨by omega, above _ _ hk kv lo⟩
  have h6 : High r 6 := by
    by_contra low6
    apply no
    have e := fun a b c d => edge 6 a b c d (by decide) low6
    exact of_cycle (r := r) (z := true) 6 7 8 9 10 11 12 (by decide)
      (e 6 7 8 9 (by decide) (by decide)) (e 7 8 9 10 (by decide) (by decide))
      (e 8 9 10 11 (by decide) (by decide)) (e 9 10 11 12 (by decide) (by decide))
      (e 10 11 12 6 (by decide) (by decide)) (e 11 12 6 7 (by decide) (by decide))
      (e 12 6 7 8 (by decide) (by decide))
  have h5 : High r 5 := ord 5 6 (by decide) (by decide) h6
  have last (a b c d : Fin 13) (hd : [a,b,c,d].Nodup)
      (hs : 9 ≤ a.val ∧ 9 ≤ b.val ∧ 9 ≤ c.val ∧ 9 ≤ d.val) :
      r a b = true ∧ ∃ x y : Fin 13, x.val < 5 ∧ y.val < 5 ∧ x ≠ y ∧
        r a x = false ∧ r b x = false ∧ r b y = false ∧ r c y = false := by
    refine four a b c d hd ?_
    intro v hv
    have kv : 9 ≤ v.val := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl <;> omega
    exact ⟨by omega, above 9 v (by decide) (by omega) low9⟩
  have pair (a b : Fin 13) (ha : 5 ≤ a.val) (hb : 5 ≤ b.val)
      (ne : a ≠ b) (hi : High r a) (hj : High r b) :
      r a 9 ≠ r b 9 ∧ r a 9 = r a 10 ∧ r b 9 = r b 10 := by
    obtain ⟨ab, t, ht, at', bt⟩ := hh a b ha hb ne hi hj
    have a9 : a.val < 9 := by
      by_contra! h
      exact above 9 a (by decide) (by omega) low9 hi
    have b9 : b.val < 9 := by
      by_contra! h
      exact above 9 b (by decide) (by omega) low9 hj
    have different (u v w z : Fin 13) (hd : [u,v,w,z].Nodup)
        (hs : 9 ≤ u.val ∧ 9 ≤ v.val ∧ 9 ≤ w.val ∧ 9 ≤ z.val) :
        r a u ≠ r b v := by
      obtain ⟨_, x, y, hx, hy, xy, ux, wx, wy, vy⟩ :=
        last u w v z (by simp at hd ⊢; omega) (by omega)
      have uw := (last u w z v (by simp at hd ⊢; omega) (by omega)).1
      have wz := (last w z u v (by simp at hd ⊢; omega) (by omega)).1
      have zv := (last z v u w (by simp at hd ⊢; omega) (by omega)).1
      simp at hd
      intro eq
      apply no
      cases h : r a u with
      | false =>
        exact of_cycle (r := r) (z := false) a u x w y v b (by simp; omega)
          h ux ((symm x w).trans wx) wy ((symm y v).trans vy)
          ((symm v b).trans (eq.symm.trans h)) ((symm b a).trans ab)
      | true =>
        exact of_cycle (r := r) (z := true) a u w z v b t (by simp; omega)
          h uw wz zv ((symm v b).trans (eq.symm.trans h)) bt ((symm t a).trans at')
    have p := different 9 10 11 12 (by decide) (by decide)
    have q := different 11 10 9 12 (by decide) (by decide)
    have s := different 11 9 10 12 (by decide) (by decide)
    have t' := different 10 9 11 12 (by decide) (by decide)
    revert p q s t'
    cases r a 9 <;> cases r a 10 <;> cases r a 11 <;> cases r b 9 <;>
      cases r b 10 <;> decide
  obtain ⟨opp, e5, e6⟩ := pair 5 6 (by decide) (by decide) (by decide) h5 h6
  have low7 : ¬ High r 7 := by
    intro h7
    have p := (pair 5 7 (by decide) (by decide) (by decide) h5 h7).1
    have q := (pair 6 7 (by decide) (by decide) (by decide) h6 h7).1
    revert opp p q
    cases r 5 9 <;> cases r 6 9 <;> cases r 7 9 <;> decide
  -- One of the high vertices now closes a red path through all six lows.
  have close (a : Fin 13) (ha : a.val < 7) (h : r a 9 = true) (h' : r a 10 = true) :
      HasSeven r := by
    have e := fun a b c d => edge 7 a b c d (by decide) low7
    exact of_cycle (r := r) (z := true) a 9 7 8 11 12 10 (by simp; omega) h
      (e 9 7 8 10 (by decide) (by decide)) (e 7 8 9 10 (by decide) (by decide))
      (e 8 11 9 10 (by decide) (by decide)) (e 11 12 9 10 (by decide) (by decide))
      (e 12 10 9 11 (by decide) (by decide)) ((symm 10 a).trans h')
  apply no
  cases h : r 5 9 with
  | true => exact close 5 (by decide) h (e5.symm.trans h)
  | false =>
    have h' : r 6 9 = true := by
      cases e : r 6 9
      · exact False.elim (opp (h.trans e.symm))
      · rfl
    exact close 6 (by decide) h' (e6.symm.trans h')

end CyclePairs

namespace CyclePairs

/-- Every two-coloring of the complete graph on thirteen vertices
has a monochromatic seven-cycle. -/
theorem ramsey_seven (r : Fin 13 → Fin 13 → Bool) (symm : ∀ i j, r i j = r j i) :
    HasSeven r :=
  normalize start5 (sortedOutside finish) r symm

end CyclePairs

namespace CyclePairs

open scoped SimpleGraph
open SimpleGraph

/-- On the selected vertices, give the first graph priority whenever both
graphs contain the same edge. Every edge receiving the other color then
belongs to the second graph by the cover hypothesis. -/
theorem bridge
    (ram : ∀ (r : Fin 13 → Fin 13 → Bool), (∀ i j, r i j = r j i) →
      ∃ (b : Bool) (f : Fin 7 ↪ Fin 13), ∀ i : Fin 7, r (f i) (f (i + 1)) = b)
    (G H : SimpleGraph (Fin 25)) (S : Finset (Fin 25)) (hc : S.card = 13)
    (cover : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y ∨ H.Adj x y) :
    cycleGraph 7 ⊑ G ∨ cycleGraph 7 ⊑ H := by
  classical
  let e : Fin 13 ≃ S := (Finset.equivFinOfCardEq hc).symm
  let r (i j : Fin 13) := decide (G.Adj (e i).val (e j).val)
  have sym (i j : Fin 13) : r i j = r j i := by
    unfold r
    rw [adj_comm]
  obtain ⟨b, f, hf⟩ := ram r sym
  let g : Fin 7 → Fin 25 := fun i => (e (f i)).val
  have inj : Function.Injective g := Subtype.val_injective.comp (e.injective.comp f.injective)
  have mono {i j : Fin 7} (h : (cycleGraph 7).Adj i j) : r (f i) (f j) = b := by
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

end CyclePairs

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H2_R1_H2_R1.H1 :=
  CyclePairs.bridge CyclePairs.ramsey_seven
