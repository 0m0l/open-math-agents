import OMAReductions.R_wpc_dynamic_optimality_R2_H1_R1

-- Step wpc-dynamic-optimality.R2.H1.R1.H1: hypothesis H1 of reduction wpc-dynamic-optimality.R2.H1.R1
-- Credit: @sdphadke
-- Rotation diameter bound: any two BSTs on Fin n are joined by at most 2n
-- rotations. Each tree reaches the right vine (all left children empty) by
-- right rotations on its right spine, each increasing spine length by one,
-- so at most n rotations; the vine is determined by the inorder traversal,
-- hence both trees reach the same vine, and the second path is reversed.

open OMA.S_wpc_dynamic_optimality

namespace VineProof

variable {α : Type}

def size : OMA.S_wpc_dynamic_optimality.Tree α → ℕ
  | .empty => 0
  | .node a _ b => size a + size b + 1

def spine : OMA.S_wpc_dynamic_optimality.Tree α → ℕ
  | .empty => 0
  | .node _ _ b => spine b + 1

def IsVine : OMA.S_wpc_dynamic_optimality.Tree α → Prop
  | .empty => True
  | .node a _ b => a = .empty ∧ IsVine b

inductive Reach : OMA.S_wpc_dynamic_optimality.Tree α → OMA.S_wpc_dynamic_optimality.Tree α → ℕ → Prop
  | refl (t : OMA.S_wpc_dynamic_optimality.Tree α) : Reach t t 0
  | step {t u v : OMA.S_wpc_dynamic_optimality.Tree α} {m : ℕ} : Rotation t u → Reach u v m → Reach t v (m + 1)

theorem size_node (a : OMA.S_wpc_dynamic_optimality.Tree α) (x : α) (b : OMA.S_wpc_dynamic_optimality.Tree α) :
    size (.node a x b) = size a + size b + 1 := rfl

theorem spine_node (a : OMA.S_wpc_dynamic_optimality.Tree α) (x : α) (b : OMA.S_wpc_dynamic_optimality.Tree α) :
    spine (.node a x b) = spine b + 1 := rfl

theorem inorder_node (a : OMA.S_wpc_dynamic_optimality.Tree α) (x : α) (b : OMA.S_wpc_dynamic_optimality.Tree α) :
    (OMA.S_wpc_dynamic_optimality.Tree.node a x b).inorder = a.inorder ++ x :: b.inorder := rfl

theorem rotation_inorder {t u : OMA.S_wpc_dynamic_optimality.Tree α} (h : Rotation t u) :
    t.inorder = u.inorder := by
  induction h with
  | right a x b y c => simp [inorder_node, List.append_assoc]
  | left a x b y c => simp [inorder_node, List.append_assoc]
  | inLeft key b _ ih => simp [inorder_node, ih]
  | inRight a key _ ih => simp [inorder_node, ih]

theorem rotation_symm {t u : OMA.S_wpc_dynamic_optimality.Tree α} (h : Rotation t u) : Rotation u t := by
  induction h with
  | right a x b y c => exact Rotation.left a x b y c
  | left a x b y c => exact Rotation.right a x b y c
  | inLeft key b _ ih => exact Rotation.inLeft key b ih
  | inRight a key _ ih => exact Rotation.inRight a key ih

theorem reach_inorder {t u : OMA.S_wpc_dynamic_optimality.Tree α} {m : ℕ} (h : Reach t u m) :
    t.inorder = u.inorder := by
  induction h with
  | refl t => rfl
  | step hrot _ ih => rw [rotation_inorder hrot, ih]

theorem reach_trans {t u v : OMA.S_wpc_dynamic_optimality.Tree α} {m k : ℕ}
    (h₁ : Reach t u m) (h₂ : Reach u v k) : Reach t v (m + k) := by
  revert h₂
  induction h₁ with
  | refl t => intro h₂; simpa using h₂
  | @step t u v m hrot _ ih =>
      intro h₂
      have h := Reach.step hrot (ih h₂)
      have e : m + 1 + k = m + k + 1 := by omega
      rw [e]
      exact h

theorem reach_symm {t u : OMA.S_wpc_dynamic_optimality.Tree α} {m : ℕ} (h : Reach t u m) : Reach u t m := by
  induction h with
  | refl t => exact Reach.refl t
  | @step t u v m hrot _ ih =>
      have h := reach_trans ih (Reach.step (rotation_symm hrot) (Reach.refl t))
      simpa using h

theorem reach_inRight (a : OMA.S_wpc_dynamic_optimality.Tree α) (x : α) {b b' : OMA.S_wpc_dynamic_optimality.Tree α} {m : ℕ}
    (h : Reach b b' m) : Reach (.node a x b) (.node a x b') m := by
  induction h with
  | refl b => exact Reach.refl _
  | step hrot _ ih => exact Reach.step (Rotation.inRight a x hrot) ih

theorem size_eq_inorder_length (t : OMA.S_wpc_dynamic_optimality.Tree α) : size t = t.inorder.length := by
  induction t with
  | empty => rfl
  | node a x b iha ihb =>
      rw [size_node, inorder_node, List.length_append, iha, ihb]
      simp
      omega

theorem spine_le_size (t : OMA.S_wpc_dynamic_optimality.Tree α) : spine t ≤ size t := by
  induction t with
  | empty => exact le_refl 0
  | node a x b _ ihb => rw [spine_node, size_node]; omega

theorem vine_eq_of_inorder {t u : OMA.S_wpc_dynamic_optimality.Tree α} (ht : IsVine t) (hu : IsVine u)
    (h : t.inorder = u.inorder) : t = u := by
  induction t generalizing u with
  | empty =>
      cases u with
      | empty => rfl
      | node a x b =>
          obtain ⟨ha, -⟩ := hu
          subst ha
          simp [inorder_node] at h
  | node a x b iha ihb =>
      obtain ⟨ha, hb⟩ := ht
      subst ha
      cases u with
      | empty => simp [inorder_node] at h
      | node a' y b' =>
          obtain ⟨ha', hb'⟩ := hu
          subst ha'
          simp only [OMA.S_wpc_dynamic_optimality.Tree.inorder, List.nil_append,
            List.cons.injEq] at h
          obtain ⟨rfl, hbb⟩ := h
          rw [ihb hb hb' hbb]

theorem toVine_aux : ∀ k : ℕ, ∀ t : OMA.S_wpc_dynamic_optimality.Tree α,
    (size t - spine t) + size t = k →
    ∃ v : OMA.S_wpc_dynamic_optimality.Tree α, ∃ m : ℕ, IsVine v ∧ Reach t v m ∧ m ≤ size t - spine t := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      intro t hk
      cases t with
      | empty => exact ⟨.empty, 0, trivial, Reach.refl _, le_refl 0⟩
      | node a x b =>
          cases a with
          | empty =>
              have hlt : (size b - spine b) + size b < k := by
                rw [← hk, size_node, spine_node]
                have h1 : size (.empty : OMA.S_wpc_dynamic_optimality.Tree α) = 0 := rfl
                have h2 := spine_le_size b
                omega
              obtain ⟨v, m, hv, hreach, hm⟩ := ih _ hlt b rfl
              refine ⟨.node .empty x v, m, ⟨rfl, hv⟩,
                reach_inRight .empty x hreach, ?_⟩
              rw [size_node, spine_node]
              have h1 : size (.empty : OMA.S_wpc_dynamic_optimality.Tree α) = 0 := rfl
              have h2 := spine_le_size b
              omega
          | node a₁ y a₂ =>
              set t' : OMA.S_wpc_dynamic_optimality.Tree α := .node a₁ y (.node a₂ x b) with ht'
              have hs : size t' = size (.node (.node a₁ y a₂) x b) := by
                simp only [ht', size_node]; omega
              have hp : spine t' = spine (.node (.node a₁ y a₂) x b) + 1 := by
                simp only [ht', spine_node]
              have hle : spine (.node (.node a₁ y a₂) x b) <
                  size (.node (.node a₁ y a₂) x b) := by
                simp only [size_node, spine_node]
                have h2 := spine_le_size b
                omega
              have hlt : (size t' - spine t') + size t' < k := by rw [hs, hp]; omega
              obtain ⟨v, m, hv, hreach, hm⟩ := ih _ hlt t' rfl
              refine ⟨v, m + 1, hv,
                Reach.step (Rotation.right a₁ y a₂ x b) hreach, ?_⟩
              rw [hs, hp] at hm
              omega

theorem toVine (t : OMA.S_wpc_dynamic_optimality.Tree α) :
    ∃ v : OMA.S_wpc_dynamic_optimality.Tree α, ∃ m : ℕ, IsVine v ∧ Reach t v m ∧ m ≤ size t - spine t :=
  toVine_aux _ t rfl

theorem reach_to_seq {t u : OMA.S_wpc_dynamic_optimality.Tree α} {m : ℕ} (h : Reach t u m) :
    ∃ O : ℕ → OMA.S_wpc_dynamic_optimality.Tree α, O 0 = t ∧ O m = u ∧
      ∀ i < m, Rotation (O i) (O (i + 1)) := by
  induction h with
  | refl t => exact ⟨fun _ => t, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @step t u v m hrot _ ih =>
      obtain ⟨O, hO0, hOm, hstep⟩ := ih
      refine ⟨fun i => if i = 0 then t else O (i - 1), rfl, ?_, ?_⟩
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [Nat.add_sub_cancel, hOm]
      · intro i hi
        by_cases hi0 : i = 0
        · subst hi0
          simp only [↓reduceIte]
          have e : (0 + 1 : ℕ) - 1 = 0 := rfl
          rw [show (if 0 + 1 = 0 then t else O (0 + 1 - 1)) = O 0 from by simp,
            hO0]
          exact hrot
        · have h1 : (if i = 0 then t else O (i - 1)) = O (i - 1) := by
            simp [hi0]
          have h2 : (if i + 1 = 0 then t else O (i + 1 - 1)) = O i := by
            simp
          show Rotation (if i = 0 then t else O (i - 1))
            (if i + 1 = 0 then t else O (i + 1 - 1))
          rw [h1, h2]
          have := hstep (i - 1) (by omega)
          rwa [show i - 1 + 1 = i from by omega] at this

theorem main_proof : ∀ n : ℕ, 4 ≤ n →
    ∀ o o' : OMA.S_wpc_dynamic_optimality.Tree (Fin n), IsBST o → IsBST o' →
      ∃ (m : ℕ) (O : ℕ → OMA.S_wpc_dynamic_optimality.Tree (Fin n)),
        m ≤ 2 * n ∧ O 0 = o ∧ O m = o' ∧
        (∀ i ≤ m, IsBST (O i)) ∧
        (∀ i < m, Rotation (O i) (O (i + 1))) := by
  intro n _ o o' ho ho'
  obtain ⟨v, m₁, hv, hr₁, hm₁⟩ := toVine o
  obtain ⟨v', m₂, hv', hr₂, hm₂⟩ := toVine o'
  have hino : o.inorder = List.finRange n := ho
  have hino' : o'.inorder = List.finRange n := ho'
  have hvv : v = v' := by
    apply vine_eq_of_inorder hv hv'
    rw [← reach_inorder hr₁, ← reach_inorder hr₂, hino, hino']
  subst hvv
  have hr : Reach o o' (m₁ + m₂) := reach_trans hr₁ (reach_symm hr₂)
  obtain ⟨O, hO0, hOm, hstep⟩ := reach_to_seq hr
  have hsize_o : size o = n := by
    rw [size_eq_inorder_length, hino, List.length_finRange]
  have hsize_o' : size o' = n := by
    rw [size_eq_inorder_length, hino', List.length_finRange]
  refine ⟨m₁ + m₂, O, by omega, hO0, hOm, ?_, hstep⟩
  intro i hi
  have hpath : ∀ j ≤ m₁ + m₂, (O j).inorder = o.inorder := by
    intro j
    induction j with
    | zero => intro _; rw [hO0]
    | succ j ihj =>
        intro hj
        have h1 := ihj (by omega)
        have h2 := rotation_inorder (hstep j (by omega))
        rw [← h2, h1]
  show IsBST (O i)
  unfold IsBST
  rw [hpath i hi, hino]

end VineProof

theorem OMA.solution : OMA.R_wpc_dynamic_optimality_R2_H1_R1.H1 :=
  VineProof.main_proof
