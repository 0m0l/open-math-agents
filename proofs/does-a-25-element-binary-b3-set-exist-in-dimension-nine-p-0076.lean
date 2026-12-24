import OMAStatements.S_does_a_25_element_binary_b3_set_exist_in_dimension_nine_p_0076
import Mathlib

namespace OMA_Helpers

def w : Fin 25 → Fin 9 → ℤ :=
  ![![0, 1, 0, 0, 0, 0, 0, 0, 1],
    ![1, 1, 1, 0, 1, 0, 1, 0, 1],
    ![1, 0, 1, 0, 1, 1, 1, 1, 0],
    ![0, 0, 1, 0, 0, 1, 1, 1, 0],
    ![0, 1, 0, 1, 1, 0, 0, 1, 0],
    ![0, 0, 1, 1, 1, 0, 0, 0, 1],
    ![1, 1, 0, 1, 0, 1, 0, 1, 1],
    ![1, 0, 1, 1, 0, 1, 0, 0, 0],
    ![0, 1, 1, 0, 0, 1, 1, 0, 1],
    ![1, 1, 0, 0, 0, 0, 1, 1, 0],
    ![0, 1, 0, 1, 0, 1, 1, 0, 0],
    ![0, 1, 0, 1, 1, 1, 1, 1, 1],
    ![0, 0, 0, 1, 0, 1, 0, 0, 0],
    ![0, 1, 1, 1, 1, 0, 0, 1, 0],
    ![1, 1, 1, 1, 0, 0, 1, 1, 1],
    ![0, 0, 1, 0, 0, 0, 1, 0, 1],
    ![1, 1, 1, 0, 1, 1, 0, 0, 0],
    ![1, 0, 0, 0, 0, 1, 0, 1, 1],
    ![0, 0, 0, 0, 1, 1, 0, 1, 0],
    ![1, 0, 1, 0, 1, 1, 0, 1, 1],
    ![1, 0, 0, 1, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 1, 0, 1, 0, 1],
    ![0, 1, 1, 0, 0, 1, 0, 1, 1],
    ![1, 1, 0, 0, 1, 0, 0, 0, 0],
    ![1, 1, 0, 1, 1, 1, 1, 0, 1]]

def c : Fin 25 → ℕ :=
  ![65540, 69909, 21777, 21520, 16708, 65872, 83013, 1105, 70676, 20485, 5188, 87364,
    1088, 16724, 86101, 69648, 1301, 82945, 17664, 83217, 16449, 69952, 82964, 261, 70981]

def phi (x : Fin 9 → ℤ) : ℤ := ∑ b : Fin 9, x b * 4 ^ (b : ℕ)

lemma phi_add (x y : Fin 9 → ℤ) : phi (x + y) = phi x + phi y := by
  simp [phi, add_mul, Finset.sum_add_distrib]

lemma phi_w (i : Fin 25) : phi (w i) = c i := by
  fin_cases i <;> simp [phi, w, c, Fin.sum_univ_succ]

def chk : List ℕ → ℕ → Bool
  | [], _ => true
  | s :: l, M => !(M.testBit s) && chk l (M ||| 2 ^ s)

lemma chk_nodup : ∀ (l : List ℕ) (M : ℕ), chk l M = true → l.Nodup ∧ ∀ x ∈ l, M.testBit x = false
  | [], _, _ => by simp
  | s :: l, M, h => by
    simp only [chk, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := chk_nodup l _ h.2
    refine ⟨List.nodup_cons.2 ⟨fun hs => ?_, h1⟩, ?_⟩
    · have := h2 s hs
      simp [Nat.testBit_or] at this
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h.1
      · have := h2 x hx
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1

def T : List (Fin 25 × Fin 25 × Fin 25) :=
  (List.finRange 25).flatMap (fun i => ((List.finRange 25).filter (fun j => decide (i ≤ j))).flatMap
    (fun j => ((List.finRange 25).filter (fun k => decide (j ≤ k))).map (fun k => (i, j, k))))

def sc (t : Fin 25 × Fin 25 × Fin 25) : ℕ := c t.1 + c t.2.1 + c t.2.2

lemma mem_T (i j k : Fin 25) (h1 : i ≤ j) (h2 : j ≤ k) : (i, j, k) ∈ T := by
  simp [T, List.mem_flatMap, List.mem_filter, h1, h2]

lemma chkT : chk (T.map sc) 0 = true := by decide +kernel

lemma sorted (i j k : Fin 25) : ∃ a b d : Fin 25, a ≤ b ∧ b ≤ d ∧ List.Perm [a, b, d] [i, j, k] := by
  rcases le_total i j with h1 | h1 <;> rcases le_total j k with h2 | h2 <;>
    rcases le_total i k with h3 | h3
  · exact ⟨i, j, k, h1, h2, List.Perm.refl _⟩
  · exact ⟨i, j, k, h1, h2, List.Perm.refl _⟩
  · exact ⟨i, k, j, h3, h2, List.Perm.cons _ (List.Perm.swap _ _ _)⟩
  · exact ⟨k, i, j, h3, h1, (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))⟩
  · exact ⟨j, i, k, h1, h3, List.Perm.swap _ _ _⟩
  · exact ⟨j, k, i, h2, h3, (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)⟩
  · exact ⟨k, j, i, h2, h1, ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))).trans (List.Perm.swap _ _ _)⟩
  · exact ⟨k, j, i, h2, h1, ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))).trans (List.Perm.swap _ _ _)⟩

lemma perm_sum {a b d i j k : Fin 25} (h : List.Perm [a, b, d] [i, j, k]) :
    c a + c b + c d = c i + c j + c k := by
  have := (h.map c).sum_eq
  simp at this
  omega

lemma key (i j k l m n : Fin 25) (h : c i + c j + c k = c l + c m + c n) :
    List.Perm [l, m, n] [i, j, k] := by
  obtain ⟨a, b, d, h1, h2, p⟩ := sorted i j k
  obtain ⟨a', b', d', h1', h2', p'⟩ := sorted l m n
  have hnd := (chk_nodup _ _ chkT).1
  have e := List.inj_on_of_nodup_map hnd (mem_T a b d h1 h2) (mem_T a' b' d' h1' h2')
    (by have := perm_sum p; have := perm_sum p'; simp only [sc]; omega)
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact p'.symm.trans p

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_does_a_25_element_binary_b3_set_exist_in_dimension_nine_p_0076.main := by
  have winj : Function.Injective w := by
    intro i j h
    have hc : (c i : ℤ) = c j := by rw [← phi_w, ← phi_w, h]
    have : c i = c j := by exact_mod_cast hc
    revert i j; decide
  refine ⟨Finset.univ.image w, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ winj]; simp
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    revert i; decide
  · intro a ha b hb e he d hd f hf g hg hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hg
    have h1 := congrArg phi hs
    simp only [phi_add, phi_w] at h1
    have h2 : c i + c j + c k = c l + c m + c n := by exact_mod_cast h1
    exact (key i j k l m n h2).map w
