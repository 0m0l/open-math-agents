import OMAStatements.S_mo_194924
import Mathlib.Tactic

namespace OMA.P_mo_194924
open OMA.S_mo_194924

theorem sig_eq (xs : List Int) : signature xs = (xs.map Int.sign).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    unfold signature
    simp only [posCount, negCount]
    rcases lt_trichotomy x 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h]
      simp only [h, if_true, show ¬ (0 < x) by omega, if_false]; push_cast; ring
    · subst h; simp
    · rw [Int.sign_eq_one_of_pos h]
      simp only [h, if_true, show ¬ (x < 0) by omega, if_false]; push_cast; ring

theorem sig_tensor (xs ys : List Int) :
    signature (tensorForm xs ys) = signature xs * signature ys := by
  rw [sig_eq, sig_eq, sig_eq]
  induction xs with
  | nil => simp [tensorForm]
  | cons x xs ih =>
    rw [tensorForm, List.map_append, List.sum_append, ih, List.map_map]
    have : (ys.map (Int.sign ∘ fun y => x * y)).sum = Int.sign x * (ys.map Int.sign).sum := by
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro y _
      simp [Int.sign_mul]
    rw [this]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem sig_hyp (xs : List Int) : signature (xs ++ negForm xs) = 0 := by
  rw [sig_eq, List.map_append, List.sum_append, negForm, List.map_map]
  have : (xs.map (Int.sign ∘ fun x => -x)) = (xs.map Int.sign).map (fun t => -t) := by
    rw [List.map_map]; apply List.map_congr_left; intro x _; simp
  rw [this]
  generalize xs.map Int.sign = l
  induction l with
  | nil => rfl
  | cons t l ih => simp only [List.map_cons, List.sum_cons]; linarith

theorem sig_app (xs ys : List Int) : signature (xs ++ ys) = signature xs + signature ys := by
  rw [sig_eq, sig_eq, sig_eq, List.map_append, List.sum_append]

theorem sumFin_eq : ∀ {n : Nat} (F : Fin n → Int), sumFin F = ∑ i, F i
  | 0, _ => rfl
  | n + 1, F => by
    rw [sumFin, sumFin_eq, Fin.sum_univ_castSucc]
    rfl

theorem kp_eq {m n : Nat} (c : Fin m → Fin n → Int) (a : Fin m → Int) (b : Fin n → Int) :
    kroneckerProd c a b = ∑ i, ∑ j, c i j * (a i * b j) := by
  unfold kroneckerProd
  rw [sumFin_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [sumFin_eq]

theorem part3 (m n : Nat) (c1 c2 : Fin m → Fin n → Int)
    (h : ∀ (a : Fin m → Int) (b : Fin n → Int), kroneckerProd c1 a b = kroneckerProd c2 a b)
    (i : Fin m) (j : Fin n) : c1 i j = c2 i j := by
  have := h (fun k => if k = i then 1 else 0) (fun k => if k = j then 1 else 0)
  rw [kp_eq, kp_eq] at this
  simpa using this

end OMA.P_mo_194924

/-- Hirzebruch identities by `ring`; signature is the sum of signs, so it is additive,
cancels on hyperbolic pairs and is multiplicative on tensor forms; indicator classes separate
cohomology; hence `lMN = lM × lN` and the Kronecker pairing factors. -/
theorem OMA.solution : type_of% @OMA.S_mo_194924.main := by
  open OMA.S_mo_194924 OMA.P_mo_194924 in
  refine ⟨fun p1 p2 p3 q1 q2 q3 => ⟨?_, ?_, ?_⟩,
    fun xs ys => ⟨sig_app xs ys, sig_hyp xs, sig_tensor xs ys⟩, part3, ?_⟩
  · simp [hirzebruchL1]
  · simp only [hirzebruchL1, hirzebruchL2]; ring
  · simp only [hirzebruchL1, hirzebruchL2, hirzebruchL3]; ring
  · intro m n lM lN lMN formM formN offDiag hM hN hMN
    have hp : ∀ i j, lMN i j = crossProd lM lN i j := by
      intro i j
      rw [hMN, sig_app, sig_hyp, sig_tensor, add_zero, crossProd, hM, hN]
    refine ⟨fun a b => ?_, hp⟩
    rw [kp_eq, kronecker, kronecker, sumFin_eq, sumFin_eq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hp, crossProd]
    ring
