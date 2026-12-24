import OMAStatements.S_mo_58722
import Mathlib

-- Problem: mo-58722
-- Upstream: https://mathoverflow.net/questions/58722
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.S_mo_58722

theorem aux_rank1 (C : SlopeCategory) (L : C.Obj) (h : C.rk L = 1) : IsSemistable C L := by
  refine ⟨by omega, fun A B hs hA hB => ?_⟩
  have := C.rk_add hs
  omega

theorem aux_sub (f q dF dQ : Int) (h : dQ * f < dF * q) :
    (dF + dQ) * f < dF * (f + q) := by
  rw [Int.add_mul, Int.mul_add]
  omega

theorem aux_quot (f q dF dQ : Int) (h : dQ * f < dF * q) :
    dQ * (f + q) < (dF + dQ) * q := by
  rw [Int.add_mul, Int.mul_add]
  omega

theorem aux_cross (n f q dE dF dQ : Int) (hn : 0 < n) (hf : 0 < f) (hq : 0 < q)
    (h1 : dE * f < dF * n) (h2 : dQ * n < dE * q) : dQ * f < dF * q := by
  have a := Int.mul_lt_mul_of_pos_right h1 hq
  have b := Int.mul_lt_mul_of_pos_right h2 hf
  have e1 : dE * f * q = dE * q * f := by rw [Int.mul_assoc, Int.mul_comm f q, ← Int.mul_assoc]
  have e2 : dF * n * q = dF * q * n := by rw [Int.mul_assoc, Int.mul_comm n q, ← Int.mul_assoc]
  have e3 : dQ * n * f = dQ * f * n := by rw [Int.mul_assoc, Int.mul_comm n f, ← Int.mul_assoc]
  rw [e1, e2] at a
  rw [e3] at b
  exact Int.lt_of_mul_lt_mul_right (Int.lt_trans b a) (Int.le_of_lt hn)

theorem aux_hn (C : SlopeCategory) (E F Q : C.Obj) (h : IsTwoStepHN C E F Q) :
    C.deg E * (C.rk F : Int) < C.deg F * (C.rk E : Int) ∧
    C.deg Q * (C.rk E : Int) < C.deg E * (C.rk Q : Int) := by
  obtain ⟨hs, _, _, hl⟩ := h
  rw [C.rk_add hs, C.deg_add hs, Int.natCast_add]
  exact ⟨aux_sub _ _ _ _ hl, aux_quot _ _ _ _ hl⟩

theorem aux_compat (C : SlopeCategory) (E F₁ Q₁ F₂ Q₂ : C.Obj)
    (h1 : IsTwoStepHN C E F₁ Q₁) (h2 : IsTwoStepHN C E F₂ Q₂) :
    (C.rk F₁ = C.rk F₂ ∧ C.deg F₁ = C.deg F₂) ∨ C.rk F₁ < C.rk F₂ := by
  have a := (aux_hn C E F₁ Q₁ h1).1
  have b := (aux_hn C E F₂ Q₂ h2).2
  obtain ⟨s1, f1, q1, _⟩ := h1
  obtain ⟨s2, f2, q2, _⟩ := h2
  have hr := C.rk_add s1
  have p1 := f1.1
  have p2 := q2.1
  have hlt := aux_cross (C.rk E) (C.rk F₁) (C.rk Q₂) _ _ _ (by omega) (by omega) (by omega) a b
  rcases C.hn_sub_compat s1 s2 f1.1 q1.1 f2.1 q2.1 f1.2 q2.2 hlt with h | h
  · exact Or.inl h
  · exact Or.inr h.1

theorem aux_sum (c : Int) (A : List Int) (h : ∀ x, x ≠ c → countInt x A = 0) :
    intListSum A = c * (A.length : Int) := by
  induction A with
  | nil => simp [intListSum]
  | cons y ys ih =>
    have hy : y = c := by
      by_cases e : y = c
      · exact e
      · have := h y e
        simp [countInt] at this
    have := ih (fun x hx => by
      have := h x hx
      rw [hy] at this
      simpa [countInt, hx] using this)
    simp only [intListSum, List.length_cons, Int.natCast_add, Int.mul_add, this, hy]
    omega

theorem aux_const (c : Int) (l : List Int) (hl : 0 < l.length)
    (h : ∀ x, x ≠ c → countInt x l = 0) : IsSemistable splitSlopeCat l := by
  refine ⟨hl, fun A B hs _ _ => ?_⟩
  have hs' : SplitShortExact A l B := hs
  have hA := aux_sum c A (fun x hx => by
    have := hs' x
    have := h x hx
    omega)
  have hL := aux_sum c l h
  change intListSum A * (l.length : Int) ≤ intListSum l * (List.length A : Int)
  exact Int.le_of_eq (by
    rw [hA, hL, Int.mul_assoc, Int.mul_assoc, Int.mul_comm (l.length : Int)])

theorem aux_split (E F Q : List Int) (a b : Int)
    (hs : SplitShortExact F E Q) (hF : 0 < F.length) (hQ : 0 < Q.length)
    (h1 : ∀ x, x ≠ a → countInt x F = 0) (h2 : ∀ x, x ≠ b → countInt x Q = 0)
    (hl : intListSum Q * (F.length : Int) < intListSum F * (Q.length : Int)) :
    HasHNRanks splitSlopeCat E F.length Q.length :=
  ⟨F, Q, ⟨hs, aux_const a F hF h1, aux_const b Q hQ h2, hl⟩, rfl, rfl⟩


end OMA.S_mo_58722

open OMA.S_mo_58722 in
theorem OMA.solution : type_of% @OMA.S_mo_58722.main := by
  refine ⟨aux_rank1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C E F₁ Q₁ F₂ Q₂ h1 h2
    rcases aux_compat C E F₁ Q₁ F₂ Q₂ h1 h2 with h | h
    · exact h
    · rcases aux_compat C E F₂ Q₂ F₁ Q₁ h2 h1 with h' | h'
      · exact ⟨h'.1.symm, h'.2.symm⟩
      · omega
  · rintro C E r₁ r₂ ⟨F, Q, h, _, _⟩ hE
    have a := (aux_hn C E F Q h).1
    have b : C.deg F * (C.rk E : Int) ≤ C.deg E * (C.rk F : Int) :=
      hE.2 F Q h.1 h.2.1.1 h.2.2.1.1
    omega
  · intro C E hE
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨F, Q, ⟨hs, hF, hQ, hl⟩, h1, h2⟩
      have hd := C.deg_add hs
      simp only [slopeLt, h1, h2] at hl
      exact ⟨F, Q, hs, h1, h2, hF, by omega⟩
    · rintro ⟨F, Q, hs, h1, h2, hF, hl⟩
      have hd := C.deg_add hs
      refine ⟨F, Q, ⟨hs, hF, aux_rank1 C Q h2, ?_⟩, h1, h2⟩
      simp only [slopeLt, h1, h2]
      omega
    · rintro ⟨F, Q, ⟨hs, hF, hQ, hl⟩, h1, h2⟩
      have hd := C.deg_add hs
      simp only [slopeLt, h1, h2] at hl
      exact ⟨F, Q, hs, h1, h2, hQ, by omega⟩
    · rintro ⟨F, Q, hs, h1, h2, hQ, hl⟩
      have hd := C.deg_add hs
      refine ⟨F, Q, ⟨hs, aux_rank1 C F h1, hQ, ?_⟩, h1, h2⟩
      simp only [slopeLt, h1, h2]
      omega
    · rintro ⟨F, Q, ⟨hs, hF, hQ, hl⟩, h1, h2⟩
      have hd := C.deg_add hs
      simp only [slopeLt, h1, h2] at hl
      exact ⟨F, Q, hs, h1, h2, hF, hQ, by omega⟩
    · rintro ⟨F, Q, hs, h1, h2, hF, hQ, hl⟩
      have hd := C.deg_add hs
      refine ⟨F, Q, ⟨hs, hF, hQ, ?_⟩, h1, h2⟩
      simp only [slopeLt, h1, h2]
      omega
  · exact aux_split [1, 1, 1, 0] [1, 1, 1] [0] 1 0
      (fun x => by simp only [countInt]; split <;> split <;> omega) (by decide) (by decide)
      (fun x hx => by simp [countInt, hx]) (fun x hx => by simp [countInt, hx]) (by decide)
  · exact aux_split [1, 1, 0, 0] [1, 1] [0, 0] 1 0
      (fun x => by simp only [countInt]; split <;> split <;> omega) (by decide) (by decide)
      (fun x hx => by simp [countInt, hx]) (fun x hx => by simp [countInt, hx]) (by decide)
  · exact aux_split [1, 0, 0, 0] [1] [0, 0, 0] 1 0
      (fun x => by simp only [countInt]; split <;> split <;> omega) (by decide) (by decide)
      (fun x hx => by simp [countInt, hx]) (fun x hx => by simp [countInt, hx]) (by decide)
