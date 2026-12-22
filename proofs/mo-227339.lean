import OMAStatements.S_mo_227339

open OMA.S_mo_227339

namespace OMA.P_mo_227339

theorem motive_eq {G : GaloisGroup} {M N : OneMotive G}
    (hX : M.X = N.X) (hA : M.A = N.A) (hu : HEq M.u.toFun N.u.toFun) :
    M = N := by
  cases M with
  | mk X A u =>
    cases N with
    | mk Y B v =>
      change X = Y at hX
      change A = B at hA
      subst Y
      subst B
      cases u
      cases v
      cases eq_of_heq hu
      rfl

theorem module_mul {G : GaloisGroup} (χ₁ χ₂ : QuadChar G) (M : GaloisAbModule G) :
    twistAbModule χ₂ (twistAbModule χ₁ M) = twistAbModule (QuadChar.mul χ₁ χ₂) M := by
  have h : (twistAbModule χ₂ (twistAbModule χ₁ M)).act =
      (twistAbModule (QuadChar.mul χ₁ χ₂) M).act := by
    funext g x
    simp only [twistAbModule, QuadChar.mul]
    cases χ₁.val g <;> cases χ₂.val g <;> first | rfl | exact M.neg_neg _
  unfold twistAbModule at h ⊢
  congr 1

theorem motive_mul {G : GaloisGroup} (χ₁ χ₂ : QuadChar G) (M : OneMotive G) :
    twistOneMotive χ₂ (twistOneMotive χ₁ M) = twistOneMotive (QuadChar.mul χ₁ χ₂) M :=
  motive_eq (module_mul χ₁ χ₂ M.X) (module_mul χ₁ χ₂ M.A) HEq.rfl

theorem char_square {G : GaloisGroup} (χ : QuadChar G) :
    QuadChar.mul χ χ = QuadChar.triv G := by
  have h : (QuadChar.mul χ χ).val = (QuadChar.triv G).val := by
    funext g
    change xor (χ.val g) (χ.val g) = false
    cases χ.val g <;> rfl
  unfold QuadChar.mul QuadChar.triv at h ⊢
  congr 1

theorem act_of_false {G : GaloisGroup} (χ : QuadChar G) (M : GaloisAbModule G)
    (g : G.Carrier) (h : χ.val g = false) (x : M.Carrier) :
    (twistAbModule χ M).act g x = M.act g x := by
  simp [twistAbModule, h]

theorem act_of_double_zero {G : GaloisGroup} (χ : QuadChar G) (M : GaloisAbModule G)
    (g : G.Carrier) (x : M.Carrier) (h : M.add x x = M.zero) :
    (twistAbModule χ M).act g x = M.act g x := by
  have hx : M.neg x = x := calc
    M.neg x = M.add (M.neg x) M.zero := by rw [M.add_comm, M.zero_add]
    _ = M.add (M.neg x) (M.add x x) := by rw [h]
    _ = M.add (M.add (M.neg x) x) x := (M.add_assoc _ _ _).symm
    _ = x := by rw [M.add_comm (M.neg x) x, M.add_neg, M.zero_add]
  change (match χ.val g with | true => M.neg (M.act g x) | false => M.act g x) = M.act g x
  cases χ.val g
  · rfl
  · exact (M.act_neg g x).symm.trans (congrArg (M.act g) hx)

end OMA.P_mo_227339

open OMA.P_mo_227339

theorem OMA.solution : type_of% @OMA.S_mo_227339.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros
    rfl
  · intros
    rfl
  · intros
    rfl
  · exact @motive_mul
  · intro G χ M
    rw [motive_mul, char_square]
    rfl
  · intro G χ M g h
    exact ⟨act_of_false χ M.X g h, act_of_false χ M.A g h⟩
  · intro G χ M g
    exact ⟨act_of_double_zero χ M.A g, act_of_double_zero χ M.X g⟩
