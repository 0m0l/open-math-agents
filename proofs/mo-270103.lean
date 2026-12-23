import OMAStatements.S_mo_270103
import Mathlib
-- Credit: @pankajarm
namespace OMA.X210w8A

open OMA.S_mo_270103

def qd (z a : ℚ × ℚ) : ℚ × ℚ :=
  ((z.1 * a.1 + z.2 * a.2) / (a.1 * a.1 + a.2 * a.2),
   (z.2 * a.1 - z.1 * a.2) / (a.1 * a.1 + a.2 * a.2))

lemma normpos (a : ℚ × ℚ) (ha : a ≠ (0, 0)) : a.1 * a.1 + a.2 * a.2 ≠ 0 := by
  intro h
  apply ha
  have h1 : a.1 = 0 := by nlinarith [mul_self_nonneg a.1, mul_self_nonneg a.2]
  have h2 : a.2 = 0 := by nlinarith [mul_self_nonneg a.1, mul_self_nonneg a.2]
  exact Prod.ext h1 h2

lemma mul_qd (z a : ℚ × ℚ) (ha : a ≠ (0, 0)) : qiMul a (qd z a) = z := by
  have hN := normpos a ha
  unfold qiMul qd
  apply Prod.ext
  · simp only
    rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_iff hN]
    ring
  · simp only
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hN]
    ring

lemma mul_eq_zero' (a x : ℚ × ℚ) (ha : a ≠ (0, 0)) (h : qiMul a x = (0, 0)) : x = (0, 0) := by
  have hN := normpos a ha
  unfold qiMul at h
  have e1 : a.1 * x.1 - a.2 * x.2 = 0 := congrArg Prod.fst h
  have e2 : a.1 * x.2 + a.2 * x.1 = 0 := congrArg Prod.snd h
  have k1 : (a.1 * a.1 + a.2 * a.2) * x.1 = 0 := by linear_combination a.1 * e1 + a.2 * e2
  have k2 : (a.1 * a.1 + a.2 * a.2) * x.2 = 0 := by linear_combination a.1 * e2 - a.2 * e1
  exact Prod.ext (by simpa [hN] using k1) (by simpa [hN] using k2)

lemma mul_cancel' (a x y : ℚ × ℚ) (ha : a ≠ (0, 0)) (h : qiMul a x = qiMul a y) : x = y := by
  have : qiSub x y = (0, 0) := by
    apply mul_eq_zero' a _ ha
    unfold qiMul qiSub at *
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    simp only at e1 e2
    apply Prod.ext
    · simp only; linear_combination e1
    · simp only; linear_combination e2
  unfold qiSub at this
  have e1 := congrArg Prod.fst this
  have e2 := congrArg Prod.snd this
  simp only at e1 e2
  exact Prod.ext (by linarith) (by linarith)

lemma mul_zero' (x : ℚ × ℚ) : qiMul (0, 0) x = (0, 0) := by
  unfold qiMul; simp

lemma eig_ne (t : ℚ × ℚ) (h0 : 0 < t.1 * t.1 + t.2 * t.2) (h1 : t.1 * t.1 + t.2 * t.2 < 1)
    (m n : ℤ) : dbarEig t m n ≠ (0, 0) := by
  intro h
  unfold dbarEig at h
  have e1 : t.1 = -(m : ℚ) := by have := congrArg Prod.fst h; simp only at this; linarith
  have e2 : t.2 = (n : ℚ) := by have := congrArg Prod.snd h; simp only at this; linarith
  rw [e1, e2] at h0 h1
  have a0 : (0 : ℤ) < m * m + n * n := by exact_mod_cast (by linarith : (0:ℚ) < (m:ℚ) * m + n * n)
  have a1 : m * m + n * n < (1 : ℤ) := by exact_mod_cast (by linarith : (m:ℚ) * m + n * n < 1)
  nlinarith

lemma eig0_ne (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0) : dbarEig (0, 0) m n ≠ (0, 0) := by
  intro he
  unfold dbarEig at he
  have e1 := congrArg Prod.fst he
  have e2 := congrArg Prod.snd he
  simp at e1 e2
  rcases h with h | h <;> simp_all

lemma part1 (lam1 lam2 : ℚ × ℚ) (hl : lam1 ≠ (1, 0)) :
      (∀ x, locD1 lam1 lam2 (locD0 lam1 lam2 x) = (0, 0)) ∧
      (∀ x, locD0 lam1 lam2 x = ((0, 0), (0, 0)) → x = (0, 0)) ∧
      (∀ ab, locD1 lam1 lam2 ab = (0, 0) ↔ ∃ x, locD0 lam1 lam2 x = ab) ∧
      (∀ z, ∃ ab, locD1 lam1 lam2 ab = z) := by
  have ha : qiSub lam1 (1, 0) ≠ (0, 0) := by
    intro h
    apply hl
    unfold qiSub at h
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    simp only at e1 e2
    exact Prod.ext (by simp; linarith) (by simp; linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    unfold locD1 locD0 qiSub qiMul
    apply Prod.ext <;> simp <;> ring
  · intro x hx
    exact mul_eq_zero' _ _ ha (congrArg Prod.fst hx)
  · intro ab
    constructor
    · intro h
      refine ⟨qd ab.1 (qiSub lam1 (1, 0)), ?_⟩
      have key : qiMul (qiSub lam1 (1, 0)) ab.2 = qiMul (qiSub lam2 (1, 0)) ab.1 := by
        unfold locD1 at h
        generalize qiMul (qiSub lam1 (1, 0)) ab.2 = P at h ⊢
        generalize qiMul (qiSub lam2 (1, 0)) ab.1 = Q at h ⊢
        unfold qiSub at h
        have e1 := congrArg Prod.fst h
        have e2 := congrArg Prod.snd h
        simp only at e1 e2
        apply Prod.ext
        · linarith
        · linarith
      unfold locD0
      apply Prod.ext
      · exact mul_qd _ _ ha
      · simp only
        apply mul_cancel' _ _ _ ha
        rw [key]
        set a := qiSub lam1 (1, 0)
        set b := qiSub lam2 (1, 0)
        have hq := mul_qd ab.1 a ha
        set q := qd ab.1 a
        rw [← hq]
        unfold qiMul
        apply Prod.ext <;> simp only <;> ring
    · rintro ⟨x, rfl⟩
      unfold locD1 locD0 qiSub qiMul
      apply Prod.ext <;> simp <;> ring
  · intro z
    refine ⟨((0, 0), qd z (qiSub lam1 (1, 0))), ?_⟩
    unfold locD1
    rw [mul_qd _ _ ha]
    unfold qiSub qiMul
    apply Prod.ext <;> simp

theorem solution' : type_of% @OMA.S_mo_270103.main := by
  refine ⟨part1, ?_, ?_, ?_, ?_⟩
  · intro t h0 h1
    have he := eig_ne t h0 h1
    refine ⟨he, ?_, ?_, ?_⟩
    · intro f₁ f₂ h
      funext mn
      exact mul_cancel' _ _ _ (he mn.1 mn.2) (congrFun h mn)
    · intro g
      exact ⟨fun mn => qd (g mn) (dbarEig t mn.1 mn.2), funext fun mn => mul_qd _ _ (he _ _)⟩
    · intro f h
      funext mn
      exact mul_eq_zero' _ _ (he mn.1 mn.2) (congrFun h mn)
  · refine ⟨?_, eig0_ne, ?_, ?_, ?_⟩
    · unfold dbarEig; simp
    · intro f
      constructor
      · intro h m n hmn
        exact mul_eq_zero' _ _ (eig0_ne m n hmn) (congrFun h (m, n))
      · intro h
        funext mn
        obtain ⟨m, n⟩ := mn
        by_cases hmn : m ≠ 0 ∨ n ≠ 0
        · unfold dbarOp; rw [h m n hmn]; unfold qiMul; simp
        · push Not at hmn
          obtain ⟨rfl, rfl⟩ := hmn
          unfold dbarOp
          have : dbarEig (0, 0) 0 0 = (0, 0) := by unfold dbarEig; simp
          simp only
          rw [this, mul_zero']
    · intro g
      constructor
      · rintro ⟨f, rfl⟩
        unfold dbarOp
        have : dbarEig (0, 0) 0 0 = (0, 0) := by unfold dbarEig; simp
        simp only
        rw [this, mul_zero']
      · intro hg
        refine ⟨fun mn => qd (g mn) (dbarEig (0, 0) mn.1 mn.2), ?_⟩
        funext mn
        obtain ⟨m, n⟩ := mn
        by_cases hmn : m ≠ 0 ∨ n ≠ 0
        · exact mul_qd _ _ (eig0_ne m n hmn)
        · push Not at hmn
          obtain ⟨rfl, rfl⟩ := hmn
          unfold dbarOp
          have : dbarEig (0, 0) 0 0 = (0, 0) := by unfold dbarEig; simp
          simp only
          rw [this, mul_zero', hg]
    · refine ⟨fun mn => if mn = (0, 0) then (1, 0) else (0, 0), ?_, ?_⟩
      · intro h
        have := congrFun h (0, 0)
        simp at this
      · funext mn
        obtain ⟨m, n⟩ := mn
        unfold dbarOp
        by_cases hmn : (m, n) = (0, 0)
        · simp only [Prod.mk.injEq] at hmn
          obtain ⟨rfl, rfl⟩ := hmn
          have : dbarEig (0, 0) 0 0 = (0, 0) := by unfold dbarEig; simp
          simp only
          rw [this, mul_zero']
        · simp only [hmn, if_false]
          unfold qiMul; simp
  · unfold delEig0; simp
  · intro lam2
    refine ⟨fun ab h => ((part1 (-1, 0) lam2 (by simp; norm_num)).2.2.1 ab).1 h, fun _ => (1, 0), ?_⟩
    intro f h
    have := congrFun h (0, 0)
    unfold dbarOp at this
    have e : dbarEig (0, 0) 0 0 = (0, 0) := by unfold dbarEig; simp
    simp only at this
    rw [e, mul_zero'] at this
    simp at this

end OMA.X210w8A

theorem OMA.solution : type_of% @OMA.S_mo_270103.main := OMA.X210w8A.solution'
