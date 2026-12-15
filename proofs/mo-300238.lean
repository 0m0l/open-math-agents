import OMAStatements.S_mo_300238
import Mathlib

/-!
The statement is false: take p = 3, q = 5, n = 1. Taking determinants, every represented
matrix has determinant (det s)^i * (det t)^j with i, j natural numbers (an inverse of s has
determinant (det s)^3 in ZMod 15). Since a^5 = a in ZMod 15, only exponents below 5 matter,
and a finite check shows that these products never cover all of ZMod 15
(the unit group of ZMod 15 is not cyclic).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300238.main) := by
  intro h
  have h5 : ∀ a : ZMod (3 * 5), a ^ 5 = a := by decide +kernel
  have hinv : ∀ a c : ZMod (3 * 5), c * a = 1 → c = a ^ 3 := by decide +kernel
  have hkey : ∀ a b : ZMod (3 * 5), ∃ c : ZMod (3 * 5),
      ∀ i < 5, ∀ j < 5, a ^ i * b ^ j ≠ c := by decide +kernel
  have hpow : ∀ (a : ZMod (3 * 5)) (k : ℕ), ∃ i < 5, a ^ k = a ^ i := by
    intro a k
    induction k with
    | zero => exact ⟨0, by norm_num, rfl⟩
    | succ k ih =>
      obtain ⟨i, hi, e⟩ := ih
      rw [pow_succ, e]
      by_cases hi4 : i = 4
      · subst hi4
        exact ⟨1, by norm_num, (pow_succ a 4).symm.trans ((h5 a).trans (pow_one a).symm)⟩
      · exact ⟨i + 1, by omega, (pow_succ a i).symm⟩
  have hip : ∀ s v : Matrix (Fin 1) (Fin 1) (ZMod (3 * 5)),
      OMA.S_mo_300238.IsIntegerPower s v → ∃ i : ℕ, v.det = s.det ^ i := by
    intro s v hv
    rcases hv with ⟨k, rfl⟩ | ⟨b, -, hb2, k, rfl⟩
    · exact ⟨k, Matrix.det_pow s k⟩
    · have hd : b.det = s.det ^ 3 :=
        hinv _ _ (by rw [← Matrix.det_mul, hb2, Matrix.det_one])
      exact ⟨3 * k, by rw [Matrix.det_pow, hd, ← pow_mul]⟩
  obtain ⟨s, t, hst⟩ := h 3 5 1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c, hc⟩ := hkey s.det t.det
  obtain ⟨s1, t1, s2, t2, s3, h1, h2, h3, h4, h5', hx⟩ :=
    hst (Matrix.of fun _ _ => c)
  have hd := congrArg Matrix.det hx
  rw [Matrix.det_fin_one, Matrix.of_apply, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_mul] at hd
  obtain ⟨i1, e1⟩ := hip s s1 h1
  obtain ⟨j1, f1⟩ := hip t t1 h2
  obtain ⟨i2, e2⟩ := hip s s2 h3
  obtain ⟨j2, f2⟩ := hip t t2 h4
  obtain ⟨i3, e3⟩ := hip s s3 h5'
  have e : c = s.det ^ (i1 + i2 + i3) * t.det ^ (j1 + j2) := by
    rw [hd, e1, f1, e2, f2, e3]
    ring
  obtain ⟨i, hi, ei⟩ := hpow s.det (i1 + i2 + i3)
  obtain ⟨j, hj, ej⟩ := hpow t.det (j1 + j2)
  exact hc i hi j hj (by rw [e, ei, ej])
