import OMAStatements.S_mo_359442

open OMA.S_mo_359442

private theorem independence_aux
    {A : Type*} [AddCommGroup A] (P Q : A) (p : ℕ) [Fact p.Prime]
    (f g : A →+ ZMod p)
    (hQ : ∀ n : ℤ, n • Q = 0 → n = 0)
    (hinj : Function.Injective (fun S : A => (p : ℤ) • S))
    (hdet : f P * g Q - f Q * g P ≠ 0) :
    ∀ a b : ℤ, a • P + b • Q = 0 → a = 0 ∧ b = 0 := by
  have hp : p.Prime := Fact.out
  letI : NeZero p := ⟨hp.ne_zero⟩
  have key : ∀ N : ℕ, ∀ a b : ℤ, a.natAbs = N →
      a • P + b • Q = 0 → a = 0 ∧ b = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro a b hN hab
      by_cases ha : a = 0
      · subst a
        exact ⟨rfl, hQ b (by simpa using hab)⟩
      have hf : (a : ZMod p) * f P + (b : ZMod p) * f Q = 0 := by
        have h := congrArg f hab
        simpa [zsmul_eq_mul] using h
      have hg : (a : ZMod p) * g P + (b : ZMod p) * g Q = 0 := by
        have h := congrArg g hab
        simpa [zsmul_eq_mul] using h
      have haZ : (a : ZMod p) = 0 := by
        have hmul : (a : ZMod p) * (f P * g Q - f Q * g P) = 0 := by
          linear_combination g Q * hf - f Q * hg
        exact (mul_eq_zero.mp hmul).resolve_right hdet
      have hbZ : (b : ZMod p) = 0 := by
        have hmul : (b : ZMod p) * (f P * g Q - f Q * g P) = 0 := by
          linear_combination f P * hg - g P * hf
        exact (mul_eq_zero.mp hmul).resolve_right hdet
      have hadvd : (p : ℤ) ∣ a :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp haZ
      have hbdvd : (p : ℤ) ∣ b :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hbZ
      rcases hadvd with ⟨c, hc⟩
      rcases hbdvd with ⟨d, hd⟩
      have hcd : c • P + d • Q = 0 := by
        apply hinj
        simp only [smul_add, smul_smul, smul_zero]
        rw [← hc, ← hd]
        exact hab
      have hcne : c ≠ 0 := by
        intro hc0
        exact ha (by simp [hc, hc0])
      have hcpos : 0 < c.natAbs := Int.natAbs_pos.mpr hcne
      have hNa : N = p * c.natAbs := by
        calc
          N = a.natAbs := hN.symm
          _ = p * c.natAbs := by rw [hc]; simp [Int.natAbs_mul]
      have hclt : c.natAbs < N := by
        rw [hNa]
        have hprod : 2 * c.natAbs ≤ p * c.natAbs :=
          Nat.mul_le_mul_right _ hp.two_le
        omega
      have hcd0 := ih c.natAbs hclt c d rfl hcd
      exact ⟨by simp [hc, hcd0.1], by simp [hd, hcd0.2]⟩
  intro a b hab
  exact key a.natAbs a b rfl hab

theorem OMA.solution : type_of% @OMA.S_mo_359442.main := by
  intro _F _ _ _W _V _ _ P Q p _ f g _hP hQ hinj hdet
  exact independence_aux P Q p f g hQ hinj hdet
