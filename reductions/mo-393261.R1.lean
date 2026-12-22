import OMAStatements.S_mo_393261

namespace OMA.R_mo_393261_R1

-- Credit: @bigdegenenergy.

/-- The degree-two case, stated as transcendence of the single power. -/
def H1 : Prop :=
  (∀ (n : ℕ) (u : Fin n → ℂ),
    (∀ j, IsAlgebraic ℚ (Complex.exp (u j))) →
    LinearIndependent ℚ u → AlgebraicIndependent ℚ u) →
  ∀ (a b w : ℂ),
    IsAlgebraic ℚ a → IsAlgebraic ℚ b → a ≠ 0 → a ≠ 1 →
    Complex.exp w = a → (minpoly ℚ b).natDegree = 2 →
    Transcendental ℚ (Complex.exp (b * w))

/-- The complementary degree range. The cubic case is known; this step also
contains the higher-degree cases, which are not proved here. -/
def H2 : Prop :=
  (∀ (n : ℕ) (u : Fin n → ℂ),
    (∀ j, IsAlgebraic ℚ (Complex.exp (u j))) →
    LinearIndependent ℚ u → AlgebraicIndependent ℚ u) →
  ∀ (a b w : ℂ) (d : ℕ),
    IsAlgebraic ℚ a → IsAlgebraic ℚ b → a ≠ 0 → a ≠ 1 →
    Complex.exp w = a → 3 ≤ d → (minpoly ℚ b).natDegree = d →
    AlgebraicIndependent ℚ (fun j : Fin (d - 1) => Complex.exp (b ^ (j.val + 1) * w))

/-- If both exponentials were algebraic, the conjecture would make the pair
`(b*w,w)` algebraically independent, hence linearly independent even over the
algebraic numbers. But `b` itself gives a linear dependence over that field. -/
theorem degree_two : H1 := by
  intro hlog a b w ha hb _ ha1 hw hd
  have hw0 : w ≠ 0 := by
    intro e
    apply ha1
    simpa [e] using hw.symm
  have hbirr : b ∉ (algebraMap ℚ ℂ).range :=
    (minpoly.two_le_natDegree_iff hb.isIntegral).mp (by omega)
  let u : Fin 2 → ℂ := ![b * w, w]
  have hu : LinearIndependent ℚ u := by
    apply linearIndependent_fin2.mpr
    refine ⟨hw0, ?_⟩
    intro q hq
    have he : algebraMap ℚ ℂ q * w = b * w := by
      simpa [u, Algebra.smul_def] using hq
    exact hbirr ⟨q, (mul_right_cancel₀ hw0 he)⟩
  intro hz
  have hue : ∀ j, IsAlgebraic ℚ (Complex.exp (u j)) := by
    intro j
    fin_cases j
    · exact hz
    · simpa [u, hw] using ha
  have hi : AlgebraicIndependent ℚ u := hlog 2 u hue hu
  let c : algebraicClosure ℚ ℂ := ⟨b, mem_algebraicClosure_iff.mpr hb⟩
  have hlin : LinearIndependent (algebraicClosure ℚ ℂ) u :=
    hi.algebraicClosure.linearIndependent
  exact (linearIndependent_fin2.mp hlin).2 c (by
    change (algebraMap (algebraicClosure ℚ ℂ) ℂ c) * w = b * w
    rfl)

theorem main : H1 → H2 → type_of% @OMA.S_mo_393261.main := by
  intro h1 h2 hlog a b w d ha hb ha0 ha1 hw hd hdeg
  have hlog' : ∀ (n : ℕ) (u : Fin n → ℂ),
      (∀ j, IsAlgebraic ℚ (Complex.exp (u j))) →
      LinearIndependent ℚ u → AlgebraicIndependent ℚ u := hlog
  by_cases e : d = 2
  · rw [e]
    change AlgebraicIndependent ℚ (fun j : Fin 1 => Complex.exp (b ^ (j.val + 1) * w))
    apply (algebraicIndependent_singleton_iff (0 : Fin 1)).mpr
    change Transcendental ℚ (Complex.exp (b ^ (1 : ℕ) * w))
    simpa only [pow_one] using h1 hlog' a b w ha hb ha0 ha1 hw (hdeg.trans e)
  · exact h2 hlog' a b w d ha hb ha0 ha1 hw (by omega) hdeg

end OMA.R_mo_393261_R1
