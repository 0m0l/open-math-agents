import OMAStatements.S_oeis_a230369

/-!
A natural divisor divides both conjugate differences. The Gaussian norm
bounds the set in the supremum and translates the common divisor estimate
into a real limit. The second input is the two-generator Gaussian integer
case of the Corvaja and Zannier bound.
-/

namespace OMA.R_oeis_a230369_R1

open Filter OMA.S_oeis_a230369

private theorem npow (z : GaussianInt) (n : ℕ) :
    Zsqrtd.norm (z^n) = (Zsqrtd.norm z)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

private theorem attained (n : ℕ) (hn : 0 < n) :
    (a n : GaussianInt) ∣ (⟨2,1⟩ : GaussianInt)^n-1 := by
  let z : GaussianInt := ⟨2,1⟩
  have ne : z^n-1 ≠ 0 := by
    intro e
    have eq := congrArg Zsqrtd.norm (sub_eq_zero.mp e)
    rw [npow, Zsqrtd.norm_one] at eq
    exact (one_lt_pow₀ (by decide : 1 < Zsqrtd.norm (⟨2,1⟩ : GaussianInt))
      hn.ne').ne eq.symm
  let s := {d : ℕ | (d : GaussianInt) ∣ z^n-1}
  have non : s.Nonempty := ⟨1,by simp [s]⟩
  have bd : BddAbove s := by
    refine ⟨(Zsqrtd.norm (z^n-1)).natAbs,?_⟩
    intro d hd
    obtain ⟨q,hq⟩ := hd
    have nq : 0 < Zsqrtd.norm q :=
      GaussianInt.norm_pos.mpr (fun e => ne (by rw [hq,e,mul_zero]))
    rw [hq, Zsqrtd.norm_mul, Zsqrtd.norm_natCast]
    have hsq : (d : ℤ) ≤ d * (d : ℤ) := by nlinarith
    have le := mul_le_mul_of_nonneg_left (show 1 ≤ Zsqrtd.norm q by omega)
      (mul_self_nonneg (d : ℤ))
    rw [mul_one] at le
    omega
  exact Nat.sSup_mem non bd

/-- Two coprime nonunits have independent positive powers. -/
def H1 : Prop :=
  ∀ x y : GaussianInt, IsCoprime x y → ¬ IsUnit x → ¬ IsUnit y →
    x ≠ 0 → y ≠ 0 → ∀ i j : ℕ, 0 < i → 0 < j →
    ∀ r s t u : ℕ, (x^i)^r * (y^j)^s = (x^i)^t * (y^j)^u → r=t ∧ s=u

/-- Gaussian specialization of Corvaja and Zannier, Corollary 1.
The finitely generated group consists of all pairs of powers of x and y. -/
def H2 : Prop :=
  ∀ x y : GaussianInt, 1 < Zsqrtd.norm x → 1 < Zsqrtd.norm y →
    ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ i j : ℕ, 0 < i → 0 < j → B ≤ max i j →
      (∀ r s t u : ℕ, (x^i)^r * (y^j)^s = (x^i)^t * (y^j)^u → r=t ∧ s=u) →
      ∀ d : GaussianInt, d ∣ x^i-1 → d ∣ y^j-1 →
        Real.log (Zsqrtd.norm d : ℝ) < ε * (max i j : ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230369.main := by
  intro independent estimate
  let x : GaussianInt := ⟨2,1⟩
  let y : GaussianInt := ⟨2,-1⟩
  have cp : IsCoprime x y := ⟨-1,⟨1,1⟩,by rfl⟩
  have nx : 1 < Zsqrtd.norm x := by unfold x; decide
  have ny : 1 < Zsqrtd.norm y := by unfold y; decide
  have ux : ¬ IsUnit x := by
    rw [Zsqrtd.isUnit_iff_norm_isUnit, show Zsqrtd.norm x = 5 by rfl, isUnit_iff_dvd_one]
    decide
  have uy : ¬ IsUnit y := by
    rw [Zsqrtd.isUnit_iff_norm_isUnit, show Zsqrtd.norm y = 5 by rfl, isUnit_iff_dvd_one]
    decide
  have hx := GaussianInt.norm_pos.mp (lt_trans zero_lt_one nx)
  have hy := GaussianInt.norm_pos.mp (lt_trans zero_lt_one ny)
  have lim : Tendsto (fun n : ℕ => Real.log (a n) / n) atTop (nhds 0) := by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro b hb
      exact Eventually.of_forall fun n => hb.trans_le (div_nonneg
        (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    intro ε hε
    obtain ⟨B,hB⟩ := estimate x y nx ny ε hε
    filter_upwards [eventually_ge_atTop B, eventually_gt_atTop 0] with n hn hn'
    have h : (a n : GaussianInt) ∣ x^n-1 := attained n hn'
    have hc : (a n : GaussianInt) ∣ y^n-1 := by
      obtain ⟨q,hq⟩ := h
      have e := congrArg star hq
      rw [star_sub,star_pow,star_one,star_mul,star_natCast,mul_comm (star q)] at e
      exact ⟨star q,e⟩
    have l := hB n n hn' hn' (by simpa) (independent x y cp ux uy hx hy n n hn' hn') _ h hc
    rw [max_self,Zsqrtd.norm_natCast, ← sq] at l
    push_cast at l
    rw [Real.log_pow] at l
    apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ))).mpr
    norm_num at l
    linarith [Real.log_natCast_nonneg (a n)]
  simpa using (EReal.tendsto_coe.mpr lim).limsup_eq

end OMA.R_oeis_a230369_R1
