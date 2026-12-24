import OMAReductions.R_arxiv_2206_15373_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2206_15373_R1_H2_R1_H2

open scoped RealInnerProductSpace

noncomputable def ι (p : (Fin 4 → ℤ) × (Fin 4 → ℤ)) :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  (WithLp.toLp 2 (fun i => (p.1 i : ℝ)), WithLp.toLp 2 (fun i => (p.2 i : ℝ)))

theorem inner_h (a : Fin 4 → ℤ) (h : EuclideanSpace ℝ (Fin 4)) (hh : ∀ i, h i = 1 / 2) :
    ⟪(WithLp.toLp 2 (fun i => (a i : ℝ)) : EuclideanSpace ℝ (Fin 4)), h⟫ =
      ((∑ i, a i : ℤ) : ℝ) / 2 := by
  simp only [PiLp.inner_apply, hh, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial]
  push_cast
  ring

theorem exp_half (x : ℝ) (n : ℤ) (hx : x = (n : ℝ) / 2) :
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by
  have e : -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = (n : ℂ) * (-(Real.pi * Complex.I)) := by
    rw [hx]
    push_cast
    ring
  rw [e, Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  push_cast
  simp

theorem sig_mul (a b : ℤ) : (-1 : ℝ) ^ (a + b) = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b :=
  zpow_add₀ (by norm_num) a b

theorem sig_abs (n : ℤ) : |(-1 : ℝ) ^ n| = 1 := by
  rw [abs_zpow]
  simp

theorem count (a b : ℤ) :
    1 + (-1 : ℝ) ^ a + (-1 : ℝ) ^ b + (-1 : ℝ) ^ (a + b) =
      4 * (if Even a ∧ Even b then 1 else 0) := by
  rw [sig_mul]
  rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd b with hb | hb
  · rw [ha.neg_one_zpow, hb.neg_one_zpow, if_pos ⟨ha, hb⟩]; norm_num
  · rw [ha.neg_one_zpow, hb.neg_one_zpow, if_neg (fun h => (Int.not_even_iff_odd.mpr hb) h.2)]
    norm_num
  · rw [ha.neg_one_zpow, hb.neg_one_zpow, if_neg (fun h => (Int.not_even_iff_odd.mpr ha) h.1)]
    norm_num
  · rw [ha.neg_one_zpow, hb.neg_one_zpow, if_neg (fun h => (Int.not_even_iff_odd.mpr ha) h.1)]
    norm_num

theorem ι_inj : Function.Injective ι := by
  intro p q hpq
  simp only [ι, Prod.mk.injEq] at hpq
  obtain ⟨h1, h2⟩ := hpq
  have h1' := congrArg WithLp.ofLp h1
  have h2' := congrArg WithLp.ofLp h2
  ext i
  · simpa using congrFun h1' i
  · simpa using congrFun h2' i

noncomputable def φ : {p : (Fin 4 → ℤ) × (Fin 4 → ℤ) // Even (∑ i, p.1 i) ∧ Even (∑ i, p.2 i)} ≃
    {z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) //
        (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, z.1 i = (a i : ℝ)) ∧
        (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, z.2 i = (a i : ℝ))} :=
  Equiv.ofBijective (fun q => ⟨ι q.1, ⟨q.1.1, q.2.1, fun i => rfl⟩, ⟨q.1.2, q.2.2, fun i => rfl⟩⟩)
    ⟨fun q r hqr => Subtype.ext (ι_inj (congrArg Subtype.val hqr)), by
      rintro ⟨z, ⟨a, ha, hza⟩, ⟨b, hb, hzb⟩⟩
      refine ⟨⟨(a, b), ha, hb⟩, Subtype.ext ?_⟩
      show ι (a, b) = z
      refine Prod.ext ?_ ?_
      · ext i
        exact (hza i).symm
      · ext i
        exact (hzb i).symm⟩

theorem term (g : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (s : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (n : (Fin 4 → ℤ) × (Fin 4 → ℤ) → ℤ)
    (hn : ∀ p : (Fin 4 → ℤ) × (Fin 4 → ℤ),
      ⟪(WithLp.toLp 2 (fun i => (p.1 i : ℝ)) : EuclideanSpace ℝ (Fin 4)), s.1⟫ +
        ⟪(WithLp.toLp 2 (fun i => (p.2 i : ℝ)) : EuclideanSpace ℝ (Fin 4)), s.2⟫ = (n p : ℝ) / 2) :
    (∑' p : (Fin 4 → ℤ) × (Fin 4 → ℤ),
          (g (WithLp.toLp 2 (fun i => (p.1 i : ℝ)), WithLp.toLp 2 (fun i => (p.2 i : ℝ))) : ℂ) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              ((⟪(WithLp.toLp 2 (fun i => (p.1 i : ℝ)) : EuclideanSpace ℝ (Fin 4)), s.1⟫ +
                ⟪(WithLp.toLp 2 (fun i => (p.2 i : ℝ)) : EuclideanSpace ℝ (Fin 4)), s.2⟫ : ℝ) :
                  ℂ))).re =
      ∑' p : (Fin 4 → ℤ) × (Fin 4 → ℤ), g (ι p) * (-1 : ℝ) ^ (n p) := by
  have e : (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) =>
      (g (WithLp.toLp 2 (fun i => (p.1 i : ℝ)), WithLp.toLp 2 (fun i => (p.2 i : ℝ))) : ℂ) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              ((⟪(WithLp.toLp 2 (fun i => (p.1 i : ℝ)) : EuclideanSpace ℝ (Fin 4)), s.1⟫ +
                ⟪(WithLp.toLp 2 (fun i => (p.2 i : ℝ)) : EuclideanSpace ℝ (Fin 4)), s.2⟫ : ℝ) :
                  ℂ))) = fun p => ((g (ι p) * (-1 : ℝ) ^ (n p) : ℝ) : ℂ) := by
    funext p
    rw [exp_half _ (n p) (hn p)]
    push_cast
    rfl
  rw [e, ← Complex.ofReal_tsum, Complex.ofReal_re]

theorem summ (g : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ)
    (hg : Summable (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => g (ι p)))
    (n : (Fin 4 → ℤ) × (Fin 4 → ℤ) → ℤ) :
    Summable (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => g (ι p) * (-1 : ℝ) ^ (n p)) := by
  refine Summable.of_norm_bounded hg.abs (fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, sig_abs, mul_one]

end OMA.P_arxiv_2206_15373_R1_H2_R1_H2

open OMA.P_arxiv_2206_15373_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_arxiv_2206_15373_R1_H2_R1.H2 := by
  intro g hg h hh
  have hg' : Summable (fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => g (ι p)) := hg
  have h0 : h ≠ 0 := by
    intro e
    have := hh 0
    rw [e] at this
    norm_num at this
  have hsumL : Summable (fun q : {p : (Fin 4 → ℤ) × (Fin 4 → ℤ) //
      Even (∑ i, p.1 i) ∧ Even (∑ i, p.2 i)} => g (ι q.1)) := hg'.subtype _
  have hφ : ∑' z : {z : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) //
        (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, z.1 i = (a i : ℝ)) ∧
        (∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, z.2 i = (a i : ℝ))}, g z.1 =
      ∑' q : {p : (Fin 4 → ℤ) × (Fin 4 → ℤ) // Even (∑ i, p.1 i) ∧ Even (∑ i, p.2 i)},
        g (ι q.1) := (φ.tsum_eq (fun z => g z.1)).symm
  have key : ∑' q : {p : (Fin 4 → ℤ) × (Fin 4 → ℤ) // Even (∑ i, p.1 i) ∧ Even (∑ i, p.2 i)},
        g (ι q.1) = ∑' p, {p : (Fin 4 → ℤ) × (Fin 4 → ℤ) | Even (∑ i, p.1 i) ∧ Even (∑ i, p.2 i)}.indicator
        (fun p => g (ι p)) p := tsum_subtype _ (fun p => g (ι p))
  refine ⟨?_, ?_⟩
  · rw [← φ.summable_iff]
    exact hsumL
  rw [Finset.sum_insert (by simp [h0, h0.symm]), Finset.sum_insert (by simp [h0, h0.symm]),
    Finset.sum_insert (by simp [h0, h0.symm]), Finset.sum_singleton]
  rw [term g (0, 0) (fun _ => 0) (fun p => by simp),
    term g (h, 0) (fun p => ∑ i, p.1 i) (fun p => by simp [inner_h _ h hh]),
    term g (0, h) (fun p => ∑ i, p.2 i) (fun p => by simp [inner_h _ h hh]),
    term g (h, h) (fun p => ∑ i, p.1 i + ∑ i, p.2 i) (fun p => by
      rw [inner_h _ h hh, inner_h _ h hh]; push_cast; ring)]
  have hA := summ g hg' (fun _ => 0)
  have hB := summ g hg' (fun p => ∑ i, p.1 i)
  have hC := summ g hg' (fun p => ∑ i, p.2 i)
  have hD := summ g hg' (fun p => ∑ i, p.1 i + ∑ i, p.2 i)
  rw [← hC.tsum_add hD, ← hB.tsum_add (hC.add hD), ← hA.tsum_add (hB.add (hC.add hD))]
  rw [hφ, key, ← tsum_mul_left]
  apply tsum_congr
  intro p
  have c := count (∑ i, p.1 i) (∑ i, p.2 i)
  simp only [zpow_zero, Set.indicator_apply, Set.mem_setOf_eq] at c ⊢
  split_ifs at c ⊢ with hp <;> linear_combination (-(g (ι p))) * c
