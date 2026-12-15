import OMAReductions.R_oeis_a227598_R1

-- Credit: @nixhound
-- The six-angle integral extracts the constant coefficient of a finite Laurent polynomial.
-- The two remaining identities are finite algebraic counting problems.
namespace OMA.R_oeis_a227598_R1_H1_R1

open MeasureTheory Set Real Finset OMA.S_oeis_a227598

def H1 : Prop :=
  let U : Fin 7 → AddMonoidAlgebra ℂ (Fin 6 → ℤ) := Fin.cases 1
    (fun i => AddMonoidAlgebra.single (Pi.single i (1:ℤ)) 1)
  let V : Fin 7 → AddMonoidAlgebra ℂ (Fin 6 → ℤ) := Fin.cases 1
    (fun i => AddMonoidAlgebra.single (Pi.single i (-1:ℤ)) 1)
  let D (v : Fin 7 → AddMonoidAlgebra ℂ (Fin 6 → ℤ)) :=
    ∏ i, ∏ j, if i < j then v i - v j else 1
  let W := D U * D V
  let S := ∑ i, U i
  let T := ∏ i, V i
  let B := (((7:ℂ)⁻¹) • S)^7 * T
  let Q := (∏ i, ((8:ℂ)⁻¹) • (S + U i)) * T
  ∀ n : ℕ, 0 < n → (a n:ℝ) =
    7^7 * 8^(7*(n-1)) * ((W * (B * Q^(n-1))).coeff 0).re / ((Nat.factorial 7):ℝ)

def H2 : Prop :=
  let U : Fin 7 → AddMonoidAlgebra ℂ (Fin 6 → ℤ) := Fin.cases 1
    (fun i => AddMonoidAlgebra.single (Pi.single i (1:ℤ)) 1)
  let V : Fin 7 → AddMonoidAlgebra ℂ (Fin 6 → ℤ) := Fin.cases 1
    (fun i => AddMonoidAlgebra.single (Pi.single i (-1:ℤ)) 1)
  let D (v : Fin 7 → AddMonoidAlgebra ℂ (Fin 6 → ℤ)) :=
    ∏ i, ∏ j, if i < j then v i - v j else 1
  let W := D U * D V
  let S := ∑ i, U i
  let T := ∏ i, V i
  let B := (((7:ℂ)⁻¹) • S)^7 * T
  ∀ n : ℕ, 0 < n → (((7*n).factorial:ℝ) * (∏ j ∈ range 7, (j.factorial:ℝ)) /
    ∏ j ∈ range 7, ((n+j).factorial:ℝ)) =
    7^(7*n) * ((W * (B * B^(n-1))).coeff 0).re / ((Nat.factorial 7):ℝ)

theorem integral_char (k : ℤ) :
    (∫ x in Icc (-Real.pi) Real.pi, Complex.exp ((k:ℂ)*Complex.I*(x:ℂ))) =
      if k = 0 then (2*Real.pi:ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hk : k = 0
  · subst k
    simp
    ring
  · rw [if_neg hk, integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero)]
    have he := Complex.exp_int_mul_two_pi_mul_I k
    have hr : (k:ℂ)*Complex.I*(Real.pi:ℂ) =
        (k:ℂ)*Complex.I*((-Real.pi:ℝ):ℂ) + k*(2*Real.pi*Complex.I) := by push_cast; ring
    conv_lhs => lhs; lhs; rw [hr,Complex.exp_add,he,mul_one]
    simp

theorem cube_char {d : ℕ} (k : Fin d → ℤ) :
    (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi},
      ∏ i, Complex.exp ((k i:ℂ)*Complex.I*(x i:ℂ))) =
      if k = 0 then (2*Real.pi:ℂ)^d else 0 := by
  classical
  have box : {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} =
      univ.pi (fun _ => Icc (-Real.pi) Real.pi) := by
    ext x
    simp [abs_le, Pi.le_def, forall_and]
  rw [box,volume_pi,Measure.restrict_pi_pi,integral_fintype_prod_eq_prod (fun (i : Fin d) (x : ℝ) => Complex.exp ((k i:ℂ)*Complex.I*(x:ℂ)))]
  simp_rw [integral_char]
  by_cases hk : k = 0
  · subst k; simp
  · rw [if_neg hk]
    obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by simpa [funext_iff] using hk
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem finite_fourier_integral {d : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (k : ι → Fin d → ℤ) :
    (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi},
      ∑ j ∈ s, c j * ∏ i, Complex.exp ((k j i:ℂ)*Complex.I*(x i:ℂ))) =
      (∑ j ∈ s, if k j = 0 then c j else 0) * (2*Real.pi:ℂ)^d := by
  classical
  have box : {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} =
      Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi) := by
    ext x; simp [abs_le, Pi.le_def, forall_and]
  rw [integral_finsetSum, Finset.sum_mul]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [integral_const_mul, cube_char]
    split <;> simp_all
  · intro j hj
    rw [box]
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    fun_prop

theorem exists_chart (d : ℕ) :
    ∃ E : (Fin d → ℝ) → AddMonoidAlgebra ℂ (Fin d → ℤ) →ₐ[ℂ] ℂ,
    (∀ x i, E x (AddMonoidAlgebra.single (Pi.single i (1:ℤ)) 1) =
      Complex.exp (Complex.I * (x i:ℂ))) ∧
    (∀ x i, E x (AddMonoidAlgebra.single (Pi.single i (-1:ℤ)) 1) =
      star (Complex.exp (Complex.I * (x i:ℂ)))) ∧
    ∀ p, (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi}, (E x p).re) =
      (p.coeff 0).re * (2*Real.pi)^d := by
  classical
  let character (x : Fin d → ℝ) : Multiplicative (Fin d → ℤ) →* ℂ := {
    toFun k := ∏ i, Complex.exp (((Multiplicative.toAdd k i : ℤ):ℂ)*Complex.I*(x i:ℂ))
    map_one' := by simp
    map_mul' k l := by
      change (∏ i, Complex.exp ((((k.toAdd i + l.toAdd i : ℤ):ℂ))*Complex.I*x i)) = _
      simp_rw [Int.cast_add,add_mul,Complex.exp_add]
      rw [Finset.prod_mul_distrib] }

  let evaluate (x : Fin d → ℝ) : AddMonoidAlgebra ℂ (Fin d → ℤ) →ₐ[ℂ] ℂ :=
    AddMonoidAlgebra.lift ℂ ℂ _ (character x)

  have eval_single (x : Fin d → ℝ) (k : Fin d → ℤ) (c : ℂ) :
      evaluate x (AddMonoidAlgebra.single k c) =
        c * ∏ i, Complex.exp ((k i:ℂ)*Complex.I*x i) := by
    simp [evaluate, AddMonoidAlgebra.lift_apply, character]

  have integral_evaluate (p : AddMonoidAlgebra ℂ (Fin d → ℤ)) :
      (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi}, evaluate x p) =
        p.coeff 0 * (2*Real.pi:ℂ)^d := by
    classical
    have he (x : Fin d → ℝ) : evaluate x p = ∑ j ∈ p.coeff.support,
        p.coeff j * ∏ i, Complex.exp ((j i:ℂ)*Complex.I*x i) := by
      rfl
    simp_rw [he]
    rw [finite_fourier_integral]
    by_cases hz : 0 ∈ p.coeff.support
    · simp [hz]
    · have hc : p.coeff 0 = 0 := Finsupp.notMem_support_iff.mp hz
      simp [hz,hc]
  refine ⟨evaluate, ?_, ?_, ?_⟩
  · intro x i
    rw [eval_single,one_mul,Finset.prod_eq_single i]
    · simp
    · intro j hj hji; simp [Pi.single_eq_of_ne hji]
    · simp
  · intro x i
    rw [eval_single,one_mul,Finset.prod_eq_single i]
    · simp [← Complex.exp_conj]
    · intro j hj hji; simp [Pi.single_eq_of_ne hji]
    · simp
  · intro p
    have hc : Continuous (fun x : Fin d → ℝ => evaluate x p) := by
      change Continuous (fun x : Fin d → ℝ => ∑ j ∈ p.coeff.support,
        p.coeff j * ∏ i, Complex.exp ((j i:ℂ)*Complex.I*x i))
      fun_prop
    have box : {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} =
        Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi) := by
      ext x; simp [abs_le, Pi.le_def, forall_and]
    have hi : IntegrableOn (fun x => evaluate x p) {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} := by
      rw [box]; exact hc.continuousOn.integrableOn_compact isCompact_Icc
    rw [show (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi}, (evaluate x p).re) =
        (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi}, evaluate x p).re from integral_re hi,
      integral_evaluate]
    rw [show (2*(Real.pi:ℂ))^d = (((2*Real.pi)^d:ℝ):ℂ) by push_cast; rfl]
    exact Complex.re_mul_ofReal _ _

theorem orderedWeight {d : ℕ} (z : Fin d → ℂ) :
    (∏ i, ∏ j ∈ univ.erase i, ‖z i - z j‖) =
    ‖∏ i, ∏ j, (if i < j then z i-z j else 1)‖ ^ 2 := by
  classical
  have row (i : Fin d) : (∏ j ∈ univ.erase i, ‖z i-z j‖) =
      ∏ j, (‖(if i < j then z i-z j else 1)‖ * ‖(if j < i then z j-z i else 1)‖) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [lt_irrefl, if_false, norm_one, mul_one]
    apply Finset.prod_congr rfl
    intro j hj
    have hij := (Finset.mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hij with h | h
    · simp [h,not_lt.mpr h.le,norm_sub_rev]
    · simp [h,not_lt.mpr h.le]
  simp_rw [row,Finset.prod_mul_distrib]
  conv_lhs => rhs; rw [Finset.prod_comm]
  simp [sq, norm_prod]

theorem main : H1 → H2 → OMA.R_oeis_a227598_R1.H1 := by
  classical
  intro count hook
  let U : Fin 7 → AddMonoidAlgebra ℂ (Fin 6 → ℤ) := Fin.cases 1
    (fun i => AddMonoidAlgebra.single (Pi.single i (1:ℤ)) 1)
  let V : Fin 7 → AddMonoidAlgebra ℂ (Fin 6 → ℤ) := Fin.cases 1
    (fun i => AddMonoidAlgebra.single (Pi.single i (-1:ℤ)) 1)
  let D (v : Fin 7 → AddMonoidAlgebra ℂ (Fin 6 → ℤ)) :=
    ∏ i, ∏ j, if i < j then v i - v j else 1
  let W := D U * D V
  let S := ∑ i, U i
  let T := ∏ i, V i
  let B := (((7:ℂ)⁻¹) • S)^7 * T
  let Q := (∏ i, ((8:ℂ)⁻¹) • (S + U i)) * T
  obtain ⟨E,hpos,hneg,hint⟩ := exists_chart 6
  let angle (x : Fin 6 → ℝ) : Fin 7 → ℝ := Fin.cases 0 x
  let z (x : Fin 6 → ℝ) (i : Fin 7) := Complex.exp (Complex.I * (angle x i:ℂ))
  let s (x : Fin 6 → ℝ) := ∑ i, z x i
  let t (x : Fin 6 → ℝ) := ∏ i, z x i
  let b (x : Fin 6 → ℝ) := (s x/7)^7/t x
  let q (x : Fin 6 → ℝ) := (∏ i, (s x+z x i)/8)/t x
  let w (x : Fin 6 → ℝ) := ∏ i, ∏ j ∈ univ.erase i, ‖z x i-z x j‖
  have hu (x) (i : Fin 7) : E x (U i) = z x i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [U,z,angle]
    · simpa [U,z,angle] using hpos x j
  have hv (x) (i : Fin 7) : E x (V i) = star (z x i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [V,z,angle]
    · simpa [V,z,angle] using hneg x j
  have invz (x i) : star (z x i) = (z x i)⁻¹ := by
    simp [z, ← Complex.exp_conj, ← Complex.exp_neg]
  have hs (x) : E x S = s x := by simp [S,s,hu]
  have ht (x) : E x T = (t x)⁻¹ := by simp [T,t,hv,invz]
  have hb (x) : E x B = b x := by simp [B,b,map_smul,hs,ht,div_eq_mul_inv,mul_comm]
  have hq (x) : E x Q = q x := by simp [Q,q,map_smul,hs,ht,hu,div_eq_mul_inv,mul_comm,mul_add]
  have hw (x) : E x W = (w x:ℂ) := by
    let u : ℂ := ∏ i, ∏ j, if i < j then z x i-z x j else 1
    have hw' : w x = ‖u‖^2 := orderedWeight (z x)
    have hdu : E x (D U) = u := by simp [D,u,apply_ite,hu]
    have hdv : E x (D V) = star u := by simp [D,u,apply_ite,hv,map_prod,star_prod,star_sub]
    rw [show W = D U * D V from rfl,map_mul,hdu,hdv,hw']
    change u * (starRingEnd ℂ) u = _
    rw [Complex.mul_conj,Complex.sq_norm]
  intro n hn
  have area : (2*Real.pi)^6 ≠ 0 := by positivity
  have bridge (P : AddMonoidAlgebra ℂ (Fin 6 → ℤ)) (f : (Fin 6 → ℝ) → ℂ)
      (hp : ∀ x, E x P = f x) :
      (∫ x in {x : Fin 6 → ℝ | ∀ i, |x i| ≤ Real.pi},
        w x * (b x * (f x)^(n-1)).re) =
        ((W * (B * P^(n-1))).coeff 0).re * (2*Real.pi)^6 := by
    convert hint (W * (B * P^(n-1))) using 1
    simp [map_mul,map_pow,hw,hb,hp]
  have hc : (a n:ℝ) = 7^7 * 8^(7*(n-1)) * ((W*(B*Q^(n-1))).coeff 0).re / (Nat.factorial 7:ℝ) := count n hn
  have hh : (((7*n).factorial:ℝ) * (∏ j ∈ range 7, (j.factorial:ℝ)) /
      ∏ j ∈ range 7, ((n+j).factorial:ℝ)) = 7^(7*n) * ((W*(B*B^(n-1))).coeff 0).re / (Nat.factorial 7:ℝ) := hook n hn
  constructor
  · change (a n:ℝ) = 7^7 * 8^(7*(n-1)) * ((∫ x in _, w x * (b x * (q x)^(n-1)).re) / _)
    rw [bridge Q q hq, hc]
    field_simp [area]
  · change _ = (7:ℝ)^(7*n) * ((∫ x in _, w x * (b x * (b x)^(n-1)).re) / _)
    rw [bridge B b hb, hh]
    field_simp [area]

end OMA.R_oeis_a227598_R1_H1_R1
