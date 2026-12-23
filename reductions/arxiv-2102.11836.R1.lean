import OMAStatements.S_arxiv_2102_11836

-- Credit: @LudovicTuncay
-- The descent/peak correspondence is due to Brändén and Defant.
open Polynomial Finset OMA.S_arxiv_2102_11836

namespace OMA.R_arxiv_2102_11836_R1

/-- For nonnegative `c`, the quadratic `(1 + z)² + c z` has only real roots. -/
theorem quadratic_factor_real {z : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hz : (1+z)^2 + (c : ℂ)*z = 0) : z.im = 0 := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hre him
  by_contra hy
  have hxy : (2*(1+z.re)+c) * z.im = 0 := by linarith only [him]
  have hx : z.re = -1 - c/2 := by
    have := (mul_eq_zero.mp hxy).resolve_right hy
    linarith
  rw [hx] at hre
  nlinarith [sq_nonneg c, sq_pos_of_ne_zero hy]

theorem quadratic_factor_sub_real {z : ℂ} {r : ℝ} (hr : r ≤ 0)
    (hz : (1+z)^2 - (r : ℂ)*z = 0) : z.im = 0 := by
  apply quadratic_factor_real (c := -r) (by linarith)
  simpa [sub_eq_add_neg] using hz

/-- The preimage of a nonpositive real value under `z ↦ z / (1 + z)²` is real. -/
theorem gamma_preimage_real {z : ℂ} {r : ℝ} (hr : r ≤ 0) (hz : z ≠ -1)
    (hval : z / (1+z)^2 = (r : ℂ)) : z.im = 0 := by
  have hd : (1+z)^2 ≠ 0 := pow_ne_zero _ (by intro h; apply hz; linear_combination h)
  have h := (div_eq_iff hd).mp hval
  rcases eq_or_lt_of_le hr with rfl | hr'
  · simp at h
    simp [h]
  · have hne : (r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne
    apply quadratic_factor_sub_real (r := r⁻¹) (inv_nonpos.mpr hr)
    rw [Complex.ofReal_inv, sub_eq_zero, eq_comm]
    calc
      (r : ℂ)⁻¹ * z = (r : ℂ)⁻¹ * ((r : ℂ) * (1+z)^2) := congrArg _ h
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- A nonempty sum of monomials with coefficient one is positive at every positive real input. -/
theorem enumerator_real_root_nonpos {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → ℕ) {w : ℂ} (him : w.im = 0) (hroot : ∑ i ∈ S, w^(f i) = 0) : w.re ≤ 0 := by
  by_contra! hpos
  have hw : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [him])
  have he : (((∑ i ∈ S, w.re ^ f i) : ℝ) : ℂ) = 0 := by
    push_cast
    simpa only [← hw] using hroot
  have hzero : (∑ i ∈ S, w.re ^ f i) = 0 := by exact_mod_cast he
  exact (Finset.sum_pos (fun i (_ : i ∈ S) => pow_pos hpos (f i)) hS).ne' hzero

/-- With two adjacent possible exponents, the monomial sum factors into a power and a linear term. -/
theorem enumerator_adjacent_roots {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → ℕ) (k : ℕ) (hs : ∀ i ∈ S, f i = k ∨ f i = k+1)
    {w : ℂ} (hroot : ∑ i ∈ S, w^(f i) = 0) : w.im = 0 ∧ w.re ≤ 0 := by
  classical
  suffices him : w.im = 0 from ⟨him, enumerator_real_root_nonpos S hS f him hroot⟩
  by_cases hw : w = 0
  · simp [hw]
  let a := (S.filter fun i => f i = k).card
  let b := (S.filter fun i => f i ≠ k).card
  have hfactor : ∑ i ∈ S, w^(f i) = w^k * ((a : ℂ) + (b : ℂ)*w) := by
    calc
      _ = ∑ i ∈ S, w^k * (if f i = k then 1 else w) := by
        apply sum_congr rfl
        intro i hi
        rcases hs i hi with he | he <;> simp [he, pow_succ]
      _ = _ := by rw [← mul_sum, sum_ite]; simp [a,b,nsmul_eq_mul]
  have he := (mul_eq_zero.mp (hfactor.symm.trans hroot)).resolve_left (pow_ne_zero _ hw)
  have hb : b ≠ 0 := by
    intro h
    have ha : a = 0 := by simpa [h] using he
    have hc : a+b = S.card := card_filter_add_card_filter_not ..
    have hp := card_pos.mpr hS
    omega
  have him := congrArg Complex.im he
  simp [Complex.mul_im] at him
  exact him.resolve_left hb

theorem fert_coeff_count (n : ℕ) (π : Equiv.Perm (Fin n)) (d : ℕ) :
    (fertPoly n π).coeff (d+1) =
      (((univ.filter fun σ : Equiv.Perm (Fin n) => stackSort n (word σ) = word π ∧ des σ = d).card : ℕ) : ℝ) := by
  classical
  simp [fertPoly, Polynomial.coeff_X_pow, Finset.filter_filter, eq_comm]

theorem fert_coeff_vanish {n k : ℕ} (π : Equiv.Perm (Fin n))
    (h : ∀ σ : Equiv.Perm (Fin n), stackSort n (word σ) = word π → des σ+1 ≠ k) :
    (fertPoly n π).coeff k = 0 := by
  classical
  rw [fertPoly, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro σ hσ
  rw [coeff_X_pow, if_neg (h σ (Finset.mem_filter.mp hσ).2).symm]

theorem fert_three_terms {n d : ℕ} (π : Equiv.Perm (Fin n))
    (hs : ∀ σ : Equiv.Perm (Fin n), stackSort n (word σ) = word π → d ≤ des σ ∧ des σ ≤ d+2) :
    let P := fertPoly n π
    P = monomial (d+1) (P.coeff (d+1)) + monomial (d+2) (P.coeff (d+2)) +
      monomial (d+3) (P.coeff (d+3)) := by
  dsimp only
  ext k
  simp only [coeff_add, coeff_monomial]
  split_ifs with h1 h2 h3 <;> try omega
  all_goals first | (subst k; simp_all) | (simp; apply fert_coeff_vanish; intro σ hσ; have := hs σ hσ; omega)

theorem quadratic_im_zero_of_discrim {a b c : ℝ} {z : ℂ}
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (hd : 4*c*a ≤ b^2)
    (hz : (a : ℂ) + b*z + c*z^2 = 0) : z.im = 0 := by
  by_cases hc : c = 0
  · subst c
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hz
    by_cases hb : b = 0
    · subst b
      simp_all
    · have h := congrArg Complex.im hz
      simp [Complex.mul_im] at h
      exact h.resolve_left hb
  · let t := Real.sqrt (b^2-4*c*a)
    have ht : discrim (c:ℂ) b a = (t:ℂ)*t := by
      unfold discrim
      norm_cast
      have := Real.sq_sqrt (sub_nonneg.mpr hd)
      dsimp [t]
      nlinarith
    have h := (quadratic_eq_zero_iff (Complex.ofReal_ne_zero.mpr hc) ht z).mp
      (by linear_combination hz)
    rcases h with h | h <;> rw [h] <;> simp [Complex.div_im, Complex.mul_re, Complex.mul_im]

theorem fert_three_adjacent {n d : ℕ} (π : Equiv.Perm (Fin n))
    (hs : ∀ σ : Equiv.Perm (Fin n), stackSort n (word σ) = word π → d ≤ des σ ∧ des σ ≤ d+2)
    (hP : fertPoly n π ≠ 0)
    (hd : 4*(fertPoly n π).coeff (d+3)*(fertPoly n π).coeff (d+1) ≤ (fertPoly n π).coeff (d+2)^2)
    {z : ℂ} (hz : aeval z (fertPoly n π) = 0) : z.im = 0 := by
  let P := fertPoly n π
  have he := fert_three_terms π hs
  change P = _ at he
  let a := P.coeff (d+1)
  let b := P.coeff (d+2)
  let c := P.coeff (d+3)
  change P = monomial _ a + monomial _ b + monomial _ c at he
  have hnon : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    by_contra! h
    obtain ⟨ha,hb,hc⟩ := h
    apply hP
    change P = 0
    simpa [ha,hb,hc] using he
  by_cases hzero : z = 0
  · simp [hzero]
  change aeval z P = 0 at hz
  rw [he] at hz
  simp only [map_add, aeval_monomial] at hz
  change (a:ℂ)*z^(d+1) + (b:ℂ)*z^(d+2) + (c:ℂ)*z^(d+3) = 0 at hz
  apply quadratic_im_zero_of_discrim hnon hd
  apply (mul_eq_zero.mp (show z^(d+1) * ((a:ℂ) + b*z + c*z^2) = 0 from ?_)).resolve_left (pow_ne_zero _ hzero)
  rw [← hz, show d+2=(d+1)+1 by omega, show d+3=(d+1)+2 by omega, pow_add, pow_add]
  ring

theorem fert_two_adjacent {n d : ℕ} (π : Equiv.Perm (Fin n))
    (hs : ∀ σ : Equiv.Perm (Fin n), stackSort n (word σ) = word π → d ≤ des σ ∧ des σ ≤ d+1)
    (hP : fertPoly n π ≠ 0) {z : ℂ} (hz : aeval z (fertPoly n π) = 0) : z.im = 0 := by
  have htop : (fertPoly n π).coeff (d+3) = 0 := by
    apply fert_coeff_vanish
    intro σ hσ
    have := hs σ hσ
    omega
  apply fert_three_adjacent π (d := d) (fun σ hσ => ⟨(hs σ hσ).1, by have := (hs σ hσ).2; omega⟩) hP _ hz
  simpa [htop] using sq_nonneg ((fertPoly n π).coeff (d+2))

/-- A negative discriminant yields a nonreal root, with either sign of the leading coefficient. -/
theorem quadratic_negative_discriminant {a b c : ℝ} (hd : b^2 < 4*a*c) :
    ∃ z : ℂ, z.im ≠ 0 ∧ (a : ℂ) + (b : ℂ)*z + (c : ℂ)*z^2 = 0 := by
  have hc : c ≠ 0 := by rintro rfl; nlinarith [sq_nonneg b]
  let d := Real.sqrt (4*a*c-b^2)
  have hdpos : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have hd2 : d^2 = 4*a*c-b^2 := Real.sq_sqrt (by linarith)
  let z : ℂ := ⟨-b/(2*c), d/(2*c)⟩
  refine ⟨z, div_ne_zero hdpos.ne' (mul_ne_zero (by norm_num) hc), ?_⟩
  apply Complex.ext
  · simp [z, pow_two, Complex.mul_re, Complex.mul_im]
    field_simp [hc]
    nlinarith [hd2]
  · simp [z, pow_two, Complex.mul_re, Complex.mul_im]
    field_simp [hc]
    ring

/-- For a nonzero fertility polynomial supported on three consecutive descent counts,
real-rootedness is equivalent to nonnegativity of the residual quadratic's discriminant. -/
theorem fert_three_adjacent_iff {n d : ℕ} (π : Equiv.Perm (Fin n))
    (hs : ∀ σ : Equiv.Perm (Fin n), stackSort n (word σ) = word π → d ≤ des σ ∧ des σ ≤ d+2)
    (hP : fertPoly n π ≠ 0) :
    (∀ z : ℂ, aeval z (fertPoly n π) = 0 → z.im = 0) ↔
      4 * (fertPoly n π).coeff (d+1) * (fertPoly n π).coeff (d+3) ≤
        (fertPoly n π).coeff (d+2)^2 := by
  let P := fertPoly n π
  let a := P.coeff (d+1)
  let b := P.coeff (d+2)
  let c := P.coeff (d+3)
  change (∀ z : ℂ, aeval z P = 0 → z.im = 0) ↔ 4*a*c ≤ b^2
  constructor
  · intro hreal
    by_contra! hdisc
    obtain ⟨z, him, hquad⟩ := quadratic_negative_discriminant hdisc
    apply him (hreal z ?_)
    have he := fert_three_terms π hs
    change P = monomial _ a + monomial _ b + monomial _ c at he
    rw [he]
    simp only [map_add, aeval_monomial]
    change (a:ℂ)*z^(d+1) + (b:ℂ)*z^(d+2) + (c:ℂ)*z^(d+3) = 0
    calc
      _ = z^(d+1) * ((a:ℂ) + b*z + c*z^2) := by
        rw [show d+2 = (d+1)+1 by omega, show d+3 = (d+1)+2 by omega, pow_add, pow_add]
        ring
      _ = 0 := by rw [hquad, mul_zero]
  · intro hd z hz
    exact fert_three_adjacent π hs hP (by change 4*c*a ≤ b^2; linarith only [hd]) hz

theorem gamma_substitution_surjective {w : ℂ} (hw : w ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ z ≠ -1 ∧ 4*z/(1+z)^2 = w := by
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (1-w) (by decide : 0 < 2)
  have hp : 1+q ≠ 0 := by
    intro h
    apply hw
    linear_combination hq - (q-1)*h
  have hm : 1-q ≠ 0 := by
    intro h
    apply hw
    linear_combination hq + (q+1)*h
  let z := (1-q)/(1+q)
  have hz : (1+z)*(1+q) = 2 := by
    dsimp [z]
    field_simp
    ring
  have hn : 1+z ≠ 0 := by intro h; rw [h] at hz; norm_num at hz
  refine ⟨z, div_ne_zero hm hp, fun h => hn (by rw [h]; ring), ?_⟩
  apply (div_eq_iff (pow_ne_zero 2 hn)).mpr
  apply mul_right_cancel₀ (pow_ne_zero 2 hp)
  calc
    4*z*(1+q)^2 = 4*((1-q)*(1+q)) := by dsimp [z]; field_simp
    _ = w*2^2 := by linear_combination -4*hq
    _ = w*(1+z)^2*(1+q)^2 := by rw [← hz]; ring

theorem gamma_substitution_im {z : ℂ} (hz : z.im = 0) : (4*z/(1+z)^2).im = 0 := by
  simp [Complex.div_im, Complex.mul_im, Complex.mul_re, pow_two, hz]

/-- Nonzero roots of the descent enumerator transport to roots of the peak enumerator.
The factor four accounts for the two choices of orientation at each unary vertex. -/
theorem descent_roots_of_peak_roots {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (pk : α → ℕ) (D : ℂ → ℂ) (d : ℕ)
    (hidentity : ∀ z : ℂ, z ≠ -1 → D z = z * ((1+z)/2)^d *
      ∑ σ ∈ S, (4*z/(1+z)^2)^(pk σ))
    (hpeak : ∀ w : ℂ, (∑ σ ∈ S, w^(pk σ)) = 0 → w.im = 0) :
    ∀ z : ℂ, D z = 0 → z.im = 0 := by
  intro z hroot
  by_cases h0 : z = 0
  · simp [h0]
  by_cases h1 : z = -1
  · simp [h1]
  have hden : 1 + z ≠ 0 := fun h => h1 (by linear_combination h)
  let w := 4*z/(1+z)^2
  have he : (∑ σ ∈ S, w^(pk σ)) = 0 := by
    rw [hidentity z h1] at hroot
    exact (mul_eq_zero.mp hroot).resolve_left
      (mul_ne_zero h0 (pow_ne_zero _ (div_ne_zero hden (by norm_num))))
  have him := hpeak w he
  have hsign := enumerator_real_root_nonpos S hS pk him he
  have hw : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [him])
  apply gamma_preimage_real (r := w.re / 4) (by linarith) h1
  push_cast
  rw [← hw]
  dsimp [w]
  ring

/-- The extra root at zero and the possible root at minus one cause no exceptions
to the equivalence of real-rootedness of the descent and peak enumerators. -/
theorem descent_roots_iff_peak_roots {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (pk : α → ℕ) (D : ℂ → ℂ) (d : ℕ)
    (hidentity : ∀ z : ℂ, z ≠ -1 → D z = z * ((1+z)/2)^d *
      ∑ σ ∈ S, (4*z/(1+z)^2)^(pk σ)) :
    (∀ z : ℂ, D z = 0 → z.im = 0) ↔
      (∀ w : ℂ, (∑ σ ∈ S, w^(pk σ)) = 0 → w.im = 0) := by
  refine ⟨?_, descent_roots_of_peak_roots S hS pk D d hidentity⟩
  intro hD w hw
  by_cases h0 : w = 0
  · simp [h0]
  obtain ⟨z, _, h1, hz⟩ := gamma_substitution_surjective h0
  have he : D z = 0 := by rw [hidentity z h1, hz, hw, mul_zero]
  rw [← hz]
  exact gamma_substitution_im (hD z he)

/-- Binary-tree orbit identity specialized to the project's definitions, with the
original extra factor of x. See Defant, arXiv:2611.13479, Proposition 3.1 and §9.1. -/
def H1 : Prop := ∀ (n : ℕ) (π : Equiv.Perm (Fin n)),
  let S := univ.filter fun σ : Equiv.Perm (Fin n) => stackSort n (word σ) = word π
  let pk := fun σ : Equiv.Perm (Fin n) =>
    ((range (n-2)).filter fun i => (word σ).getD i 0 < (word σ).getD (i+1) 0 ∧
      (word σ).getD (i+2) 0 < (word σ).getD (i+1) 0).card
  ∀ z : ℂ, z ≠ -1 → aeval z (fertPoly n π) =
    z * ((1+z)/2)^(n-1) * ∑ σ ∈ S, (4*z/(1+z)^2)^(pk σ)

/-- Spectral question only for fibers containing nonadjacent peak counts. -/
def H2 : Prop := ∀ (n : ℕ) (π : Equiv.Perm (Fin n)),
  let S := univ.filter fun σ : Equiv.Perm (Fin n) => stackSort n (word σ) = word π
  let pk := fun σ : Equiv.Perm (Fin n) =>
    ((range (n-2)).filter fun i => (word σ).getD i 0 < (word σ).getD (i+1) 0 ∧
      (word σ).getD (i+2) 0 < (word σ).getD (i+1) 0).card
  (∃ σ ∈ S, ∃ τ ∈ S, pk σ + 2 ≤ pk τ) →
  ∀ w : ℂ, (∑ σ ∈ S, w^(pk σ)) = 0 → w.im = 0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2102_11836.main := by
  classical
  intro identity broad n π hn
  let S := univ.filter fun σ : Equiv.Perm (Fin n) => stackSort n (word σ) = word π
  let pk := fun σ : Equiv.Perm (Fin n) =>
    ((range (n-2)).filter fun i => (word σ).getD i 0 < (word σ).getD (i+1) 0 ∧
      (word σ).getD (i+2) 0 < (word σ).getD (i+1) 0).card
  have hS : S.Nonempty := by
    by_contra he
    have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    apply hn
    change (∑ σ ∈ S, (X : ℝ[X])^(des σ+1)) = 0
    rw [hempty, Finset.sum_empty]
  apply descent_roots_of_peak_roots S hS pk _ (n-1) (identity n π)
  intro w hw
  by_cases hb : ∃ σ ∈ S, ∃ τ ∈ S, pk σ + 2 ≤ pk τ
  · exact broad n π hb w hw
  obtain ⟨σ, hσ, hmin⟩ := S.exists_min_image pk hS
  apply (enumerator_adjacent_roots S hS pk (pk σ) ?_ hw).1
  intro τ hτ
  have hle := hmin τ hτ
  have hlt : ¬ pk σ + 2 ≤ pk τ := fun h => hb ⟨σ, hσ, τ, hτ, h⟩
  omega

end OMA.R_arxiv_2102_11836_R1
