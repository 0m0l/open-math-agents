import OMAStatements.S_mo_505906

open OMA.S_mo_505906
open Real Complex Finset intervalIntegral
open scoped ComplexConjugate

namespace OMA.P_mo_505906

theorem inside (m : ℕ) (he : Even m) (hm : 2 ≤ m) {a b c d : ℤ}
    (hc : a < c) (hc' : c < b) (hd : a < d) (hd' : d < b)
    (hs : a + b = c + d) : c ^ m + d ^ m < a ^ m + b ^ m := by
  have h : StrictConvexOn ℝ Set.univ (fun x : ℝ => x ^ m) :=
    he.strictConvexOn_pow (by omega)
  let A : ℝ := a
  let B : ℝ := b
  let C : ℝ := c
  let D : ℝ := d
  have hAC : A < C := by dsimp [A,B,C,D]; exact_mod_cast hc
  have hCB : C < B := by dsimp [A,B,C,D]; exact_mod_cast hc'
  have hAD : A < D := by dsimp [A,B,C,D]; exact_mod_cast hd
  have hDB : D < B := by dsimp [A,B,C,D]; exact_mod_cast hd'
  have hAB : A < B := hAC.trans hCB
  have hS : A + B = C + D := by dsimp [A,B,C,D]; exact_mod_cast hs
  let u := (B-C)/(B-A)
  let v := (C-A)/(B-A)
  have hu : 0 < u := div_pos (by linarith) (by linarith)
  have hv : 0 < v := div_pos (by linarith) (by linarith)
  have huv : u + v = 1 := by dsimp [u,v]; field_simp [sub_ne_zero.mpr hAB.ne.symm] <;> ring
  have hC : u*A + v*B = C := by dsimp [u,v]; field_simp [sub_ne_zero.mpr hAB.ne.symm] <;> ring
  have hD : v*A + u*B = D := by rw [← sub_eq_of_eq_add (show A+B = D+C by linarith)]; dsimp [u,v]; field_simp [sub_ne_zero.mpr hAB.ne.symm] <;> ring
  have hc1 := h.2 (Set.mem_univ A) (Set.mem_univ B) hAB.ne hu hv huv
  have hd1 := h.2 (Set.mem_univ A) (Set.mem_univ B) hAB.ne hv hu (by linarith)
  simp only [smul_eq_mul, hC, hD] at hc1 hd1
  have hr : C ^ m + D ^ m < A ^ m + B ^ m := by
    calc C ^ m + D ^ m < (u*A^m+v*B^m)+(v*A^m+u*B^m) := add_lt_add hc1 hd1
    _ = (u+v)*(A^m+B^m) := by ring
    _ = _ := by rw [huv, one_mul]
  dsimp [A,B,C,D] at hr
  exact_mod_cast hr

theorem resonance (m : ℕ) (he : Even m) (hm : 2 ≤ m) {a b c d : ℤ}
    (hs : a+b=c+d) (hp : a^m+b^m=c^m+d^m) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  by_contra hn
  have h : (a<c ∧ c<b ∧ a<d ∧ d<b) ∨ (b<c ∧ c<a ∧ b<d ∧ d<a) ∨
    (c<a ∧ a<d ∧ c<b ∧ b<d) ∨ (d<a ∧ a<c ∧ d<b ∧ b<c) := by omega
  rcases h with h | h | h | h
  · have := inside m he hm h.1 h.2.1 h.2.2.1 h.2.2.2 hs
    omega
  · have := inside m he hm h.1 h.2.1 h.2.2.1 h.2.2.2 (show b+a=c+d by omega)
    omega
  · have := inside m he hm h.1 h.2.1 h.2.2.1 h.2.2.2 hs.symm
    omega
  · have := inside m he hm h.1 h.2.1 h.2.2.1 h.2.2.2 (show d+c=a+b by omega)
    omega

noncomputable def E (k : ℤ) (x : ℝ) : ℂ := Complex.exp ((k : ℂ) * I * (x : ℂ))

theorem E_add (k l : ℤ) (x : ℝ) : E k x * E l x = E (k+l) x := by
  rw [E, E, E, ← Complex.exp_add]
  push_cast
  ring_nf

theorem E_conj (k : ℤ) (x : ℝ) : conj (E k x) = E (-k) x := by
  rw [E, ← Complex.exp_conj, E]
  simp

theorem E_int (k : ℤ) : (∫ x in (0:ℝ)..2*π, E k x) =
    if k=0 then (2*π : ℂ) else 0 := by
  by_cases hk : k=0
  · simp [hk, E, intervalIntegral.integral_const, Complex.real_smul]
  · rw [if_neg hk]
    unfold E
    rw [integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero)]
    have h : (k:ℂ)*I*(↑(2*π:ℝ):ℂ) = (k:ℂ)*(2*π*I) := by push_cast; ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
    simp

theorem integral_re_E (z : ℂ) (k : ℤ) :
    (∫ t in (0:ℝ)..2*π, (z * E k t).re) =
      (z * (if k=0 then (2*π:ℂ) else 0)).re := by
  change (∫ t in (0:ℝ)..2*π, Complex.reCLM (z * E k t)) =
    Complex.reCLM (z * (if k=0 then (2*π:ℂ) else 0))
  rw [Complex.reCLM.intervalIntegral_comp_comm (by
    apply Continuous.intervalIntegrable
    unfold E
    fun_prop), intervalIntegral.integral_const_mul, E_int]

theorem term_inner (z : ℂ) (k l : ℤ) (x : ℝ) :
    (∫ t in (0:ℝ)..2*π, (z * E k x * E l t).re) =
      (z * E k x * (if l=0 then (2*π:ℂ) else 0)).re :=
  integral_re_E (z * E k x) l

theorem term_integral (z : ℂ) (k l : ℤ) :
    (∫ x in (0:ℝ)..2*π, ∫ t in (0:ℝ)..2*π, (z * E k x * E l t).re) =
    if k=0 ∧ l=0 then (2*π)^2 * z.re else 0 := by
  simp_rw [term_inner]
  by_cases hl : l=0
  · simp only [hl, if_true, and_true]
    have h' (x : ℝ) : z * E k x * (2*π:ℂ) = (z*(2*π:ℂ))*E k x := by ring
    simp_rw [h']
    rw [integral_re_E]
    split <;> simp [Complex.mul_re, pow_two] <;> ring
  · simp [hl]

def K (p : ℤ × ℤ) : ℤ := p.1+p.2
def L (m : ℕ) (p : ℤ × ℤ) : ℤ := p.1^m+p.2^m
def W (a : ℤ → ℂ) (p : ℤ × ℤ) : ℂ := a p.1*a p.2

theorem expansion (m : ℕ) (he : Even m) (S : Finset ℤ) (a : ℤ → ℂ) (x t : ℝ) :
    ‖∑ n ∈ S, a n * Complex.exp (I * ((n : ℂ) * (x : ℂ)
      + ((|n| ^ m : ℤ) : ℂ) * (t : ℂ)))‖ ^ 4 =
    ∑ p ∈ (S ×ˢ S), ∑ q ∈ (S ×ˢ S),
      (W a p * conj (W a q) * E (K p-K q) x * E (L m p-L m q) t).re := by
  let f := fun n : ℤ => a n * E n x * E (n^m) t
  have hf (n : ℤ) : a n * Complex.exp (I * ((n : ℂ) * (x : ℂ)
      + ((|n| ^ m : ℤ) : ℂ) * (t : ℂ))) = f n := by
    rw [he.pow_abs]
    unfold f E
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [hf]
  have hs : (∑ n ∈ S, f n)^2 = ∑ p ∈ (S ×ˢ S), W a p * E (K p) x * E (L m p) t := by
    rw [pow_two, Finset.sum_mul, Finset.sum_product]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [f, W, K, L]
    rw [← E_add, ← E_add]
    ring
  have hnorm : ‖∑ n ∈ S, f n‖^4 = (((∑ n ∈ S, f n)^2) * conj ((∑ n ∈ S, f n)^2)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_pow]
    ring
  rw [hnorm, hs, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_mul, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  simp_rw [E_conj, sub_eq_add_neg, ← E_add]
  congr 1
  ring

end OMA.P_mo_505906
open OMA.P_mo_505906

theorem OMA.solution : type_of% @OMA.S_mo_505906.main := by
  classical
  intro m he hm S a
  simp_rw [expansion m he S a]
  let P := (S ×ˢ S)
  change (∫ x in (0:ℝ)..2*π, ∫ t in (0:ℝ)..2*π, ∑ p ∈ P, ∑ q ∈ P,
      (W a p * conj (W a q) * E (K p-K q) x * E (L m p-L m q) t).re) ≤ _
  have hinner (x : ℝ) : (∫ t in (0:ℝ)..2*π, ∑ p ∈ P, ∑ q ∈ P,
      (W a p * conj (W a q) * E (K p-K q) x * E (L m p-L m q) t).re) =
      ∑ p ∈ P, ∑ q ∈ P, (W a p * conj (W a q) * E (K p-K q) x *
        (if L m p-L m q=0 then (2*π:ℂ) else 0)).re := by
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro p hp
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro q hq
        exact term_inner (W a p * conj (W a q)) (K p-K q) (L m p-L m q) x
      · intro q hq
        apply Continuous.intervalIntegrable
        unfold E
        fun_prop
    · intro p hp
      apply Continuous.intervalIntegrable
      unfold E
      fun_prop
  rw [show (∫ x in (0:ℝ)..2*π, ∫ t in (0:ℝ)..2*π, ∑ p ∈ P, ∑ q ∈ P,
    (W a p * conj (W a q) * E (K p-K q) x * E (L m p-L m q) t).re) =
    ∑ p ∈ P, ∑ q ∈ P, if K p-K q=0 ∧ L m p-L m q=0 then
      (2*π)^2 * (W a p * conj (W a q)).re else 0 by
    simp_rw [hinner]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro p hp
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro q hq
        rw [← term_integral]
        congr 1
        funext x
        exact (term_inner (W a p * conj (W a q)) (K p-K q) (L m p-L m q) x).symm
      · intro q hq
        apply Continuous.intervalIntegrable
        unfold E
        fun_prop
    · intro p hp
      apply Continuous.intervalIntegrable
      unfold E
      fun_prop]
  have hbound (p : ℤ × ℤ) : (∑ q ∈ P, if K p-K q=0 ∧ L m p-L m q=0 then
      (2*π)^2 * (W a p * conj (W a q)).re else 0) ≤
      2 * ((2*π)^2 * ‖W a p‖^2) := by
    calc
      _ ≤ ∑ q ∈ P, ((if q=p then (2*π)^2*‖W a p‖^2 else 0) +
          (if q=p.swap then (2*π)^2*‖W a p‖^2 else 0)) := by
        apply Finset.sum_le_sum
        intro q hq
        by_cases h : K p-K q=0 ∧ L m p-L m q=0
        · rw [if_pos h]
          have hr := resonance m he hm (a := p.1) (b := p.2) (c := q.1) (d := q.2)
            (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2)
          have hq' : q=p ∨ q=p.swap := by
            rcases hr with ⟨h3,h4⟩ | ⟨h3,h4⟩
            · exact Or.inl (Prod.ext h3.symm h4.symm)
            · exact Or.inr (Prod.ext h4.symm h3.symm)
          have hw : W a q = W a p := by
            rcases hq' with hq' | hq'
            · rw [hq']
            · rw [hq']; simp [W, mul_comm]
          rw [hw, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
          have hn : 0 ≤ (2*π)^2*‖W a p‖^2 := by positivity
          rcases hq' with hq' | hq'
          · rw [if_pos hq']; split_ifs <;> linarith
          · rw [if_pos hq']; split_ifs <;> linarith
        · rw [if_neg h]
          split_ifs <;> positivity
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq']
        have hn : 0 ≤ (2*π)^2*‖W a p‖^2 := by positivity
        split_ifs <;> linarith
  calc
    _ ≤ ∑ p ∈ P, 2 * ((2*π)^2 * ‖W a p‖^2) := Finset.sum_le_sum fun p _ => hbound p
    _ = _ := by
      calc
        _ = ∑ p ∈ P, (2*(2*π)^2) * (‖a p.1‖^2 * ‖a p.2‖^2) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [W, norm_mul, mul_pow]
          ring
        _ = _ := by
          rw [← Finset.mul_sum]
          dsimp [P]
          rw [Finset.sum_product]
          change 2*(2*π)^2*(∑ x ∈ S, ∑ y ∈ S, ‖a x‖^2*‖a y‖^2) = _
          rw [← Finset.sum_mul_sum]
          ring
