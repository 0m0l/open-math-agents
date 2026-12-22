import OMAStatements.S_mo_488591
import Mathlib

-- Credit: @pankajarm
-- Proof: Parts 1 and 3 via a coercivity bound and the pair v, -v. Part 2 via an
-- Eratosthenes-type upper bound sieve modulo the product of good primes up to log(x)/4,
-- with point counts of the quadric over F_p from quadratic character sums, and the
-- elementary Euler-product bound for the product of (1 - 1/p).

open Finset Matrix

namespace X302A

section FF
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma card_quad_roots (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) (b c : F) :
    ((univ.filter (fun t : F => a*t^2 + b*t + c = 0)).card : ℤ)
      = quadraticChar F (b^2 - 4*a*c) + 1 := by
  rw [← quadraticChar_card_sqrts hF]
  have h2 : (2:F) ≠ 0 := Ring.two_ne_zero hF
  have h2a : (2:F) * a ≠ 0 := mul_ne_zero h2 ha
  congr 1
  rw [Set.toFinset_ofPred]
  apply Finset.card_bij (fun t _ => 2*a*t + b)
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    linear_combination 4*a*ht
  · intro t1 _ t2 _ h
    have : 2*a*t1 = 2*a*t2 := by linear_combination h
    exact mul_left_cancel₀ h2a this
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    refine ⟨(s - b)/(2*a), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      have h4 : (4:F) * a ≠ 0 := by
        have : (4:F) = 2*2 := by norm_num
        rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) ha
      apply mul_left_cancel₀ h4
      field_simp
      linear_combination (4:F) * hs
    · field_simp; ring

lemma card_prod_eq (d : F) (hd : d ≠ 0) :
    (univ.filter (fun x : F × F => x.1 * x.2 = d)).card = Fintype.card F - 1 := by
  have : (univ.filter (fun x : F × F => x.1 * x.2 = d)).card
      = (univ.filter (fun e : F => e ≠ 0)).card := by
    symm
    apply Finset.card_bij (fun e _ => (e, d / e))
    · intro e he
      simp only [mem_filter, mem_univ, true_and] at he ⊢
      field_simp
    · intro e1 _ e2 _ h
      exact (Prod.mk.inj h).1
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      have h1 : x.1 ≠ 0 := by
        intro h; rw [h, zero_mul] at hx; exact hd hx.symm
      refine ⟨x.1, by simp [h1], ?_⟩
      ext
      · rfl
      · simp only; field_simp; exact hx.symm
  rw [this, filter_ne' univ (0:F), card_erase_of_mem (mem_univ _), card_univ]

lemma sum_char_sq_sub (hF : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) :
    ∑ s : F, quadraticChar F (s^2 - d) = -1 := by
  have h2 : (2:F) ≠ 0 := Ring.two_ne_zero hF
  have key : ∀ s : F, quadraticChar F (s^2 - d)
      = ((univ.filter (fun u : F => u^2 = s^2 - d)).card : ℤ) - 1 := by
    intro s
    have := quadraticChar_card_sqrts hF (s^2 - d)
    rw [Set.toFinset_ofPred] at this
    omega
  simp_rw [key]
  rw [Finset.sum_sub_distrib]
  have hsum : ∑ s : F, ((univ.filter (fun u : F => u^2 = s^2 - d)).card : ℤ)
      = ((univ.filter (fun x : F × F => x.2^2 = x.1^2 - d)).card : ℤ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  rw [hsum]
  have hbij : (univ.filter (fun x : F × F => x.2^2 = x.1^2 - d)).card
      = (univ.filter (fun x : F × F => x.1 * x.2 = d)).card := by
    apply Finset.card_bij (fun x _ => (x.1 - x.2, x.1 + x.2))
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      linear_combination -hx
    · intro x _ y _ h
      have e1 := (Prod.mk.inj h).1
      have e2 := (Prod.mk.inj h).2
      have h1 : 2 * x.1 = 2 * y.1 := by linear_combination e1 + e2
      have h1' := mul_left_cancel₀ h2 h1
      have h3 : x.2 = y.2 := by linear_combination e2 - h1'
      exact Prod.ext h1' h3
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      refine ⟨((y.1 + y.2)/2, (y.2 - y.1)/2), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        field_simp
        linear_combination (-4:F) * hy
      · ext <;> simp <;> field_simp <;> ring
  rw [hbij, card_prod_eq d hd]
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  simp [Finset.card_univ]
  omega

/-- the character sum of a quadratic polynomial with nonzero discriminant -/
lemma sum_char_quad (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) (b c : F)
    (hdisc : b^2 - 4*a*c ≠ 0) :
    ∑ t : F, quadraticChar F (a*t^2 + b*t + c) = - quadraticChar F a := by
  have h2 : (2:F) ≠ 0 := Ring.two_ne_zero hF
  have h2a : (2:F) * a ≠ 0 := mul_ne_zero h2 ha
  set χ := quadraticChar F
  have hχa : χ a * χ a = 1 := by
    rw [← map_mul, ← sq]; exact quadraticChar_sq_one' ha
  have h4 : χ (4*a) = χ a := by
    rw [map_mul]
    have : (4:F) = 2^2 := by norm_num
    rw [this, quadraticChar_sq_one' h2, one_mul]
  have hpt : ∀ t : F, χ (a*t^2 + b*t + c) = χ a * χ ((2*a*t+b)^2 - (b^2 - 4*a*c)) := by
    intro t
    have : (2*a*t+b)^2 - (b^2 - 4*a*c) = (4*a) * (a*t^2 + b*t + c) := by ring
    rw [this, map_mul, h4, ← mul_assoc, hχa, one_mul]
  simp_rw [hpt]
  rw [← Finset.mul_sum]
  have hre : ∑ t : F, χ ((2*a*t+b)^2 - (b^2 - 4*a*c)) = ∑ s : F, χ (s^2 - (b^2 - 4*a*c)) := by
    apply Fintype.sum_bijective (fun t => 2*a*t + b)
    · constructor
      · intro t1 t2 h
        have : 2*a*t1 = 2*a*t2 := by simpa using h
        exact mul_left_cancel₀ h2a this
      · intro s; exact ⟨(s-b)/(2*a), by field_simp; ring⟩
    · intro t; rfl
  rw [hre, sum_char_sq_sub hF hdisc]
  ring


lemma char_ge (x : F) : -1 ≤ quadraticChar F x := by
  by_cases hx : x = 0
  · simp [hx]
  · rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> norm_num

lemma char_le (x : F) : quadraticChar F x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> norm_num

lemma sum_char_quad_ge (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) (b c : F) :
    -1 - (Fintype.card F : ℤ) * (if b^2 - 4*a*c = 0 then 1 else 0)
      ≤ ∑ t : F, quadraticChar F (a*t^2 + b*t + c) := by
  by_cases hd : b^2 - 4*a*c = 0
  · simp only [hd, if_true, mul_one]
    have : ∑ t : F, (-1 : ℤ) ≤ ∑ t : F, quadraticChar F (a*t^2 + b*t + c) :=
      Finset.sum_le_sum (fun t _ => char_ge _)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg_one] at this
    linarith
  · rw [sum_char_quad hF ha b c hd]
    simp only [hd, if_false, mul_zero, sub_zero]
    linarith [char_le (F := F) a]

lemma card_quad_roots_le (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) (b c : F) :
    (univ.filter (fun t : F => a*t^2 + b*t + c = 0)).card ≤ 2 := by
  have h := card_quad_roots hF ha b c
  have := char_le (F := F) (b^2 - 4*a*c)
  omega

end FF

section Poly
variable {R : Type*} [CommRing R]

def sv (c : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) : R := c i j + c j i
def linq (c : Matrix (Fin 4) (Fin 4) R) (v1 v2 v3 : R) : R :=
  sv c 0 1 * v1 + sv c 0 2 * v2 + sv c 0 3 * v3
def restq (c : Matrix (Fin 4) (Fin 4) R) (v1 v2 v3 : R) : R :=
  c 1 1 * v1^2 + c 2 2 * v2^2 + c 3 3 * v3^2 + sv c 1 2 * v1 * v2 + sv c 1 3 * v1 * v3
    + sv c 2 3 * v2 * v3
def Dq (c : Matrix (Fin 4) (Fin 4) R) (v1 v2 v3 : R) : R :=
  linq c v1 v2 v3 ^ 2 - 4 * c 0 0 * restq c v1 v2 v3
def alphaq (c : Matrix (Fin 4) (Fin 4) R) : R := sv c 0 1 ^ 2 - 4 * c 0 0 * c 1 1
def betaq (c : Matrix (Fin 4) (Fin 4) R) (v2 v3 : R) : R :=
  2 * sv c 0 1 * (sv c 0 2 * v2 + sv c 0 3 * v3) - 4 * c 0 0 * (sv c 1 2 * v2 + sv c 1 3 * v3)
def gammaq (c : Matrix (Fin 4) (Fin 4) R) (v2 v3 : R) : R :=
  (sv c 0 2 * v2 + sv c 0 3 * v3)^2 - 4 * c 0 0 * (c 2 2 * v2^2 + c 3 3 * v3^2 + sv c 2 3 * v2 * v3)
def eA (c : Matrix (Fin 4) (Fin 4) R) : R :=
  (2 * sv c 0 1 * sv c 0 2 - 4 * c 0 0 * sv c 1 2)^2
    - 4 * alphaq c * (sv c 0 2 ^ 2 - 4 * c 0 0 * c 2 2)
def eB (c : Matrix (Fin 4) (Fin 4) R) : R :=
  2 * (2 * sv c 0 1 * sv c 0 2 - 4 * c 0 0 * sv c 1 2) * (2 * sv c 0 1 * sv c 0 3 - 4 * c 0 0 * sv c 1 3)
    - 4 * alphaq c * (2 * sv c 0 2 * sv c 0 3 - 4 * c 0 0 * sv c 2 3)
def eC (c : Matrix (Fin 4) (Fin 4) R) : R :=
  (2 * sv c 0 1 * sv c 0 3 - 4 * c 0 0 * sv c 1 3)^2
    - 4 * alphaq c * (sv c 0 3 ^ 2 - 4 * c 0 0 * c 3 3)

lemma form_expand (c : Matrix (Fin 4) (Fin 4) R) (v : Fin 4 → R) :
    v ⬝ᵥ c *ᵥ v = c 0 0 * (v 0)^2 + linq c (v 1) (v 2) (v 3) * v 0 + restq c (v 1) (v 2) (v 3) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, linq, restq, sv]
  ring

lemma Dq_expand (c : Matrix (Fin 4) (Fin 4) R) (v1 v2 v3 : R) :
    Dq c v1 v2 v3 = alphaq c * v1^2 + betaq c v2 v3 * v1 + gammaq c v2 v3 := by
  simp only [Dq, alphaq, betaq, gammaq, linq, restq, sv]
  ring

lemma E_expand (c : Matrix (Fin 4) (Fin 4) R) (v2 v3 : R) :
    betaq c v2 v3 ^ 2 - 4 * alphaq c * gammaq c v2 v3 = eA c * v2^2 + (eB c * v3) * v2 + eC c * v3^2 := by
  simp only [eA, eB, eC, betaq, gammaq]
  ring

end Poly

section Count
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def e4 : (F × F × F × F) ≃ (Fin 4 → F) where
  toFun x := ![x.1, x.2.1, x.2.2.1, x.2.2.2]
  invFun v := (v 0, v 1, v 2, v 3)
  left_inv x := rfl
  right_inv v := by ext i; fin_cases i <;> rfl

lemma zeros_ge (hF : ringChar F ≠ 2) (c : Matrix (Fin 4) (Fin 4) F) (h0 : c 0 0 ≠ 0)
    (hα : alphaq c ≠ 0) (he : eA c ≠ 0) :
    (Fintype.card F : ℤ)^3 - 3 * (Fintype.card F : ℤ)^2
      ≤ ((univ.filter (fun v : Fin 4 → F => v ⬝ᵥ c *ᵥ v = 0)).card : ℤ) := by
  set q : ℤ := (Fintype.card F : ℤ) with hq
  have hN : ((univ.filter (fun v : Fin 4 → F => v ⬝ᵥ c *ᵥ v = 0)).card : ℤ)
      = ∑ y : F × F × F, ((univ.filter (fun t : F =>
          c 0 0 * t^2 + linq c y.1 y.2.1 y.2.2 * t + restq c y.1 y.2.1 y.2.2 = 0)).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    rw [← Equiv.sum_comp e4]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [form_expand]
    rfl
  have hinner : ∀ y : F × F × F, ((univ.filter (fun t : F =>
          c 0 0 * t^2 + linq c y.1 y.2.1 y.2.2 * t + restq c y.1 y.2.1 y.2.2 = 0)).card : ℤ)
        = quadraticChar F (Dq c y.1 y.2.1 y.2.2) + 1 := by
    intro y
    rw [card_quad_roots hF h0]
    rfl
  simp_rw [hinner] at hN
  rw [Finset.sum_add_distrib] at hN
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, mul_one] at hN
  have hS : ∑ y : F × F × F, quadraticChar F (Dq c y.1 y.2.1 y.2.2)
      = ∑ z : F × F, ∑ t : F, quadraticChar F (alphaq c * t^2 + betaq c z.1 z.2 * t + gammaq c z.1 z.2) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro t _
    rw [Dq_expand]
  have hlow : ∀ z : F × F, -1 - q * (if betaq c z.1 z.2 ^ 2 - 4 * alphaq c * gammaq c z.1 z.2 = 0 then 1 else 0)
      ≤ ∑ t : F, quadraticChar F (alphaq c * t^2 + betaq c z.1 z.2 * t + gammaq c z.1 z.2) :=
    fun z => sum_char_quad_ge hF hα _ _
  have hsum := Finset.sum_le_sum (fun z (_ : z ∈ (univ : Finset (F × F))) => hlow z)
  rw [← hS] at hsum
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hcnt : (∑ z : F × F, (if betaq c z.1 z.2 ^ 2 - 4 * alphaq c * gammaq c z.1 z.2 = 0 then (1:ℤ) else 0))
      ≤ 2 * q := by
    simp_rw [E_expand]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have : ∀ v3 : F, (∑ v2 : F, (if eA c * v2^2 + (eB c * v3) * v2 + eC c * v3^2 = 0 then (1:ℤ) else 0)) ≤ 2 := by
      intro v3
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_quad_roots_le hF he _ _
    calc _ ≤ ∑ v3 : F, (2:ℤ) := Finset.sum_le_sum (fun v3 _ => this v3)
      _ = 2 * q := by simp [hq]; ring
  have hq0 : 0 ≤ q := by positivity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul] at hsum
  rw [hN]
  push_cast at hsum ⊢
  rw [← hq] at hsum ⊢
  nlinarith

end Count

section Euler

lemma log_le_prod_inv (z : ℕ) :
    Real.log ((z:ℝ)+1) ≤ ∏ p ∈ Nat.primesBelow (z+1), (1 - (p:ℝ)⁻¹)⁻¹ := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n:ℝ)⁻¹, map_one' := by simp,
      map_mul' := by intro a b; simp; ring }
  have h : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, norm_inv, Real.norm_natCast]
    exact inv_lt_one_of_one_lt₀ h1
  obtain ⟨_, hh⟩ :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric h (z+1)
  have hlog := log_add_one_le_harmonic z
  rw [harmonic_eq_sum_Icc] at hlog
  push_cast at hlog
  let s : Finset (Nat.smoothNumbers (z+1)) := (Icc 1 z).subtype (· ∈ Nat.smoothNumbers (z+1))
  have hs : ∑ i ∈ s, f i = ∑ i ∈ Icc 1 z, (i:ℝ)⁻¹ := by
    have := Finset.sum_map s (Function.Embedding.subtype _) (fun n => f n)
    simp only [s, Finset.subtype_map] at this
    rw [show (∑ i ∈ (Icc 1 z).subtype (· ∈ Nat.smoothNumbers (z+1)), f ↑i) =
      ∑ x ∈ (Icc 1 z).filter (· ∈ Nat.smoothNumbers (z+1)), f x from this.symm]
    rw [Finset.filter_true_of_mem]
    · rfl
    · intro n hn
      rw [Finset.mem_Icc] at hn
      exact Nat.mem_smoothNumbers_of_lt (by omega) (by omega)
  have hle := sum_le_hasSum s (fun i _ => by simp [f]) hh
  rw [hs] at hle
  calc Real.log ((z:ℝ)+1) ≤ ∑ i ∈ Icc 1 z, (i:ℝ)⁻¹ := by exact_mod_cast hlog
    _ ≤ _ := hle

lemma sum_inv_sq_le (N : ℕ) : ∑ n ∈ range (N+1), 1/((n:ℝ))^2 ≤ 2 - 2/((N:ℝ)+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hN : (0:ℝ) < (N:ℝ) + 1 := by positivity
    have key : 1/(((N+1:ℕ):ℝ))^2 ≤ 2/((N:ℝ)+1) - 2/(((N+1:ℕ):ℝ)+1) := by
      push_cast
      rw [div_sub_div _ _ hN.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at key ⊢
    linarith

lemma prod_bound (z : ℕ) (Bad : Finset ℕ) (hBad : ∀ p ∈ Bad, p.Prime)
    (h5 : ∀ p ∈ (Nat.primesBelow (z+1)).filter (fun p => p ∉ Bad), 5 ≤ p)
    (hlog : 0 < Real.log ((z:ℝ)+1)) :
    ∏ p ∈ (Nat.primesBelow (z+1)).filter (fun p => p ∉ Bad), (1 - 1/(p:ℝ) + 3/(p:ℝ)^2)
      ≤ Real.exp 8 * (∏ p ∈ Bad, (1 - 1/(p:ℝ)))⁻¹ / Real.log ((z:ℝ)+1) := by
  set Q := Nat.primesBelow (z+1) with hQ
  set P := Q.filter (fun p => p ∉ Bad) with hP
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => (Nat.mem_primesBelow.mp hp).2
  have hfac_nn : ∀ p : ℕ, 2 ≤ p → 0 < 1 - 1/(p:ℝ) ∧ 1 - 1/(p:ℝ) ≤ 1 := by
    intro p hp
    have : (2:ℝ) ≤ p := by exact_mod_cast hp
    constructor
    · rw [sub_pos, div_lt_one (by linarith)]; linarith
    · have : 0 ≤ 1/(p:ℝ) := by positivity
      linarith
  -- step 1
  have h1 : ∏ p ∈ P, (1 - 1/(p:ℝ) + 3/(p:ℝ)^2)
      ≤ ∏ p ∈ P, ((1 - 1/(p:ℝ)) * (1 + 4/(p:ℝ)^2)) := by
    apply Finset.prod_le_prod
    · intro p hp
      have : (5:ℝ) ≤ p := by exact_mod_cast h5 p hp
      have h0 : 1/(p:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have : 0 ≤ 3/(p:ℝ)^2 := by positivity
      linarith
    · intro p hp
      have : (5:ℝ) ≤ p := by exact_mod_cast h5 p hp
      have hp0 : (0:ℝ) < p := by linarith
      rw [show (1 - 1/(p:ℝ)) * (1 + 4/(p:ℝ)^2) = 1 - 1/(p:ℝ) + 3/(p:ℝ)^2 + (p - 4)/(p:ℝ)^3 by
        field_simp; ring]
      have : 0 ≤ ((p:ℝ) - 4)/(p:ℝ)^3 := by apply div_nonneg <;> [linarith; positivity]
      linarith
  rw [Finset.prod_mul_distrib] at h1
  -- step 2
  have h2 : ∏ p ∈ P, (1 + 4/(p:ℝ)^2) ≤ Real.exp 8 := by
    calc ∏ p ∈ P, (1 + 4/(p:ℝ)^2) ≤ ∏ p ∈ P, Real.exp (4/(p:ℝ)^2) := by
          apply Finset.prod_le_prod
          · intro p _; positivity
          · intro p _
            have := Real.add_one_le_exp (4/(p:ℝ)^2)
            linarith
      _ = Real.exp (∑ p ∈ P, 4/(p:ℝ)^2) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 8 := by
          apply Real.exp_le_exp.mpr
          have hsub : P ⊆ range (z+1) := by
            intro p hp
            have := (Finset.mem_filter.mp hp).1
            exact (Nat.mem_primesBelow.mp this).1 |> Finset.mem_range.mpr
          have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1/((n:ℝ))^2) hsub
            (fun i _ _ => by positivity)
          have h3 := sum_inv_sq_le z
          have h4 : (0:ℝ) ≤ 2/((z:ℝ)+1) := by positivity
          have : ∑ p ∈ P, 4/(p:ℝ)^2 = 4 * ∑ p ∈ P, 1/(p:ℝ)^2 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
          linarith
  -- step 3
  have hQpos : 0 < ∏ p ∈ Q, (1 - 1/(p:ℝ)) :=
    Finset.prod_pos (fun p hp => (hfac_nn p (hQp p hp).two_le).1)
  have h3 : ∏ p ∈ Q, (1 - 1/(p:ℝ)) ≤ 1 / Real.log ((z:ℝ)+1) := by
    have := log_le_prod_inv z
    rw [Finset.prod_inv_distrib] at this
    have e1 : ∏ p ∈ Q, (1 - 1/(p:ℝ)) = ∏ p ∈ Q, (1 - (p:ℝ)⁻¹) := by simp only [one_div]
    rw [e1] at hQpos ⊢
    rw [one_div, le_inv_comm₀ hQpos hlog]
    exact this
  have hsplit := Finset.prod_filter_mul_prod_filter_not Q (fun p => p ∉ Bad)
    (f := fun p => 1 - 1/(p:ℝ))
  set F := Q.filter (fun p => ¬ (p ∉ Bad)) with hF
  have hFsub : F ⊆ Bad := by
    intro p hp; have := (Finset.mem_filter.mp hp).2; simpa using this
  have hBadpos : 0 < ∏ p ∈ Bad, (1 - 1/(p:ℝ)) :=
    Finset.prod_pos (fun p hp => (hfac_nn p (hBad p hp).two_le).1)
  have hFge : ∏ p ∈ Bad, (1 - 1/(p:ℝ)) ≤ ∏ p ∈ F, (1 - 1/(p:ℝ)) := by
    rw [← Finset.prod_sdiff hFsub]
    have hle1 : ∏ p ∈ Bad \ F, (1 - 1/(p:ℝ)) ≤ 1 :=
      Finset.prod_le_one (fun p hp => (hfac_nn p (hBad p (Finset.mem_sdiff.mp hp).1).two_le).1.le)
        (fun p hp => (hfac_nn p (hBad p (Finset.mem_sdiff.mp hp).1).two_le).2)
    have hFnn : 0 ≤ ∏ p ∈ F, (1 - 1/(p:ℝ)) :=
      Finset.prod_nonneg (fun p hp => (hfac_nn p (hBad p (hFsub hp)).two_le).1.le)
    nlinarith
  have hPnn : 0 ≤ ∏ p ∈ P, (1 - 1/(p:ℝ)) :=
    Finset.prod_nonneg (fun p hp => (hfac_nn p (hQp p (Finset.mem_filter.mp hp).1).two_le).1.le)
  have h4 : ∏ p ∈ P, (1 - 1/(p:ℝ)) ≤ (∏ p ∈ Bad, (1 - 1/(p:ℝ)))⁻¹ / Real.log ((z:ℝ)+1) := by
    have e : (∏ p ∈ P, (1 - 1/(p:ℝ))) * (∏ p ∈ F, (1 - 1/(p:ℝ))) = ∏ p ∈ Q, (1 - 1/(p:ℝ)) := hsplit
    have ee : (∏ p ∈ Bad, (1 - 1/(p:ℝ)))⁻¹ / Real.log ((z:ℝ)+1)
        = 1 / ((∏ p ∈ Bad, (1 - 1/(p:ℝ))) * Real.log ((z:ℝ)+1)) := by
      field_simp
    rw [ee, le_div_iff₀ (by positivity)]
    have : (∏ p ∈ P, (1 - 1/(p:ℝ))) * (∏ p ∈ Bad, (1 - 1/(p:ℝ)))
        ≤ ∏ p ∈ Q, (1 - 1/(p:ℝ)) := by rw [← e]; exact mul_le_mul_of_nonneg_left hFge hPnn
    have h3' : (∏ p ∈ Q, (1 - 1/(p:ℝ))) * Real.log ((z:ℝ)+1) ≤ 1 := by
      rw [le_div_iff₀ hlog] at h3; exact h3
    nlinarith
  have h2nn : 0 ≤ ∏ p ∈ P, (1 + 4/(p:ℝ)^2) := Finset.prod_nonneg (fun p _ => by positivity)
  calc _ ≤ _ := h1
    _ ≤ ((∏ p ∈ Bad, (1 - 1/(p:ℝ)))⁻¹ / Real.log ((z:ℝ)+1)) * Real.exp 8 :=
        mul_le_mul h4 h2 h2nn (by positivity)
    _ = _ := by ring

end Euler

section Core
open OMA.S_mo_488591

lemma form_map {S : Type} [CommRing S] (f : ℤ →+* S) (A : Coeff ℤ) (v : Four ℤ) :
    f (form A v) = form (A.map f) (fun i => f (v i)) := by
  simp only [form, dotProduct, Matrix.mulVec, map_sum, map_mul, Matrix.map_apply]

noncomputable def Bx (R : ℕ) : Finset (Fin 4 → ℤ) := Fintype.piFinset (fun _ => Icc (-(R:ℤ)) R)

lemma card_Bx (R : ℕ) : (Bx R).card = (2*R+1)^4 := by
  simp only [Bx, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  omega

lemma exists_lam (A : Coeff ℤ) (hA : positive A) :
    ∃ l : ℝ, 0 < l ∧ ∀ v : Fin 4 → ℝ, ∀ i, l * (v i)^2 ≤ form (A.map (Int.cast : ℤ → ℝ)) v := by
  set c := A.map (Int.cast : ℤ → ℝ) with hc
  set Q := fun v : Fin 4 → ℝ => form c v with hQdef
  have hQ : Q = fun v => c 0 0 * (v 0)^2 + linq c (v 1) (v 2) (v 3) * v 0 + restq c (v 1) (v 2) (v 3) :=
    funext (fun v => form_expand c v)
  have hcont : Continuous Q := by
    rw [hQ]; simp only [linq, restq, sv]; fun_prop
  have hS : IsCompact (Metric.sphere (0 : Fin 4 → ℝ) 1) := isCompact_sphere _ _
  have hne : (Metric.sphere (0 : Fin 4 → ℝ) 1).Nonempty :=
    ⟨fun _ => 1, by simp [pi_norm_const]⟩
  obtain ⟨x0, hx0, hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
  have hx0ne : x0 ≠ 0 := by
    intro h; rw [h] at hx0; simp at hx0
  have hl : 0 < Q x0 := hA x0 hx0ne
  refine ⟨Q x0, hl, ?_⟩
  intro v i
  by_cases hv : v = 0
  · subst hv
    have : form c (0 : Fin 4 → ℝ) = 0 := by simp [form]
    simp [this]
  · have ht : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u := ‖v‖⁻¹ • v with hu
    have hun : u ∈ Metric.sphere (0 : Fin 4 → ℝ) 1 := by
      simp only [mem_sphere_iff_norm, sub_zero, hu, norm_smul, norm_inv, norm_norm]
      field_simp
    have hvu : v = ‖v‖ • u := by
      rw [hu, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    have hhom : Q v = ‖v‖^2 * Q u := by
      have : Q (‖v‖ • u) = ‖v‖^2 * Q u := by
        simp only [hQdef, form, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      rw [← hvu] at this; exact this
    have hmu : Q x0 ≤ Q u := hmin hun
    have hvi : (v i)^2 ≤ ‖v‖^2 := by
      have h1 : |v i| ≤ ‖v‖ := by
        have := norm_le_pi_norm v i
        simpa [Real.norm_eq_abs] using this
      have h2 : (v i)^2 = |v i|^2 := (sq_abs _).symm
      rw [h2]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    show Q x0 * (v i)^2 ≤ Q v
    rw [hhom]
    nlinarith [sq_nonneg (v i), sq_nonneg ‖v‖]

lemma form_cast_real (A : Coeff ℤ) (v : Four ℤ) :
    ((form A v : ℤ) : ℝ) = form (A.map (Int.cast : ℤ → ℝ)) (fun i => (v i : ℝ)) := by
  have := form_map (Int.castRingHom ℝ) A v
  simpa using this

lemma pos_facts (A : Coeff ℤ) (hA : positive A) :
    0 < A 0 0 ∧ alphaq A < 0 ∧ eA A < 0 := by
  set c := A.map (Int.cast : ℤ → ℝ) with hc
  have hQ : ∀ v : Fin 4 → ℝ, v ≠ 0 →
      0 < c 0 0 * (v 0)^2 + linq c (v 1) (v 2) (v 3) * v 0 + restq c (v 1) (v 2) (v 3) := by
    intro v hv
    have := hA v hv
    simp only [form] at this
    rwa [form_expand] at this
  have h00 : (0:ℝ) < c 0 0 := by
    have := hQ ![1, 0, 0, 0] (by intro h; have := congrFun h 0; simp at this)
    simpa [linq, restq] using this
  have hD : ∀ v1 v2 v3 : ℝ, ![v1, v2, v3] ≠ 0 → Dq c v1 v2 v3 < 0 := by
    intro v1 v2 v3 hv
    set t := - linq c v1 v2 v3 / (2 * c 0 0) with ht
    have hne : (![t, v1, v2, v3] : Fin 4 → ℝ) ≠ 0 := by
      intro h
      apply hv
      ext i
      fin_cases i
      · exact congrFun h 1
      · exact congrFun h 2
      · exact congrFun h 3
    have h1 := hQ _ hne
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] at h1
    have key : Dq c v1 v2 v3 = -4 * c 0 0 *
        (c 0 0 * t^2 + linq c v1 v2 v3 * t + restq c v1 v2 v3) := by
      rw [ht]; simp only [Dq]; field_simp; ring
    rw [key]
    have : 0 < 4 * c 0 0 * (c 0 0 * t^2 + linq c v1 v2 v3 * t + restq c v1 v2 v3) := by positivity
    linarith
  have hα : alphaq c < 0 := by
    have h := hD 1 0 0 (by intro h; have := congrFun h 0; simp at this)
    have : alphaq c = Dq c 1 0 0 := by simp only [alphaq, Dq, linq, restq]; ring
    rw [this]; exact h
  have he : eA c < 0 := by
    set t := - betaq c 1 0 / (2 * alphaq c) with ht
    have h := hD t 1 0 (by intro h; have := congrFun h 1; simp at this)
    have hE := E_expand c 1 0
    have key : eA c = -4 * alphaq c * Dq c t 1 0 := by
      rw [Dq_expand]
      have hαne : alphaq c ≠ 0 := hα.ne
      have hE' : eA c = betaq c 1 0 ^ 2 - 4 * alphaq c * gammaq c 1 0 := by
        rw [hE]; ring
      rw [hE', ht]; field_simp; ring
    rw [key]
    nlinarith
  have c00 : c 0 0 = (A 0 0 : ℝ) := by simp [hc]
  have cα : alphaq c = ((alphaq A : ℤ) : ℝ) := by
    simp only [alphaq, sv, hc, Matrix.map_apply]; push_cast; ring
  have ce : eA c = ((eA A : ℤ) : ℝ) := by
    simp only [eA, alphaq, sv, hc, Matrix.map_apply]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (c00 ▸ h00)
  · exact_mod_cast (cα ▸ hα)
  · exact_mod_cast (ce ▸ he)

lemma mem_Bx_of (A : Coeff ℤ) {l : ℝ} (hl : 0 < l)
    (hlam : ∀ v : Fin 4 → ℝ, ∀ i, l * (v i)^2 ≤ form (A.map (Int.cast : ℤ → ℝ)) v)
    (v : Four ℤ) (X : ℝ) (hX : ((form A v : ℤ) : ℝ) ≤ X) : v ∈ Bx ⌊√(X/l)⌋₊ := by
  simp only [Bx, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have h1 := hlam (fun i => (v i : ℝ)) i
  rw [← form_cast_real] at h1
  have h2 : ((v i : ℝ))^2 ≤ X / l := by rw [le_div_iff₀ hl]; linarith
  have h3 : |(v i : ℝ)| ≤ √(X/l) := Real.abs_le_sqrt h2
  have h4 : (v i).natAbs ≤ ⌊√(X/l)⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs]; push_cast; exact h3
  have h5 : |v i| ≤ (⌊√(X/l)⌋₊ : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h4
  exact abs_le.mp h5

noncomputable def Gc (A : Coeff ℤ) (p : ℕ) : ℕ :=
  Nat.card {u : Fin 4 → ZMod p // u ⬝ᵥ (A.map (Int.cast : ℤ → ZMod p)) *ᵥ u ≠ 0}

def Nbad (A : Coeff ℤ) : ℤ := 6 * A 0 0 * alphaq A * eA A

lemma Gc_le (A : Coeff ℤ) (p : ℕ) (hp : p.Prime) (hgood : ¬ (p:ℤ) ∣ Nbad A) :
    (Gc A p : ℤ) ≤ (p:ℤ)^4 - (p:ℤ)^3 + 3*(p:ℤ)^2 := by
  have := Fact.mk hp
  set c := A.map (Int.cast : ℤ → ZMod p) with hc
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    intro h; subst h; apply hgood
    simp only [Nbad]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _) _
  have h0 : c 0 0 ≠ 0 := by
    simp only [hc, Matrix.map_apply]
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h; apply hgood; simp only [Nbad]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left h _) _) _
  have hα : alphaq c ≠ 0 := by
    have : alphaq c = ((alphaq A : ℤ) : ZMod p) := by
      simp only [alphaq, sv, hc, Matrix.map_apply]; push_cast; ring
    rw [this, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h; apply hgood; simp only [Nbad]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h _) _
  have he : eA c ≠ 0 := by
    have : eA c = ((eA A : ℤ) : ZMod p) := by
      simp only [eA, alphaq, sv, hc, Matrix.map_apply]; push_cast; ring
    rw [this, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h; apply hgood; simp only [Nbad]
    exact Dvd.dvd.mul_left h _
  have hz := zeros_ge hF c h0 hα he
  rw [ZMod.card] at hz
  have htot := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin 4 → ZMod p))) (fun v : Fin 4 → ZMod p => v ⬝ᵥ c *ᵥ v = 0)
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at htot
  have hG : Gc A p = (univ.filter (fun v : Fin 4 → ZMod p => ¬ (v ⬝ᵥ c *ᵥ v = 0))).card := by
    simp only [Gc]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hG]
  have : ((univ.filter (fun v : Fin 4 → ZMod p => v ⬝ᵥ c *ᵥ v = 0)).card : ℤ)
      + ((univ.filter (fun v : Fin 4 → ZMod p => ¬ (v ⬝ᵥ c *ᵥ v = 0))).card : ℤ) = (p:ℤ)^4 := by
    exact_mod_cast htot
  linarith

lemma sieve_core (A : Coeff ℤ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (R : ℕ) :
    ((Bx R).filter (fun v => ∀ p ∈ P, ¬ (p:ℤ) ∣ form A v)).card
      ≤ ((2*R+1) / (∏ p ∈ P, p) + 1)^4 * ∏ p ∈ P, Gc A p := by
  set M := ∏ p ∈ P, p with hM
  have hMpos : 0 < M := Finset.prod_pos (fun p hp => (hP p hp).pos)
  set K := (2*R+1)/M + 1 with hK
  have : ∀ p : P, NeZero (p:ℕ) := fun p => ⟨(hP p p.2).ne_zero⟩
  set Sg := (Bx R).filter (fun v => ∀ p ∈ P, ¬ (p:ℤ) ∣ form A v) with hSg
  have hbx : ∀ v ∈ Sg, ∀ i, -(R:ℤ) ≤ v i ∧ v i ≤ R := by
    intro v hv i
    simp only [hSg, Finset.mem_filter, Bx, Fintype.mem_piFinset, Finset.mem_Icc] at hv
    exact hv.1 i
  have hblk : ∀ v ∈ Sg, ∀ i, (v i + R).toNat / M < K := by
    intro v hv i
    have h := hbx v hv i
    have : (v i + R).toNat ≤ 2*R+1 := by omega
    have := Nat.div_le_div_right (c := M) this
    omega
  have hgood : ∀ v ∈ Sg, ∀ p : P,
      (fun i => ((v i : ℤ) : ZMod p)) ⬝ᵥ (A.map (Int.cast : ℤ → ZMod p)) *ᵥ (fun i => ((v i : ℤ) : ZMod p)) ≠ 0 := by
    intro v hv p
    simp only [hSg, Finset.mem_filter] at hv
    have h1 := form_map (Int.castRingHom (ZMod p)) A v
    simp only [form, Int.coe_castRingHom] at h1
    rw [← h1]
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hv.2 p p.2
  let φ : Sg → (Fin 4 → Fin K) × ((p : P) →
      {u : Fin 4 → ZMod p // u ⬝ᵥ (A.map (Int.cast : ℤ → ZMod p)) *ᵥ u ≠ 0}) :=
    fun v => (fun i => ⟨(v.1 i + R).toNat / M, hblk v.1 v.2 i⟩,
      fun p => ⟨fun i => ((v.1 i : ℤ) : ZMod p), hgood v.1 v.2 p⟩)
  have hinj : Function.Injective φ := by
    intro v w hvw
    simp only [φ, Prod.mk.injEq] at hvw
    obtain ⟨h1, h2⟩ := hvw
    apply Subtype.ext
    funext i
    have hb : (v.1 i + R).toNat / M = (w.1 i + R).toNat / M := by
      have := congrFun h1 i
      simpa using congrArg Fin.val this
    have hres : ∀ p ∈ P, (p:ℤ) ∣ v.1 i - w.1 i := by
      intro p hp
      have := congrArg Subtype.val (congrFun h2 ⟨p, hp⟩)
      have := congrFun this i
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub (w.1 i) (v.1 i) p).mp this.symm
    have hMd : ((M:ℕ):ℤ) ∣ v.1 i - w.1 i := by
      rw [hM, Nat.cast_prod]
      apply Finset.prod_dvd_of_coprime
      · intro p hp q hq hpq
        exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq)
      · exact hres
    have hv := hbx v.1 v.2 i
    have hw := hbx w.1 w.2 i
    set a := (v.1 i + R).toNat with ha
    set b := (w.1 i + R).toNat with hb'
    have ha' : (a:ℤ) = v.1 i + R := Int.toNat_of_nonneg (by omega)
    have hb2 : (b:ℤ) = w.1 i + R := Int.toNat_of_nonneg (by omega)
    have hmod : a % M = b % M := by
      have : a ≡ b [MOD M] := by
        rw [Nat.modEq_iff_dvd]
        have : (b:ℤ) - a = -(v.1 i - w.1 i) := by rw [ha', hb2]; ring
        rw [this]; exact (dvd_neg).mpr hMd
      exact this
    have hab : a = b := by
      rw [← Nat.div_add_mod a M, ← Nat.div_add_mod b M, hb, hmod]
    have : (a:ℤ) = b := by rw [hab]
    omega
  have hcard := Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_pi] at hcard
  have hprod : ∏ p : P, Fintype.card {u : Fin 4 → ZMod p //
      u ⬝ᵥ (A.map (Int.cast : ℤ → ZMod p)) *ᵥ u ≠ 0} = ∏ p ∈ P, Gc A p := by
    rw [← Finset.prod_coe_sort P (fun p => Gc A p)]
    apply Finset.prod_congr rfl
    intro p _
    simp only [Gc]
    rw [Nat.card_eq_fintype_card]
  rw [hprod] at hcard
  exact hcard

lemma reps_eq (A : Coeff ℤ) {l : ℝ} (hl : 0 < l)
    (hlam : ∀ v : Fin 4 → ℝ, ∀ i, l * (v i)^2 ≤ form (A.map (Int.cast : ℤ → ℝ)) v)
    (q : ℕ) (X : ℝ) (hq : (q:ℝ) ≤ X) :
    representations A q = ↑((Bx ⌊√(X/l)⌋₊).filter (fun v => form A v = (q:ℤ))) := by
  ext v
  simp only [representations, Set.mem_ofPred_eq, coe_filter]
  constructor
  · intro h
    refine ⟨mem_Bx_of A hl hlam v X ?_, h⟩
    rw [h]; push_cast; exact hq
  · intro h; exact h.2

lemma r_eq (A : Coeff ℤ) {l : ℝ} (hl : 0 < l)
    (hlam : ∀ v : Fin 4 → ℝ, ∀ i, l * (v i)^2 ≤ form (A.map (Int.cast : ℤ → ℝ)) v)
    (q : ℕ) (X : ℝ) (hq : (q:ℝ) ≤ X) :
    r A q = ((Bx ⌊√(X/l)⌋₊).filter (fun v => form A v = (q:ℤ))).card := by
  simp only [r]
  rw [reps_eq A hl hlam q X hq, Set.ncard_coe_finset]

lemma log4_lt : Real.log 4 < 1.39 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  rw [h]; linarith [Real.log_two_lt_d9]

lemma stepA (A : Coeff ℤ) {l : ℝ} (hl : 0 < l)
    (hlam : ∀ v : Fin 4 → ℝ, ∀ i, l * (v i)^2 ≤ form (A.map (Int.cast : ℤ → ℝ)) v)
    (x : ℝ) (hx0 : 0 < x) (z : ℕ) (P : Finset ℕ) (hPp : ∀ p ∈ P, p.Prime)
    (hPle : ∀ p ∈ P, p ≤ z) :
    primeSum A 0 ⌊x⌋₊ ≤ (2*⌊√((z:ℝ)/l)⌋₊+1)^4
      + ((Bx ⌊√(x/l)⌋₊).filter (fun v => ∀ p ∈ P, ¬ (p:ℤ) ∣ form A v)).card := by
  set X := ⌊x⌋₊ with hX
  set R := ⌊√(x/l)⌋₊ with hR
  set Rz := ⌊√((z:ℝ)/l)⌋₊ with hRz
  set Sbig := (Bx R).filter (fun v => ∀ p ∈ P, ¬ (p:ℤ) ∣ form A v) with hSbig
  have hX' : (X:ℝ) ≤ x := Nat.floor_le hx0.le
  have e1 : primeSum A 0 X = ∑ q ∈ primes 0 X, ((Bx R).filter (fun v => form A v = (q:ℤ))).card := by
    simp only [primeSum]
    apply Finset.sum_congr rfl
    intro q hq
    have hqX : q ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    apply r_eq A hl hlam q x
    have : (q:ℝ) ≤ X := by exact_mod_cast hqX
    linarith
  rw [e1, ← Finset.card_biUnion]
  · calc _ ≤ (Bx Rz ∪ Sbig).card := by
          apply Finset.card_le_card
          intro v hv
          rw [Finset.mem_biUnion] at hv
          obtain ⟨q, hq, hv⟩ := hv
          rw [Finset.mem_filter] at hv
          have hqp : q.Prime := (Finset.mem_filter.mp hq).2
          rw [Finset.mem_union]
          by_cases hqz : q ≤ z
          · left
            apply mem_Bx_of A hl hlam v
            rw [hv.2]; exact_mod_cast hqz
          · right
            rw [hSbig, Finset.mem_filter]
            refine ⟨hv.1, ?_⟩
            intro p hp hd
            rw [hv.2, Int.natCast_dvd_natCast] at hd
            have := (Nat.prime_dvd_prime_iff_eq (hPp p hp) hqp).mp hd
            have := hPle p hp
            omega
      _ ≤ (Bx Rz).card + Sbig.card := Finset.card_union_le _ _
      _ = _ := by rw [card_Bx]
  · intro q1 _ q2 _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro v _ h1 h2
    rw [h1] at h2
    exact hne (by exact_mod_cast h2)

lemma stepB (A : Coeff ℤ) (P : Finset ℕ) (hPp : ∀ p ∈ P, p.Prime)
    (hPgood : ∀ p ∈ P, ¬ (p:ℤ) ∣ Nbad A) (R : ℕ) :
    ((((Bx R).filter (fun v => ∀ p ∈ P, ¬ (p:ℤ) ∣ form A v)).card : ℕ) : ℝ)
      ≤ ((((2*R+1) / (∏ p ∈ P, p) + 1 : ℕ) : ℝ) * ((∏ p ∈ P, p : ℕ) : ℝ))^4
        * ∏ p ∈ P, (1 - 1/(p:ℝ) + 3/(p:ℝ)^2) := by
  have hB1 := sieve_core A P hPp R
  set K := (2*R+1) / (∏ p ∈ P, p) + 1
  have c1 : ((((Bx R).filter (fun v => ∀ p ∈ P, ¬ (p:ℤ) ∣ form A v)).card : ℕ) : ℝ)
      ≤ (K:ℝ)^4 * ∏ p ∈ P, (Gc A p : ℝ) := by
    exact_mod_cast hB1
  have c2 : ∏ p ∈ P, (Gc A p : ℝ) ≤ ∏ p ∈ P, ((p:ℝ)^4 * (1 - 1/(p:ℝ) + 3/(p:ℝ)^2)) := by
    apply Finset.prod_le_prod
    · intro p _; positivity
    · intro p hp
      have h := Gc_le A p (hPp p hp) (hPgood p hp)
      have hp0 : (0:ℝ) < p := by exact_mod_cast (hPp p hp).pos
      have : ((Gc A p : ℤ) : ℝ) ≤ (((p:ℤ)^4 - (p:ℤ)^3 + 3*(p:ℤ)^2 : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at this
      have e : (p:ℝ)^4 * (1 - 1/(p:ℝ) + 3/(p:ℝ)^2) = (p:ℝ)^4 - (p:ℝ)^3 + 3*(p:ℝ)^2 := by
        field_simp; try ring
      rw [e]
      exact this
  rw [Finset.prod_mul_distrib, Finset.prod_pow] at c2
  have hK0 : (0:ℝ) ≤ (K:ℝ)^4 := by positivity
  calc _ ≤ (K:ℝ)^4 * ∏ p ∈ P, (Gc A p : ℝ) := c1
    _ ≤ (K:ℝ)^4 * ((∏ p ∈ P, (p:ℝ))^4 * ∏ p ∈ P, (1 - 1/(p:ℝ) + 3/(p:ℝ)^2)) :=
        mul_le_mul_of_nonneg_left c2 hK0
    _ = _ := by push_cast; ring

lemma stepM (z : ℕ) (P : Finset ℕ) (hP : P ⊆ Nat.primesBelow (z+1)) (x : ℝ) (hx : 16 ≤ x)
    (hz4 : (z:ℝ) ≤ Real.log x / 4) : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ √x := by
  have hx0 : 0 < x := by linarith
  have h1 : ∏ p ∈ P, p ≤ 4^z := by
    calc ∏ p ∈ P, p ≤ ∏ p ∈ Nat.primesBelow (z+1), p := by
          apply Finset.prod_le_prod_of_subset_of_one_le' hP
          intro p hp _; exact (Nat.mem_primesBelow.mp hp).2.one_lt.le
      _ = primorial z := rfl
      _ ≤ 4^z := primorial_le_four_pow z
  have h2 : ((4:ℝ)^z)^2 ≤ x := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.exp_log (show (0:ℝ) < 4 by norm_num),
      ← Real.exp_mul]
    rw [← Real.exp_log hx0]
    apply Real.exp_le_exp.mpr
    have := log4_lt
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    push_cast
    nlinarith
  have h3 : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ (4:ℝ)^z := by exact_mod_cast h1
  apply Real.le_sqrt_of_sq_le
  have : ((∏ p ∈ P, p : ℕ) : ℝ)^2 ≤ ((4:ℝ)^z)^2 := pow_le_pow_left₀ (by positivity) h3 2
  linarith

lemma stepBig {l : ℝ} (hl : 0 < l) (x : ℝ) (hx : 16 ≤ x) (R M K : ℕ)
    (hKM : K * M ≤ 2*R+1+M) (hMx : (M:ℝ) ≤ √x) (hRx : (R:ℝ) ≤ √x / √l) :
    ((K:ℝ) * M)^4 ≤ (2/√l + 2)^4 * x^2 := by
  have hx0 : 0 < x := by linarith
  have hsx : 4 ≤ √x := by
    rw [show (4:ℝ) = √16 by rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hKM' : (K:ℝ) * M ≤ 2*R+1+M := by exact_mod_cast hKM
  have h1 : (K:ℝ) * M ≤ (2/√l + 2) * √x := by
    have e : 2/√l * √x = 2 * (√x / √l) := by ring
    have : 2 * (R:ℝ) ≤ 2/√l * √x := by rw [e]; linarith
    nlinarith
  have h0 : (0:ℝ) ≤ (K:ℝ) * M := by positivity
  calc ((K:ℝ) * M)^4 ≤ ((2/√l + 2) * √x)^4 := pow_le_pow_left₀ h0 h1 4
    _ = (2/√l + 2)^4 * (√x^2)^2 := by ring
    _ = (2/√l + 2)^4 * x^2 := by rw [Real.sq_sqrt hx0.le]

lemma stepSmall {l : ℝ} (hl : 0 < l) (x : ℝ) (hx : 16 ≤ x) (z : ℕ)
    (hz4 : (z:ℝ) ≤ Real.log x / 4) :
    ((2*⌊√((z:ℝ)/l)⌋₊+1 : ℕ) : ℝ)^4 * Real.log (Real.log x) ≤ 8 * (2/√l + 1)^4 * x^2 := by
  have hx0 : 0 < x := by linarith
  have hsl : 0 < √l := Real.sqrt_pos.mpr hl
  set L := Real.log x with hL
  have hL1 : 1 < L := by
    rw [hL, Real.lt_log_iff_exp_lt hx0]
    have := Real.exp_one_lt_d9; linarith
  have hlogL : 0 < Real.log L := Real.log_pos hL1
  set Rz := ⌊√((z:ℝ)/l)⌋₊ with hRz
  set a := 2/√l + 1 with ha
  have hsx : 4 ≤ √x := by
    rw [show (4:ℝ) = √16 by rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hz0 : (0:ℝ) ≤ z := Nat.cast_nonneg z
  have h1 : ((2*Rz+1 : ℕ) : ℝ) ≤ a * √((z:ℝ)+1) := by
    have hRz' : (Rz:ℝ) ≤ √(z:ℝ) / √l := by
      rw [← Real.sqrt_div' _ hl.le]
      exact Nat.floor_le (Real.sqrt_nonneg _)
    have hs1 : √(z:ℝ) ≤ √((z:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have hs2 : 1 ≤ √((z:ℝ)+1) := Real.one_le_sqrt.mpr (by linarith)
    have h3 : √(z:ℝ) / √l ≤ √((z:ℝ)+1) / √l := div_le_div_of_nonneg_right hs1 hsl.le
    have e : 2/√l * √((z:ℝ)+1) = 2 * (√((z:ℝ)+1) / √l) := by ring
    have : 2 * (Rz:ℝ) ≤ 2/√l * √((z:ℝ)+1) := by rw [e]; linarith
    push_cast
    rw [ha]
    nlinarith
  have h2 : ((2*Rz+1 : ℕ) : ℝ)^4 ≤ a^4 * ((z:ℝ)+1)^2 := by
    calc ((2*Rz+1 : ℕ) : ℝ)^4 ≤ (a * √((z:ℝ)+1))^4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = a^4 * (√((z:ℝ)+1)^2)^2 := by ring
      _ = a^4 * ((z:ℝ)+1)^2 := by rw [Real.sq_sqrt (by linarith)]
  have hL2 : L ≤ 2 * √x := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
    rw [Real.log_sqrt hx0.le] at this
    linarith
  have hlL : Real.log L ≤ L := by
    have := Real.log_le_sub_one_of_pos (show 0 < L by linarith); linarith
  have hz1 : (z:ℝ) + 1 ≤ 2 * √x := by linarith
  have hz2 : ((z:ℝ)+1)^2 ≤ 4 * x := by
    have : ((z:ℝ)+1)^2 ≤ (2 * √x)^2 := pow_le_pow_left₀ (by linarith) hz1 2
    rw [mul_pow, Real.sq_sqrt hx0.le] at this; linarith
  have hsxx : √x ≤ x := by have := Real.sq_sqrt hx0.le; nlinarith
  have hlx : Real.log L ≤ 2 * x := by linarith
  calc ((2*Rz+1 : ℕ) : ℝ)^4 * Real.log L ≤ (a^4 * ((z:ℝ)+1)^2) * Real.log L :=
        mul_le_mul_of_nonneg_right h2 hlogL.le
    _ ≤ (a^4 * (4 * x)) * (2 * x) := by
        apply mul_le_mul _ hlx hlogL.le (by positivity)
        exact mul_le_mul_of_nonneg_left hz2 (by positivity)
    _ = 8 * a^4 * x^2 := by ring

lemma stepD (z : ℕ) (Bad : Finset ℕ) (hBadp : ∀ p ∈ Bad, p.Prime)
    (hP5 : ∀ p ∈ (Nat.primesBelow (z+1)).filter (fun p => p ∉ Bad), 5 ≤ p)
    (x : ℝ) (hx : 16 ≤ x) (hz : z = ⌊Real.log x / 4⌋₊) :
    (∏ p ∈ (Nat.primesBelow (z+1)).filter (fun p => p ∉ Bad), (1 - 1/(p:ℝ) + 3/(p:ℝ)^2))
      * Real.log (Real.log x)
      ≤ 2 * (Real.exp 8 * (∏ p ∈ Bad, (1 - 1/(p:ℝ)))⁻¹) + 3 := by
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hL
  have hL1 : 1 < L := by
    rw [hL, Real.lt_log_iff_exp_lt hx0]
    have := Real.exp_one_lt_d9; linarith
  have hlogL : 0 < Real.log L := Real.log_pos hL1
  set P := (Nat.primesBelow (z+1)).filter (fun p => p ∉ Bad) with hP
  set Pz := ∏ p ∈ P, (1 - 1/(p:ℝ) + 3/(p:ℝ)^2) with hPzd
  set E := Real.exp 8 * (∏ p ∈ Bad, (1 - 1/(p:ℝ)))⁻¹ with hE
  have hcB0 : 0 < ∏ p ∈ Bad, (1 - 1/(p:ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    have : (2:ℝ) ≤ p := by exact_mod_cast (hBadp p hp).two_le
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hE0 : 0 < E := by positivity
  have hPz0 : 0 ≤ Pz := by
    apply Finset.prod_nonneg; intro p hp
    have : (5:ℝ) ≤ p := by exact_mod_cast hP5 p hp
    have : 1/(p:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have : 0 ≤ 3/(p:ℝ)^2 := by positivity
    linarith
  have hPz1 : Pz ≤ 1 := by
    apply Finset.prod_le_one
    · intro p hp
      have : (5:ℝ) ≤ p := by exact_mod_cast hP5 p hp
      have : 1/(p:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have : 0 ≤ 3/(p:ℝ)^2 := by positivity
      linarith
    · intro p hp
      have h5 : (5:ℝ) ≤ p := by exact_mod_cast hP5 p hp
      have hp0 : (0:ℝ) < p := by linarith
      have e : 1 - 1/(p:ℝ) + 3/(p:ℝ)^2 = 1 - (p - 3)/(p:ℝ)^2 := by field_simp; try ring
      rw [e]
      have : 0 ≤ ((p:ℝ) - 3)/(p:ℝ)^2 := by apply div_nonneg <;> [linarith; positivity]
      linarith
  by_cases hcase : 2 * Real.log 4 ≤ Real.log L
  · have hL16 : 16 ≤ L := by
      have : Real.log 16 ≤ Real.log L := by
        rw [show (16:ℝ) = 4^2 by norm_num, Real.log_pow]; push_cast; linarith
      exact (Real.log_le_log_iff (by norm_num) (by linarith)).mp this
    have hz1 : L/4 < (z:ℝ) + 1 := by rw [hz]; exact Nat.lt_floor_add_one _
    have hlz : Real.log L - Real.log 4 < Real.log ((z:ℝ)+1) := by
      rw [← Real.log_div (by linarith) (by norm_num)]
      exact Real.log_lt_log (by linarith) hz1
    have hlz0 : 0 < Real.log ((z:ℝ)+1) := by
      linarith [Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]
    have hpb := prod_bound z Bad hBadp hP5 hlz0
    have : Pz ≤ E / Real.log ((z:ℝ)+1) := by
      rw [hPzd, hE]; rw [mul_div_assoc] at hpb ⊢
      calc _ ≤ _ := hpb
        _ = _ := by ring
    have h2 : Real.log L ≤ 2 * Real.log ((z:ℝ)+1) := by linarith
    calc Pz * Real.log L ≤ (E / Real.log ((z:ℝ)+1)) * (2 * Real.log ((z:ℝ)+1)) :=
          mul_le_mul this h2 hlogL.le (by positivity)
      _ = 2 * E := by field_simp
      _ ≤ 2 * E + 3 := by linarith
  · push Not at hcase
    have : Real.log L < 3 := by linarith [log4_lt]
    nlinarith

lemma total_bound (A : Coeff ℤ) (hA : positive A) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
    (primeSum A 0 ⌊x⌋₊ : ℝ) * Real.log (Real.log x) ≤ C * x^2 := by
  obtain ⟨l, hl, hlam⟩ := exists_lam A hA
  obtain ⟨h00, hα, he⟩ := pos_facts A hA
  have hN : Nbad A ≠ 0 := by
    simp only [Nbad]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h00.ne') hα.ne) he.ne
  set Bad := (Nbad A).natAbs.primeFactors with hBad
  have hBadp : ∀ p ∈ Bad, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hcB0 : 0 < ∏ p ∈ Bad, (1 - 1/(p:ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    have : (2:ℝ) ≤ p := by exact_mod_cast (hBadp p hp).two_le
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  set E := Real.exp 8 * (∏ p ∈ Bad, (1 - 1/(p:ℝ)))⁻¹ with hE
  have hE0 : 0 < E := by positivity
  have hsl : 0 < √l := Real.sqrt_pos.mpr hl
  set a := 2/√l + 1 with ha
  set b := 2/√l + 2 with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  refine ⟨8 * a^4 + b^4 * (2*E + 3), by positivity, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hL1 : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx0]
    have := Real.exp_one_lt_d9; linarith
  have hlogL : 0 < Real.log (Real.log x) := Real.log_pos hL1
  set z := ⌊Real.log x / 4⌋₊ with hz
  have hz4 : (z:ℝ) ≤ Real.log x / 4 := Nat.floor_le (by linarith)
  set P := (Nat.primesBelow (z+1)).filter (fun p => p ∉ Bad) with hP
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2
  have hPle : ∀ p ∈ P, p ≤ z := fun p hp => by
    have := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).1; omega
  have hPgood : ∀ p ∈ P, ¬ (p:ℤ) ∣ Nbad A := by
    intro p hp hd
    have hnot := (Finset.mem_filter.mp hp).2
    apply hnot
    rw [Nat.mem_primeFactors]
    exact ⟨hPp p hp, Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr hN⟩
  have hP5 : ∀ p ∈ P, 5 ≤ p := by
    intro p hp
    have hpp := hPp p hp
    have hg := hPgood p hp
    have h2 : p ≠ 2 := by
      intro h; subst h; apply hg; simp only [Nbad]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _) _
    have h3 : p ≠ 3 := by
      intro h; subst h; apply hg; simp only [Nbad]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _) _
    have h4 : p ≠ 4 := by intro h; subst h; norm_num at hpp
    have := hpp.two_le
    omega
  set R := ⌊√(x/l)⌋₊ with hR
  set M := ∏ p ∈ P, p with hM
  set K := (2*R+1)/M + 1 with hK
  have hA1 := stepA A hl hlam x hx0 z P hPp hPle
  have hB2 := stepB A P hPp hPgood R
  have hMx := stepM z P (Finset.filter_subset _ _) x hx hz4
  have hKM : K * M ≤ 2*R+1+M := by
    rw [hK, add_mul, one_mul]
    have := Nat.div_mul_le_self (2*R+1) M
    omega
  have hRx : (R:ℝ) ≤ √x / √l := by
    rw [← Real.sqrt_div' x hl.le]
    exact Nat.floor_le (Real.sqrt_nonneg _)
  have hbig := stepBig hl x hx R M K hKM hMx hRx
  have hsmall := stepSmall hl x hx z hz4
  have hD := stepD z Bad hBadp hP5 x hx hz
  set Pz := ∏ p ∈ P, (1 - 1/(p:ℝ) + 3/(p:ℝ)^2) with hPzd
  set Sc := ((Bx R).filter (fun v => ∀ p ∈ P, ¬ (p:ℤ) ∣ form A v)).card with hSc
  set Rz := ⌊√((z:ℝ)/l)⌋₊ with hRz
  have hfin : (primeSum A 0 ⌊x⌋₊ : ℝ) ≤ ((2*Rz+1 : ℕ) : ℝ)^4 + ((K:ℝ) * M)^4 * Pz := by
    have : (primeSum A 0 ⌊x⌋₊ : ℝ) ≤ (((2*Rz+1)^4 + Sc : ℕ) : ℝ) := by exact_mod_cast hA1
    have hB2' : (Sc:ℝ) ≤ ((K:ℝ)*(M:ℝ))^4 * Pz := hB2
    push_cast at this ⊢
    linarith
  have hPz0 : 0 ≤ Pz := by
    apply Finset.prod_nonneg; intro p hp
    have : (5:ℝ) ≤ p := by exact_mod_cast hP5 p hp
    have : 1/(p:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have : 0 ≤ 3/(p:ℝ)^2 := by positivity
    linarith
  calc (primeSum A 0 ⌊x⌋₊ : ℝ) * Real.log (Real.log x)
      ≤ (((2*Rz+1 : ℕ) : ℝ)^4 + ((K:ℝ) * M)^4 * Pz) * Real.log (Real.log x) :=
        mul_le_mul_of_nonneg_right hfin hlogL.le
    _ = ((2*Rz+1 : ℕ) : ℝ)^4 * Real.log (Real.log x)
          + ((K:ℝ) * M)^4 * (Pz * Real.log (Real.log x)) := by ring
    _ ≤ 8 * a^4 * x^2 + (b^4 * x^2) * (2 * E + 3) := by
        apply add_le_add hsmall
        apply mul_le_mul hbig hD (by positivity) (by positivity)
    _ = (8 * a^4 + b^4 * (2*E + 3)) * x^2 := by ring

theorem sol488591 : type_of% @OMA.S_mo_488591.main := by
  intro A hA
  obtain ⟨l, hl, hlam⟩ := exists_lam A hA
  have hfin : ∀ q : ℕ, (representations A q).Finite := by
    intro q
    rw [reps_eq A hl hlam q q le_rfl]
    exact Finset.finite_toSet _
  refine ⟨hfin, ?_, ?_⟩
  · obtain ⟨C, hC, hb⟩ := total_bound A hA
    refine ⟨C, hC, ?_⟩
    intro x hx y
    have hx0 : 0 < x := by linarith
    have hL1 : 1 < Real.log x := by
      rw [Real.lt_log_iff_exp_lt hx0]
      have := Real.exp_one_lt_d9; linarith
    have hL : 0 ≤ Real.log (Real.log x) := (Real.log_pos hL1).le
    have hle : intervalSum A y x ≤ primeSum A 0 ⌊x⌋₊ := by
      simp only [intervalSum, primeSum]
      apply Finset.sum_le_sum_of_subset
      intro q hq
      simp only [primes, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      exact ⟨⟨Nat.zero_le _, hq.1.2⟩, hq.2⟩
    calc (intervalSum A y x : ℝ) * Real.log (Real.log x)
        ≤ (primeSum A 0 ⌊x⌋₊ : ℝ) * Real.log (Real.log x) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hL
      _ ≤ C * x^2 := hb x hx
  · intro p hp N hN y x hy
    simp only [intervalSum, primeSum]
    calc 2 * ((primes ⌈y⌉₊ ⌊x⌋₊).erase p).card
        = ∑ q ∈ (primes ⌈y⌉₊ ⌊x⌋₊).erase p, 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ (primes ⌈y⌉₊ ⌊x⌋₊).erase p, r A q := by
          apply Finset.sum_le_sum
          intro q hq
          rw [Finset.mem_erase] at hq
          obtain ⟨hqp, hq⟩ := hq
          simp only [primes, Finset.mem_filter, Finset.mem_Icc] at hq
          have hqprime := hq.2
          have hNq : N ≤ q := by
            have h1 : (N:ℝ) ≤ ⌈y⌉₊ := le_trans hy (Nat.le_ceil y)
            have h2 : N ≤ ⌈y⌉₊ := by exact_mod_cast h1
            omega
          have hcop : q.Coprime p := (Nat.coprime_primes hqprime hp).mpr hqp
          obtain ⟨v, hv⟩ := hN q hNq hcop
          have hv' : form A v = (q:ℤ) := hv
          have hneg : -v ∈ representations A q := by
            show form A (-v) = (q:ℤ)
            rw [← hv']
            simp only [form, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
          have hne : v ≠ -v := by
            intro h
            have h0 : v = 0 := by
              funext i
              have := congrFun h i
              simp only [Pi.neg_apply] at this
              simp only [Pi.zero_apply]
              omega
            rw [h0] at hv'
            simp [form] at hv'
            have := hqprime.two_le
            omega
          simp only [r]
          rw [← Set.ncard_pair hne]
          apply Set.ncard_le_ncard _ (hfin q)
          intro w hw
          rcases hw with h | h
          · rw [h]; exact hv
          · rw [Set.mem_singleton_iff] at h; rw [h]; exact hneg
      _ ≤ ∑ q ∈ primes ⌈y⌉₊ ⌊x⌋₊, r A q :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)

end Core

end X302A

theorem OMA.solution : type_of% @OMA.S_mo_488591.main := X302A.sol488591
