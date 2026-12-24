import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-211034.lean (via LTS Wiki)
-- Reuses `OMA.P_mo_211034.real_zero_upper_bound` for the effective real-zero repulsion
-- `β ≤ 1 - 1 / (128 * √d₀ * (log d₀)^2)`, combined with elementary conductor-factorization
-- bounds for primitive quadratic characters (`¬ p^2 ∣ d₀` for odd prime `p`, `¬ 16 ∣ d₀`)
-- and Mathlib's `primorial_le_four_pow`.

namespace OMA.P_mo_211034

open scoped BigOperators
open Complex Real Filter Topology DirichletCharacter

noncomputable section

/-! ### Section 1: Real Dirichlet characters, integer values, and Gauss sums -/

section RealCharBasics

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
lemma chi_inv_eq {χ : DirichletCharacter ℂ N} (hχ : χ ^ 2 = 1) : χ⁻¹ = χ := by
  have h : χ * χ = 1 := by simpa [sq] using hχ
  exact inv_eq_of_mul_eq_one_right h

lemma chi_sq_apply {χ : DirichletCharacter ℂ N} (hχ : χ ^ 2 = 1) (a : ZMod N) :
    χ a * χ a = if IsUnit a then 1 else 0 := by
  by_cases ha : IsUnit a
  · rw [if_pos ha, ← MulChar.mul_apply, ← sq, hχ, MulChar.one_apply ha]
  · rw [if_neg ha, MulChar.map_nonunit _ ha, mul_zero]

lemma chi_eq_zero_or_one_or_neg_one {χ : DirichletCharacter ℂ N} (hχ : χ ^ 2 = 1) (a : ZMod N) :
    χ a = 0 ∨ χ a = 1 ∨ χ a = -1 := by
  by_cases ha : IsUnit a
  · have h := chi_sq_apply hχ a
    rw [if_pos ha] at h
    have hfac : (χ a - 1) * (χ a + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h2))
  · exact Or.inl (MulChar.map_nonunit _ ha)

/-- Integer value of a real Dirichlet character `χ : ZMod N → ℂ`. -/
def chiInt (χ : DirichletCharacter ℂ N) (a : ZMod N) : ℤ :=
  if χ a = 1 then 1 else if χ a = -1 then -1 else 0

lemma chiInt_cast {χ : DirichletCharacter ℂ N} (hχ : χ ^ 2 = 1) (a : ZMod N) :
    ((chiInt χ a : ℤ) : ℂ) = χ a := by
  rcases chi_eq_zero_or_one_or_neg_one hχ a with h | h | h
  · simp [chiInt, h]
  · simp [chiInt, h]
  · have hne1 : (-1 : ℂ) ≠ 1 := by norm_num
    simp [chiInt, h, hne1]

lemma chiInt_mul {χ : DirichletCharacter ℂ N} (hχ : χ ^ 2 = 1) (a b : ZMod N) :
    chiInt χ (a * b) = chiInt χ a * chiInt χ b := by
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [chiInt_cast hχ, chiInt_cast hχ, chiInt_cast hχ, map_mul]

omit [NeZero N] in
lemma chiInt_abs_le_one (χ : DirichletCharacter ℂ N) (a : ZMod N) :
    |chiInt χ a| ≤ 1 := by
  unfold chiInt
  split_ifs <;> norm_num

lemma chi_star_eq {χ : DirichletCharacter ℂ N} (hχ : χ ^ 2 = 1) (a : ZMod N) :
    starRingEnd ℂ (χ a) = χ a := by
  rw [← chiInt_cast hχ a, map_intCast]

lemma chi_sum_eq_zero {χ : DirichletCharacter ℂ N} (hne : χ ≠ 1) :
    ∑ a : ZMod N, χ a = 0 :=
  MulChar.sum_eq_zero_of_ne_one hne

lemma level_ge_three_of_primitive {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hne : χ ≠ 1) : 3 ≤ N := by
  have hpos : 0 < N := NeZero.pos N
  by_contra hlt
  push Not at hlt
  interval_cases N
  · apply hne
    ext a
    have ha : a = 1 := Subsingleton.elim a 1
    simp [ha]
  · apply hne
    ext a
    fin_cases a
    exact (map_one χ).trans (map_one (1 : DirichletCharacter ℂ 2)).symm
  -- unreachable: hlt < 3 and hpos > 0 only has N = 1, 2

lemma norm_gaussSum_eq_sqrt {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ^ 2 = 1) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt N := by
  have hmul : gaussSum χ ZMod.stdAddChar * starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) = (N : ℂ) := by
    have hconj : starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) =
        χ (-1) * gaussSum χ ZMod.stdAddChar := by
      rw [gaussSum, map_sum, Finset.mul_sum]
      refine Finset.sum_equiv (Equiv.neg (ZMod N)) (fun _ => by simp) fun a _ => ?_
      simp only [Equiv.neg_apply, map_mul, chi_star_eq hχ]
      have hstd : starRingEnd ℂ (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
        rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
        exact (Circle.coe_inv_eq_conj _).symm
      rw [hstd, ← mul_assoc, ← map_mul, neg_one_mul, neg_neg]
    rw [hconj]
    have hsq : gaussSum χ ZMod.stdAddChar * gaussSum χ ZMod.stdAddChar =
        χ (-1) * (N : ℂ) := by
      have h1 : ∑ b : ZMod N, gaussSum χ (ZMod.stdAddChar.mulShift b) *
          ZMod.stdAddChar (-b) = ∑ b : ZMod N, χ b * gaussSum χ ZMod.stdAddChar *
          ZMod.stdAddChar (-b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hprim b, chi_inv_eq hχ]
      have h2 : ∑ b : ZMod N, χ b * gaussSum χ ZMod.stdAddChar * ZMod.stdAddChar (-b) =
          gaussSum χ ZMod.stdAddChar * (χ (-1) * gaussSum χ ZMod.stdAddChar) := by
        have hrhs : gaussSum χ ZMod.stdAddChar * (χ (-1) * gaussSum χ ZMod.stdAddChar) =
            ∑ b : ZMod N, gaussSum χ ZMod.stdAddChar * (χ (-1) * (χ b * ZMod.stdAddChar b)) := by
          have hgs : gaussSum χ ZMod.stdAddChar = ∑ b : ZMod N, χ b * ZMod.stdAddChar b := rfl
          conv_lhs => rhs; rhs; rw [hgs]
          rw [Finset.mul_sum, Finset.mul_sum]
        rw [hrhs]
        have hneg1 : χ (-1) * χ (-1) = 1 := by
          simpa [isUnit_one.neg] using chi_sq_apply hχ (-1)
        refine Finset.sum_equiv (Equiv.neg (ZMod N)) (fun _ => by simp) fun b _ => ?_
        simp only [Equiv.neg_apply]
        have hmb : χ (-b) = χ (-1) * χ b := by rw [← map_mul, neg_one_mul]
        rw [hmb]
        linear_combination -χ b * gaussSum χ ZMod.stdAddChar * ZMod.stdAddChar (-b) * hneg1
      have h3 : ∑ b : ZMod N, gaussSum χ (ZMod.stdAddChar.mulShift b) * ZMod.stdAddChar (-b) =
          (N : ℂ) := by
        simp only [gaussSum, AddChar.mulShift_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hinner : ∀ a : ZMod N,
            ∑ b : ZMod N, χ a * ZMod.stdAddChar (b * a) * ZMod.stdAddChar (-b) =
            if a = 1 then (N : ℂ) else 0 := by
          intro a
          have hrew : ∀ b : ZMod N,
              χ a * ZMod.stdAddChar (b * a) * ZMod.stdAddChar (-b) =
              χ a * ZMod.stdAddChar (b * (a - 1)) := by
            intro b
            rw [mul_assoc, ← AddChar.map_add_eq_mul]
            congr 2; ring
          simp_rw [hrew, ← Finset.mul_sum]
          by_cases ha : a = 1
          · subst ha
            simp [AddChar.map_zero_eq_one, ZMod.card]
          · rw [if_neg ha]
            have hne0 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
            have hne1 : ZMod.stdAddChar.mulShift (a - 1) ≠ 1 := by
              intro h1
              have hval := DFunLike.ext_iff.mp h1 1
              simp only [AddChar.mulShift_apply, mul_one, AddChar.one_apply] at hval
              exact hne0 (ZMod.injective_stdAddChar (hval.trans (AddChar.map_zero_eq_one _).symm))
            have hsum0 : ∑ b : ZMod N, ZMod.stdAddChar (b * (a - 1)) = 0 := by
              simpa [AddChar.mulShift_apply, mul_comm] using AddChar.sum_eq_zero_of_ne_one hne1
            rw [hsum0, mul_zero]
        simp_rw [hinner]
        simp
      have hcomb : gaussSum χ ZMod.stdAddChar * (χ (-1) * gaussSum χ ZMod.stdAddChar) = (N : ℂ) :=
        h2.symm.trans (h1.symm.trans h3)
      have hneg1 : χ (-1) * χ (-1) = 1 := by
        simpa [isUnit_one.neg] using chi_sq_apply hχ (-1)
      calc gaussSum χ ZMod.stdAddChar * gaussSum χ ZMod.stdAddChar
          = χ (-1) * (gaussSum χ ZMod.stdAddChar * (χ (-1) * gaussSum χ ZMod.stdAddChar)) := by
            linear_combination -gaussSum χ ZMod.stdAddChar * gaussSum χ ZMod.stdAddChar * hneg1
        _ = χ (-1) * (N : ℂ) := by rw [hcomb]
    have hneg1 : χ (-1) * χ (-1) = 1 := by
      simpa [isUnit_one.neg] using chi_sq_apply hχ (-1)
    calc gaussSum χ ZMod.stdAddChar * (χ (-1) * gaussSum χ ZMod.stdAddChar)
        = χ (-1) * (gaussSum χ ZMod.stdAddChar * gaussSum χ ZMod.stdAddChar) := by ring
      _ = χ (-1) * (χ (-1) * (N : ℂ)) := by rw [hsq]
      _ = (N : ℂ) := by rw [← mul_assoc, hneg1, one_mul]
  have hnormSq : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (N : ℝ) := by
    have hre := congrArg Complex.re hmul
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.natCast_re] at hre
    simpa [Complex.normSq_eq_norm_sq] using hre
  rw [← Real.sqrt_sq (norm_nonneg _), hnormSq]

lemma gaussSum_ne_zero_of_primitive {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ^ 2 = 1) :
    gaussSum χ ZMod.stdAddChar ≠ 0 := by
  intro h0
  have hn := norm_gaussSum_eq_sqrt hprim hχ
  rw [h0, norm_zero] at hn
  have hpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  linarith

end RealCharBasics

/-! ### Section 2: Abel summation representation of `L(s, χ)` and derivative bound -/

section AbelSummation

variable {N : ℕ} [NeZero N]

/-- Partial sum `S(n) = ∑_{k=1}^n χ(k)`. -/
def charPartialSum (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, χ k

omit [NeZero N] in
lemma charPartialSum_zero (χ : DirichletCharacter ℂ N) : charPartialSum χ 0 = 0 := by
  simp [charPartialSum]

omit [NeZero N] in
lemma charPartialSum_succ (χ : DirichletCharacter ℂ N) (n : ℕ) :
    charPartialSum χ (n + 1) - charPartialSum χ n = χ (n + 1 : ℕ) := by
  rw [charPartialSum, charPartialSum]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), add_sub_cancel_right]

lemma norm_charPartialSum_le {χ : DirichletCharacter ℂ N} (hne : χ ≠ 1) (n : ℕ) :
    ‖charPartialSum χ n‖ ≤ (N : ℝ) := by
  have hperiod : ∀ m : ℕ, charPartialSum χ (m + N) = charPartialSum χ m := by
    intro m
    have hsplit : Finset.Icc 1 (m + N) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (m + N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (m + N)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [charPartialSum, hsplit, Finset.sum_union hdisj]
    have hblk : ∑ k ∈ Finset.Icc (m + 1) (m + N), χ k = 0 := by
      have hbij : ∑ k ∈ Finset.Icc (m + 1) (m + N), χ k = ∑ j : ZMod N, χ j := by
        refine Finset.sum_nbij (fun k => (k : ZMod N)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
          have hdvd : N ∣ (a + N - b) := by
            have hz0 : (((a : ℤ) - (b : ℤ) : ℤ) : ZMod N) = 0 := by
              rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero]; exact hab
            have hzd : (N : ℤ) ∣ (a : ℤ) - b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz0
            obtain ⟨t, ht⟩ := hzd
            have hzd2 : (N : ℤ) ∣ ((a + N - b : ℕ) : ℤ) := by
              refine ⟨t + 1, ?_⟩
              have hle : b ≤ a + N := by omega
              rw [Nat.cast_sub hle, Nat.cast_add]; linarith
            exact Int.natCast_dvd_natCast.mp hzd2
          have hlt : a + N - b < 2 * N := by omega
          have hgt : 0 < a + N - b := by omega
          have heq : a + N - b = N := by
            obtain ⟨c, hc⟩ := hdvd
            have hc1 : c = 1 := by nlinarith
            rw [hc, hc1, mul_one]
          omega
        · intro j _
          have hpos : 0 < N := NeZero.pos N
          let r := (j.val + N - (m + 1) % N) % N
          refine ⟨m + 1 + r, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_Icc]
            have hr : r < N := Nat.mod_lt _ hpos
            omega
          · dsimp only
            have h2 : (((m + 1) % N : ℕ) : ZMod N) = ((m + 1 : ℕ) : ZMod N) := by
              simp [ZMod.natCast_mod]
            have h3 : (r : ZMod N) = j - ((m + 1 : ℕ) : ZMod N) := by
              have hmod : (r : ZMod N) = ((j.val + N - (m + 1) % N : ℕ) : ZMod N) := by
                simp [r, ZMod.natCast_mod]
              rw [hmod]
              have hle : (m + 1) % N ≤ j.val + N := by
                have := Nat.mod_lt (m + 1) hpos; omega
              rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero, h2]
            push_cast
            have h3' : (r : ZMod N) = j - ((m : ZMod N) + 1) := by simpa using h3
            rw [h3']
            ring
      rw [hbij, chi_sum_eq_zero hne]
    rw [hblk, add_zero]
    rfl
  have hmod : charPartialSum χ n = charPartialSum χ (n % N) := by
    have hdiv : n = n % N + N * (n / N) := (Nat.mod_add_div n N).symm
    conv_lhs => rw [hdiv]
    induction (n / N) with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← add_assoc, hperiod, ih]
  rw [hmod, charPartialSum]
  calc ‖∑ k ∈ Finset.Icc 1 (n % N), χ k‖
      ≤ ∑ k ∈ Finset.Icc 1 (n % N), ‖χ k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 (n % N), (1 : ℝ) := Finset.sum_le_sum fun k _ => χ.norm_le_one k
    _ = ((n % N : ℕ) : ℝ) := by simp
    _ ≤ (N : ℝ) := by exact_mod_cast (Nat.mod_lt n (NeZero.pos N)).le

omit [NeZero N] in
/-- Finite summation by parts for `∑_{k=1}^M χ(k) f(k)`. -/
lemma sum_by_parts (χ : DirichletCharacter ℂ N) (f : ℕ → ℂ) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, χ k * f k =
      charPartialSum χ M * f (M + 1) +
      ∑ n ∈ Finset.Icc 1 M, charPartialSum χ n * (f n - f (n + 1)) := by
  induction M with
  | zero => simp [charPartialSum_zero]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
    have hstep := charPartialSum_succ χ m
    have hchi : χ (m + 1 : ℕ) = charPartialSum χ (m + 1) - charPartialSum χ m := hstep.symm
    rw [hchi]
    ring

/-- The `n`-th term of the Abel-summed series `∑_{n=1}^∞ S(n) (n^{-s} - (n+1)^{-s})`. -/
def abelTerm (χ : DirichletCharacter ℂ N) (n : ℕ) (s : ℂ) : ℂ :=
  if n = 0 then 0 else charPartialSum χ n * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))

/-- The formal derivative of `abelTerm χ n` with respect to `s`. -/
def abelTermDeriv (χ : DirichletCharacter ℂ N) (n : ℕ) (s : ℂ) : ℂ :=
  if n = 0 then 0 else
    charPartialSum χ n * (-(n : ℂ) ^ (-s) * Complex.log n +
      ((n + 1 : ℕ) : ℂ) ^ (-s) * Complex.log (n + 1 : ℕ))

lemma hasDerivAt_nat_cpow_neg {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    HasDerivAt (fun z : ℂ => (n : ℂ) ^ (-z)) (-(n : ℂ) ^ (-s) * Complex.log n) s := by
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : HasDerivAt (fun z : ℂ => -z) (-1) s := (hasDerivAt_id s).neg
  have h2 := h1.const_cpow (Or.inl hne)
  convert h2 using 1
  ring

omit [NeZero N] in
lemma hasDerivAt_abelTerm (χ : DirichletCharacter ℂ N) (n : ℕ) (s : ℂ) :
    HasDerivAt (abelTerm χ n) (abelTermDeriv χ n s) s := by
  by_cases hn : n = 0
  · subst hn
    change HasDerivAt (fun s => abelTerm χ 0 s) _ s
    have hfn : (fun s => abelTerm χ 0 s) = fun _ => 0 := by ext z; simp [abelTerm]
    rw [hfn]
    simp only [abelTermDeriv, ↓reduceIte]
    exact hasDerivAt_const s 0
  · change HasDerivAt (fun z => abelTerm χ n z) _ s
    have hfn : (fun z => abelTerm χ n z) =
        fun z => charPartialSum χ n * ((n : ℂ) ^ (-z) - ((n + 1 : ℕ) : ℂ) ^ (-z)) := by
      ext z; simp [abelTerm, hn]
    rw [hfn]
    simp only [abelTermDeriv, hn, ↓reduceIte]
    have h1 := hasDerivAt_nat_cpow_neg hn s
    have h2 := hasDerivAt_nat_cpow_neg (show n + 1 ≠ 0 by omega) s
    have hsub : HasDerivAt (fun z => charPartialSum χ n * ((n : ℂ) ^ (-z) - ((n + 1 : ℕ) : ℂ) ^ (-z)))
        (charPartialSum χ n * (-(n : ℂ) ^ (-s) * Complex.log n -
          -((n + 1 : ℕ) : ℂ) ^ (-s) * Complex.log (n + 1 : ℕ))) s := by
      simpa only [Pi.sub_apply] using (h1.sub h2).const_mul (charPartialSum χ n)
    exact hsub.congr_deriv (by ring)

lemma norm_cpow_neg_sub_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (n : ℝ) ^ (-(s.re + 1)) := by
  let g : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  have hdiff : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivWithinAt g (-s * (t : ℂ) ^ (-s - 1)) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) t := by
    intro t ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le (Nat.cast_pos.mpr hn) ht.1
    have hcp : HasDerivAt (fun z : ℂ => z ^ (-s)) (-s * (t : ℂ) ^ (-s - 1)) (t : ℂ) := by
      have h := (hasDerivAt_id (t : ℂ)).cpow_const (c := -s)
        (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using htpos)))
      simpa using h
    exact hcp.comp_ofReal.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (n : ℝ) ((n + 1 : ℕ) : ℝ),
      ‖-s * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (n : ℝ) ^ (-(s.re + 1)) := by
    intro t ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le (Nat.cast_pos.mpr hn) ht.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    have hre : (-s - 1).re = -(s.re + 1) := by simp; ring
    rw [hre]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hn) ht.1 (by linarith)) (norm_nonneg s)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hdiff hbound
    ((n + 1 : ℕ) : ℝ) ⟨by push_cast; linarith, le_refl _⟩
  rw [norm_sub_rev]
  simpa [g] using hmvt

lemma norm_cpow_neg_log_sub_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    ‖-(n : ℂ) ^ (-s) * Complex.log n + ((n + 1 : ℕ) : ℂ) ^ (-s) * Complex.log (n + 1 : ℕ)‖ ≤
      (1 + ‖s‖ * Real.log (n + 1 : ℕ)) * (n : ℝ) ^ (-(s.re + 1)) := by
  let g : ℝ → ℂ := fun t => (t : ℂ) ^ (-s) * Complex.log t
  have hdiff : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivWithinAt g
        ((t : ℂ) ^ (-s - 1) * (1 - s * Complex.log t))
        (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) t := by
    intro t ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le (Nat.cast_pos.mpr hn) ht.1
    have hsp : (t : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using htpos))
    have hcp : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) (-s * (t : ℂ) ^ (-s - 1)) t := by
      have h := (hasDerivAt_id (t : ℂ)).cpow_const (c := -s) hsp
      simpa using h.comp_ofReal
    have hlog : HasDerivAt (fun x : ℝ => Complex.log (x : ℂ)) ((t : ℂ)⁻¹) t :=
      (Complex.hasDerivAt_log hsp).comp_ofReal
    have hprod := hcp.mul hlog
    have hrew : -s * (t : ℂ) ^ (-s - 1) * Complex.log t + (t : ℂ) ^ (-s) * (t : ℂ)⁻¹ =
        (t : ℂ) ^ (-s - 1) * (1 - s * Complex.log t) := by
      have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
      have hpow : (t : ℂ) ^ (-s - 1) = (t : ℂ) ^ (-s) * (t : ℂ)⁻¹ := by
        rw [sub_eq_add_neg, Complex.cpow_add _ _ htne, Complex.cpow_neg_one]
      rw [hpow]; ring
    rw [hrew] at hprod
    exact hprod.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (n : ℝ) ((n + 1 : ℕ) : ℝ),
      ‖(t : ℂ) ^ (-s - 1) * (1 - s * Complex.log t)‖ ≤
        (1 + ‖s‖ * Real.log (n + 1 : ℕ)) * (n : ℝ) ^ (-(s.re + 1)) := by
    intro t ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le (Nat.cast_pos.mpr hn) ht.1
    have ht1 : (1 : ℝ) ≤ t := le_trans (by exact_mod_cast hn) ht.1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    have hre : (-s - 1).re = -(s.re + 1) := by simp; ring
    rw [hre]
    have hlog_eq : Complex.log (t : ℂ) = (Real.log t : ℂ) := (Complex.ofReal_log htpos.le).symm
    have hlog_norm : ‖Complex.log (t : ℂ)‖ ≤ Real.log (n + 1 : ℕ) := by
      rw [hlog_eq, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg ht1)]
      exact Real.log_le_log htpos ht.2.le
    have h1 : ‖1 - s * Complex.log (t : ℂ)‖ ≤ 1 + ‖s‖ * Real.log (n + 1 : ℕ) := by
      calc ‖1 - s * Complex.log (t : ℂ)‖
          ≤ ‖(1 : ℂ)‖ + ‖s * Complex.log (t : ℂ)‖ := norm_sub_le _ _
        _ = 1 + ‖s‖ * ‖Complex.log (t : ℂ)‖ := by rw [norm_one, norm_mul]
        _ ≤ 1 + ‖s‖ * Real.log (n + 1 : ℕ) := by gcongr
    have h2 : t ^ (-(s.re + 1)) ≤ (n : ℝ) ^ (-(s.re + 1)) :=
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hn) ht.1 (by linarith)
    rw [mul_comm]
    exact mul_le_mul h1 h2 (Real.rpow_nonneg htpos.le _) (by positivity)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hdiff hbound
    ((n + 1 : ℕ) : ℝ) ⟨by push_cast; linarith, le_refl _⟩
  have hgoal : -(n : ℂ) ^ (-s) * Complex.log n + ((n + 1 : ℕ) : ℂ) ^ (-s) * Complex.log (n + 1 : ℕ) =
      g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) := by
    simp only [g, Complex.ofReal_natCast]; ring
  rw [hgoal]
  simpa using hmvt

lemma summable_log_rpow_neg {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ => Real.log (n + 1 : ℕ) * (n : ℝ) ^ (-(δ + 1))) := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + δ / 2))) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
      Real.summable_nat_rpow_inv.mpr (show 1 < 1 + δ / 2 by linarith)
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ (hsum.mul_left (2 / δ * 2 ^ (δ / 2)))
  intro n
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, Real.zero_rpow (by linarith : -(δ + 1) ≠ 0), mul_zero]
    positivity
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hnp : (0 : ℝ) < n := by linarith
    have hlog_le : Real.log (n + 1 : ℕ) ≤ (2 / δ) * ((n + 1 : ℕ) : ℝ) ^ (δ / 2) := by
      have h1 : Real.log (((n + 1 : ℕ) : ℝ) ^ (δ / 2)) ≤ ((n + 1 : ℕ) : ℝ) ^ (δ / 2) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      rw [Real.log_rpow (by positivity)] at h1
      have hpos : (0 : ℝ) < δ / 2 := by linarith
      calc Real.log (n + 1 : ℕ) = (2 / δ) * (δ / 2 * Real.log (n + 1 : ℕ)) := by field_simp
        _ ≤ (2 / δ) * ((n + 1 : ℕ) : ℝ) ^ (δ / 2) := by gcongr
    have hle2n : ((n + 1 : ℕ) : ℝ) ^ (δ / 2) ≤ 2 ^ (δ / 2) * (n : ℝ) ^ (δ / 2) := by
      rw [← Real.mul_rpow (by norm_num) hnp.le]
      exact Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by linarith)
    calc Real.log (n + 1 : ℕ) * (n : ℝ) ^ (-(δ + 1))
        ≤ ((2 / δ) * (2 ^ (δ / 2) * (n : ℝ) ^ (δ / 2))) * (n : ℝ) ^ (-(δ + 1)) := by
          gcongr
          exact hlog_le.trans (mul_le_mul_of_nonneg_left hle2n (by positivity))
      _ = 2 / δ * 2 ^ (δ / 2) * ((n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-(δ + 1))) := by ring
      _ = 2 / δ * 2 ^ (δ / 2) * (n : ℝ) ^ (-(1 + δ / 2)) := by
          rw [← Real.rpow_add hnp]; congr 2; ring

lemma summable_abelTerm {χ : DirichletCharacter ℂ N} (hne : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n => abelTerm χ n s) := by
  have hsum : Summable (fun n : ℕ => (N : ℝ) * ‖s‖ * (n : ℝ) ^ (-(s.re + 1))) := by
    have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-(s.re + 1))) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
        Real.summable_nat_rpow_inv.mpr (show 1 < s.re + 1 by linarith)
    exact hp.mul_left ((N : ℝ) * ‖s‖)
  refine Summable.of_norm_bounded hsum fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [abelTerm]; positivity
  · simp only [abelTerm, hn, ↓reduceIte, norm_mul]
    calc ‖charPartialSum χ n‖ * ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖
        ≤ (N : ℝ) * (‖s‖ * (n : ℝ) ^ (-(s.re + 1))) :=
          mul_le_mul (norm_charPartialSum_le hne n)
            (norm_cpow_neg_sub_le (Nat.one_le_iff_ne_zero.mpr hn) hs) (norm_nonneg _) (Nat.cast_nonneg _)
      _ = (N : ℝ) * ‖s‖ * (n : ℝ) ^ (-(s.re + 1)) := by ring

lemma hasDerivAt_abelSeries {χ : DirichletCharacter ℂ N} (hne : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (fun z => ∑' n, abelTerm χ n z) (∑' n, abelTermDeriv χ n s) s := by
  let δ : ℝ := s.re / 2
  let R : ℝ := ‖s‖ + 1
  have hδ : 0 < δ := by positivity
  let t : Set ℂ := {z | δ < z.re ∧ ‖z‖ < R}
  have ht_open : IsOpen t :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have ht_conv : Convex ℝ t := by
    have hc1 : Convex ℝ {z : ℂ | δ < z.re} := by
      intro x hx y hy a b ha hb hab
      change δ < (a • x + b • y).re
      have hx' : δ < x.re := hx
      have hy' : δ < y.re := hy
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]; linarith
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith
    have hc2 : Convex ℝ {z : ℂ | ‖z‖ < R} := by
      simpa [Metric.ball, dist_eq_norm] using convex_ball (0 : ℂ) R
    exact hc1.inter hc2
  have hs_mem : s ∈ t := ⟨by dsimp [δ]; linarith, by dsimp [R]; linarith⟩
  let u : ℕ → ℝ := fun n =>
    (N : ℝ) * (1 + R * Real.log (n + 1 : ℕ)) * (n : ℝ) ^ (-(δ + 1))
  have hu : Summable u := by
    have h1 : Summable (fun n : ℕ => (N : ℝ) * (n : ℝ) ^ (-(δ + 1))) := by
      have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-(δ + 1))) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
          Real.summable_nat_rpow_inv.mpr (show 1 < δ + 1 by linarith)
      exact hp.mul_left (N : ℝ)
    have h2 : Summable (fun n : ℕ => (N : ℝ) * R * (Real.log (n + 1 : ℕ) * (n : ℝ) ^ (-(δ + 1)))) :=
      (summable_log_rpow_neg hδ).mul_left ((N : ℝ) * R)
    convert h1.add h2 using 1
    ext n; dsimp [u]; ring
  refine hasDerivAt_tsum_of_isPreconnected hu ht_open ht_conv.isPreconnected
    (fun n z _ => hasDerivAt_abelTerm χ n z) ?_ hs_mem (summable_abelTerm hne hs) hs_mem
  intro n z hz
  by_cases hn : n = 0
  · subst hn; simp only [abelTermDeriv, ↓reduceIte, norm_zero, u]; positivity
  · simp only [abelTermDeriv, hn, ↓reduceIte, norm_mul]
    have hzre : 0 < z.re := lt_trans hδ hz.1
    have h1 := norm_charPartialSum_le hne n
    have h2 := norm_cpow_neg_log_sub_le (Nat.one_le_iff_ne_zero.mpr hn) hzre
    have h3 : (1 + ‖z‖ * Real.log (n + 1 : ℕ)) ≤ 1 + R * Real.log (n + 1 : ℕ) := by
      gcongr; exact hz.2.le
    have h4 : (n : ℝ) ^ (-(z.re + 1)) ≤ (n : ℝ) ^ (-(δ + 1)) := by
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
        (by linarith [hz.1])
    calc ‖charPartialSum χ n‖ *
          ‖-(n : ℂ) ^ (-z) * Complex.log n + ((n + 1 : ℕ) : ℂ) ^ (-z) * Complex.log (n + 1 : ℕ)‖
        ≤ (N : ℝ) * ((1 + ‖z‖ * Real.log (n + 1 : ℕ)) * (n : ℝ) ^ (-(z.re + 1))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)
      _ ≤ (N : ℝ) * ((1 + R * Real.log (n + 1 : ℕ)) * (n : ℝ) ^ (-(δ + 1))) := by
          gcongr
      _ = u n := by dsimp [u]; ring

lemma abelSeries_eq_LFunction_of_one_lt_re {χ : DirichletCharacter ℂ N}
    (hne : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    (∑' n, abelTerm χ n s) = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  have hsumL : Summable (fun n : ℕ => LSeries.term (fun k => χ k) s n) :=
    ZMod.LSeriesSummable_of_one_lt_re χ hs
  have hsumA : Summable (fun n : ℕ => abelTerm χ n s) :=
    summable_abelTerm hne (by linarith)
  have hlimL : Tendsto (fun M => ∑ k ∈ Finset.Icc (1 : ℕ) M, χ k * (k : ℂ) ^ (-s)) atTop
      (nhds (LSeries (fun k => χ k) s)) := by
    have h := hsumL.hasSum.tendsto_sum_nat
    have hcomp := h.comp (tendsto_add_atTop_nat 1)
    refine hcomp.congr fun M => ?_
    dsimp only [Function.comp_apply]
    rw [Finset.sum_range_succ']
    simp only [LSeries.term_zero, add_zero]
    refine Finset.sum_bij (fun k _ => k + 1) (fun k hk => by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega)
      (fun a _ b _ hab => by omega) (fun k hk => ⟨k - 1, by simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega, by simp only [Finset.mem_Icc] at hk; omega⟩) ?_
    intro k _
    simp only [LSeries.term_of_ne_zero (Nat.succ_ne_zero k), Complex.cpow_neg, div_eq_mul_inv]
  have hlimA : Tendsto (fun M => ∑ n ∈ Finset.Icc 1 M, abelTerm χ n s) atTop
      (nhds (∑' n, abelTerm χ n s)) := by
    have h := hsumA.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine h.congr fun M => ?_
    dsimp only [Function.comp_apply]
    rw [Finset.sum_range_succ']
    simp only [abelTerm, ↓reduceIte, add_zero]
    refine Finset.sum_bij (fun k _ => k + 1) (fun k hk => by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega)
      (fun a _ b _ hab => by omega) (fun k hk => ⟨k - 1, by simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega, by simp only [Finset.mem_Icc] at hk; omega⟩) ?_
    intro k _
    simp
  have hrem : Tendsto (fun M : ℕ => charPartialSum χ M * ((M + 1 : ℕ) : ℂ) ^ (-s)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_)
      ((tendsto_rpow_neg_atTop (show 0 < s.re by linarith)).comp
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ)) atTop atTop) |>.const_mul (N : ℝ) |>.trans (by simp))
    rw [norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.succ_pos M))]
    simp only [Complex.neg_re, Function.comp_apply]
    exact mul_le_mul_of_nonneg_right (norm_charPartialSum_le hne M) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hlim2 : Tendsto (fun M => ∑ k ∈ Finset.Icc (1 : ℕ) M, χ k * (k : ℂ) ^ (-s)) atTop
      (nhds (∑' n, abelTerm χ n s)) := by
    have hadd := hrem.add hlimA
    rw [zero_add] at hadd
    refine hadd.congr fun M => ?_
    rw [sum_by_parts χ (fun k => (k : ℂ) ^ (-s)) M]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by simp only [Finset.mem_Icc] at hn; omega
    simp [abelTerm, hn0]
  exact tendsto_nhds_unique hlim2 hlimL

lemma abelSeries_eq_LFunction {χ : DirichletCharacter ℂ N} (hne : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    (∑' n, abelTerm χ n s) = χ.LFunction s := by
  let U : Set ℂ := {z | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).re
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]; linarith
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  have hf_an : AnalyticOnNhd ℂ (fun z => ∑' n, abelTerm χ n z) U :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hasDerivAt_abelSeries hne hz).differentiableAt.differentiableWithinAt) hU_open
  have hg_an : AnalyticOnNhd ℂ χ.LFunction U :=
    (χ.differentiable_LFunction hne).differentiableOn.analyticOnNhd hU_open
  have hev : (fun z => ∑' n, abelTerm χ n z) =ᶠ[nhds (2 : ℂ)] χ.LFunction := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : 1 < (2 : ℂ).re)] with z hz
    exact abelSeries_eq_LFunction_of_one_lt_re hne hz
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an hU_conv.isPreconnected
    (by change (0 : ℝ) < (2 : ℂ).re; norm_num) hev hs

lemma tendsto_partialSum_LFunction_one {χ : DirichletCharacter ℂ N} (hne : χ ≠ 1) :
    Tendsto (fun M => ∑ k ∈ Finset.Icc (1 : ℕ) M, χ k / (k : ℂ)) atTop (nhds (χ.LFunction 1)) := by
  rw [← abelSeries_eq_LFunction hne (by norm_num : 0 < (1 : ℂ).re)]
  have hsumA := summable_abelTerm hne (by norm_num : 0 < (1 : ℂ).re)
  have hlimA : Tendsto (fun M => ∑ n ∈ Finset.Icc 1 M, abelTerm χ n 1) atTop
      (nhds (∑' n, abelTerm χ n 1)) := by
    have h := hsumA.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine h.congr fun M => ?_
    dsimp only [Function.comp_apply]
    rw [Finset.sum_range_succ']
    simp only [abelTerm, ↓reduceIte, add_zero]
    refine Finset.sum_bij (fun k _ => k + 1) (fun k hk => by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega)
      (fun a _ b _ hab => by omega) (fun k hk => ⟨k - 1, by simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega, by simp only [Finset.mem_Icc] at hk; omega⟩) ?_
    intro k _
    simp
  have hrem : Tendsto (fun M : ℕ => charPartialSum χ M * ((M + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hinv : Tendsto (fun M : ℕ => (N : ℝ) * (((M + 1 : ℕ) : ℝ)⁻¹)) atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul (N : ℝ)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) hinv
    rw [norm_mul, Complex.cpow_neg_one, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (norm_charPartialSum_le hne M) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hadd := hrem.add hlimA
  rw [zero_add] at hadd
  refine hadd.congr fun M => ?_
  have hparts := sum_by_parts χ (fun k => (k : ℂ) ^ (-(1 : ℂ))) M
  have hrew : ∑ k ∈ Finset.Icc (1 : ℕ) M, χ k / (k : ℂ) = ∑ k ∈ Finset.Icc 1 M, χ k * (k : ℂ) ^ (-(1 : ℂ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.cpow_neg_one, div_eq_mul_inv]
  rw [hrew, hparts]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := by simp only [Finset.mem_Icc] at hn; omega
  simp [abelTerm, hn0]

lemma deriv_LFunction_eq_abelTermDeriv {χ : DirichletCharacter ℂ N} (hne : χ ≠ 1)
    {σ : ℝ} (hσ : 0 < σ) :
    deriv (fun x : ℝ => χ.LFunction (x : ℂ)) σ = ∑' n, abelTermDeriv χ n (σ : ℂ) := by
  have hd_c : HasDerivAt χ.LFunction (∑' n, abelTermDeriv χ n (σ : ℂ)) (σ : ℂ) := by
    have h1 := hasDerivAt_abelSeries hne (by simpa using hσ : 0 < (σ : ℂ).re)
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds (by simpa using hσ)] with z hz
    exact (abelSeries_eq_LFunction hne hz).symm
  have hd_r : HasDerivAt (fun x : ℝ => χ.LFunction (x : ℂ)) (∑' n, abelTermDeriv χ n (σ : ℂ)) σ :=
    hd_c.comp_ofReal
  exact hd_r.deriv

/-- Helper: `x ↦ Real.log x / x ^ σ` is antitone on `[8, ∞)` for `σ ≥ 1 / 2`. -/
lemma log_div_rpow_antitone {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    AntitoneOn (fun x : ℝ => Real.log x / x ^ σ) (Set.Ici 8) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 8)
  · refine ContinuousOn.div (Real.continuousOn_log.mono fun x hx => by
        have hx' : (8 : ℝ) ≤ x := hx; exact ne_of_gt (by linarith))
      (ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by
        have hx' : (8 : ℝ) ≤ x := hx; linarith))
      fun x hx => (Real.rpow_pos_of_pos (by
        have hx' : (8 : ℝ) ≤ x := hx; linarith) _).ne'
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : (8 : ℝ) < x := hx
    have hxp : 0 < x := by linarith
    exact ((Real.hasDerivAt_log hxp.ne').div (Real.hasDerivAt_rpow_const (Or.inl hxp.ne'))
      (Real.rpow_pos_of_pos hxp _).ne').differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : (8 : ℝ) < x := hx
    have hxp : 0 < x := by linarith
    have hd : HasDerivAt (fun t : ℝ => Real.log t / t ^ σ)
        ((x⁻¹ * x ^ σ - Real.log x * (σ * x ^ (σ - 1))) / (x ^ σ) ^ 2) x :=
      (Real.hasDerivAt_log hxp.ne').div (Real.hasDerivAt_rpow_const (Or.inl hxp.ne'))
        (Real.rpow_pos_of_pos hxp _).ne'
    rw [hd.deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hpow : x⁻¹ * x ^ σ = x ^ (σ - 1) := by
      rw [sub_eq_add_neg, Real.rpow_add hxp, Real.rpow_neg_one, mul_comm]
    rw [hpow]
    have hfac : x ^ (σ - 1) - Real.log x * (σ * x ^ (σ - 1)) = x ^ (σ - 1) * (1 - σ * Real.log x) := by ring
    rw [hfac]
    have hlog8 : (2 : ℝ) < Real.log 8 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
        _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
        _ < 2.72 * 2.72 := by nlinarith [Real.exp_pos 1]
        _ < 8 := by norm_num
    have hlogx : (2 : ℝ) < Real.log x := lt_trans hlog8 (Real.log_lt_log (by norm_num) hx)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hxp.le _) (by nlinarith)

lemma harmonic_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / k ≤ 1 + Real.log M := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / (m + 1 : ℕ) ≤ Real.log (m + 1 : ℕ) - Real.log m := by
        have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        have h1 : Real.log ((m : ℝ) / (m + 1 : ℕ)) ≤ (m : ℝ) / (m + 1 : ℕ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div hmp.ne' (by positivity)] at h1
        have hsub : (m : ℝ) / (m + 1 : ℕ) - 1 = -(1 / (m + 1 : ℕ)) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hm1]

lemma norm_deriv_LFunction_le {q : ℕ} [NeZero q] (hq : 3 ≤ q) {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {σ : ℝ} (hσ1 : 1 - 1 / (2 * Real.log q) ≤ σ) (hσ2 : σ ≤ 1) :
    ‖deriv (fun x : ℝ => χ.LFunction (x : ℂ)) σ‖ ≤ 30 * (Real.log q) ^ 2 := by
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlogq : (1 : ℝ) < Real.log q := lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) (by exact_mod_cast hq))
  have hσhalf : (1 / 2 : ℝ) ≤ σ := by
    have : 1 / (2 * Real.log q) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hσpos : 0 < σ := by linarith
  rw [deriv_LFunction_eq_abelTermDeriv hne hσpos]
  let M : ℕ := max q 8
  have hMq : q ≤ M := le_max_left q 8
  have hM8 : 8 ≤ M := le_max_right q 8
  have hM1 : 1 ≤ M := by omega
  have hM3q : M ≤ 3 * q := by
    dsimp [M]; omega
  let f : ℕ → ℝ := fun n => Real.log n / (n : ℝ) ^ σ
  have hf_eq : ∀ n : ℕ, 1 ≤ n →
      abelTermDeriv χ n (σ : ℂ) = charPartialSum χ n * ((f (n + 1) - f n : ℝ) : ℂ) := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    simp only [abelTermDeriv, hn0, ↓reduceIte, f]
    congr 1
    have h1 : ((n : ℂ) ^ (-(σ : ℂ))) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    have h2 : (((n + 1 : ℕ) : ℂ) ^ (-(σ : ℂ))) = ((((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    have hl1 : Complex.log (n : ℂ) = (Real.log n : ℂ) := (Complex.ofReal_log (Nat.cast_nonneg n)).symm
    have hl2 : Complex.log ((n + 1 : ℕ) : ℂ) = (Real.log (n + 1 : ℕ) : ℂ) :=
      (Complex.ofReal_log (Nat.cast_nonneg _)).symm
    rw [h1, h2, hl1, hl2]
    have h1r : (n : ℝ) ^ (-σ) = ((n : ℝ) ^ σ)⁻¹ := Real.rpow_neg (Nat.cast_nonneg n) σ
    have h2r : (((n + 1 : ℕ) : ℝ)) ^ (-σ) = ((((n + 1 : ℕ) : ℝ)) ^ σ)⁻¹ :=
      Real.rpow_neg (Nat.cast_nonneg (n + 1)) σ
    rw [h1r, h2r]
    push_cast
    simp only [div_eq_mul_inv]
    ring
  have hsumD : Summable (fun n => abelTermDeriv χ n (σ : ℂ)) := by
    have h := (hasDerivAt_abelSeries hne (by simpa using hσpos : 0 < (σ : ℂ).re))
    -- Direct summability from `norm_cpow_neg_log_sub_le`
    let u : ℕ → ℝ := fun n =>
      (q : ℝ) * (1 + σ * Real.log (n + 1 : ℕ)) * (n : ℝ) ^ (-(σ + 1))
    have hu : Summable u := by
      have h1 : Summable (fun n : ℕ => (q : ℝ) * (n : ℝ) ^ (-(σ + 1))) := by
        have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-(σ + 1))) := by
          simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
            Real.summable_nat_rpow_inv.mpr (show 1 < σ + 1 by linarith)
        exact hp.mul_left (q : ℝ)
      have h2 : Summable (fun n : ℕ => (q : ℝ) * σ * (Real.log (n + 1 : ℕ) * (n : ℝ) ^ (-(σ + 1)))) :=
        (summable_log_rpow_neg hσpos).mul_left ((q : ℝ) * σ)
      convert h1.add h2 using 1
      ext n; dsimp [u]; ring
    refine Summable.of_norm_bounded hu fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp only [abelTermDeriv, ↓reduceIte, norm_zero, u]; positivity
    · simp only [abelTermDeriv, hn, ↓reduceIte, norm_mul]
      have h1 := norm_charPartialSum_le hne n
      have h2 := norm_cpow_neg_log_sub_le (Nat.one_le_iff_ne_zero.mpr hn) (by simpa using hσpos : 0 < (σ : ℂ).re)
      simp only [Complex.norm_real, Real.norm_of_nonneg hσpos.le, Complex.ofReal_re] at h2
      calc ‖charPartialSum χ n‖ *
            ‖-(n : ℂ) ^ (-(σ : ℂ)) * Complex.log n + ((n + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) * Complex.log (n + 1 : ℕ)‖
          ≤ (q : ℝ) * ((1 + σ * Real.log (n + 1 : ℕ)) * (n : ℝ) ^ (-(σ + 1))) :=
            mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)
        _ = u n := by dsimp [u]; ring
  rw [← hsumD.sum_add_tsum_nat_add M]
  -- Split into head `n < M` and tail `n ≥ M`
  have hhead_eq : ∑ n ∈ Finset.range M, abelTermDeriv χ n (σ : ℂ) =
      charPartialSum χ (M - 1) * (f M : ℂ) - ∑ k ∈ Finset.Icc 1 (M - 1), χ k * (f k : ℂ) := by
    have hparts := sum_by_parts χ (fun k => (f k : ℂ)) (M - 1)
    have hMsub : M - 1 + 1 = M := Nat.sub_add_cancel hM1
    rw [hMsub] at hparts
    have hrange : ∑ n ∈ Finset.range M, abelTermDeriv χ n (σ : ℂ) =
        ∑ n ∈ Finset.Icc 1 (M - 1), abelTermDeriv χ n (σ : ℂ) := by
      have hM0 : M = (M - 1) + 1 := hMsub.symm
      conv_lhs => rw [hM0, Finset.sum_range_succ']
      simp only [abelTermDeriv, ↓reduceIte, add_zero]
      refine Finset.sum_bij (fun k _ => k + 1) (fun k hk => by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega)
        (fun a _ b _ hab => by omega) (fun k hk => ⟨k - 1, by simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega, by simp only [Finset.mem_Icc] at hk; omega⟩)
        (fun _ _ => rfl)
    rw [hrange]
    have hneg : ∑ n ∈ Finset.Icc 1 (M - 1), abelTermDeriv χ n (σ : ℂ) =
        - ∑ n ∈ Finset.Icc 1 (M - 1), charPartialSum χ n * ((f n : ℂ) - (f (n + 1) : ℂ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hf_eq n (Finset.mem_Icc.mp hn).1]
      push_cast; ring
    rw [hneg, hparts]; ring
  have htail_bound : ‖∑' n, abelTermDeriv χ (n + M) (σ : ℂ)‖ ≤ (q : ℝ) * f M := by
    have hf_anti := log_div_rpow_antitone hσhalf
    have hterm_le : ∀ n : ℕ, ‖abelTermDeriv χ (n + M) (σ : ℂ)‖ ≤ (q : ℝ) * (f (n + M) - f (n + M + 1)) := by
      intro n
      have hge1 : 1 ≤ n + M := by omega
      have hge8 : (8 : ℝ) ≤ (n + M : ℕ) := by exact_mod_cast (show 8 ≤ n + M by omega)
      have hge8' : (8 : ℝ) ≤ (n + M + 1 : ℕ) := by exact_mod_cast (show 8 ≤ n + M + 1 by omega)
      have hle_f : f (n + M + 1) ≤ f (n + M) := hf_anti hge8 hge8' (by push_cast; linarith)
      rw [hf_eq (n + M) hge1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hle_f), neg_sub]
      exact mul_le_mul_of_nonneg_right (norm_charPartialSum_le hne _) (sub_nonneg.mpr hle_f)
    have hf_tend : Tendsto (fun n : ℕ => f (n + M)) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ σ) atTop (nhds 0) := by
        have h := isLittleO_log_rpow_atTop hσpos
        exact h.tendsto_div_nhds_zero
      exact h1.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M))
    have htelesc : HasSum (fun n : ℕ => f (n + M) - f (n + M + 1)) (f M) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hsum_eq : ∀ k : ℕ, ∑ i ∈ Finset.range k, (f (i + M) - f (i + M + 1)) = f M - f (k + M) := by
          intro k
          induction k with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih, Nat.add_right_comm m M 1]; ring
        simp_rw [hsum_eq]
        simpa using tendsto_const_nhds.sub hf_tend
      · intro n
        have hge8 : (8 : ℝ) ≤ (n + M : ℕ) := by exact_mod_cast (show 8 ≤ n + M by omega)
        have hge8' : (8 : ℝ) ≤ (n + M + 1 : ℕ) := by exact_mod_cast (show 8 ≤ n + M + 1 by omega)
        exact sub_nonneg.mpr (hf_anti hge8 hge8' (by push_cast; linarith))
    have hsum_t := (hsumD.comp_injective (add_left_injective M))
    calc ‖∑' n, abelTermDeriv χ (n + M) (σ : ℂ)‖
        ≤ ∑' n, ‖abelTermDeriv χ (n + M) (σ : ℂ)‖ := norm_tsum_le_tsum_norm hsum_t.norm
      _ ≤ ∑' n, (q : ℝ) * (f (n + M) - f (n + M + 1)) :=
          Summable.tsum_le_tsum hterm_le hsum_t.norm (htelesc.summable.mul_left (q : ℝ))
      _ = (q : ℝ) * f M := by rw [tsum_mul_left, htelesc.tsum_eq]
  have hMpow : (M : ℝ) ^ (1 - σ) ≤ 3 := by
    have hle : (M : ℝ) ≤ (q : ℝ) ^ 2 := by
      have h1 : (M : ℝ) ≤ 3 * q := by exact_mod_cast hM3q
      have h2 : (3 : ℝ) ≤ q := by exact_mod_cast hq
      nlinarith
    have hexp : 1 - σ ≤ 1 / (2 * Real.log q) := by linarith
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    calc (M : ℝ) ^ (1 - σ)
        ≤ ((q : ℝ) ^ 2) ^ (1 - σ) := Real.rpow_le_rpow hMpos.le hle (by linarith)
      _ = (q : ℝ) ^ (2 * (1 - σ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]; norm_num
      _ ≤ (q : ℝ) ^ (1 / Real.log q) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ q by omega)) (by
            have : 2 * (1 - σ) ≤ 2 * (1 / (2 * Real.log q)) := by linarith
            have heq : 2 * (1 / (2 * Real.log q)) = 1 / Real.log q := by field_simp
            linarith)
      _ = Real.exp 1 := by
          rw [Real.rpow_def_of_pos hqpos]
          congr 1; field_simp
      _ ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have hlogM : Real.log M ≤ 2 * Real.log q := by
    have hle : (M : ℝ) ≤ (q : ℝ) ^ 2 := by
      have h1 : (M : ℝ) ≤ 3 * q := by exact_mod_cast hM3q
      have h2 : (3 : ℝ) ≤ q := by exact_mod_cast hq
      nlinarith
    calc Real.log M ≤ Real.log ((q : ℝ) ^ 2) := Real.log_le_log (Nat.cast_pos.mpr hM1) hle
      _ = 2 * Real.log q := by rw [Real.log_pow]; norm_num
  have hqfM : (q : ℝ) * f M ≤ 6 * Real.log q := by
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    have hrew : f M = (Real.log M / M) * (M : ℝ) ^ (1 - σ) := by
      dsimp [f]
      rw [Real.rpow_sub hMpos, Real.rpow_one]
      field_simp
    rw [hrew]
    have hqM : (q : ℝ) / M ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast hMq)
    calc (q : ℝ) * (Real.log M / M * (M : ℝ) ^ (1 - σ))
        = ((q : ℝ) / M) * Real.log M * (M : ℝ) ^ (1 - σ) := by ring
      _ ≤ 1 * (2 * Real.log q) * 3 := by
          gcongr
      _ = 6 * Real.log q := by ring
  have hfin_bound : ‖∑ k ∈ Finset.Icc 1 (M - 1), χ k * (f k : ℂ)‖ ≤ 18 * (Real.log q) ^ 2 := by
    calc ‖∑ k ∈ Finset.Icc 1 (M - 1), χ k * (f k : ℂ)‖
        ≤ ∑ k ∈ Finset.Icc 1 (M - 1), ‖χ k * (f k : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 (M - 1), (3 * Real.log M) * (1 / (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkM : k ≤ M := by have := (Finset.mem_Icc.mp hk).2; omega
          have hkp : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
          have hfnonneg : 0 ≤ f k := div_nonneg (Real.log_nonneg (by exact_mod_cast hk1)) (by positivity)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfnonneg]
          have hkpow : (k : ℝ) ^ (1 - σ) ≤ 3 :=
            (Real.rpow_le_rpow hkp.le (by exact_mod_cast hkM) (by linarith)).trans hMpow
          have hfk : f k = (Real.log k * (k : ℝ) ^ (1 - σ)) * (1 / (k : ℝ)) := by
            dsimp [f]; rw [Real.rpow_sub hkp, Real.rpow_one]; field_simp
          calc ‖χ k‖ * f k ≤ 1 * f k := mul_le_mul_of_nonneg_right (χ.norm_le_one k) hfnonneg
            _ = (Real.log k * (k : ℝ) ^ (1 - σ)) * (1 / (k : ℝ)) := by rw [one_mul, hfk]
            _ ≤ (Real.log M * 3) * (1 / (k : ℝ)) := by
                have hlogk : Real.log k ≤ Real.log M := Real.log_le_log hkp (by exact_mod_cast hkM)
                gcongr
            _ = (3 * Real.log M) * (1 / (k : ℝ)) := by ring
      _ = 3 * Real.log M * ∑ k ∈ Finset.Icc 1 (M - 1), (1 / (k : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ 3 * Real.log M * ∑ k ∈ Finset.Icc 1 M, (1 / (k : ℝ)) := by
          have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM1)
          have hsub : ∑ k ∈ Finset.Icc 1 (M - 1), (1 / (k : ℝ)) ≤ ∑ k ∈ Finset.Icc 1 M, (1 / (k : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le M 1))
              (fun _ _ _ => by positivity)
          exact mul_le_mul_of_nonneg_left hsub (by positivity)
      _ ≤ 3 * Real.log M * (1 + Real.log M) := by
          have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM1)
          exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log M hM1) (by positivity)
      _ ≤ 3 * (2 * Real.log q) * (1 + 2 * Real.log q) := by
          gcongr
      _ ≤ 18 * (Real.log q) ^ 2 := by nlinarith
  have htermM : ‖charPartialSum χ (M - 1) * (f M : ℂ)‖ ≤ 6 * Real.log q := by
    have hfnonneg : 0 ≤ f M := div_nonneg (Real.log_nonneg (by exact_mod_cast hM1)) (by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfnonneg]
    exact (mul_le_mul_of_nonneg_right (norm_charPartialSum_le hne _) hfnonneg).trans hqfM
  calc ‖∑ n ∈ Finset.range M, abelTermDeriv χ n (σ : ℂ) + ∑' n, abelTermDeriv χ (n + M) (σ : ℂ)‖
      ≤ ‖∑ n ∈ Finset.range M, abelTermDeriv χ n (σ : ℂ)‖ +
          ‖∑' n, abelTermDeriv χ (n + M) (σ : ℂ)‖ := norm_add_le _ _
    _ ≤ (‖charPartialSum χ (M - 1) * (f M : ℂ)‖ + ‖∑ k ∈ Finset.Icc 1 (M - 1), χ k * (f k : ℂ)‖) +
          (q : ℝ) * f M := by
        gcongr
        rw [hhead_eq]; exact norm_sub_le _ _
    _ ≤ (6 * Real.log q + 18 * (Real.log q) ^ 2) + 6 * Real.log q := by linarith
    _ ≤ 30 * (Real.log q) ^ 2 := by nlinarith

end AbelSummation

/-! ### Section 3: Closed-form evaluation of `gaussSum χ stdAddChar * χ.LFunction 1` -/

section ClosedFormL1

lemma norm_geom_sum_le {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (M : ℕ) :
    ‖∑ n ∈ Finset.Icc (1 : ℕ) M, z ^ n‖ ≤ 2 / ‖1 - z‖ := by
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hsum : (∑ n ∈ Finset.Icc (1 : ℕ) M, z ^ n) * (z - 1) = z ^ (M + 1) - z := by
    induction M with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), add_mul, ih]
      ring
  have hnorm : ‖∑ n ∈ Finset.Icc (1 : ℕ) M, z ^ n‖ * ‖z - 1‖ = ‖z ^ (M + 1) - z‖ := by
    rw [← norm_mul, hsum]
  have hle : ‖z ^ (M + 1) - z‖ ≤ 2 := by
    calc ‖z ^ (M + 1) - z‖ ≤ ‖z ^ (M + 1)‖ + ‖z‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, hz, one_pow]
      _ = 2 := by norm_num
  rw [norm_sub_rev] at hnorm
  have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1.symm)
  exact (le_div_iff₀ hpos).mpr (hnorm.trans_le hle)

/-- For `‖z‖ = 1` and `z ≠ 1`, `∑_{n=1}^M z^n / n → -log (1 - z)`. -/
lemma tendsto_pow_div_nat_neg_log {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    Tendsto (fun M => ∑ n ∈ Finset.Icc (1 : ℕ) M, z ^ n / (n : ℂ)) atTop
      (nhds (-Complex.log (1 - z))) := by
  let B : ℝ := 2 / ‖1 - z‖
  let G : ℕ → ℂ := fun M => ∑ n ∈ Finset.Icc (1 : ℕ) M, z ^ n
  have hG : ∀ M, ‖G M‖ ≤ B := norm_geom_sum_le hz hz1
  have hB : 0 ≤ B := div_nonneg (by norm_num) (norm_nonneg _)
  -- Summation by parts for `∑_{n=1}^M (r * z)^n / n` for any `r ∈ [0, 1]`
  have hparts : ∀ (r : ℝ) (M : ℕ),
      ∑ n ∈ Finset.Icc (1 : ℕ) M, ((r : ℂ) * z) ^ n / (n : ℂ) =
      G M * ((r : ℂ) ^ (M + 1) / ((M + 1 : ℕ) : ℂ)) +
      ∑ n ∈ Finset.Icc 1 M, G n * ((r : ℂ) ^ n / (n : ℂ) - (r : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) := by
    intro r M
    induction M with
    | zero => simp [G]
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
      have hGstep : G (m + 1) - G m = z ^ (m + 1) := by
        dsimp [G]; rw [hIcc, Finset.sum_insert (by simp), add_sub_cancel_right]
      have hpow : ((r : ℂ) * z) ^ (m + 1) = (r : ℂ) ^ (m + 1) * (G (m + 1) - G m) := by
        rw [mul_pow, hGstep]
      rw [hpow]
      ring
  have hterm_le : ∀ (r : ℝ), 0 ≤ r → r ≤ 1 → ∀ n : ℕ, 1 ≤ n →
      ‖G n * ((r : ℂ) ^ n / (n : ℂ) - (r : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ))‖ ≤
        B * (r ^ n / (n : ℝ) - r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
    intro r hr0 hr1 n hn
    have hdec : r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ≤ r ^ n / (n : ℝ) := by
      have h1 : r ^ (n + 1) ≤ r ^ n := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr0 n) hr1
      exact div_le_div₀ (pow_nonneg hr0 n) h1 (Nat.cast_pos.mpr hn) (by push_cast; linarith)
    rw [norm_mul]
    have hcast : ((r : ℂ) ^ n / (n : ℂ) - (r : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) =
        ((r ^ n / (n : ℝ) - r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hdec)]
    exact mul_le_mul_of_nonneg_right (hG n) (sub_nonneg.mpr hdec)
  -- For `0 ≤ r < 1`, the Abel-summed series equals `-log(1 - r * z)`
  have htail_bound : ∀ (r : ℝ), 0 ≤ r → r ≤ 1 → ∀ (M K : ℕ), 1 ≤ M → M ≤ K →
      ‖(∑ n ∈ Finset.Icc (1 : ℕ) K, ((r : ℂ) * z) ^ n / (n : ℂ)) -
        (∑ n ∈ Finset.Icc (1 : ℕ) M, ((r : ℂ) * z) ^ n / (n : ℂ))‖ ≤ 3 * B / (M : ℝ) := by
    intro r hr0 hr1 M K hM1 hMK
    have hdiff : (∑ n ∈ Finset.Icc (1 : ℕ) K, ((r : ℂ) * z) ^ n / (n : ℂ)) -
        (∑ n ∈ Finset.Icc (1 : ℕ) M, ((r : ℂ) * z) ^ n / (n : ℂ)) =
        G K * ((r : ℂ) ^ (K + 1) / ((K + 1 : ℕ) : ℂ)) -
        G M * ((r : ℂ) ^ (M + 1) / ((M + 1 : ℕ) : ℂ)) +
        ∑ n ∈ Finset.Icc (M + 1) K,
          G n * ((r : ℂ) ^ n / (n : ℂ) - (r : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) := by
      rw [hparts r K, hparts r M]
      have hsplit : Finset.Icc 1 K = Finset.Icc 1 M ∪ Finset.Icc (M + 1) K := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) K) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2; omega
      rw [hsplit, Finset.sum_union hdisj]; ring
    rw [hdiff]
    have h1 : ‖G K * ((r : ℂ) ^ (K + 1) / ((K + 1 : ℕ) : ℂ))‖ ≤ B / (M : ℝ) := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_natCast]
      have hrp : r ^ (K + 1) ≤ 1 := pow_le_one₀ hr0 hr1
      calc ‖G K‖ * (r ^ (K + 1) / (K + 1 : ℕ))
          ≤ B * (1 / (M : ℝ)) := by
            gcongr
            · exact hG K
            · omega
        _ = B / (M : ℝ) := by ring
    have h2 : ‖G M * ((r : ℂ) ^ (M + 1) / ((M + 1 : ℕ) : ℂ))‖ ≤ B / (M : ℝ) := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_natCast]
      have hrp : r ^ (M + 1) ≤ 1 := pow_le_one₀ hr0 hr1
      calc ‖G M‖ * (r ^ (M + 1) / (M + 1 : ℕ))
          ≤ B * (1 / (M : ℝ)) := by
            gcongr
            · exact hG M
            · omega
        _ = B / (M : ℝ) := by ring
    have h3 : ‖∑ n ∈ Finset.Icc (M + 1) K,
        G n * ((r : ℂ) ^ n / (n : ℂ) - (r : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ))‖ ≤ B / (M : ℝ) := by
      have htelesc : ∑ n ∈ Finset.Icc (M + 1) K, (r ^ n / (n : ℝ) - r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) ≤
          1 / (M : ℝ) := by
        by_cases hlt : K < M + 1
        · have hempty : Finset.Icc (M + 1) K = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hempty, Finset.sum_empty]; positivity
        · have heq : ∑ n ∈ Finset.Icc (M + 1) K, (r ^ n / (n : ℝ) - r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) =
              r ^ (M + 1) / ((M + 1 : ℕ) : ℝ) - r ^ (K + 1) / ((K + 1 : ℕ) : ℝ) := by
            have hMK1 : M + 1 ≤ K := by omega
            have ht_ind : ∀ m, M + 1 ≤ m →
                ∑ n ∈ Finset.Icc (M + 1) m, (r ^ n / (n : ℝ) - r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) =
                  r ^ (M + 1) / ((M + 1 : ℕ) : ℝ) - r ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
              intro m hm
              induction m, hm using Nat.le_induction with
              | base => simp
              | succ k hk ih =>
                have hIcc : Finset.Icc (M + 1) (k + 1) = insert (k + 1) (Finset.Icc (M + 1) k) := by
                  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hIcc, Finset.sum_insert (by simp), ih]; ring
            exact ht_ind K hMK1
          rw [heq]
          have hsub : r ^ (M + 1) / ((M + 1 : ℕ) : ℝ) - r ^ (K + 1) / ((K + 1 : ℕ) : ℝ) ≤
              r ^ (M + 1) / ((M + 1 : ℕ) : ℝ) := sub_le_self _ (by positivity)
          exact hsub.trans (div_le_div₀ zero_le_one (pow_le_one₀ hr0 hr1) (Nat.cast_pos.mpr hM1)
            (by exact_mod_cast (show M ≤ M + 1 by omega)))
      calc ‖∑ n ∈ Finset.Icc (M + 1) K,
              G n * ((r : ℂ) ^ n / (n : ℂ) - (r : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ))‖
          ≤ ∑ n ∈ Finset.Icc (M + 1) K,
              ‖G n * ((r : ℂ) ^ n / (n : ℂ) - (r : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc (M + 1) K,
              B * (r ^ n / (n : ℝ) - r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun n hn => hterm_le r hr0 hr1 n (by have := (Finset.mem_Icc.mp hn).1; omega)
        _ = B * ∑ n ∈ Finset.Icc (M + 1) K, (r ^ n / (n : ℝ) - r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ B * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left htelesc hB
        _ = B / (M : ℝ) := by ring
    calc ‖G K * ((r : ℂ) ^ (K + 1) / ((K + 1 : ℕ) : ℂ)) -
            G M * ((r : ℂ) ^ (M + 1) / ((M + 1 : ℕ) : ℂ)) +
            ∑ n ∈ Finset.Icc (M + 1) K,
              G n * ((r : ℂ) ^ n / (n : ℂ) - (r : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ))‖
        ≤ ‖G K * ((r : ℂ) ^ (K + 1) / ((K + 1 : ℕ) : ℂ)) -
            G M * ((r : ℂ) ^ (M + 1) / ((M + 1 : ℕ) : ℂ))‖ +
            ‖∑ n ∈ Finset.Icc (M + 1) K,
              G n * ((r : ℂ) ^ n / (n : ℂ) - (r : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ))‖ := norm_add_le _ _
      _ ≤ (‖G K * ((r : ℂ) ^ (K + 1) / ((K + 1 : ℕ) : ℂ))‖ +
            ‖G M * ((r : ℂ) ^ (M + 1) / ((M + 1 : ℕ) : ℂ))‖) + B / (M : ℝ) := by
          gcongr; exact norm_sub_le _ _
      _ ≤ B / (M : ℝ) + B / (M : ℝ) + B / (M : ℝ) := by linarith
      _ = 3 * B / (M : ℝ) := by ring
  -- For `0 ≤ r < 1`, pass `K → ∞` to get `‖-log(1 - r z) - S_M(r)‖ ≤ 3 B / M`
  have hlog_bound : ∀ (r : ℝ), 0 ≤ r → r < 1 → ∀ M : ℕ, 1 ≤ M →
      ‖-Complex.log (1 - (r : ℂ) * z) - ∑ n ∈ Finset.Icc (1 : ℕ) M, ((r : ℂ) * z) ^ n / (n : ℂ)‖ ≤
        3 * B / (M : ℝ) := by
    intro r hr0 hr1 M hM1
    have hnorm_rz : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hz, mul_one]; exact hr1
    have hlim : Tendsto (fun K => ∑ n ∈ Finset.Icc (1 : ℕ) K, ((r : ℂ) * z) ^ n / (n : ℂ)) atTop
        (nhds (-Complex.log (1 - (r : ℂ) * z))) := by
      have h := (Complex.hasSum_taylorSeries_neg_log' hnorm_rz).tendsto_sum_nat
      refine h.congr fun K => ?_
      refine Finset.sum_bij (fun k _ => k + 1) (fun k hk => by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega)
        (fun a _ b _ hab => by omega) (fun k hk => ⟨k - 1, by simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega, by simp only [Finset.mem_Icc] at hk; omega⟩) ?_
      intro k _; push_cast; rfl
    have hlim_sub : Tendsto (fun K =>
        ‖(∑ n ∈ Finset.Icc (1 : ℕ) K, ((r : ℂ) * z) ^ n / (n : ℂ)) -
          (∑ n ∈ Finset.Icc (1 : ℕ) M, ((r : ℂ) * z) ^ n / (n : ℂ))‖) atTop
        (nhds ‖-Complex.log (1 - (r : ℂ) * z) - ∑ n ∈ Finset.Icc (1 : ℕ) M, ((r : ℂ) * z) ^ n / (n : ℂ)‖) :=
      (hlim.sub tendsto_const_nhds).norm
    exact le_of_tendsto hlim_sub (eventually_atTop.mpr ⟨M, fun K hMK => htail_bound r hr0 hr1.le M K hM1 hMK⟩)
  -- Take `r → 1⁻` to get `‖-log(1 - z) - S_M(1)‖ ≤ 3 B / M`!
  have h1_slit : 1 - z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : z.re < 1 := by
      by_contra hge
      push Not at hge
      have hre1 : z.re = 1 := le_antisymm (by linarith [Complex.re_le_norm z]) hge
      have him0 : z.im = 0 := by
        have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
          have := Complex.sq_norm z; rw [hz, one_pow, Complex.normSq_apply] at this; nlinarith
        nlinarith
      exact hz1 (Complex.ext hre1 him0)
    simp [hre]
  have hbound_1 : ∀ M : ℕ, 1 ≤ M →
      ‖-Complex.log (1 - z) - ∑ n ∈ Finset.Icc (1 : ℕ) M, z ^ n / (n : ℂ)‖ ≤ 3 * B / (M : ℝ) := by
    intro M hM1
    have hcont_log : ContinuousWithinAt (fun r : ℝ => -Complex.log (1 - (r : ℂ) * z)) (Set.Iio 1) 1 := by
      have h1 : ContinuousAt (fun r : ℝ => 1 - (r : ℂ) * z) 1 :=
        continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
      have h2 : ContinuousAt Complex.log ((fun r : ℝ => 1 - (r : ℂ) * z) 1) := by
        simpa using (Complex.hasDerivAt_log h1_slit).continuousAt
      exact (ContinuousAt.comp (f := fun r : ℝ => 1 - (r : ℂ) * z) (g := Complex.log) h2 h1).neg.continuousWithinAt
    have hcont_sum : ContinuousWithinAt
        (fun r : ℝ => ∑ n ∈ Finset.Icc (1 : ℕ) M, ((r : ℂ) * z) ^ n / (n : ℂ)) (Set.Iio 1) 1 := by
      refine (continuous_finsetSum _ fun n _ => ?_).continuousWithinAt
      exact ((Complex.continuous_ofReal.mul continuous_const).pow n).div_const _
    have hlim : Tendsto (fun r : ℝ =>
        ‖-Complex.log (1 - (r : ℂ) * z) - ∑ n ∈ Finset.Icc (1 : ℕ) M, ((r : ℂ) * z) ^ n / (n : ℂ)‖)
        (nhdsWithin 1 (Set.Iio 1))
        (nhds ‖-Complex.log (1 - z) - ∑ n ∈ Finset.Icc (1 : ℕ) M, z ^ n / (n : ℂ)‖) := by
      simpa using (hcont_log.sub hcont_sum).norm.tendsto
    have hev : ∀ᶠ (r : ℝ) in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)),
        ‖-Complex.log (1 - (r : ℂ) * z) - ∑ n ∈ Finset.Icc (1 : ℕ) M, ((r : ℂ) * z) ^ n / (n : ℂ)‖ ≤
          3 * B / (M : ℝ) := by
      have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) := by
        have h1 : Set.Iio (1 : ℝ) ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 1 := by
          ext x; simp [and_comm]
        rw [← h1]
        exact inter_mem_nhdsWithin _ (Ioi_mem_nhds zero_lt_one)
      filter_upwards [hmem] with r hr
      exact hlog_bound r hr.1.le hr.2 M hM1
    exact le_of_tendsto hlim hev
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (3 * B / ε)
  refine ⟨max M₀ 1, fun M hM => ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hlt : 3 * B / ε < M := lt_of_lt_of_le hM₀ (by exact_mod_cast le_trans (le_max_left _ _) hM)
  exact (hbound_1 M hM1).trans_lt ((div_lt_iff₀ hMp).mpr (by rw [div_lt_iff₀ hε] at hlt; linarith))

lemma gaussSum_mul_LFunction_one {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ^ 2 = 1) (hne : χ ≠ 1) :
    gaussSum χ ZMod.stdAddChar * χ.LFunction 1 =
      - ∑ a ∈ Finset.Ico 1 N, χ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod N)) := by
  have h1 : Tendsto (fun M => ∑ n ∈ Finset.Icc (1 : ℕ) M,
      gaussSum χ ZMod.stdAddChar * (χ n / (n : ℂ))) atTop
      (nhds (gaussSum χ ZMod.stdAddChar * χ.LFunction 1)) := by
    have h := (tendsto_partialSum_LFunction_one hne).const_mul (gaussSum χ ZMod.stdAddChar)
    simpa [Finset.mul_sum] using h
  have h2 : Tendsto (fun M => ∑ a ∈ Finset.Ico 1 N,
      χ a * (∑ n ∈ Finset.Icc (1 : ℕ) M, (ZMod.stdAddChar (a : ZMod N)) ^ n / (n : ℂ))) atTop
      (nhds (∑ a ∈ Finset.Ico 1 N, χ a * (-Complex.log (1 - ZMod.stdAddChar (a : ZMod N))))) := by
    refine tendsto_finsetSum _ fun a ha => ?_
    have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
    have haN : a < N := (Finset.mem_Ico.mp ha).2
    have hnorm : ‖ZMod.stdAddChar (a : ZMod N)‖ = 1 := by
      rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
    have hne1 : ZMod.stdAddChar (a : ZMod N) ≠ 1 := by
      intro h
      have h0 : (a : ZMod N) = 0 :=
        ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm)
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact (Nat.not_dvd_of_pos_of_lt ha1 haN) h0
    exact (tendsto_pow_div_nat_neg_log hnorm hne1).const_mul (χ a)
  have heq : ∀ M, ∑ n ∈ Finset.Icc (1 : ℕ) M, gaussSum χ ZMod.stdAddChar * (χ n / (n : ℂ)) =
      ∑ a ∈ Finset.Ico 1 N, χ a * (∑ n ∈ Finset.Icc (1 : ℕ) M, (ZMod.stdAddChar (a : ZMod N)) ^ n / (n : ℂ)) := by
    intro M
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hgs : gaussSum χ ZMod.stdAddChar * χ n =
        ∑ a ∈ Finset.Ico 1 N, χ a * (ZMod.stdAddChar (a : ZMod N)) ^ n := by
      have hms := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hprim (n : ZMod N)
      rw [chi_inv_eq hχ, mul_comm] at hms
      rw [← hms, gaussSum]
      have hrange : ∑ a : ZMod N, χ a * ZMod.stdAddChar.mulShift (n : ZMod N) a =
          ∑ a ∈ Finset.range N, χ a * ZMod.stdAddChar.mulShift (n : ZMod N) a := by
        refine Finset.sum_bij (fun a _ => a.val) (fun a _ => Finset.mem_range.mpr a.val_lt)
          (fun a _ b _ hab => ZMod.val_injective N hab)
          (fun k hk => ⟨(k : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
          (fun a _ => by simp)
      rw [hrange]
      have hNpos : 0 < N := NeZero.pos N
      have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h0 : χ (0 : ZMod N) = 0 := by
        have hN3 := level_ge_three_of_primitive hprim hne
        exact MulChar.map_nonunit χ (by
          rw [isUnit_iff_exists_inv]; rintro ⟨b, hb⟩
          have h01 : (0 : ZMod N) = 1 := by simpa using hb
          have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
          exact zero_ne_one h01)
      simp only [Nat.cast_zero, h0, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [AddChar.mulShift_apply, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    calc gaussSum χ ZMod.stdAddChar * (χ n / (n : ℂ))
        = (gaussSum χ ZMod.stdAddChar * χ n) / (n : ℂ) := by ring
      _ = (∑ a ∈ Finset.Ico 1 N, χ a * (ZMod.stdAddChar (a : ZMod N)) ^ n) / (n : ℂ) := by rw [hgs]
      _ = ∑ a ∈ Finset.Ico 1 N, χ a * ((ZMod.stdAddChar (a : ZMod N)) ^ n / (n : ℂ)) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
  have huniq := tendsto_nhds_unique (h1.congr heq) h2
  rw [huniq]
  simp [Finset.sum_neg_distrib]

lemma log_one_sub_stdAddChar {N : ℕ} [NeZero N] {a : ℕ} (ha1 : 1 ≤ a) (haN : a < N) :
    Complex.log (1 - ZMod.stdAddChar (a : ZMod N)) =
      (Real.log (2 * Real.sin (Real.pi * a / N)) : ℂ) +
        Complex.I * (Real.pi * a / N - Real.pi / 2) := by
  let θ : ℝ := Real.pi * a / N
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hθ0 : 0 < θ := div_pos (mul_pos Real.pi_pos ha_pos) hN_pos
  have hθpi : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (NeZero.pos N))]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast haN) Real.pi_pos
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hstd : ZMod.stdAddChar (a : ZMod N) = Complex.exp (2 * Real.pi * Complex.I * a / N) := by
    simpa [Int.cast_natCast] using ZMod.stdAddChar_coe (N := N) (a : ℤ)
  have hpolar : 1 - ZMod.stdAddChar (a : ZMod N) =
      Complex.exp ((Real.log (2 * Real.sin θ) : ℂ) + Complex.I * (θ - Real.pi / 2)) := by
    rw [hstd, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity)]
    have h2θ : (2 * Real.pi * Complex.I * a / N : ℂ) = 2 * θ * Complex.I := by
      dsimp [θ]; push_cast; ring
    rw [h2θ]
    have h1 : Complex.exp (Complex.I * (θ - Real.pi / 2)) =
        Complex.exp ((θ - Real.pi / 2 : ℝ) * Complex.I) := by congr 1; push_cast; ring
    rw [h1, Complex.exp_mul_I, Complex.exp_mul_I]
    have hcos : Complex.cos (θ - Real.pi / 2 : ℝ) = Complex.sin θ := by
      rw [← Complex.ofReal_cos, Real.cos_sub_pi_div_two, Complex.ofReal_sin]
    have hsin' : Complex.sin (θ - Real.pi / 2 : ℝ) = -Complex.cos θ := by
      rw [← Complex.ofReal_sin, Real.sin_sub_pi_div_two, Complex.ofReal_neg, Complex.ofReal_cos]
    have hcos2 : Complex.cos (2 * (θ : ℂ)) = 1 - 2 * Complex.sin (θ : ℂ) ^ 2 := by
      have hc := Complex.cos_two_mul (θ : ℂ)
      have hsq := Complex.sin_sq_add_cos_sq (θ : ℂ)
      linear_combination hc + 2 * hsq
    have hsin2 : Complex.sin (2 * (θ : ℂ)) = 2 * Complex.sin (θ : ℂ) * Complex.cos (θ : ℂ) :=
      Complex.sin_two_mul (θ : ℂ)
    rw [hcos, hsin', hcos2, hsin2]
    push_cast
    ring
  have him : ((Real.log (2 * Real.sin θ) : ℂ) + Complex.I * ((θ : ℂ) - Real.pi / 2)).im = θ - Real.pi / 2 := by
    simp [Complex.add_im, Complex.mul_im]
  rw [hpolar, Complex.log_exp (by rw [him]; linarith) (by rw [him]; linarith)]
  dsimp [θ]
  push_cast
  ring

end ClosedFormL1

/-! ### Section 4: Primitive lower bound `1 / (4 * √N) ≤ ‖L(1, χ)‖` (odd and even cases) -/

section PrimitiveLowerBound

lemma odd_sum_congruence {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ^ 2 = 1) (b : ℕ) (hb : Nat.Coprime b N) :
    (N : ℤ) ∣ ((b : ℤ) - chiInt χ b) * ∑ a ∈ Finset.Ico 1 N, (a : ℤ) * chiInt χ a := by
  let S : ℤ := ∑ a ∈ Finset.Ico 1 N, (a : ℤ) * chiInt χ a
  have hmod : ∀ a ∈ Finset.Ico 1 N,
      (b : ℤ) * a = ((b * a) % N : ℕ) + (N : ℤ) * ((b * a) / N : ℕ) := by
    intro a _
    have h := (Nat.mod_add_div (b * a) N).symm
    exact_mod_cast h
  have h1 : (b : ℤ) * S = (∑ a ∈ Finset.Ico 1 N, (((b * a) % N : ℕ) : ℤ) * chiInt χ a) +
      (N : ℤ) * ∑ a ∈ Finset.Ico 1 N, (((b * a) / N : ℕ) : ℤ) * chiInt χ a := by
    dsimp [S]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hm := hmod a ha
    calc (b : ℤ) * ((a : ℤ) * chiInt χ a) = ((b : ℤ) * a) * chiInt χ a := by ring
      _ = ((((b * a) % N : ℕ) : ℤ) + (N : ℤ) * (((b * a) / N : ℕ) : ℤ)) * chiInt χ a := by rw [hm]
      _ = (((b * a) % N : ℕ) : ℤ) * chiInt χ a + (N : ℤ) * ((((b * a) / N : ℕ) : ℤ) * chiInt χ a) := by ring
  have h2 : ∑ a ∈ Finset.Ico 1 N, (((b * a) % N : ℕ) : ℤ) * chiInt χ a =
      chiInt χ b * S := by
    have hunit : IsUnit (b : ZMod N) := (ZMod.isUnit_iff_coprime b N).mpr hb
    have hchib2 : chiInt χ b * chiInt χ b = 1 := by
      apply Int.cast_injective (α := ℂ)
      push_cast
      rw [chiInt_cast hχ, chi_sq_apply hχ, if_pos hunit]
    have hbij : ∑ a ∈ Finset.Ico 1 N, (((b * a) % N : ℕ) : ℤ) * chiInt χ (b * a : ℕ) = S := by
      refine Finset.sum_bij (fun a _ => (b * a) % N) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_Ico] at ha ⊢
        refine ⟨?_, Nat.mod_lt _ (NeZero.pos N)⟩
        by_contra h0
        have hdvd : N ∣ b * a := Nat.dvd_of_mod_eq_zero (by omega)
        have hdvd' : N ∣ a := (Nat.Coprime.symm hb).dvd_of_dvd_mul_left hdvd
        exact Nat.not_dvd_of_pos_of_lt ha.1 ha.2 hdvd'
      · intro a₁ ha₁ a₂ ha₂ heq
        have hzm : ((b * a₁ : ℕ) : ZMod N) = ((b * a₂ : ℕ) : ZMod N) := by
          have h' : (((b * a₁) % N : ℕ) : ZMod N) = (((b * a₂) % N : ℕ) : ZMod N) := congrArg Nat.cast heq
          simpa [ZMod.natCast_mod] using h'
        push_cast at hzm
        obtain ⟨u, hu⟩ := hunit
        rw [← hu] at hzm
        have haeq : (a₁ : ZMod N) = (a₂ : ZMod N) := by
          have := congrArg (fun x : ZMod N => ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * x) hzm
          simpa [← mul_assoc] using this
        have hv := congrArg ZMod.val haeq
        rwa [ZMod.val_natCast_of_lt (Finset.mem_Ico.mp ha₁).2,
          ZMod.val_natCast_of_lt (Finset.mem_Ico.mp ha₂).2] at hv
      · intro c hc
        let u := hunit.unit
        let a := ((u⁻¹ : (ZMod N)ˣ).val * (c : ZMod N)).val
        have ha_lt : a < N := ZMod.val_lt _
        have hba : (b : ZMod N) * (a : ZMod N) = (c : ZMod N) := by
          simp only [a, ZMod.natCast_zmod_val]
          rw [← mul_assoc]
          have : (b : ZMod N) * (u⁻¹ : (ZMod N)ˣ).val = 1 := by
            change u.val * (u⁻¹ : (ZMod N)ˣ).val = 1
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          rw [this, one_mul]
        have ha_pos : 1 ≤ a := by
          by_contra h0
          have ha0 : a = 0 := by omega
          rw [ha0, Nat.cast_zero, mul_zero] at hba
          have hdvd : N ∣ c := (ZMod.natCast_eq_zero_iff c N).mp hba.symm
          exact Nat.not_dvd_of_pos_of_lt (Finset.mem_Ico.mp hc).1 (Finset.mem_Ico.mp hc).2 hdvd
        refine ⟨a, Finset.mem_Ico.mpr ⟨ha_pos, ha_lt⟩, ?_⟩
        have hmod_c : ((b * a) % N : ℕ) = ((b : ZMod N) * (a : ZMod N)).val := by
          rw [← Nat.cast_mul, ZMod.val_natCast]
        rw [hmod_c, hba, ZMod.val_natCast_of_lt (Finset.mem_Ico.mp hc).2]
      · intro a _
        congr 1
        have : (((b * a) % N : ℕ) : ZMod N) = ((b * a : ℕ) : ZMod N) := ZMod.natCast_mod _ _
        rw [this]
    have hmul_S : chiInt χ b * S =
        chiInt χ b * ∑ a ∈ Finset.Ico 1 N, (((b * a) % N : ℕ) : ℤ) * chiInt χ (b * a : ℕ) := by
      rw [hbij]
    rw [hmul_S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcm : chiInt χ ((b * a : ℕ) : ZMod N) = chiInt χ b * chiInt χ a := by
      push_cast; exact chiInt_mul hχ _ _
    rw [hcm]
    calc (((b * a) % N : ℕ) : ℤ) * chiInt χ a
        = (((b * a) % N : ℕ) : ℤ) * ((chiInt χ b * chiInt χ b) * chiInt χ a) := by
          rw [hchib2, one_mul]
      _ = chiInt χ b * ((((b * a) % N : ℕ) : ℤ) * (chiInt χ b * chiInt χ a)) := by ring
  refine ⟨∑ a ∈ Finset.Ico 1 N, (((b * a) / N : ℕ) : ℤ) * chiInt χ a, ?_⟩
  linarith

lemma dvd_twelve_mul_odd_sum {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ^ 2 = 1) :
    (N : ℤ) ∣ 12 * ∑ a ∈ Finset.Ico 1 N, (a : ℤ) * chiInt χ a := by
  let S : ℤ := ∑ a ∈ Finset.Ico 1 N, (a : ℤ) * chiInt χ a
  -- Show for every prime power `p ^ e ∣ N`, `p ^ e ∣ 12 * S`.
  suffices hpp : ∀ p : ℕ, p.Prime → ∀ e : ℕ, p ^ e ∣ N → ((p ^ e : ℕ) : ℤ) ∣ 12 * S by
    have hprod : N = ∏ p ∈ N.primeFactors, p ^ (N.factorization p) :=
      (Nat.prod_factorization_pow_eq_self (NeZero.ne N)).symm
    have hprod_z : (N : ℤ) = ∏ p ∈ N.primeFactors, ((p ^ (N.factorization p) : ℕ) : ℤ) := by
      rw [← Nat.cast_prod, ← hprod]
    rw [hprod_z]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro p hp q hq hpq
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq |>.pow _ _).isCoprime
    · intro p hp
      exact hpp p (Nat.prime_of_mem_primeFactors hp) _ (Nat.ordProj_dvd N p)
  intro p hp e hpe
  by_cases he0 : e = 0
  · subst he0; simp
  -- Split `N = p ^ k * m` with `p ∤ m`
  let k := N.factorization p
  let m := N / p ^ k
  have hpk_dvd : p ^ k ∣ N := Nat.ordProj_dvd N p
  have hN_eq : p ^ k * m = N := Nat.mul_div_cancel' hpk_dvd
  have hcop : Nat.Coprime (p ^ k) m := by
    have hm_ndvd : ¬ p ∣ m := by
      intro hd
      have h1 : p ^ (k + 1) ∣ N := by
        rw [← hN_eq, pow_succ]; exact mul_dvd_mul_left (p ^ k) hd
      have h2 := (Nat.Prime.pow_dvd_iff_le_factorization hp (NeZero.ne N)).mp h1
      omega
    exact (hp.coprime_iff_not_dvd.mpr hm_ndvd).pow_left k
  have hek : e ≤ k := (Nat.Prime.pow_dvd_iff_le_factorization hp (NeZero.ne N)).mp hpe
  -- Helper: find `b : ℕ` with `b ≡ r [MOD p^k]` and `b ≡ 1 [MOD m]`
  have hcrt : ∀ r : ℕ, Nat.Coprime r p → ∃ b : ℕ, Nat.Coprime b N ∧ b % p ^ k = r % p ^ k := by
    intro r hrp
    let x := Nat.chineseRemainder hcop r 1
    refine ⟨x.1, ?_, ?_⟩
    · rw [← hN_eq, Nat.coprime_mul_iff_right]
      refine ⟨?_, ?_⟩
      · have h1 : Nat.Coprime r (p ^ k) := hrp.pow_right k
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, x.2.1, ← Nat.gcd_rec, Nat.gcd_comm]
        exact h1
      · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, x.2.2, ← Nat.gcd_rec, Nat.gcd_comm]
        exact Nat.coprime_one_left m
    · exact x.2.1
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨b, hbN, hbmod⟩ := hcrt 3 (by norm_num)
    have hcong := odd_sum_congruence hχ b hbN
    have hpk_dvd_b : ((2 ^ k : ℕ) : ℤ) ∣ ((b : ℤ) - chiInt χ b) * S :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hpk_dvd) hcong
    by_cases hk2 : k ≤ 2
    · have h2e4 : 2 ^ e ∣ 12 := by
        have he2 : e ≤ 2 := le_trans hek hk2
        interval_cases e <;> norm_num
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h2e4) S
    · have hk3 : 3 ≤ k := by omega
      have h8dvd : 8 ∣ 2 ^ k := by
        have : (8 : ℕ) = 2 ^ 3 := by norm_num
        rw [this]; exact Nat.pow_dvd_pow 2 hk3
      have hb8 : b % 8 = 3 := by
        have h1 : b % 8 = (b % 2 ^ k) % 8 := (Nat.mod_mod_of_dvd b h8dvd).symm
        have h2 : 3 % 8 = (3 % 2 ^ k) % 8 := (Nat.mod_mod_of_dvd 3 h8dvd).symm
        rw [h1, hbmod, ← h2]
      have hchi := abs_le.mp (chiInt_abs_le_one χ b)
      have hb_ge3 : (3 : ℤ) ≤ b := by
        have : 3 ≤ b := by omega
        exact_mod_cast this
      have hne0 : (b : ℤ) - chiInt χ b ≠ 0 := by omega
      have hval2 : ((b : ℤ) - chiInt χ b).natAbs.factorization 2 ≤ 2 := by
        by_contra hgt
        push Not at hgt
        have h8 : 8 ∣ ((b : ℤ) - chiInt χ b).natAbs := by
          have : (8 : ℕ) = 2 ^ 3 := by norm_num
          rw [this]
          exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Int.natAbs_ne_zero.mpr hne0)).mpr hgt
        have hmod8 : ((b : ℤ) - chiInt χ b) % 8 = 0 := Int.emod_eq_zero_of_dvd (Int.natCast_dvd.mpr h8)
        have hb8z : (b : ℤ) % 8 = 3 := by exact_mod_cast hb8
        omega
      have hdvd_nat : 2 ^ k ∣ ((b : ℤ) - chiInt χ b).natAbs * S.natAbs := by
        rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp hpk_dvd_b
      have h2k_S : 2 ^ (k - 2) ∣ S.natAbs := by
        have hcop2 : Nat.Coprime (2 ^ (k - 2)) (((b : ℤ) - chiInt χ b).natAbs / 2 ^ (((b : ℤ) - chiInt χ b).natAbs.factorization 2)) := by
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (Int.natAbs_ne_zero.mpr hne0))).pow_left _
        have hfac : ((b : ℤ) - chiInt χ b).natAbs =
            2 ^ (((b : ℤ) - chiInt χ b).natAbs.factorization 2) *
              (((b : ℤ) - chiInt χ b).natAbs / 2 ^ (((b : ℤ) - chiInt χ b).natAbs.factorization 2)) :=
          (Nat.mul_div_cancel' (Nat.ordProj_dvd _ 2)).symm
        rw [hfac, mul_assoc] at hdvd_nat
        have hdiv : 2 ^ (k - 2) ∣ (((b : ℤ) - chiInt χ b).natAbs / 2 ^ (((b : ℤ) - chiInt χ b).natAbs.factorization 2)) * S.natAbs := by
          have hpow_le : 2 ^ (((b : ℤ) - chiInt χ b).natAbs.factorization 2) * 2 ^ (k - 2) ∣ 2 ^ k := by
            rw [← pow_add]; exact Nat.pow_dvd_pow 2 (by omega)
          exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp (dvd_trans hpow_le hdvd_nat)
        exact hcop2.dvd_of_dvd_mul_left hdiv
      have h2k_12S : 2 ^ k ∣ 12 * S.natAbs := by
        have h1 : 2 ^ k = 2 ^ 2 * 2 ^ (k - 2) := by rw [← pow_add]; congr 1; omega
        rw [h1]
        exact mul_dvd_mul (by norm_num : 2 ^ 2 ∣ 12) h2k_S
      have h2e_12S : 2 ^ e ∣ (12 * S).natAbs := by
        rw [Int.natAbs_mul]; exact dvd_trans (Nat.pow_dvd_pow 2 hek) h2k_12S
      exact Int.natCast_dvd.mpr h2e_12S
  · -- `p ≥ 3` (odd prime!)
    obtain ⟨b, hbN, hbmod⟩ := hcrt 2 (by
      exact (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
    have hcong := odd_sum_congruence hχ b hbN
    have hpk_dvd_b : ((p ^ k : ℕ) : ℤ) ∣ ((b : ℤ) - chiInt χ b) * S :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hpk_dvd) hcong
    have hb_modp : b % p = 2 % p := by
      have hpdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
      have h1 : b % p = (b % p ^ k) % p := (Nat.mod_mod_of_dvd b hpdvd).symm
      have h2 : 2 % p = (2 % p ^ k) % p := (Nat.mod_mod_of_dvd 2 hpdvd).symm
      rw [h1, hbmod, ← h2]
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    by_cases hp3eq : p = 3
    · subst hp3eq
      by_cases hk1 : k ≤ 1
      · have h3e12 : 3 ^ e ∣ 12 := by
          have he1 : e ≤ 1 := le_trans hek hk1
          interval_cases e <;> norm_num
        exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h3e12) S
      · have hk2 : 2 ≤ k := by omega
        have h9dvd : 9 ∣ 3 ^ k := by
          have : (9 : ℕ) = 3 ^ 2 := by norm_num
          rw [this]; exact Nat.pow_dvd_pow 3 hk2
        have hb9 : b % 9 = 2 := by
          have h1 : b % 9 = (b % 3 ^ k) % 9 := (Nat.mod_mod_of_dvd b h9dvd).symm
          have h2 : 2 % 9 = (2 % 3 ^ k) % 9 := (Nat.mod_mod_of_dvd 2 h9dvd).symm
          rw [h1, hbmod, ← h2]
        have hchi := abs_le.mp (chiInt_abs_le_one χ b)
        have hb_ge2 : (2 : ℤ) ≤ b := by
          have : 2 ≤ b := by omega
          exact_mod_cast this
        have hne0 : (b : ℤ) - chiInt χ b ≠ 0 := by omega
        have hval3 : ((b : ℤ) - chiInt χ b).natAbs.factorization 3 ≤ 1 := by
          by_contra hgt
          push Not at hgt
          have h9 : 9 ∣ ((b : ℤ) - chiInt χ b).natAbs := by
            have : (9 : ℕ) = 3 ^ 2 := by norm_num
            rw [this]
            exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (Int.natAbs_ne_zero.mpr hne0)).mpr hgt
          have hmod9 : ((b : ℤ) - chiInt χ b) % 9 = 0 := Int.emod_eq_zero_of_dvd (Int.natCast_dvd.mpr h9)
          have hb9z : (b : ℤ) % 9 = 2 := by exact_mod_cast hb9
          omega
        have hdvd_nat : 3 ^ k ∣ ((b : ℤ) - chiInt χ b).natAbs * S.natAbs := by
          rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp hpk_dvd_b
        have h3k_S : 3 ^ (k - 1) ∣ S.natAbs := by
          have hcop3 : Nat.Coprime (3 ^ (k - 1)) (((b : ℤ) - chiInt χ b).natAbs / 3 ^ (((b : ℤ) - chiInt χ b).natAbs.factorization 3)) :=
            (Nat.prime_three.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_three (Int.natAbs_ne_zero.mpr hne0))).pow_left _
          have hfac : ((b : ℤ) - chiInt χ b).natAbs =
              3 ^ (((b : ℤ) - chiInt χ b).natAbs.factorization 3) *
                (((b : ℤ) - chiInt χ b).natAbs / 3 ^ (((b : ℤ) - chiInt χ b).natAbs.factorization 3)) :=
            (Nat.mul_div_cancel' (Nat.ordProj_dvd _ 3)).symm
          rw [hfac, mul_assoc] at hdvd_nat
          have hdiv : 3 ^ (k - 1) ∣ (((b : ℤ) - chiInt χ b).natAbs / 3 ^ (((b : ℤ) - chiInt χ b).natAbs.factorization 3)) * S.natAbs := by
            have hpow_le : 3 ^ (((b : ℤ) - chiInt χ b).natAbs.factorization 3) * 3 ^ (k - 1) ∣ 3 ^ k := by
              rw [← pow_add]; exact Nat.pow_dvd_pow 3 (by omega)
            exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp (dvd_trans hpow_le hdvd_nat)
          exact hcop3.dvd_of_dvd_mul_left hdiv
        have h3k_12S : 3 ^ k ∣ 12 * S.natAbs := by
          have h1 : 3 ^ k = 3 * 3 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
          rw [h1]
          exact mul_dvd_mul (by norm_num : 3 ∣ 12) h3k_S
        have h3e_12S : 3 ^ e ∣ (12 * S).natAbs := by
          rw [Int.natAbs_mul]; exact dvd_trans (Nat.pow_dvd_pow 3 hek) h3k_12S
        exact Int.natCast_dvd.mpr h3e_12S
    · -- `p ≥ 5`: `p ∤ (b - chiInt χ b)`, so `p ^ k ∣ S`!
      have hp5 : 5 ≤ p := by
        by_contra hlt; push Not at hlt
        have hp4 : p = 4 := by omega
        subst hp4; exact absurd hp (by decide)
      have hndvd : ¬ p ∣ ((b : ℤ) - chiInt χ b).natAbs := by
        intro hd
        have hmodp : ((b : ℤ) - chiInt χ b) % p = 0 := Int.emod_eq_zero_of_dvd (Int.natCast_dvd.mpr hd)
        have hbp : (b : ℤ) % p = 2 := by
          have : b % p = 2 := by rw [hb_modp, Nat.mod_eq_of_lt (by omega)]
          exact_mod_cast this
        have hchi := abs_le.mp (chiInt_abs_le_one χ b)
        have hpz : (5 : ℤ) ≤ p := by exact_mod_cast hp5
        have h2p : (2 : ℤ) % p = 2 := Int.emod_eq_of_lt (by norm_num) (by omega)
        have hrem : ((b : ℤ) - chiInt χ b) % p = (2 - chiInt χ b) % p := by
          rw [Int.sub_emod, hbp, ← h2p, ← Int.sub_emod, h2p]
        rw [hrem] at hmodp
        have hlt : 0 < 2 - chiInt χ b ∧ 2 - chiInt χ b < p := by omega
        have heq : (2 - chiInt χ b) % p = 2 - chiInt χ b := Int.emod_eq_of_lt (by omega) hlt.2
        omega
      have hcop_p : Nat.Coprime (p ^ k) ((b : ℤ) - chiInt χ b).natAbs :=
        (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
      have hdvd_nat : p ^ k ∣ ((b : ℤ) - chiInt χ b).natAbs * S.natAbs := by
        rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp hpk_dvd_b
      have hpk_S : p ^ k ∣ S.natAbs := hcop_p.dvd_of_dvd_mul_left hdvd_nat
      exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (dvd_trans (Nat.pow_dvd_pow p hek) hpk_S)) 12

lemma primitive_odd_lower_bound {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ^ 2 = 1) (hne : χ ≠ 1) (hodd : χ (-1) = -1) :
    (1 : ℝ) / (4 * Real.sqrt N) ≤ ‖χ.LFunction 1‖ := by
  have hgsL := gaussSum_mul_LFunction_one hprim hχ hne
  have hreal_cancel : ∑ a ∈ Finset.Ico 1 N, χ a * (Real.log (2 * Real.sin (Real.pi * a / N)) : ℂ) = 0 := by
    have hpair : ∑ a ∈ Finset.Ico 1 N, χ a * (Real.log (2 * Real.sin (Real.pi * a / N)) : ℂ) =
        - ∑ a ∈ Finset.Ico 1 N, χ a * (Real.log (2 * Real.sin (Real.pi * a / N)) : ℂ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun a _ => N - a)
        (fun a ha => by simp only [Finset.mem_Ico] at ha ⊢; omega)
        (fun a₁ ha₁ a₂ ha₂ hab => by simp only [Finset.mem_Ico] at ha₁ ha₂; omega)
        (fun a ha => ⟨N - a, by simp only [Finset.mem_Ico] at ha ⊢; omega, by simp only [Finset.mem_Ico] at ha; omega⟩)
        ?_
      intro a ha
      have haN : a < N := (Finset.mem_Ico.mp ha).2
      have hchi_neg : χ ((N - a : ℕ) : ZMod N) = -χ a := by
        have h1 : ((N - a : ℕ) : ZMod N) = -(a : ZMod N) := by
          rw [Nat.cast_sub haN.le, ZMod.natCast_self, zero_sub]
        rw [h1, ← neg_one_mul, map_mul, hodd, neg_one_mul]
      have hsin_eq : Real.sin (Real.pi * (N - a : ℕ) / N) = Real.sin (Real.pi * a / N) := by
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
        have harg : Real.pi * (N - a : ℕ) / N = Real.pi - Real.pi * a / N := by
          rw [Nat.cast_sub haN.le]; field_simp
        rw [harg, Real.sin_pi_sub]
      rw [hchi_neg, hsin_eq]; ring
    have h2 : (2 : ℂ) * ∑ a ∈ Finset.Ico 1 N, χ a * (Real.log (2 * Real.sin (Real.pi * a / N)) : ℂ) = 0 := by
      linear_combination hpair
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hconst_cancel : ∑ a ∈ Finset.Ico 1 N, χ a = 0 := by
    have h0 := chi_sum_eq_zero hne
    have hrange : ∑ a : ZMod N, χ a = ∑ a ∈ Finset.range N, χ a := by
      refine Finset.sum_bij (fun a _ => a.val) (fun a _ => Finset.mem_range.mpr a.val_lt)
        (fun a _ b _ hab => ZMod.val_injective N hab)
        (fun k hk => ⟨(k : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun a _ => by simp)
    rw [hrange] at h0
    have hN3 := level_ge_three_of_primitive hprim hne
    have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at h0
    have hchi0 : χ (0 : ZMod N) = 0 := by
      exact MulChar.map_nonunit χ (by
        rw [isUnit_iff_exists_inv]; rintro ⟨b, hb⟩
        have h01 : (0 : ZMod N) = 1 := by simpa using hb
        have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
        exact zero_ne_one h01)
    simpa [hchi0] using h0
  let S : ℤ := ∑ a ∈ Finset.Ico 1 N, (a : ℤ) * chiInt χ a
  have heval : gaussSum χ ZMod.stdAddChar * χ.LFunction 1 =
      -Complex.I * (Real.pi / N) * (S : ℂ) := by
    rw [hgsL]
    have hsum : ∑ a ∈ Finset.Ico 1 N, χ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod N)) =
        Complex.I * (Real.pi / N) * (S : ℂ) := by
      have h1 : ∑ a ∈ Finset.Ico 1 N, χ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod N)) =
          (∑ a ∈ Finset.Ico 1 N, χ a * (Real.log (2 * Real.sin (Real.pi * a / N)) : ℂ)) +
          Complex.I * (Real.pi / N) * (∑ a ∈ Finset.Ico 1 N, (a : ℂ) * χ a) -
          Complex.I * (Real.pi / 2) * (∑ a ∈ Finset.Ico 1 N, χ a) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [log_one_sub_stdAddChar (Finset.mem_Ico.mp ha).1 (Finset.mem_Ico.mp ha).2]
        ring
      rw [h1, hreal_cancel, hconst_cancel, zero_add, mul_zero, sub_zero]
      congr 1
      dsimp [S]; push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [chiInt_cast hχ]
    rw [hsum]; ring
  have hS_ne : S ≠ 0 := by
    intro h0
    have hzero : gaussSum χ ZMod.stdAddChar * χ.LFunction 1 = 0 := by rw [heval, h0]; simp
    rcases mul_eq_zero.mp hzero with hg | hL
    · exact gaussSum_ne_zero_of_primitive hprim hχ hg
    · exact χ.LFunction_apply_one_ne_zero hne hL
  have h12S : (N : ℤ) ≤ 12 * |S| := by
    have hdvd : (N : ℤ) ∣ 12 * S := dvd_twelve_mul_odd_sum hχ
    have hdvd_abs : (N : ℤ) ∣ |12 * S| := by
      rcases le_or_gt 0 (12 * S) with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd
    have hpos : (0 : ℤ) < |12 * S| := abs_pos.mpr (mul_ne_zero (by norm_num) hS_ne)
    have hle := Int.le_of_dvd hpos hdvd_abs
    rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 12)] at hle
  have hnorm := congrArg norm heval
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
    norm_gaussSum_eq_sqrt hprim hχ, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_natCast, Complex.norm_intCast] at hnorm
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h12Sr : (N : ℝ) ≤ 12 * |(S : ℝ)| := by exact_mod_cast h12S
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Real.sqrt N)]
  have hEq : ‖χ.LFunction 1‖ * Real.sqrt N = Real.pi / N * |(S : ℝ)| := by linarith
  have h4 : 1 ≤ 4 * (Real.pi / N * |(S : ℝ)|) := by
    have hmul : 12 * (N : ℝ) ≤ 4 * Real.pi * (12 * |(S : ℝ)|) := by nlinarith
    have : (1 : ℝ) * (12 * N) ≤ 4 * Real.pi * (12 * |(S : ℝ)|) := by linarith
    have hdiv : 1 ≤ 4 * Real.pi * (12 * |(S : ℝ)|) / (12 * N) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 12 * N)).mpr this
    have hsimp : 4 * Real.pi * (12 * |(S : ℝ)|) / (12 * N) = 4 * (Real.pi / N * |(S : ℝ)|) := by
      field_simp
    linarith
  linarith

lemma primitive_even_lower_bound {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ^ 2 = 1) (hne : χ ≠ 1) (heven : χ (-1) = 1) :
    (1 : ℝ) / (4 * Real.sqrt N) ≤ ‖χ.LFunction 1‖ := by
  have hN3 : 3 ≤ N := level_ge_three_of_primitive hprim hne
  have hgsL := gaussSum_mul_LFunction_one hprim hχ hne
  -- Imaginary part cancels because `χ (-1) = 1`
  have him_cancel : ∑ a ∈ Finset.Ico 1 N, χ a * (Complex.I * (Real.pi * a / N - Real.pi / 2)) = 0 := by
    have hpair : ∑ a ∈ Finset.Ico 1 N, χ a * (Complex.I * (Real.pi * a / N - Real.pi / 2)) =
        - ∑ a ∈ Finset.Ico 1 N, χ a * (Complex.I * (Real.pi * a / N - Real.pi / 2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun a _ => N - a)
        (fun a ha => by simp only [Finset.mem_Ico] at ha ⊢; omega)
        (fun a₁ ha₁ a₂ ha₂ hab => by simp only [Finset.mem_Ico] at ha₁ ha₂; omega)
        (fun a ha => ⟨N - a, by simp only [Finset.mem_Ico] at ha ⊢; omega, by simp only [Finset.mem_Ico] at ha; omega⟩)
        ?_
      intro a ha
      have haN : a < N := (Finset.mem_Ico.mp ha).2
      have hchi_eq : χ ((N - a : ℕ) : ZMod N) = χ a := by
        have h1 : ((N - a : ℕ) : ZMod N) = -(a : ZMod N) := by
          rw [Nat.cast_sub haN.le, ZMod.natCast_self, zero_sub]
        rw [h1, ← neg_one_mul, map_mul, heven, one_mul]
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      rw [hchi_eq, Nat.cast_sub haN.le]
      field_simp; ring
    have h2 : (2 : ℂ) * ∑ a ∈ Finset.Ico 1 N, χ a * (Complex.I * (Real.pi * a / N - Real.pi / 2)) = 0 := by
      linear_combination hpair
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  -- Define `S_pos`, `S_neg` and `u : ℝ`
  let S_pos : Finset ℕ := (Finset.Ico 1 N).filter (fun a => χ a = 1)
  let S_neg : Finset ℕ := (Finset.Ico 1 N).filter (fun a => χ a = -1)
  have hsin_pos : ∀ a ∈ Finset.Ico 1 N, 0 < 2 * Real.sin (Real.pi * a / N) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
    have haN : a < N := (Finset.mem_Ico.mp ha).2
    have hθ0 : 0 < Real.pi * a / N := by positivity
    have hθpi : Real.pi * a / N < Real.pi := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr (NeZero.pos N))]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast haN) Real.pi_pos
    exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi)
  let u : ℝ := (∏ a ∈ S_pos, (2 * Real.sin (Real.pi * a / N))) /
    (∏ a ∈ S_neg, (2 * Real.sin (Real.pi * a / N)))
  have hu_pos : 0 < u :=
    div_pos (Finset.prod_pos fun a ha => hsin_pos a (Finset.mem_filter.mp ha).1)
      (Finset.prod_pos fun a ha => hsin_pos a (Finset.mem_filter.mp ha).1)
  have heval : gaussSum χ ZMod.stdAddChar * χ.LFunction 1 = -(Real.log u : ℂ) := by
    rw [hgsL]
    have hsum : ∑ a ∈ Finset.Ico 1 N, χ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod N)) =
        (Real.log u : ℂ) := by
      have h1 : ∑ a ∈ Finset.Ico 1 N, χ a * Complex.log (1 - ZMod.stdAddChar (a : ZMod N)) =
          (∑ a ∈ Finset.Ico 1 N, χ a * (Real.log (2 * Real.sin (Real.pi * a / N)) : ℂ)) +
          ∑ a ∈ Finset.Ico 1 N, χ a * (Complex.I * (Real.pi * a / N - Real.pi / 2)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [log_one_sub_stdAddChar (Finset.mem_Ico.mp ha).1 (Finset.mem_Ico.mp ha).2, mul_add]
      rw [h1, him_cancel, add_zero]
      have hlog_u : Real.log u =
          (∑ a ∈ S_pos, Real.log (2 * Real.sin (Real.pi * a / N))) -
          (∑ a ∈ S_neg, Real.log (2 * Real.sin (Real.pi * a / N))) := by
        dsimp [u]
        rw [Real.log_div (Finset.prod_pos fun a ha => hsin_pos a (Finset.mem_filter.mp ha).1).ne'
          (Finset.prod_pos fun a ha => hsin_pos a (Finset.mem_filter.mp ha).1).ne',
          Real.log_prod fun a ha => (hsin_pos a (Finset.mem_filter.mp ha).1).ne',
          Real.log_prod fun a ha => (hsin_pos a (Finset.mem_filter.mp ha).1).ne']
      rw [hlog_u, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_sum]
      have hpart : ∑ a ∈ Finset.Ico 1 N, χ a * (Real.log (2 * Real.sin (Real.pi * a / N)) : ℂ) =
          (∑ a ∈ S_pos, (Real.log (2 * Real.sin (Real.pi * a / N)) : ℂ)) -
          (∑ a ∈ S_neg, (Real.log (2 * Real.sin (Real.pi * a / N)) : ℂ)) := by
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        have hdisj : Disjoint S_pos S_neg := by
          rw [Finset.disjoint_left]; intro a ha1 ha2
          have h1 := (Finset.mem_filter.mp ha1).2
          have h2 := (Finset.mem_filter.mp ha2).2
          rw [h1] at h2; norm_num at h2
        have hsum_pos : ∑ a ∈ S_pos, (Real.log (2 * Real.sin (Real.pi * a / N)) : ℂ) =
            ∑ a ∈ S_pos, χ a * (Real.log (2 * Real.sin (Real.pi * a / N)) : ℂ) := by
          refine Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2, one_mul]
        have hsum_neg : ∑ a ∈ S_neg, -(Real.log (2 * Real.sin (Real.pi * a / N)) : ℂ) =
            ∑ a ∈ S_neg, χ a * (Real.log (2 * Real.sin (Real.pi * a / N)) : ℂ) := by
          refine Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]; ring
        rw [hsum_pos, hsum_neg, ← Finset.sum_union hdisj]
        refine (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_).symm
        intro a ha hnot
        rcases chi_eq_zero_or_one_or_neg_one hχ a with h0 | h1 | h1
        · rw [h0, zero_mul]
        · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h1⟩)) hnot
        · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, h1⟩)) hnot
      exact hpart
    rw [hsum]
  -- Now work in `L := CyclotomicField N ℚ` to prove `u + u⁻¹ ∈ ℤ`!
  have hNq : NeZero (N : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne N)⟩
  let L := CyclotomicField N ℚ
  have : IsCyclotomicExtension {N} ℚ L := @CyclotomicField.isCyclotomicExtension N inferInstance ℚ _ hNq
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {N} ℚ L
  let ζ : L := IsCyclotomicExtension.zeta N ℚ L
  have hζ : IsPrimitiveRoot ζ N := IsCyclotomicExtension.zeta_spec N ℚ L
  have hζ_int : IsIntegral ℤ ζ := hζ.isIntegral (NeZero.pos N)
  have hstd_prim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod N)) N := by
    have h1 : ZMod.stdAddChar (1 : ZMod N) = Complex.exp (2 * Real.pi * Complex.I / N) := by
      simpa using ZMod.stdAddChar_coe (N := N) 1
    rw [h1]
    exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  -- Ring homomorphism `emb : L →+* ℂ` sending `ζ ↦ stdAddChar 1`
  have hminpoly : minpoly ℚ ζ = Polynomial.cyclotomic N ℚ :=
    (hζ.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))).symm
  have hroot_std : Polynomial.aeval (ZMod.stdAddChar (1 : ZMod N)) (minpoly ℚ ζ) = 0 := by
    rw [hminpoly, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hstd_prim.isRoot_cyclotomic (NeZero.pos N)
  have hadj : Algebra.adjoin ℚ ({ζ} : Set L) = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  let emb : L →ₐ[ℚ] ℂ :=
    (hζ.powerBasis ℚ).lift (ZMod.stdAddChar (1 : ZMod N)) (by
      rw [IsPrimitiveRoot.powerBasis_gen]
      exact hroot_std)
  have hemb_ζ : emb ζ = ZMod.stdAddChar (1 : ZMod N) := by
    simpa [emb, IsPrimitiveRoot.powerBasis_gen] using
      (hζ.powerBasis ℚ).lift_gen (ZMod.stdAddChar (1 : ZMod N)) (by
        rw [IsPrimitiveRoot.powerBasis_gen]; exact hroot_std)
  have hemb_pow : ∀ a : ℕ, emb (ζ ^ a) = ZMod.stdAddChar (a : ZMod N) := by
    intro a
    rw [map_pow, hemb_ζ, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  let uL : L := (∏ a ∈ S_pos, (1 - ζ ^ a)) / (∏ a ∈ S_neg, (1 - ζ ^ a))
  have h1sub_ne : ∀ a ∈ Finset.Ico 1 N, (1 : L) - ζ ^ a ≠ 0 := by
    intro a ha h0
    have hpow1 : ζ ^ a = 1 := (sub_eq_zero.mp h0).symm
    have hdvd : N ∣ a := hζ.dvd_of_pow_eq_one a hpow1
    exact (Nat.not_dvd_of_pos_of_lt (Finset.mem_Ico.mp ha).1 (Finset.mem_Ico.mp ha).2) hdvd
  -- Compute `(emb uL) ^ 2 = (u : ℂ) ^ 2` by pairing `a` and `N - a`
  have hprod_sq : ∀ S : Finset ℕ, S ⊆ Finset.Ico 1 N →
      (∀ a ∈ S, N - a ∈ S) →
      (emb (∏ a ∈ S, (1 - ζ ^ a))) ^ 2 = ((∏ a ∈ S, (2 * Real.sin (Real.pi * a / N)) : ℝ) : ℂ) ^ 2 := by
    intro S hS hinv
    rw [map_prod, sq, sq]
    have hpair : ∏ a ∈ S, emb (1 - ζ ^ a) = ∏ a ∈ S, emb (1 - ζ ^ (N - a)) := by
      refine Finset.prod_bij (fun a _ => N - a) (fun a ha => hinv a ha)
        (fun a₁ ha₁ a₂ ha₂ hab => by
          have h1 := Finset.mem_Ico.mp (hS ha₁)
          have h2 := Finset.mem_Ico.mp (hS ha₂)
          omega)
        (fun a ha => ⟨N - a, hinv a ha, by
          have h1 := Finset.mem_Ico.mp (hS ha); omega⟩)
        (fun a ha => by
          have h1 := Finset.mem_Ico.mp (hS ha)
          congr 3; exact (Nat.sub_sub_self h1.2.le).symm)
    conv_lhs => rhs; rw [hpair]
    rw [← Finset.prod_mul_distrib, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a ha => ?_
    have haI : a ∈ Finset.Ico 1 N := hS ha
    have haN : a < N := (Finset.mem_Ico.mp haI).2
    rw [map_sub, map_one, map_sub, map_one, hemb_pow, hemb_pow]
    have hneg : ((N - a : ℕ) : ZMod N) = -(a : ZMod N) := by
      rw [Nat.cast_sub haN.le, ZMod.natCast_self, zero_sub]
    rw [hneg]
    have hstd1 : ZMod.stdAddChar (a : ZMod N) = Complex.exp (2 * Real.pi * Complex.I * a / N) := by
      simpa using ZMod.stdAddChar_coe (N := N) a
    have hstd2 : ZMod.stdAddChar (-(a : ZMod N)) = Complex.exp (-(2 * Real.pi * Complex.I * a / N)) := by
      rw [AddChar.map_neg_eq_inv, hstd1, ← Complex.exp_neg]
    rw [hstd1, hstd2]
    let w : ℂ := ((Real.pi * a / N : ℝ) : ℂ)
    have hw2 : (2 * Real.pi * Complex.I * a / N : ℂ) = w * Complex.I + w * Complex.I := by
      dsimp [w]; push_cast; ring
    have hprod_e : Complex.exp (2 * Real.pi * Complex.I * a / N) *
        Complex.exp (-(2 * Real.pi * Complex.I * a / N)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hsin : ((2 * Real.sin (Real.pi * a / N) : ℝ) : ℂ) =
        (Complex.exp (-(w * Complex.I)) - Complex.exp (w * Complex.I)) * Complex.I := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin]
      change 2 * Complex.sin w = _
      rw [Complex.sin]
      have hnegw : -(w * Complex.I) = -w * Complex.I := by ring
      rw [hnegw]
      ring
    have hsin_sq : ((2 * Real.sin (Real.pi * a / N) : ℝ) : ℂ) * ((2 * Real.sin (Real.pi * a / N) : ℝ) : ℂ) =
        2 - Complex.exp (2 * Real.pi * Complex.I * a / N) -
          Complex.exp (-(2 * Real.pi * Complex.I * a / N)) := by
      rw [hsin]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have he1 : Complex.exp (w * Complex.I) * Complex.exp (w * Complex.I) =
          Complex.exp (2 * Real.pi * Complex.I * a / N) := by
        rw [← Complex.exp_add, hw2]
      have he2 : Complex.exp (-(w * Complex.I)) * Complex.exp (-(w * Complex.I)) =
          Complex.exp (-(2 * Real.pi * Complex.I * a / N)) := by
        rw [← Complex.exp_add, hw2]; congr 1; ring
      have he3 : Complex.exp (w * Complex.I) * Complex.exp (-(w * Complex.I)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      linear_combination -(he1 + he2) + 2 * he3 +
        (Complex.exp (-(w * Complex.I)) - Complex.exp (w * Complex.I)) ^ 2 * hI2
    rw [hsin_sq]
    linear_combination hprod_e
  have hinv_pos : ∀ a ∈ S_pos, N - a ∈ S_pos := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    have ha1 := (Finset.mem_Ico.mp ha.1).1
    have haN := (Finset.mem_Ico.mp ha.1).2
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    have h1 : ((N - a : ℕ) : ZMod N) = -(a : ZMod N) := by
      rw [Nat.cast_sub haN.le, ZMod.natCast_self, zero_sub]
    rw [h1, ← neg_one_mul, map_mul, heven, one_mul, ha.2]
  have hinv_neg : ∀ a ∈ S_neg, N - a ∈ S_neg := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    have ha1 := (Finset.mem_Ico.mp ha.1).1
    have haN := (Finset.mem_Ico.mp ha.1).2
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    have h1 : ((N - a : ℕ) : ZMod N) = -(a : ZMod N) := by
      rw [Nat.cast_sub haN.le, ZMod.natCast_self, zero_sub]
    rw [h1, ← neg_one_mul, map_mul, heven, one_mul, ha.2]
  have hemb_uL_sq : (emb uL) ^ 2 = (u : ℂ) ^ 2 := by
    dsimp [uL, u]
    rw [map_div₀, div_pow, Complex.ofReal_div, div_pow,
      hprod_sq S_pos (Finset.filter_subset _ _) hinv_pos,
      hprod_sq S_neg (Finset.filter_subset _ _) hinv_neg]
  have hemb_uL_pm : emb uL = (u : ℂ) ∨ emb uL = -(u : ℂ) := sq_eq_sq_iff_eq_or_eq_neg.mp hemb_uL_sq
  have hnorm_emb_sum : ‖emb (uL + uL⁻¹)‖ = u + u⁻¹ := by
    rw [map_add, map_inv₀]
    rcases hemb_uL_pm with h | h
    · rw [h, ← Complex.ofReal_inv, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    · rw [h, inv_neg, ← neg_add, norm_neg, ← Complex.ofReal_inv, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  -- Show `IsIntegral ℤ uL` and `IsIntegral ℤ uL⁻¹` via a unit `b₀` with `χ b₀ = -1`
  have hb0_ex : ∃ b0 : ℕ, 1 ≤ b0 ∧ b0 < N ∧ Nat.Coprime b0 N ∧ χ b0 = -1 := by
    have hne_pt : ∃ x : ZMod N, χ x ≠ (1 : DirichletCharacter ℂ N) x := by
      by_contra hall
      push Not at hall
      exact hne (DFunLike.ext _ _ hall)
    obtain ⟨x, hx⟩ := hne_pt
    have hunit : IsUnit x := by
      by_contra hnu
      rw [MulChar.map_nonunit χ hnu, MulChar.map_nonunit 1 hnu] at hx
      exact hx rfl
    have hchix : χ x = -1 := by
      rcases chi_eq_zero_or_one_or_neg_one hχ x with h0 | h1 | hm1
      · have hsq := chi_sq_apply hχ x
        rw [if_pos hunit, h0, zero_mul] at hsq
        norm_num at hsq
      · rw [MulChar.one_apply hunit] at hx
        exact absurd h1 hx
      · exact hm1
    have hcop : Nat.Coprime x.val N := (ZMod.isUnit_iff_coprime x.val N).mp (by simpa using hunit)
    have hpos : 1 ≤ x.val := by
      by_contra h0
      have hx0 : x.val = 0 := by omega
      have : x = 0 := by rw [← ZMod.natCast_zmod_val x, hx0]; simp
      rw [this] at hunit
      have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
      exact not_isUnit_zero hunit
    exact ⟨x.val, hpos, x.val_lt, hcop, by simpa using hchix⟩
  obtain ⟨b0, hb0_1, hb0_lt, hb0_cop, hchi_b0⟩ := hb0_ex
  have hmul_bij : ∀ (b : ℕ), Nat.Coprime b N →
      ∀ (S₁ S₂ : Finset ℕ), S₁ ⊆ Finset.Ico 1 N → S₂ ⊆ Finset.Ico 1 N →
      (∀ a ∈ S₁, (a * b) % N ∈ S₂) → (∀ a ∈ S₂, (a * b) % N ∈ S₁) →
      (∀ a ∈ S₁, ∀ c ∈ S₁, (a * b) % N = (c * b) % N → a = c) →
      ∀ (f : ℕ → L), (∀ a ∈ S₂, f a = f a) →
      ∏ a ∈ S₂, (1 - ζ ^ a) = ∏ a ∈ S₁, (1 - ζ ^ (a * b)) := by
    intro b hbcop S₁ S₂ hS₁ hS₂ h12 h21 hinj _ _
    have hcard : S₁.card = S₂.card := by
      have hle1 : S₁.card ≤ S₂.card :=
        Finset.card_le_card_of_injOn (fun a => (a * b) % N) h12 (fun a ha c hc h => hinj a ha c hc h)
      have hle2 : S₂.card ≤ S₁.card :=
        Finset.card_le_card_of_injOn (fun a => (a * b) % N) h21 (fun a ha c hc h => by
          have haN : a < N := (Finset.mem_Ico.mp (hS₂ ha)).2
          have hcN : c < N := (Finset.mem_Ico.mp (hS₂ hc)).2
          have hz : ((a * b : ℕ) : ZMod N) = ((c * b : ℕ) : ZMod N) := by
            have h' : (((a * b) % N : ℕ) : ZMod N) = (((c * b) % N : ℕ) : ZMod N) := congrArg Nat.cast h
            simpa [ZMod.natCast_mod] using h'
          push_cast at hz
          obtain ⟨u, hu'⟩ := (ZMod.isUnit_iff_coprime b N).mpr hbcop
          rw [← hu'] at hz
          have hac : (a : ZMod N) = (c : ZMod N) := by
            have := congrArg (fun x : ZMod N => x * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) hz
            simpa [mul_assoc] using this
          have hval := congrArg ZMod.val hac
          rwa [ZMod.val_natCast_of_lt haN, ZMod.val_natCast_of_lt hcN] at hval)
      omega
    have hbij : ∏ a ∈ S₂, (1 - ζ ^ a) = ∏ a ∈ S₁, (1 - ζ ^ ((a * b) % N)) := by
      refine (Finset.prod_bij (fun a _ => (a * b) % N) (fun a ha => h12 a ha)
        (fun a ha c hc h => hinj a ha c hc h) ?_ (fun _ _ => rfl)).symm
      intro y hy
      have hsurj : Finset.image (fun a => (a * b) % N) S₁ = S₂ := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
          exact h12 a ha
        · rw [Finset.card_image_of_injOn (fun a ha c hc h => hinj a ha c hc h), hcard]
      rw [← hsurj] at hy
      rcases Finset.mem_image.mp hy with ⟨a, ha, hya⟩
      exact ⟨a, ha, hya⟩
    rw [hbij]
    refine Finset.prod_congr rfl fun a _ => ?_
    congr 1
    have hdiv : a * b = (a * b) % N + N * ((a * b) / N) := (Nat.mod_add_div (a * b) N).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have hinj_cop : ∀ b : ℕ, Nat.Coprime b N →
      ∀ a ∈ Finset.Ico 1 N, ∀ c ∈ Finset.Ico 1 N, (a * b) % N = (c * b) % N → a = c := by
    intro b hbcop a ha c hc h
    have haN : a < N := (Finset.mem_Ico.mp ha).2
    have hcN : c < N := (Finset.mem_Ico.mp hc).2
    have hz : ((a * b : ℕ) : ZMod N) = ((c * b : ℕ) : ZMod N) := by
      have h' : (((a * b) % N : ℕ) : ZMod N) = (((c * b) % N : ℕ) : ZMod N) := congrArg Nat.cast h
      simpa [ZMod.natCast_mod] using h'
    push_cast at hz
    obtain ⟨u, hu'⟩ := (ZMod.isUnit_iff_coprime b N).mpr hbcop
    rw [← hu'] at hz
    have hac : (a : ZMod N) = (c : ZMod N) := by
      have := congrArg (fun x : ZMod N => x * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) hz
      simpa [mul_assoc] using this
    have hval := congrArg ZMod.val hac
    rwa [ZMod.val_natCast_of_lt haN, ZMod.val_natCast_of_lt hcN] at hval
  have hmap_neg : ∀ (b : ℕ), Nat.Coprime b N → χ b = -1 →
      (∀ a ∈ S_pos, (a * b) % N ∈ S_neg) ∧ (∀ a ∈ S_neg, (a * b) % N ∈ S_pos) := by
    intro b hbcop hchib
    constructor
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      have hchi_ab : χ ((a * b) % N : ℕ) = -1 := by
        rw [ZMod.natCast_mod, Nat.cast_mul, map_mul, ha.2, hchib, one_mul]
      have hne0 : (a * b) % N ≠ 0 := by
        intro h0; rw [h0, Nat.cast_zero] at hchi_ab
        have hchi0 : χ (0 : ZMod N) = 0 := MulChar.map_nonunit χ (by
          have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
          exact not_isUnit_zero)
        rw [hchi0] at hchi_ab; norm_num at hchi_ab
      exact ⟨Finset.mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne0, Nat.mod_lt _ (NeZero.pos N)⟩, hchi_ab⟩
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      have hchi_ab : χ ((a * b) % N : ℕ) = 1 := by
        rw [ZMod.natCast_mod, Nat.cast_mul, map_mul, ha.2, hchib]; norm_num
      have hne0 : (a * b) % N ≠ 0 := by
        intro h0; rw [h0, Nat.cast_zero] at hchi_ab
        have hchi0 : χ (0 : ZMod N) = 0 := MulChar.map_nonunit χ (by
          have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
          exact not_isUnit_zero)
        rw [hchi0] at hchi_ab; norm_num at hchi_ab
      exact ⟨Finset.mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne0, Nat.mod_lt _ (NeZero.pos N)⟩, hchi_ab⟩
  have hgeom : ∀ a : ℕ, (1 : L) - ζ ^ (a * b0) = (1 - ζ ^ a) * ∑ j ∈ Finset.range b0, (ζ ^ a) ^ j := by
    intro a
    rw [pow_mul, mul_comm, geom_sum_mul_neg]
  have huL_int : IsIntegral ℤ uL := by
    have hnum : ∏ a ∈ S_pos, (1 - ζ ^ a) =
        (∏ a ∈ S_neg, (1 - ζ ^ a)) * ∏ a ∈ S_neg, ∑ j ∈ Finset.range b0, (ζ ^ a) ^ j := by
      have h1 := hmul_bij b0 hb0_cop S_neg S_pos (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hmap_neg b0 hb0_cop hchi_b0).2 (hmap_neg b0 hb0_cop hchi_b0).1
        (fun a ha c hc h => hinj_cop b0 hb0_cop a (Finset.mem_filter.mp ha).1 c (Finset.mem_filter.mp hc).1 h)
        (fun _ => 0) (fun _ _ => rfl)
      rw [h1, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun a _ => hgeom a
    have hden_ne : ∏ a ∈ S_neg, (1 - ζ ^ a) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a ha => h1sub_ne a (Finset.mem_filter.mp ha).1
    have huL_eq : uL = ∏ a ∈ S_neg, ∑ j ∈ Finset.range b0, (ζ ^ a) ^ j := by
      dsimp [uL]; rw [hnum, mul_div_cancel_left₀ _ hden_ne]
    rw [huL_eq]
    exact IsIntegral.prod _ fun a _ => IsIntegral.sum _ fun j _ => (hζ_int.pow a).pow j
  have huL_inv_int : IsIntegral ℤ uL⁻¹ := by
    have hnum : ∏ a ∈ S_neg, (1 - ζ ^ a) =
        (∏ a ∈ S_pos, (1 - ζ ^ a)) * ∏ a ∈ S_pos, ∑ j ∈ Finset.range b0, (ζ ^ a) ^ j := by
      have h1 := hmul_bij b0 hb0_cop S_pos S_neg (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hmap_neg b0 hb0_cop hchi_b0).1 (hmap_neg b0 hb0_cop hchi_b0).2
        (fun a ha c hc h => hinj_cop b0 hb0_cop a (Finset.mem_filter.mp ha).1 c (Finset.mem_filter.mp hc).1 h)
        (fun _ => 0) (fun _ _ => rfl)
      rw [h1, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun a _ => hgeom a
    have hden_ne : ∏ a ∈ S_pos, (1 - ζ ^ a) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a ha => h1sub_ne a (Finset.mem_filter.mp ha).1
    have huL_inv_eq : uL⁻¹ = ∏ a ∈ S_pos, ∑ j ∈ Finset.range b0, (ζ ^ a) ^ j := by
      dsimp [uL]; rw [inv_div, hnum, mul_div_cancel_left₀ _ hden_ne]
    rw [huL_inv_eq]
    exact IsIntegral.prod _ fun a _ => IsIntegral.sum _ fun j _ => (hζ_int.pow a).pow j
  -- Show `uL + uL⁻¹` is fixed by every `σ : L ≃ₐ[ℚ] L`
  have hgal_fix : ∀ σ : L ≃ₐ[ℚ] L, σ (uL + uL⁻¹) = uL + uL⁻¹ := by
    intro σ
    let bU : (ZMod N)ˣ := (IsCyclotomicExtension.autEquivPow L
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))) σ
    let b : ℕ := (bU : ZMod N).val
    have hbcop : Nat.Coprime b N := ZMod.val_coe_unit_coprime bU
    have hσζ : σ ζ = ζ ^ b := by
      have hspec := hζ.autToPow_spec ℚ σ
      simp [b, bU, hspec]
    have hσ_term : ∀ a : ℕ, σ (1 - ζ ^ a) = 1 - ζ ^ (a * b) := by
      intro a
      rw [map_sub, map_one, map_pow, hσζ, ← pow_mul, mul_comm]
    have hchib_pm : χ b = 1 ∨ χ b = -1 := by
      rcases chi_eq_zero_or_one_or_neg_one hχ (b : ZMod N) with h0 | h1 | hm1
      · have hsq := chi_sq_apply hχ (b : ZMod N)
        have hbu : IsUnit (b : ZMod N) := (ZMod.isUnit_iff_coprime b N).mpr hbcop
        rw [if_pos hbu, h0, zero_mul] at hsq
        norm_num at hsq
      · exact Or.inl h1
      · exact Or.inr hm1
    rcases hchib_pm with hchib1 | hchibm1
    · have hmap_same : (∀ a ∈ S_pos, (a * b) % N ∈ S_pos) ∧ (∀ a ∈ S_neg, (a * b) % N ∈ S_neg) := by
        constructor
        · intro a ha
          rw [Finset.mem_filter] at ha ⊢
          have hchi_ab : χ ((a * b) % N : ℕ) = 1 := by
            rw [ZMod.natCast_mod, Nat.cast_mul, map_mul, ha.2, hchib1, one_mul]
          have hne0 : (a * b) % N ≠ 0 := by
            intro h0; rw [h0, Nat.cast_zero] at hchi_ab
            have hchi0 : χ (0 : ZMod N) = 0 := MulChar.map_nonunit χ (by
              have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
              exact not_isUnit_zero)
            rw [hchi0] at hchi_ab; norm_num at hchi_ab
          exact ⟨Finset.mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne0, Nat.mod_lt _ (NeZero.pos N)⟩, hchi_ab⟩
        · intro a ha
          rw [Finset.mem_filter] at ha ⊢
          have hchi_ab : χ ((a * b) % N : ℕ) = -1 := by
            rw [ZMod.natCast_mod, Nat.cast_mul, map_mul, ha.2, hchib1, mul_one]
          have hne0 : (a * b) % N ≠ 0 := by
            intro h0; rw [h0, Nat.cast_zero] at hchi_ab
            have hchi0 : χ (0 : ZMod N) = 0 := MulChar.map_nonunit χ (by
              have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
              exact not_isUnit_zero)
            rw [hchi0] at hchi_ab; norm_num at hchi_ab
          exact ⟨Finset.mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne0, Nat.mod_lt _ (NeZero.pos N)⟩, hchi_ab⟩
      have hσ_pos : σ (∏ a ∈ S_pos, (1 - ζ ^ a)) = ∏ a ∈ S_pos, (1 - ζ ^ a) := by
        rw [map_prod]
        simp_rw [hσ_term]
        exact (hmul_bij b hbcop S_pos S_pos (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          hmap_same.1 hmap_same.1
          (fun a ha c hc h => hinj_cop b hbcop a (Finset.mem_filter.mp ha).1 c (Finset.mem_filter.mp hc).1 h)
          (fun _ => 0) (fun _ _ => rfl)).symm
      have hσ_neg : σ (∏ a ∈ S_neg, (1 - ζ ^ a)) = ∏ a ∈ S_neg, (1 - ζ ^ a) := by
        rw [map_prod]
        simp_rw [hσ_term]
        exact (hmul_bij b hbcop S_neg S_neg (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          hmap_same.2 hmap_same.2
          (fun a ha c hc h => hinj_cop b hbcop a (Finset.mem_filter.mp ha).1 c (Finset.mem_filter.mp hc).1 h)
          (fun _ => 0) (fun _ _ => rfl)).symm
      have hσu : σ uL = uL := by dsimp [uL]; rw [map_div₀, hσ_pos, hσ_neg]
      rw [map_add, map_inv₀, hσu]
    · have hσ_pos : σ (∏ a ∈ S_pos, (1 - ζ ^ a)) = ∏ a ∈ S_neg, (1 - ζ ^ a) := by
        rw [map_prod]
        simp_rw [hσ_term]
        exact (hmul_bij b hbcop S_pos S_neg (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (hmap_neg b hbcop hchibm1).1 (hmap_neg b hbcop hchibm1).2
          (fun a ha c hc h => hinj_cop b hbcop a (Finset.mem_filter.mp ha).1 c (Finset.mem_filter.mp hc).1 h)
          (fun _ => 0) (fun _ _ => rfl)).symm
      have hσ_neg : σ (∏ a ∈ S_neg, (1 - ζ ^ a)) = ∏ a ∈ S_pos, (1 - ζ ^ a) := by
        rw [map_prod]
        simp_rw [hσ_term]
        exact (hmul_bij b hbcop S_neg S_pos (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (hmap_neg b hbcop hchibm1).2 (hmap_neg b hbcop hchibm1).1
          (fun a ha c hc h => hinj_cop b hbcop a (Finset.mem_filter.mp ha).1 c (Finset.mem_filter.mp hc).1 h)
          (fun _ => 0) (fun _ _ => rfl)).symm
      have hσu : σ uL = uL⁻¹ := by dsimp [uL]; rw [map_div₀, hσ_pos, hσ_neg, inv_div]
      rw [map_add, map_inv₀, hσu, inv_inv, add_comm]
  -- Deduce `uL + uL⁻¹ ∈ ℚ`, then `∈ ℤ`, hence `u + u⁻¹ ∈ ℤ`
  have hmem_bot : uL + uL⁻¹ ∈ (⊥ : IntermediateField ℚ L) := by
    have hmem_fix : uL + uL⁻¹ ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[ℚ] L)) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro σ _
      exact hgal_fix σ
    rwa [IsGalois.fixedField_top] at hmem_fix
  obtain ⟨q, hq_eq⟩ := IntermediateField.mem_bot.mp hmem_bot
  have hq_int : IsIntegral ℤ q := by
    have hsum_int : IsIntegral ℤ (uL + uL⁻¹) := huL_int.add huL_inv_int
    rw [← hq_eq] at hsum_int
    exact (isIntegral_algebraMap_iff (algebraMap ℚ L).injective).mp hsum_int
  obtain ⟨m, hm_eq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  have hu_int : u + u⁻¹ = (|m| : ℝ) := by
    have hemb_m : emb (uL + uL⁻¹) = (m : ℂ) := by
      rw [← hq_eq, emb.commutes, ← hm_eq]
      simp
    have hn := hnorm_emb_sum
    rw [hemb_m, Complex.norm_intCast] at hn
    exact_mod_cast hn.symm
  -- Since `L(1, χ) ≠ 0`, `u ≠ 1`, so `u + u⁻¹ > 2`, hence `|m| ≥ 3`
  have hu_ne1 : u ≠ 1 := by
    intro hu1
    have hzero : gaussSum χ ZMod.stdAddChar * χ.LFunction 1 = 0 := by
      rw [heval, hu1, Real.log_one]; simp
    rcases mul_eq_zero.mp hzero with hg | hL
    · exact gaussSum_ne_zero_of_primitive hprim hχ hg
    · exact χ.LFunction_apply_one_ne_zero hne hL
  have hu_gt2 : (2 : ℝ) < u + u⁻¹ := by
    have hsq : 0 < (u - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hu_ne1)
    have hmul : 2 * u < u * u + 1 := by nlinarith
    have hdiv : 2 < (u * u + 1) / u := (lt_div_iff₀ hu_pos).mpr hmul
    have hrew : (u * u + 1) / u = u + u⁻¹ := by field_simp
    linarith
  have hm_ge3 : (3 : ℤ) ≤ |m| := by
    have h2lt : (2 : ℤ) < |m| := by
      have : (2 : ℝ) < (|m| : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hu_ge3 : (3 : ℝ) ≤ u + u⁻¹ := by
    rw [hu_int]; exact_mod_cast hm_ge3
  -- Hence `max u u⁻¹ ≥ 2`, so `|Real.log u| ≥ Real.log 2 > 1 / 4`
  have hlog_ge : (1 / 4 : ℝ) ≤ |Real.log u| := by
    let x : ℝ := max u u⁻¹
    have hx1 : 1 ≤ x := by
      by_cases h1 : 1 ≤ u
      · exact le_trans h1 (le_max_left _ _)
      · push Not at h1
        exact le_trans ((one_le_inv₀ hu_pos).mpr h1.le) (le_max_right _ _)
    have hx_sum : x + x⁻¹ = u + u⁻¹ := by
      by_cases h1 : u ≤ u⁻¹
      · simp [x, max_eq_right h1, add_comm]
      · simp [x, max_eq_left (le_of_not_ge h1)]
    have hx2 : 2 ≤ x := by
      by_contra hlt; push Not at hlt
      have hxpos : 0 < x := by linarith
      have hmul : 3 * x ≤ x * x + 1 := by
        have h1 : 3 ≤ x + x⁻¹ := by linarith
        have h2 : 3 * x ≤ (x + x⁻¹) * x := mul_le_mul_of_nonneg_right h1 hxpos.le
        have h3 : (x + x⁻¹) * x = x * x + 1 := by field_simp
        linarith
      nlinarith
    have habs_log : |Real.log u| = Real.log x := by
      by_cases h1 : 1 ≤ u
      · have hle : u⁻¹ ≤ u := by
          have := (inv_le_one_iff₀.mpr (Or.inr h1))
          linarith
        rw [abs_of_nonneg (Real.log_nonneg h1)]
        simp [x, max_eq_left hle]
      · push Not at h1
        have hle : u ≤ u⁻¹ := le_trans h1.le ((one_le_inv₀ hu_pos).mpr h1.le)
        rw [abs_of_nonpos (Real.log_nonpos hu_pos.le h1.le)]
        simp [x, max_eq_right hle, Real.log_inv]
    rw [habs_log]
    have hlog2 : (1 / 4 : ℝ) ≤ Real.log 2 := by
      have h1 : (1 : ℝ) ≤ 4 * Real.log 2 := by
        have h4 : Real.exp 1 ≤ (2 : ℝ) ^ 4 := by
          have := Real.exp_one_lt_d9
          norm_num at this ⊢; linarith
        have hlog := Real.log_le_log (Real.exp_pos 1) h4
        rw [Real.log_exp, Real.log_pow] at hlog
        push_cast at hlog; linarith
      linarith
    exact hlog2.trans (Real.log_le_log (by norm_num) hx2)
  have hnorm := congrArg norm heval
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    norm_gaussSum_eq_sqrt hprim hχ] at hnorm
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Real.sqrt N)]
  linarith

lemma primitive_lower_bound {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ^ 2 = 1) (hne : χ ≠ 1) :
    (1 : ℝ) / (4 * Real.sqrt N) ≤ ‖χ.LFunction 1‖ := by
  have hsq : χ (-1) * χ (-1) = 1 := by
    simpa [isUnit_one.neg] using chi_sq_apply hχ (-1)
  have hfac : (χ (-1) - 1) * (χ (-1) + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact primitive_even_lower_bound hprim hχ hne (sub_eq_zero.mp h1)
  · exact primitive_odd_lower_bound hprim hχ hne (eq_neg_of_add_eq_zero_left h2)

end PrimitiveLowerBound

/-! ### Section 5: Reduction to primitive characters and explicit zero-free bound -/

section MainReduction

lemma primitiveCharacter_sq_eq_one {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ^ 2 = 1) : χ.primitiveCharacter ^ 2 = 1 := by
  have hdvd : χ.conductor ∣ N := χ.conductor_dvd_level
  apply DirichletCharacter.changeLevel_injective hdvd
  rw [map_pow, DirichletCharacter.changeLevel_primitiveCharacter, hχ, map_one]

lemma primitiveCharacter_ne_one {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hne : χ ≠ 1) : χ.primitiveCharacter ≠ 1 := by
  intro h1
  apply hne
  rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, h1, map_one]

lemma eulerFactor_lower_bound {q : ℕ} [NeZero q] (χ₀ : DirichletCharacter ℂ q) (N : ℕ) :
    (Nat.totient N : ℝ) / (N : ℝ) ≤
      ‖∏ p ∈ N.primeFactors, (1 - χ₀ p * (p : ℂ) ^ (-(1 : ℂ)))‖ := by
  by_cases hN : N = 0
  · subst hN; simp
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have htot : (Nat.totient N : ℝ) / (N : ℝ) = ∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq := Nat.totient_eq_mul_prod_factors N
    have hr : (Nat.totient N : ℝ) = (N : ℝ) * ∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹) := by
      have hcast := congrArg (fun x : ℚ => (x : ℝ)) hq
      simpa using hcast
    rw [hr, mul_div_cancel_left₀ _ hNpos.ne']
  rw [htot, norm_prod]
  refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  · have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
    have h1 := norm_sub_norm_le (1 : ℂ) (χ₀ p * (p : ℂ) ^ (-(1 : ℂ)))
    rw [norm_one, norm_mul, Complex.cpow_neg_one, norm_inv, Complex.norm_natCast] at h1
    have hle : ‖χ₀ p‖ * (p : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ := by
      simpa using mul_le_mul_of_nonneg_right (χ₀.norm_le_one p) (inv_nonneg.mpr hppos.le)
    have h1' : (1 : ℝ) - ‖χ₀ p‖ * (p : ℝ)⁻¹ ≤ ‖1 - χ₀ p * (p : ℂ) ^ (-(1 : ℂ))‖ := by
      rw [Complex.cpow_neg_one]; exact h1
    linarith

lemma general_LFunction_one_lower_bound {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ^ 2 = 1) (hne : χ ≠ 1) :
    (Nat.totient N : ℝ) / (4 * (N : ℝ) * Real.sqrt N) ≤ ‖χ.LFunction 1‖ := by
  let q : ℕ := χ.conductor
  have hdvd : q ∣ N := χ.conductor_dvd_level
  have : NeZero q := ⟨fun h0 => NeZero.ne N (by simpa [h0] using hdvd)⟩
  let χ₀ : DirichletCharacter ℂ q := χ.primitiveCharacter
  have hq_le : q ≤ N := Nat.le_of_dvd (NeZero.pos N) hdvd
  have hprim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hχ₀ : χ₀ ^ 2 = 1 := primitiveCharacter_sq_eq_one hχ
  have hne₀ : χ₀ ≠ 1 := primitiveCharacter_ne_one hne
  have hch : χ.LFunction 1 = χ₀.LFunction 1 * ∏ p ∈ N.primeFactors, (1 - χ₀ p * (p : ℂ) ^ (-(1 : ℂ))) := by
    have h := DirichletCharacter.LFunction_changeLevel hdvd χ₀ (s := 1) (Or.inl hne₀)
    rwa [DirichletCharacter.changeLevel_primitiveCharacter] at h
  rw [hch, norm_mul]
  have hL0 : (1 : ℝ) / (4 * Real.sqrt N) ≤ ‖χ₀.LFunction 1‖ := by
    have h1 := primitive_lower_bound hprim hχ₀ hne₀
    have hsq : Real.sqrt q ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast hq_le)
    have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos q))
    have h2 : (1 : ℝ) / (4 * Real.sqrt N) ≤ 1 / (4 * Real.sqrt q) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    exact h2.trans h1
  have hE := eulerFactor_lower_bound χ₀ N
  have hmul : ((1 : ℝ) / (4 * Real.sqrt N)) * ((Nat.totient N : ℝ) / (N : ℝ)) ≤
      ‖χ₀.LFunction 1‖ * ‖∏ p ∈ N.primeFactors, (1 - χ₀ p * (p : ℂ) ^ (-(1 : ℂ)))‖ :=
    mul_le_mul hL0 hE (by positivity) (norm_nonneg _)
  have hrew : ((1 : ℝ) / (4 * Real.sqrt N)) * ((Nat.totient N : ℝ) / (N : ℝ)) =
      (Nat.totient N : ℝ) / (4 * (N : ℝ) * Real.sqrt N) := by ring
  linarith

lemma real_zero_upper_bound {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ^ 2 = 1) (hne : χ ≠ 1) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hzero : χ.LFunction β = 0) :
    β ≤ 1 - 1 / (128 * Real.sqrt N * (Real.log N) ^ 2) := by
  let q : ℕ := χ.conductor
  have hdvd : q ∣ N := χ.conductor_dvd_level
  have : NeZero q := ⟨fun h0 => NeZero.ne N (by simpa [h0] using hdvd)⟩
  let χ₀ : DirichletCharacter ℂ q := χ.primitiveCharacter
  have hq_le : q ≤ N := Nat.le_of_dvd (NeZero.pos N) hdvd
  have hprim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hχ₀ : χ₀ ^ 2 = 1 := primitiveCharacter_sq_eq_one hχ
  have hne₀ : χ₀ ≠ 1 := primitiveCharacter_ne_one hne
  have hq3 : 3 ≤ q := level_ge_three_of_primitive hprim hne₀
  have hN3 : 3 ≤ N := le_trans hq3 hq_le
  -- First transfer the zero `χ.LFunction β = 0` to `χ₀.LFunction β = 0`
  have hzero₀ : χ₀.LFunction (β : ℂ) = 0 := by
    have hch : χ.LFunction (β : ℂ) =
        χ₀.LFunction (β : ℂ) * ∏ p ∈ N.primeFactors, (1 - χ₀ p * (p : ℂ) ^ (-(β : ℂ))) := by
      have h := DirichletCharacter.LFunction_changeLevel hdvd χ₀ (s := (β : ℂ)) (Or.inl hne₀)
      rwa [DirichletCharacter.changeLevel_primitiveCharacter] at h
    rw [hch] at hzero
    rcases mul_eq_zero.mp hzero with hL | hP
    · exact hL
    · exfalso
      rw [Finset.prod_eq_zero_iff] at hP
      obtain ⟨p, hp, hpeq⟩ := hP
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
      have hppos : (0 : ℝ) < p := by positivity
      have hnorm_lt : ‖χ₀ p * (p : ℂ) ^ (-(β : ℂ))‖ < 1 := by
        rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hppos]
        simp only [Complex.neg_re, Complex.ofReal_re]
        have hrpow : (p : ℝ) ^ (-β) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp2) (by linarith)
        calc ‖χ₀ p‖ * (p : ℝ) ^ (-β) ≤ 1 * (p : ℝ) ^ (-β) :=
              mul_le_mul_of_nonneg_right (χ₀.norm_le_one p) (Real.rpow_nonneg hppos.le _)
          _ = (p : ℝ) ^ (-β) := one_mul _
          _ < 1 := hrpow
      have heq1 : χ₀ p * (p : ℂ) ^ (-(β : ℂ)) = 1 := (sub_eq_zero.mp hpeq).symm
      rw [heq1, norm_one] at hnorm_lt
      exact lt_irrefl 1 hnorm_lt
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlogq : (1 : ℝ) < Real.log q := lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) (by exact_mod_cast hq3))
  have hlogN : Real.log q ≤ Real.log N := Real.log_le_log (by positivity) (by exact_mod_cast hq_le)
  have hsqrtq : (1 : ℝ) ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast (show 1 ≤ q by omega)
  have hsqrtN : Real.sqrt q ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast hq_le)
  by_cases hcase : β ≤ 1 - 1 / (2 * Real.log q)
  · have hcmp : 1 / (128 * Real.sqrt N * (Real.log N) ^ 2) ≤ 1 / (2 * Real.log q) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hsq : Real.log q ≤ (Real.log N) ^ 2 := by nlinarith
      nlinarith
    linarith
  · push Not at hcase
    have hdiff : ∀ x ∈ Set.Icc β 1,
        HasDerivWithinAt (fun t : ℝ => χ₀.LFunction (t : ℂ))
          (deriv (fun t : ℝ => χ₀.LFunction (t : ℂ)) x) (Set.Icc β 1) x := by
      intro x _
      have hd : DifferentiableAt ℝ (fun t : ℝ => χ₀.LFunction (t : ℂ)) x :=
        ((χ₀.differentiable_LFunction hne₀ (x : ℂ)).hasDerivAt.comp_ofReal).differentiableAt
      exact hd.hasDerivAt.hasDerivWithinAt
    have hbound : ∀ x ∈ Set.Ico β 1,
        ‖deriv (fun t : ℝ => χ₀.LFunction (t : ℂ)) x‖ ≤ 30 * (Real.log q) ^ 2 := by
      intro x hx
      exact norm_deriv_LFunction_le hq3 hne₀ (le_trans hcase.le hx.1) hx.2.le
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hdiff hbound 1 ⟨hβ1.le, le_refl 1⟩
    rw [Complex.ofReal_one, hzero₀, sub_zero] at hmvt
    have hL1 := primitive_lower_bound hprim hχ₀ hne₀
    have h120 : 1 / (120 * Real.sqrt q * (Real.log q) ^ 2) ≤ 1 - β := by
      rw [div_le_iff₀ (by positivity)]
      have h4 : 1 ≤ 4 * Real.sqrt q * ‖χ₀.LFunction 1‖ := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Real.sqrt q)).mp hL1
        linarith
      have hmul : 4 * Real.sqrt q * ‖χ₀.LFunction 1‖ ≤
          4 * Real.sqrt q * (30 * (Real.log q) ^ 2 * (1 - β)) :=
        mul_le_mul_of_nonneg_left hmvt (by positivity)
      linarith
    have hcmp : 1 / (128 * Real.sqrt N * (Real.log N) ^ 2) ≤
        1 / (120 * Real.sqrt q * (Real.log q) ^ 2) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hsq : (Real.log q) ^ 2 ≤ (Real.log N) ^ 2 := by nlinarith
      have h1 : 120 * Real.sqrt q * (Real.log q) ^ 2 ≤ 120 * Real.sqrt N * (Real.log N) ^ 2 := by
        nlinarith [mul_le_mul hsqrtN hsq (by positivity) (by positivity)]
      nlinarith
    linarith

end MainReduction

end

end OMA.P_mo_211034

namespace OMA.P_Erdos5_merikoski_R2_H3

open Filter Real Finset

private lemma zmod_add_mul_pow_prime_eq_one {m p d : ℕ} (hp : p.Prime) (hpm : p ∣ m)
    (hmp : m * p = d) (k : ℕ) :
    ((1 + m * k : ℕ) : ZMod d) ^ p = 1 := by
  subst hmp
  have hdvd : m * p ∣ (1 + m * k) ^ p - 1 := by
    rw [add_comm 1 (m * k), add_pow]
    have h0 : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.succ_pos p)
    rw [← Finset.add_sum_erase _ _ h0]
    simp only [pow_zero, Nat.choose_zero_right, one_pow, mul_one, one_mul, Nat.cast_id,
      Nat.add_sub_cancel_left]
    apply Finset.dvd_sum
    intro j hj
    have hj_ne : j ≠ 0 := (Finset.mem_erase.mp hj).1
    have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero hj_ne
    by_cases hj1 : j = 1
    · subst hj1
      simp only [pow_one, one_pow, mul_one, Nat.choose_one_right]
      exact ⟨k, by ring⟩
    · have hj2 : 2 ≤ j := by omega
      have hpow : m ^ 2 ∣ m ^ j := Nat.pow_dvd_pow m hj2
      have hmp : m * p ∣ m ^ 2 := by
        rw [sq]
        exact Nat.mul_dvd_mul_left m hpm
      have hmk : m ^ j ∣ (m * k) ^ j := by
        rw [mul_pow]
        exact dvd_mul_right _ _
      exact dvd_trans hmp (dvd_trans hpow
        (dvd_trans hmk (dvd_mul_of_dvd_left (dvd_refl _) _)))
  have h1 : 1 ≤ (1 + m * k) ^ p := Nat.one_le_pow p (1 + m * k) (by omega)
  have hmod : (1 + m * k) ^ p ≡ 1 [MOD m * p] :=
    ((Nat.modEq_iff_dvd' h1).mpr hdvd).symm
  have hcast : (((1 + m * k) ^ p : ℕ) : ZMod (m * p)) = (1 : ZMod (m * p)) := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  simpa [Nat.cast_pow] using hcast

private lemma not_odd_prime_sq_dvd_of_primitive_sq_one {d : ℕ} [NeZero d]
    {χ : DirichletCharacter ℂ d} (hprim : χ.IsPrimitive) (hsq : χ ^ 2 = 1)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ^ 2 ∣ d := by
  intro hpsq
  set m : ℕ := d / p with hm_def
  have hp_dvd : p ∣ d := dvd_trans (dvd_pow_self p (by norm_num)) hpsq
  have hmp : m * p = d := Nat.div_mul_cancel hp_dvd
  have hm_dvd : m ∣ d := ⟨p, hmp.symm⟩
  have hpm : p ∣ m := by
    rcases hpsq with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have : m * p = (p * r) * p := by rw [hmp, hr]; ring
    exact Nat.eq_of_mul_eq_mul_right hp.pos this
  have hfact : χ.FactorsThrough m := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hm_dvd]
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    have hcast1 : ZMod.castHom hm_dvd (ZMod m) (x : ZMod d) = 1 := by
      have := congrArg Units.val hx
      simpa [ZMod.unitsMap] using this
    set a : ℕ := (x : ZMod d).val with ha_def
    have ha_cast : (a : ZMod d) = (x : ZMod d) := ZMod.natCast_zmod_val _
    have ha_mod : a ≡ 1 [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      have := hcast1
      rw [← ha_cast, map_natCast] at this
      simpa using this
    have ha_pos : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      have hx0 : (x : ZMod d) = 0 := by rw [← ha_cast, ha0, Nat.cast_zero]
      have hd1 : 1 < d := by
        have h9 : 9 ≤ p ^ 2 := by
          have : 3 ≤ p := by have := hp.two_le; omega
          nlinarith
        have : p ^ 2 ≤ d := Nat.le_of_dvd (NeZero.pos d) hpsq
        omega
      have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
      exact x.ne_zero hx0
    have hm_dvd_sub : m ∣ a - 1 := (Nat.modEq_iff_dvd' ha_pos).mp ha_mod.symm
    rcases hm_dvd_sub with ⟨k, hk⟩
    have ha_eq : a = 1 + m * k := by omega
    have hxp : x ^ p = 1 := by
      apply Units.ext
      push_cast
      rw [← ha_cast, ha_eq]
      exact zmod_add_mul_pow_prime_eq_one hp hpm hmp k
    have hχp : χ.toUnitHom x ^ p = 1 := by
      rw [← map_pow, hxp, map_one]
    have hχ2 : χ.toUnitHom x ^ 2 = 1 := by
      apply Units.ext
      have hval : ((χ.toUnitHom x : ℂˣ) : ℂ) = χ (x : ZMod d) := rfl
      have := congrArg (fun ψ : DirichletCharacter ℂ d => ψ (x : ZMod d)) hsq
      simpa [Units.val_pow_eq_pow_val, hval, sq] using this
    rcases Nat.Prime.odd_of_ne_two hp hp2 with ⟨r, hp_eq⟩
    have h1 : χ.toUnitHom x ^ (2 * r + 1) = 1 := by rwa [← hp_eq]
    rw [pow_succ, pow_mul, hχ2, one_pow, one_mul] at h1
    exact h1
  have hle : χ.conductor ≤ m := Nat.sInf_le hfact
  have hcond : χ.conductor = d := hprim
  rw [hcond] at hle
  have hmlt : m < d := Nat.div_lt_self (NeZero.pos d) hp.one_lt
  omega

private lemma not_sixteen_dvd_of_primitive_sq_one {d : ℕ} [NeZero d]
    {χ : DirichletCharacter ℂ d} (hprim : χ.IsPrimitive) (hsq : χ ^ 2 = 1) : ¬ 16 ∣ d := by
  intro h16
  rcases h16 with ⟨q, hq⟩
  set m : ℕ := 8 * q with hm_def
  have hm_dvd : m ∣ d := ⟨2, by rw [hq, hm_def]; ring⟩
  have hfact : χ.FactorsThrough m := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hm_dvd]
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    have hcast1 : ZMod.castHom hm_dvd (ZMod m) (x : ZMod d) = 1 := by
      have := congrArg Units.val hx
      simpa [ZMod.unitsMap] using this
    set a : ℕ := (x : ZMod d).val with ha_def
    have ha_cast : (a : ZMod d) = (x : ZMod d) := ZMod.natCast_zmod_val _
    have ha_mod : a ≡ 1 [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      have := hcast1
      rw [← ha_cast, map_natCast] at this
      simpa using this
    have hd1 : 1 < d := by
      have : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hqp
        · exact absurd (by simpa using hq) (NeZero.ne d)
        · exact hqp
      omega
    have ha_pos : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      have hx0 : (x : ZMod d) = 0 := by rw [← ha_cast, ha0, Nat.cast_zero]
      have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
      exact x.ne_zero hx0
    have hm_dvd_sub : m ∣ a - 1 := (Nat.modEq_iff_dvd' ha_pos).mp ha_mod.symm
    rcases hm_dvd_sub with ⟨k, hk⟩
    have ha_eq : a = 1 + 8 * q * k := by rw [hm_def] at hk; omega
    let y0 : ZMod d := ((1 + 4 * q * k : ℕ) : ZMod d)
    have hy0_sq : y0 * y0 = (x : ZMod d) := by
      rw [← ha_cast, ha_eq]
      have hsub : (1 + 4 * q * k) * (1 + 4 * q * k) = (1 + 8 * q * k) + d * (q * k ^ 2) := by
        rw [hq]; ring
      have hmod : (1 + 4 * q * k) * (1 + 4 * q * k) ≡ 1 + 8 * q * k [MOD d] := by
        rw [hsub]
        simp [Nat.ModEq.add_left, Nat.modEq_zero_iff_dvd]
      have hcast : (((1 + 4 * q * k) * (1 + 4 * q * k) : ℕ) : ZMod d) =
          ((1 + 8 * q * k : ℕ) : ZMod d) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      simpa [y0, Nat.cast_mul] using hcast
    have hy_unit : IsUnit y0 :=
      isUnit_iff_exists_inv.mpr
        ⟨y0 * ((x⁻¹ : (ZMod d)ˣ) : ZMod d), by rw [← mul_assoc, hy0_sq, Units.mul_inv]⟩
    let y : (ZMod d)ˣ := hy_unit.unit
    have hy_sq : y ^ 2 = x := by
      apply Units.ext
      push_cast
      rw [sq]
      exact hy0_sq
    rw [← hy_sq, map_pow]
    apply Units.ext
    have hval : ((χ.toUnitHom y : ℂˣ) : ℂ) = χ (y : ZMod d) := rfl
    have := congrArg (fun ψ : DirichletCharacter ℂ d => ψ (y : ZMod d)) hsq
    simpa [Units.val_pow_eq_pow_val, hval, sq] using this
  have hle : χ.conductor ≤ m := Nat.sInf_le hfact
  have hcond : χ.conductor = d := hprim
  rw [hcond] at hle
  have : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hqp
    · exact absurd (by simpa using hq) (NeZero.ne d)
    · exact hqp
  omega

private lemma conductor_le_four_mul_four_pow {d : ℕ} (hd : 1 < d)
    (h16 : ¬ 16 ∣ d) (hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ d) :
    ∃ p₀ : ℕ, p₀.Prime ∧ p₀ ∣ d ∧ d ≤ 4 * 4 ^ p₀ := by
  have hne : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hd
  set P : ℕ := d.primeFactors.max' hne with hP_def
  have hP_mem : P ∈ d.primeFactors := Finset.max'_mem d.primeFactors hne
  have hP_prime : P.Prime := Nat.prime_of_mem_primeFactors hP_mem
  have hP_dvd : P ∣ d := Nat.dvd_of_mem_primeFactors hP_mem
  refine ⟨P, hP_prime, hP_dvd, ?_⟩
  have hfac : ∀ p ∈ d.primeFactors, p ^ (d.factorization p) ≤ (if p = 2 then 4 else 1) * p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_cases hp2 : p = 2
    · subst hp2
      have hv : d.factorization 2 ≤ 3 := by
        by_contra hgt
        push_neg at hgt
        have h4 : 2 ^ 4 ∣ d :=
          dvd_trans (Nat.pow_dvd_pow 2 hgt) (Nat.ordProj_dvd d 2)
        exact h16 (by simpa using h4)
      have hpow : 2 ^ (d.factorization 2) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hv
      simpa using hpow
    · have hv : d.factorization p ≤ 1 := by
        by_contra hgt
        push_neg at hgt
        have h2 : p ^ 2 ∣ d :=
          dvd_trans (Nat.pow_dvd_pow p hgt) (Nat.ordProj_dvd d p)
        exact hodd p hpp hp2 h2
      have hpow : p ^ (d.factorization p) ≤ p ^ 1 := Nat.pow_le_pow_right hpp.pos hv
      simpa [hp2] using hpow
  have hprod_le : d ≤ (∏ p ∈ d.primeFactors, if p = 2 then 4 else 1) * ∏ p ∈ d.primeFactors, p := by
    calc d = ∏ p ∈ d.primeFactors, p ^ (d.factorization p) :=
          (Nat.factorization_prod_pow_eq_self (by omega : d ≠ 0)).symm
      _ ≤ ∏ p ∈ d.primeFactors, ((if p = 2 then 4 else 1) * p) := Finset.prod_le_prod' hfac
      _ = (∏ p ∈ d.primeFactors, if p = 2 then 4 else 1) * ∏ p ∈ d.primeFactors, p :=
          Finset.prod_mul_distrib
  have h4_le : (∏ p ∈ d.primeFactors, if p = 2 then 4 else 1) ≤ 4 := by
    by_cases h2 : 2 ∈ d.primeFactors
    · rw [Finset.prod_ite_eq']
      simp [h2]
    · rw [Finset.prod_ite_eq']
      simp [h2]
  have hsub : d.primeFactors ⊆ (Finset.range (P + 1)).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Finset.le_max' d.primeFactors p hp), Nat.prime_of_mem_primeFactors hp⟩
  have hprim_le : ∏ p ∈ d.primeFactors, p ≤ primorial P := by
    unfold primorial
    exact Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ =>
      (Finset.mem_filter.mp hp).2.one_le)
  have hfour : primorial P ≤ 4 ^ P := primorial_le_four_pow P
  calc d ≤ (∏ p ∈ d.primeFactors, if p = 2 then 4 else 1) * ∏ p ∈ d.primeFactors, p := hprod_le
    _ ≤ 4 * 4 ^ P := Nat.mul_le_mul h4_le (le_trans hprim_le hfour)

theorem main_proof : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2.H3 := by
  intro A hA
  refine ⟨1 / 20, by norm_num, ?_⟩
  have h_log_tendsto : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_loglog_tendsto : Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp h_log_tendsto
  have h1 : ∀ᶠ X : ℕ in atTop, 4 * A ^ 2 + 4 < Real.log (X : ℝ) :=
    h_log_tendsto.eventually (Filter.eventually_gt_atTop (4 * A ^ 2 + 4))
  have h2 : ∀ᶠ X : ℕ in atTop,
      4 * (Real.log (128 * A) + 3 * Real.log 4) ≤ Real.log (Real.log (X : ℝ)) :=
    h_loglog_tendsto.eventually (Filter.eventually_ge_atTop (4 * (Real.log (128 * A) + 3 * Real.log 4)))
  filter_upwards [h1, h2] with X hX1 hX2
  intro d₀ _ χ₀ hprim hne hsq ⟨β₀, hβ_ge, hβ_lt, hzero⟩
  have hd1 : 1 < d₀ := by
    have hpos : 0 < d₀ := NeZero.pos d₀
    by_contra hle
    have hd_eq : d₀ = 1 := by omega
    subst hd_eq
    exact hne (Subsingleton.elim χ₀ 1)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by nlinarith
  have hsqrt_gt : 2 * A < Real.sqrt (Real.log (X : ℝ)) := by
    rw [Real.lt_sqrt (by positivity)]
    nlinarith
  have hβ_pos : 0 < β₀ := by
    have hdiv : A / Real.sqrt (Real.log (X : ℝ)) < 1 / 2 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr hlogX_pos)]
      linarith
    linarith
  have hrep := OMA.P_mo_211034.real_zero_upper_bound hsq hne hβ_pos hβ_lt hzero
  have hd_real_ge2 : (2 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd1
  have hlogd_pos : 0 < Real.log (d₀ : ℝ) := Real.log_pos (by linarith)
  have hden_pos : 0 < 128 * Real.sqrt (d₀ : ℝ) * (Real.log (d₀ : ℝ)) ^ 2 := by positivity
  have hgap : 1 / (128 * Real.sqrt (d₀ : ℝ) * (Real.log (d₀ : ℝ)) ^ 2) ≤
      A / Real.sqrt (Real.log (X : ℝ)) := by linarith
  have hmul : Real.sqrt (Real.log (X : ℝ)) ≤
      128 * A * (Real.sqrt (d₀ : ℝ) * (Real.log (d₀ : ℝ)) ^ 2) := by
    have hcross := (div_le_div_iff₀ hden_pos (Real.sqrt_pos.mpr hlogX_pos)).mp hgap
    linarith
  have hsqrt_le : Real.sqrt (d₀ : ℝ) ≤ (d₀ : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hlog_le : Real.log (d₀ : ℝ) ≤ (d₀ : ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hcube : Real.sqrt (d₀ : ℝ) * (Real.log (d₀ : ℝ)) ^ 2 ≤ (d₀ : ℝ) ^ 3 := by
    have hsq_le : (Real.log (d₀ : ℝ)) ^ 2 ≤ (d₀ : ℝ) ^ 2 := by nlinarith
    have := mul_le_mul hsqrt_le hsq_le (by positivity) (by positivity)
    linarith
  have hd3 : Real.sqrt (Real.log (X : ℝ)) ≤ 128 * A * (d₀ : ℝ) ^ 3 := by
    exact hmul.trans (mul_le_mul_of_nonneg_left hcube (by positivity))
  have hlog_step : (1 / 2 : ℝ) * Real.log (Real.log (X : ℝ)) ≤
      Real.log (128 * A) + 3 * Real.log (d₀ : ℝ) := by
    have hl := Real.log_le_log (Real.sqrt_pos.mpr hlogX_pos) hd3
    rw [Real.log_sqrt hlogX_pos.le, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
    push_cast at hl
    linarith
  obtain ⟨p₀, hp₀_prime, hp₀_dvd, hd_bound⟩ :=
    conductor_le_four_mul_four_pow hd1
      (not_sixteen_dvd_of_primitive_sq_one hprim hsq)
      (fun p hp hp2 => not_odd_prime_sq_dvd_of_primitive_sq_one hprim hsq hp hp2)
  refine ⟨p₀, hp₀_prime, hp₀_dvd, ?_⟩
  have hd_bound_r : (d₀ : ℝ) ≤ 4 * (4 : ℝ) ^ p₀ := by exact_mod_cast hd_bound
  have hlogd_le : Real.log (d₀ : ℝ) ≤ Real.log 4 + (p₀ : ℝ) * Real.log 4 := by
    have hl := Real.log_le_log (by positivity : (0 : ℝ) < d₀) hd_bound_r
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
    linarith
  have h3p : (1 / 4 : ℝ) * Real.log (Real.log (X : ℝ)) ≤ 3 * (p₀ : ℝ) * Real.log 4 := by
    linarith
  have hlog4_lt : Real.log 4 < 5 / 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h5 : (4 : ℝ) ^ 3 < (Real.exp 1) ^ 5 := by
      have : (2.7182818283 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := by gcongr
      norm_num at this ⊢
      linarith
    have hexp : Real.exp (5 / 3 : ℝ) ^ 3 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; norm_num
    by_contra hle
    have hle' : Real.exp (5 / 3 : ℝ) ≤ 4 := le_of_not_gt hle
    have hcub : Real.exp (5 / 3 : ℝ) ^ 3 ≤ (4 : ℝ) ^ 3 := by gcongr
    linarith
  have hp0_nonneg : (0 : ℝ) ≤ (p₀ : ℝ) := Nat.cast_nonneg p₀
  have h3p_lt : 3 * (p₀ : ℝ) * Real.log 4 ≤ 5 * (p₀ : ℝ) := by nlinarith
  linarith

end OMA.P_Erdos5_merikoski_R2_H3

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2.H3 :=
  OMA.P_Erdos5_merikoski_R2_H3.main_proof
