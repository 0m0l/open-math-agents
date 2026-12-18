import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Exact L₂-ROF Variational Reduction (`R9`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture directly to a
quantifier-free L₁ norm bound on the canonical global minimizer of the hypercube L₂-ROF
(Rudin–Osher–Fatemi) total-variation denoising functional:
`J_T(ψ, u) = (1 / 2) · E_x[(u(x) - ψ(x))²] + T · ∑_j E_x[|u(x) - u(x^{⊕j})| / 2]`.

Unlike Hodge-decomposition reductions (such as `R8`), `H2` contains **zero** existential
potential quantifier `∃ H_j`: it is an unconditional a priori estimate on the unique convex
minimizer `u*` of `J_{C B}(ψ, ·)`.

* `H1` (**L₂-ROF existence and variational L₁-calibration**, proved unconditionally in `R9.H1`):
  for every `n`, every `ψ : (Fin n → Bool) → ℝ`, and every `T ≥ 0`, there exists a global
  minimizer `u*` of `J_T(ψ, ·)` satisfying
  `⟨sgn ∘ F, ψ⟩_{L²} - T · I(F) ≤ ‖u*‖₁` for every Boolean function `F`.
* `H2` (**Canonical L₂-ROF L₁-bound conjecture**):
  there exists a universal constant `C > 0` such that for every zero-mean `ψ` with Lorentz dual
  norm `‖ψ‖_{Z*} ≤ B` (`B ≥ 0`), every global minimizer `u*` of `J_{C B}(ψ, ·)` satisfies
  `‖u*‖₁ ≤ C · B`.

## Proof outline
1. **Constructive Lorentz-Dual Gradient Witness (`exists_gradient_witness`)**: For any balanced
   Boolean function `F` (`f̂(∅) = 0`), synthesizing `ψ(x) = ∑_T f̂(T) (2 + ln(1/f̂(T)²)) χ_T(x)`
   yields a zero-mean `ψ` with `E := 2 + ln 2 · H(F) ≤ ⟨sgn ∘ F, ψ⟩` and `‖ψ‖_{Z*}² ≤ 4 E`.
2. **Balanced Low-Influence Bound**: Applying `H1` and `H2` with `B = 2 √E` and `T = C B` to any
   balanced `F` with `I(F) ≤ 5/2` gives `E ≤ ‖u*‖₁ + C B I(F) ≤ C B (1 + 5/2) = 7 C √E`, hence
   `H(F) ≤ 49 C² / ln 2 =: C₀`.
3. **Balanced Collapse + Tensor Doubling**: Gating `g` on `k` bits with `I(g) ≤ 2^k ≤ 2 I(g)`,
   XORing with one fresh bit for balance, and iterating `xorDouble` when `0 < I(g) < 1`
   establishes `H(g) ≤ (98 C² / ln 2 + 1) · I(g)` for every `n` and every Boolean function `g`.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R9

open OMA.S_wpc_entropy_influence_conjecture

/-- **Hypothesis 1 (L₂-ROF Variational Existence and L₁-Calibration, proved unconditionally in
`R9.H1`)**: for every `n`, every `ψ : (Fin n → Bool) → ℝ`, and every `T ≥ 0`, the hypercube
L₂-ROF functional `J_T(ψ, ·)` admits a global minimizer `u` satisfying
`⟨sgn ∘ F, ψ⟩ - T · totalInfluence F ≤ ‖u‖₁` for every Boolean function `F`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (ψ : (Fin n → Bool) → ℝ) (T : ℝ), 0 ≤ T →
    ∃ u : (Fin n → Bool) → ℝ,
      (∀ v : (Fin n → Bool) → ℝ,
        (1 / 2 : ℝ) * ((∑ x : Fin n → Bool, (u x - ψ x) ^ 2) / (2 : ℝ) ^ n) +
          T * (∑ j : Fin n,
            (∑ x : Fin n → Bool, |u x - u (Function.update x j !(x j))| / 2) / (2 : ℝ) ^ n) ≤
        (1 / 2 : ℝ) * ((∑ x : Fin n → Bool, (v x - ψ x) ^ 2) / (2 : ℝ) ^ n) +
          T * (∑ j : Fin n,
            (∑ x : Fin n → Bool, |v x - v (Function.update x j !(x j))| / 2) / (2 : ℝ) ^ n)) ∧
      (∀ F : (Fin n → Bool) → Bool,
        (∑ x : Fin n → Bool, sgn (F x) * ψ x) / (2 : ℝ) ^ n - T * totalInfluence F ≤
        (∑ x : Fin n → Bool, |u x|) / (2 : ℝ) ^ n)

/-- **Hypothesis 2 (Canonical L₂-ROF L₁-Bound Conjecture)**: there exists a universal constant
`C > 0` such that for every zero-mean `ψ : (Fin n → Bool) → ℝ` with Lorentz dual norm at most
`B ≥ 0`, every global minimizer `u` of `J_{C B}(ψ, ·)` satisfies `‖u‖₁ ≤ C · B`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ψ : (Fin n → Bool) → ℝ) (B : ℝ),
    (∑ x : Fin n → Bool, ψ x) = 0 →
    (∀ τ : Finset (Fin n) ≃ Fin (2 ^ n),
      ∑ S : Finset (Fin n),
        ((∑ x : Fin n → Bool, ψ x * ∏ i ∈ S, sgn (x i)) / (2 : ℝ) ^ n) ^ 2 /
          (2 + Real.log (((τ S : ℕ) : ℝ) + 1)) ≤ B ^ 2) →
    0 ≤ B →
    ∀ u : (Fin n → Bool) → ℝ,
      (∀ v : (Fin n → Bool) → ℝ,
        (1 / 2 : ℝ) * ((∑ x : Fin n → Bool, (u x - ψ x) ^ 2) / (2 : ℝ) ^ n) +
          (C * B) * (∑ j : Fin n,
            (∑ x : Fin n → Bool, |u x - u (Function.update x j !(x j))| / 2) / (2 : ℝ) ^ n) ≤
        (1 / 2 : ℝ) * ((∑ x : Fin n → Bool, (v x - ψ x) ^ 2) / (2 : ℝ) ^ n) +
          (C * B) * (∑ j : Fin n,
            (∑ x : Fin n → Bool, |v x - v (Function.update x j !(x j))| / 2) / (2 : ℝ) ^ n)) →
      (∑ x : Fin n → Bool, |u x|) / (2 : ℝ) ^ n ≤ C * B

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

lemma fourier_eq_div {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fourier f S = (∑ x : Fin n → Bool, sgn (f x) * ∏ i ∈ S, sgn (x i)) / (2 : ℝ) ^ n := by
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier
  rw [one_div_mul_eq_div]

lemma sum_prod_sgn {n : ℕ} (S : Finset (Fin n)) :
    (∑ x : Fin n → Bool, ∏ i ∈ S, sgn (x i)) = if S = ∅ then (2 : ℝ) ^ n else 0 := by
  have h1 : ∀ x : Fin n → Bool, ∏ i ∈ S, sgn (x i) =
      ∏ i : Fin n, (if i ∈ S then sgn (x i) else 1) := fun x => by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i b => if i ∈ S then sgn b else 1)]
  have h2 : ∀ i : Fin n, ∑ b : Bool, (if i ∈ S then sgn b else 1) =
      if i ∈ S then 0 else 2 := fun i => by
    split_ifs <;> simp [sgn]
  simp_rw [h2]
  split_ifs with hS
  · subst hS; simp
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_pos hi)

lemma parseval_gen {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∑ S : Finset (Fin n), ((∑ x : Fin n → Bool, g x * ∏ i ∈ S, sgn (x i)) / (2 : ℝ) ^ n) ^ 2 =
      (∑ x : Fin n → Bool, g x ^ 2) / (2 : ℝ) ^ n := by
  have hS : ∀ x y : Fin n → Bool,
      ∑ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * ∏ i ∈ S, sgn (y i) =
        if x = y then (2 : ℝ) ^ n else 0 := by
    intro x y
    simp_rw [← Finset.prod_mul_distrib]
    have hsub : ∑ S : Finset (Fin n), ∏ i ∈ S, sgn (x i) * sgn (y i) =
        ∏ i : Fin n, (sgn (x i) * sgn (y i) + 1) := by
      simpa [Finset.prod_const_one, mul_one] using
        (Fintype.prod_add (fun i : Fin n => sgn (x i) * sgn (y i)) (fun _ => (1 : ℝ))).symm
    rw [hsub]
    split_ifs with hxy
    · subst hxy
      have hterm : ∀ i : Fin n, sgn (x i) * sgn (x i) + 1 = 2 := fun i => by
        rw [sgn_sq]; norm_num
      simp [hterm]
    · have hne : ∃ i : Fin n, x i ≠ y i := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      obtain ⟨i, hi⟩ := hne
      have hzero : sgn (x i) * sgn (y i) + 1 = 0 := by
        cases hx : x i <;> cases hy : y i <;> simp_all [sgn]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
  have h1 : ∀ S : Finset (Fin n),
      ((∑ x : Fin n → Bool, g x * ∏ i ∈ S, sgn (x i)) / (2 : ℝ) ^ n) ^ 2 =
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        g x * g y * ((∏ i ∈ S, sgn (x i)) * ∏ i ∈ S, sgn (y i))) / ((2 : ℝ) ^ n) ^ 2 := by
    intro S
    rw [div_pow, sq, Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp_rw [h1, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have h2 : ∀ x : Fin n → Bool, ∑ S : Finset (Fin n), ∑ y : Fin n → Bool,
      g x * g y * ((∏ i ∈ S, sgn (x i)) * ∏ i ∈ S, sgn (y i)) = g x ^ 2 * (2 : ℝ) ^ n := by
    intro x
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hS]
    simp [sq]
  simp_rw [h2, ← Finset.sum_mul]
  field_simp

lemma parseval {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  simp_rw [fourier_eq_div]
  rw [parseval_gen]
  have h1 : ∀ x : Fin n → Bool, sgn (f x) ^ 2 = 1 := fun x => by rw [sq, sgn_sq]
  simp_rw [h1]
  simp

lemma fourier_sq_le_one {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fourier f S ^ 2 ≤ 1 := by
  calc fourier f S ^ 2
      ≤ ∑ T : Finset (Fin n), fourier f T ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ S)
    _ = 1 := parseval f

lemma entropy_term_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ p * Real.logb 2 (1 / p) := by
  by_cases h0 : p = 0
  · simp [h0]
  · have hpos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
    have h1 : 1 ≤ 1 / p := (one_le_div hpos).mpr hp1
    exact mul_nonneg hp0 (Real.logb_nonneg (by norm_num) h1)

lemma spectralEntropy_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) :
    0 ≤ spectralEntropy f :=
  Finset.sum_nonneg fun S _ => entropy_term_nonneg (sq_nonneg _) (fourier_sq_le_one f S)

/-! ### Boolean Total Variation Identity (reused by `R9.H1`) -/

private lemma flip_invol {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    Function.update (Function.update x j (!(x j))) j (!(Function.update x j (!(x j)) j)) = x := by
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [Function.update, hi]

private lemma nabla_self_adj {n : ℕ} (j : Fin n) (u v : (Fin n → Bool) → ℝ) :
    ∑ x : Fin n → Bool, u x * ((v x - v (Function.update x j !(x j))) / 2) =
    ∑ x : Fin n → Bool, ((u x - u (Function.update x j !(x j))) / 2) * v x := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x => Function.update x j !(x j)
      invFun := fun x => Function.update x j !(x j)
      left_inv := flip_invol j
      right_inv := flip_invol j }
  have h1 : ∑ x : Fin n → Bool, u x * ((v x - v (e x)) / 2) =
      (∑ x : Fin n → Bool, u x * v x - ∑ x : Fin n → Bool, u x * v (e x)) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => by ring
  have h2 : ∑ x : Fin n → Bool, ((u x - u (e x)) / 2) * v x =
      (∑ x : Fin n → Bool, u x * v x - ∑ x : Fin n → Bool, u (e x) * v x) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hswap : ∑ x : Fin n → Bool, u (e x) * v x = ∑ x : Fin n → Bool, u x * v (e x) := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hee : e (e x) = x := flip_invol j x
    rw [hee]
  change ∑ x : Fin n → Bool, u x * ((v x - v (e x)) / 2) =
    ∑ x : Fin n → Bool, ((u x - u (e x)) / 2) * v x
  rw [h1, h2, hswap]

private lemma prod_sgn_flip {n : ℕ} (S : Finset (Fin n)) (j : Fin n) (x : Fin n → Bool) :
    ∏ i ∈ S, sgn (Function.update x j (!(x j)) i) =
    if j ∈ S then -(∏ i ∈ S, sgn (x i)) else ∏ i ∈ S, sgn (x i) := by
  split_ifs with hj
  · rw [← Finset.mul_prod_erase S _ hj, ← Finset.mul_prod_erase S _ hj]
    have hsame : Function.update x j (!(x j)) j = !(x j) := Function.update_self j (!(x j)) x
    have hrest : ∏ i ∈ S.erase j, sgn (Function.update x j (!(x j)) i) =
        ∏ i ∈ S.erase j, sgn (x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hsame, sgn_not, hrest]
    ring
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    rw [Function.update_of_ne hne]

private lemma fhat_nabla_bool {n : ℕ} (F : (Fin n → Bool) → Bool) (j : Fin n) (S : Finset (Fin n)) :
    (∑ x : Fin n → Bool, ((sgn (F x) - sgn (F (Function.update x j !(x j)))) / 2) *
      ∏ i ∈ S, sgn (x i)) / (2 : ℝ) ^ n =
    if j ∈ S then fourier F S else 0 := by
  rw [← nabla_self_adj j (fun x => sgn (F x)) (fun x => ∏ i ∈ S, sgn (x i))]
  simp_rw [prod_sgn_flip]
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceIte]
    rw [fourier_eq_div]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by ring
  · simp [hj]

private lemma l1_nabla_eq_infl {n : ℕ} (F : (Fin n → Bool) → Bool) (j : Fin n) :
    (∑ x : Fin n → Bool, |sgn (F x) - sgn (F (Function.update x j !(x j)))| / 2) / (2 : ℝ) ^ n =
    ∑ S : Finset (Fin n), if j ∈ S then fourier F S ^ 2 else 0 := by
  have habs_sq : ∀ x : Fin n → Bool,
      |sgn (F x) - sgn (F (Function.update x j !(x j)))| / 2 =
      ((sgn (F x) - sgn (F (Function.update x j !(x j)))) / 2) ^ 2 := by
    intro x
    cases F x <;> cases F (Function.update x j !(x j)) <;> norm_num [sgn]
  simp_rw [habs_sq]
  rw [← parseval_gen]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fhat_nabla_bool]
  split_ifs <;> simp

lemma sum_tv_bool_eq_totalInfluence {n : ℕ} (F : (Fin n → Bool) → Bool) :
    ∑ j : Fin n, (∑ x : Fin n → Bool,
      |sgn (F x) - sgn (F (Function.update x j !(x j)))| / 2) / (2 : ℝ) ^ n =
    totalInfluence F := by
  simp_rw [l1_nabla_eq_infl]
  rw [Finset.sum_comm]
  unfold totalInfluence
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-! ### Constructive Lorentz-Dual Gradient Witness -/

private lemma prod_sgn_mul {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    (∏ i ∈ S, sgn (x i)) * (∏ i ∈ T, sgn (x i)) = ∏ i ∈ symmDiff S T, sgn (x i) := by
  have hd1 : Disjoint (S \ T) (S ∩ T) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hd2 : Disjoint (T \ S) (T ∩ S) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have h1 : ∏ i ∈ S, sgn (x i) = (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) := by
    rw [← Finset.prod_union hd1, Finset.sdiff_union_inter]
  have h2 : ∏ i ∈ T, sgn (x i) = (∏ i ∈ T \ S, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) := by
    rw [Finset.inter_comm, ← Finset.prod_union hd2, Finset.sdiff_union_inter]
  rw [h1, h2]
  have hsq : (∏ i ∈ S ∩ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => sgn_sq (x i)
  have hdisj : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [Finset.symmDiff_def S T, Finset.prod_union hdisj]
  calc (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) *
        ((∏ i ∈ T \ S, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)))
      = (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ T \ S, sgn (x i)) *
        ((∏ i ∈ S ∩ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i))) := by ring
    _ = (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ T \ S, sgn (x i)) := by rw [hsq, mul_one]

private lemma fourier_inversion_coeff {n : ℕ} (c : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    (∑ x : Fin n → Bool,
      (∑ T : Finset (Fin n), c T * ∏ i ∈ T, sgn (x i)) * ∏ i ∈ S, sgn (x i)) / (2 : ℝ) ^ n =
    c S := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ T : Finset (Fin n),
      ∑ x : Fin n → Bool, (c T * ∏ i ∈ T, sgn (x i)) * ∏ i ∈ S, sgn (x i) =
      if T = S then c T * (2 : ℝ) ^ n else 0 := by
    intro T
    have hmul : ∀ x : Fin n → Bool,
        (c T * ∏ i ∈ T, sgn (x i)) * ∏ i ∈ S, sgn (x i) =
        c T * ∏ i ∈ symmDiff T S, sgn (x i) := fun x => by
      rw [mul_assoc, prod_sgn_mul]
    simp_rw [hmul, ← Finset.mul_sum, sum_prod_sgn]
    have hiff : symmDiff T S = ∅ ↔ T = S := by
      constructor
      · intro h
        ext i
        have hi := Finset.ext_iff.mp h i
        simp only [Finset.mem_symmDiff, Finset.notMem_empty, iff_false] at hi
        tauto
      · rintro rfl; simp
    by_cases hTS : T = S
    · rw [if_pos (hiff.mpr hTS), if_pos hTS]
    · rw [if_neg (fun h => hTS (hiff.mp h)), if_neg hTS, mul_zero]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ S)]
  exact mul_div_cancel_right₀ (c S) (by positivity)

private lemma inner_prod_fourier_synth {n : ℕ} (F : (Fin n → Bool) → Bool)
    (c : Finset (Fin n) → ℝ) :
    (∑ x : Fin n → Bool,
      sgn (F x) * ∑ T : Finset (Fin n), c T * ∏ i ∈ T, sgn (x i)) / (2 : ℝ) ^ n =
    ∑ T : Finset (Fin n), fourier F T * c T := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [fourier_eq_div, div_mul_eq_mul_div]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => by ring

private lemma u_sq_log_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    a * (2 + Real.log (1 / a)) ^ 2 ≤ b * (2 + Real.log (1 / b)) ^ 2 := by
  let f : ℝ → ℝ := fun x => x * (2 - Real.log x) ^ 2
  have hderiv : ∀ x ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt f (-(2 - Real.log x) * Real.log x) x := by
    intro x hx
    have hx_ne : x ≠ 0 := ne_of_gt hx.1
    have hd_sub : HasDerivAt (fun x : ℝ => 2 - Real.log x) (-x⁻¹) x := by
      have h := (hasDerivAt_const x (2 : ℝ)).sub (Real.hasDerivAt_log hx_ne)
      rwa [zero_sub] at h
    have hd_sq : HasDerivAt (fun x : ℝ => (2 - Real.log x) ^ 2)
        (2 * (2 - Real.log x) * (-x⁻¹)) x := by
      have h := hd_sub.pow 2
      rwa [show ((2 : ℕ) : ℝ) * (2 - Real.log x) ^ (2 - 1) * (-x⁻¹) =
        2 * (2 - Real.log x) * (-x⁻¹) by norm_num] at h
    have hd_f := (hasDerivAt_id' x).mul hd_sq
    have heq : 1 * (2 - Real.log x) ^ 2 + x * (2 * (2 - Real.log x) * (-x⁻¹)) =
        -(2 - Real.log x) * Real.log x := by
      field_simp [hx_ne]
      ring
    rwa [heq] at hd_f
  have hmono : MonotoneOn f (Set.Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioc (0 : ℝ) 1 := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hlog : Real.log x ≤ 0 := Real.log_nonpos hx'.1.le hx'.2
      nlinarith
  have hle := hmono ⟨ha, hab.trans hb⟩ ⟨lt_of_lt_of_le ha hab, hb⟩ hab
  have ha_eq : 2 + Real.log (1 / a) = 2 - Real.log a := by
    rw [one_div, Real.log_inv]; ring
  have hb_eq : 2 + Real.log (1 / b) = 2 - Real.log b := by
    rw [one_div, Real.log_inv]; ring
  rw [ha_eq, hb_eq]
  exact hle

private lemma sum_inv_sq_range_le (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
        1 / ((m : ℝ) + 1) - 1 / (((m + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
      have hdiff : 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1 + 1) =
          1 / (((m : ℝ) + 1) * ((m : ℝ) + 1 + 1)) := by
        field_simp [ne_of_gt hm1, ne_of_gt hm2]
        ring
      rw [hdiff]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    linarith

private lemma sum_inv_sq_fin_le (N : ℕ) :
    ∑ k : Fin N, (1 : ℝ) / (((k : ℕ) : ℝ) + 1) ^ 2 ≤ 2 := by
  cases N with
  | zero => norm_num
  | succ m =>
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2)]
    have h := sum_inv_sq_range_le m
    have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    linarith

private lemma pointwise_lorentz_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    p * (2 + Real.log (1 / p)) ^ 2 / (2 + Real.log (k : ℝ)) ≤
      3 * (p * (2 + Real.log (1 / p))) + 18 / (Real.exp 4 * (k : ℝ) ^ 2) := by
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk_ge1
  have hden_pos : 0 < 2 + Real.log (k : ℝ) := by linarith
  by_cases hp : p = 0
  · subst hp
    simp only [zero_mul, zero_div, mul_zero, zero_add]
    positivity
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
  have hlogp_nn : 0 ≤ Real.log (1 / p) := Real.log_nonneg ((one_le_div hp_pos).mpr hp1)
  have hp_term_nn : 0 ≤ p * (2 + Real.log (1 / p)) := by positivity
  set t := 1 / (Real.exp 4 * (k : ℝ) ^ 3)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_le1 : t ≤ 1 := by
    dsimp [t]
    rw [div_le_one (by positivity)]
    have hexp : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
    have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk_ge1
    nlinarith
  have hlog_t : 2 + Real.log (1 / t) = 3 * (2 + Real.log (k : ℝ)) := by
    have hinv : 1 / t = Real.exp 4 * (k : ℝ) ^ 3 := by
      dsimp [t]; rw [one_div_one_div]
    rw [hinv, Real.log_mul (ne_of_gt (Real.exp_pos 4)) (by positivity), Real.log_exp, Real.log_pow]
    push_cast
    ring
  by_cases htp : t ≤ p
  · have hlog_le : 2 + Real.log (1 / p) ≤ 3 * (2 + Real.log (k : ℝ)) := by
      have hdiv_le : 1 / p ≤ 1 / t := one_div_le_one_div_of_le ht_pos htp
      have hl := Real.log_le_log (one_div_pos.mpr hp_pos) hdiv_le
      linarith
    have hcase1 : p * (2 + Real.log (1 / p)) ^ 2 / (2 + Real.log (k : ℝ)) ≤
        3 * (p * (2 + Real.log (1 / p))) := by
      rw [div_le_iff₀ hden_pos]
      have hsq : p * (2 + Real.log (1 / p)) ^ 2 =
          (p * (2 + Real.log (1 / p))) * (2 + Real.log (1 / p)) := by ring
      rw [hsq]
      calc (p * (2 + Real.log (1 / p))) * (2 + Real.log (1 / p))
          ≤ (p * (2 + Real.log (1 / p))) * (3 * (2 + Real.log (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hlog_le hp_term_nn
        _ = 3 * (p * (2 + Real.log (1 / p))) * (2 + Real.log (k : ℝ)) := by ring
    have hrem : 0 ≤ 18 / (Real.exp 4 * (k : ℝ) ^ 2) := by positivity
    linarith
  · push Not at htp
    have hmono := u_sq_log_mono hp_pos htp.le ht_le1
    rw [hlog_t] at hmono
    have hlogk_le : 2 + Real.log (k : ℝ) ≤ 2 * (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hk_pos
      linarith
    have hcase2 : p * (2 + Real.log (1 / p)) ^ 2 / (2 + Real.log (k : ℝ)) ≤
        18 / (Real.exp 4 * (k : ℝ) ^ 2) := by
      calc p * (2 + Real.log (1 / p)) ^ 2 / (2 + Real.log (k : ℝ))
          ≤ t * (3 * (2 + Real.log (k : ℝ))) ^ 2 / (2 + Real.log (k : ℝ)) :=
            div_le_div_of_nonneg_right hmono hden_pos.le
        _ = 9 * (2 + Real.log (k : ℝ)) / (Real.exp 4 * (k : ℝ) ^ 3) := by
            dsimp [t]
            field_simp [ne_of_gt hden_pos, ne_of_gt (Real.exp_pos 4), ne_of_gt hk_pos]
            ring
        _ ≤ 9 * (2 * (k : ℝ)) / (Real.exp 4 * (k : ℝ) ^ 3) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 18 / (Real.exp 4 * (k : ℝ) ^ 2) := by
            field_simp [ne_of_gt (Real.exp_pos 4), ne_of_gt hk_pos]
            ring
    linarith

private lemma exists_gradient_witness (n : ℕ) (F : (Fin n → Bool) → Bool) (hF0 : fourier F ∅ = 0) :
    ∃ ψ : (Fin n → Bool) → ℝ,
      (∑ x : Fin n → Bool, ψ x) = 0 ∧
      2 + Real.log 2 * spectralEntropy F ≤
        (∑ x : Fin n → Bool, sgn (F x) * ψ x) / (2 : ℝ) ^ n ∧
      ∀ τ : Finset (Fin n) ≃ Fin (2 ^ n),
        ∑ S : Finset (Fin n),
          ((∑ x : Fin n → Bool, ψ x * ∏ i ∈ S, sgn (x i)) / (2 : ℝ) ^ n) ^ 2 /
            (2 + Real.log (((τ S : ℕ) : ℝ) + 1))
        ≤ 4 * (2 + Real.log 2 * spectralEntropy F) := by
  let c : Finset (Fin n) → ℝ := fun S =>
    fourier F S * (2 + Real.log (1 / fourier F S ^ 2))
  let ψ : (Fin n → Bool) → ℝ := fun x =>
    ∑ T : Finset (Fin n), c T * ∏ i ∈ T, sgn (x i)
  refine ⟨ψ, ?_, ?_, ?_⟩
  · have hinv := fourier_inversion_coeff c ∅
    have hc0 : c ∅ = 0 := by dsimp [c]; rw [hF0, zero_mul]
    simp only [Finset.prod_empty, mul_one] at hinv
    rw [hc0, div_eq_zero_iff] at hinv
    exact hinv.resolve_right (by positivity)
  · have hpair := inner_prod_fourier_synth F c
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hE : ∑ T : Finset (Fin n), fourier F T * c T =
        2 + Real.log 2 * spectralEntropy F := by
      have hterm : ∀ T : Finset (Fin n),
          fourier F T * c T =
          2 * fourier F T ^ 2 + Real.log 2 * (fourier F T ^ 2 * Real.logb 2 (1 / fourier F T ^ 2)) := by
        intro T
        dsimp only [c]
        rw [Real.logb]
        field_simp [hlog2]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [parseval F]
      unfold spectralEntropy
      ring
    change 2 + Real.log 2 * spectralEntropy F ≤
      (∑ x : Fin n → Bool, sgn (F x) * ψ x) / (2 : ℝ) ^ n
    rw [hpair, hE]
  · intro τ
    have hcoeff : ∀ S : Finset (Fin n),
        (∑ x : Fin n → Bool, ψ x * ∏ i ∈ S, sgn (x i)) / (2 : ℝ) ^ n = c S :=
      fun S => fourier_inversion_coeff c S
    simp_rw [hcoeff]
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hE_sum : ∑ S : Finset (Fin n),
        fourier F S ^ 2 * (2 + Real.log (1 / fourier F S ^ 2)) =
        2 + Real.log 2 * spectralEntropy F := by
      have hterm : ∀ S : Finset (Fin n),
          fourier F S ^ 2 * (2 + Real.log (1 / fourier F S ^ 2)) =
          2 * fourier F S ^ 2 + Real.log 2 * (fourier F S ^ 2 * Real.logb 2 (1 / fourier F S ^ 2)) := by
        intro S
        rw [Real.logb]
        field_simp [hlog2]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [parseval F]
      unfold spectralEntropy
      ring
    have hpt : ∀ S : Finset (Fin n),
        c S ^ 2 / (2 + Real.log (((τ S : ℕ) : ℝ) + 1)) ≤
        3 * (fourier F S ^ 2 * (2 + Real.log (1 / fourier F S ^ 2))) +
        18 / (Real.exp 4 * (((τ S : ℕ) : ℝ) + 1) ^ 2) := by
      intro S
      have hcsq : c S ^ 2 = fourier F S ^ 2 * (2 + Real.log (1 / fourier F S ^ 2)) ^ 2 := by
        dsimp only [c]; ring
      rw [hcsq]
      have hnat : (((τ S : ℕ) + 1 : ℕ) : ℝ) = ((τ S : ℕ) : ℝ) + 1 := by push_cast; rfl
      rw [← hnat]
      exact pointwise_lorentz_bound (sq_nonneg _) (fourier_sq_le_one F S) (Nat.succ_pos _)
    have hsum_le : ∑ S : Finset (Fin n), c S ^ 2 / (2 + Real.log (((τ S : ℕ) : ℝ) + 1)) ≤
        3 * (2 + Real.log 2 * spectralEntropy F) +
        ∑ S : Finset (Fin n), 18 / (Real.exp 4 * (((τ S : ℕ) : ℝ) + 1) ^ 2) := by
      calc _ ≤ ∑ S : Finset (Fin n),
            (3 * (fourier F S ^ 2 * (2 + Real.log (1 / fourier F S ^ 2))) +
             18 / (Real.exp 4 * (((τ S : ℕ) : ℝ) + 1) ^ 2)) :=
            Finset.sum_le_sum fun S _ => hpt S
        _ = 3 * (∑ S : Finset (Fin n), fourier F S ^ 2 * (2 + Real.log (1 / fourier F S ^ 2))) +
            ∑ S : Finset (Fin n), 18 / (Real.exp 4 * (((τ S : ℕ) : ℝ) + 1) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 3 * (2 + Real.log 2 * spectralEntropy F) +
            ∑ S : Finset (Fin n), 18 / (Real.exp 4 * (((τ S : ℕ) : ℝ) + 1) ^ 2) := by
            rw [hE_sum]
    have htail : ∑ S : Finset (Fin n), 18 / (Real.exp 4 * (((τ S : ℕ) : ℝ) + 1) ^ 2) ≤ 1 := by
      have hrew : ∑ S : Finset (Fin n), 18 / (Real.exp 4 * (((τ S : ℕ) : ℝ) + 1) ^ 2) =
          (18 / Real.exp 4) * ∑ k : Fin (2 ^ n), (1 : ℝ) / (((k : ℕ) : ℝ) + 1) ^ 2 := by
        rw [← Equiv.sum_comp τ (fun k : Fin (2 ^ n) => (1 : ℝ) / (((k : ℕ) : ℝ) + 1) ^ 2),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by rw [div_mul_div_comm, mul_one]
      rw [hrew]
      have hinv := sum_inv_sq_fin_le (2 ^ n)
      have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he4_eq : Real.exp 4 = Real.exp 1 ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he4_gt : (36 : ℝ) < Real.exp 4 := by
        rw [he4_eq]
        have h2 : (2.7 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
        have h4 : (2.7 : ℝ) ^ 4 < Real.exp 1 ^ 4 := by nlinarith
        linarith
      have h18_nn : 0 ≤ 18 / Real.exp 4 := by positivity
      calc (18 / Real.exp 4) * ∑ k : Fin (2 ^ n), (1 : ℝ) / (((k : ℕ) : ℝ) + 1) ^ 2
          ≤ (18 / Real.exp 4) * 2 := mul_le_mul_of_nonneg_left hinv h18_nn
        _ = 36 / Real.exp 4 := by ring
        _ ≤ 1 := (div_le_one (Real.exp_pos 4)).mpr he4_gt.le
    have hH_nn : 0 ≤ spectralEntropy F := spectralEntropy_nonneg F
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith

/-! ### Balanced Collapse and Tensor Doubling -/

private lemma entropy_term_le_one {p : ℝ} (hp0 : 0 ≤ p) :
    p * Real.logb 2 (1 / p) ≤ 1 := by
  by_cases h0 : p = 0
  · simp [h0]
  · have hpos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
    have hsqpos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hpos
    have hlog : Real.log (1 / p) ≤ 2 * (1 / Real.sqrt p - 1) := by
      have h1 : 1 / p = (1 / Real.sqrt p) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt hp0]
      rw [h1, Real.log_pow]
      have h2 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hsqpos)
      push_cast
      linarith
    have hmul : p * Real.log (1 / p) ≤ 1 / 2 := by
      have h3 : p * Real.log (1 / p) ≤ p * (2 * (1 / Real.sqrt p - 1)) :=
        mul_le_mul_of_nonneg_left hlog hp0
      have h4 : p * (2 * (1 / Real.sqrt p - 1)) = 2 * Real.sqrt p * (1 - Real.sqrt p) := by
        have hsq : p = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt hp0).symm
        field_simp [ne_of_gt hsqpos]
        nlinarith [hsq]
      have h5 : 2 * Real.sqrt p * (1 - Real.sqrt p) ≤ 1 / 2 := by
        nlinarith [sq_nonneg (2 * Real.sqrt p - 1)]
      linarith
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [Real.logb, ← mul_div_assoc, div_le_one (by linarith)]
    linarith

private lemma totalInfluence_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) :
    0 ≤ totalInfluence f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

private lemma spectralEntropy_eq_zero_of_totalInfluence_eq_zero {n : ℕ}
    (f : (Fin n → Bool) → Bool) (hI : totalInfluence f = 0) :
    spectralEntropy f = 0 := by
  have hall : ∀ S : Finset (Fin n), S ≠ ∅ → fourier f S = 0 := by
    intro S hS
    have hterm : (S.card : ℝ) * fourier f S ^ 2 = 0 := by
      have hle : (S.card : ℝ) * fourier f S ^ 2 ≤ totalInfluence f :=
        Finset.single_le_sum (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          (Finset.mem_univ S)
      have hge : 0 ≤ (S.card : ℝ) * fourier f S ^ 2 :=
        mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      linarith
    have hcard : (S.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS))
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hcard)
  have h0sq : fourier f ∅ ^ 2 = 1 := by
    have hp := parseval f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hp
    have hrest : ∑ S ∈ Finset.univ.erase ∅, fourier f S ^ 2 = 0 :=
      Finset.sum_eq_zero fun S hS => by rw [hall S (Finset.ne_of_mem_erase hS)]; norm_num
    linarith
  unfold spectralEntropy
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  have hrest : ∑ S ∈ Finset.univ.erase ∅,
      fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) = 0 :=
    Finset.sum_eq_zero fun S hS => by rw [hall S (Finset.ne_of_mem_erase hS)]; simp
  rw [h0sq, hrest]
  simp

private lemma fourier_not {n : ℕ} (g : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fourier (fun x => !(g x)) S = -fourier g S := by
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier
  simp_rw [sgn_not, neg_mul, Finset.sum_neg_distrib, mul_neg]

private lemma spectralEntropy_not {n : ℕ} (g : (Fin n → Bool) → Bool) :
    spectralEntropy (fun x => !(g x)) = spectralEntropy g := by
  unfold spectralEntropy
  refine Finset.sum_congr rfl fun S _ => by rw [fourier_not, neg_sq]

private lemma totalInfluence_not {n : ℕ} (g : (Fin n → Bool) → Bool) :
    totalInfluence (fun x => !(g x)) = totalInfluence g := by
  unfold totalInfluence
  refine Finset.sum_congr rfl fun S _ => by rw [fourier_not, neg_sq]

private lemma splitSet_disjoint {k n : ℕ} (A : Finset (Fin k)) (B : Finset (Fin n)) :
    Disjoint (A.map (Fin.castAddEmb n)) (B.map (Fin.natAddEmb k)) := by
  rw [Finset.disjoint_left]
  intro idx hA hB
  rcases Finset.mem_map.mp hA with ⟨a, _, rfl⟩
  rcases Finset.mem_map.mp hB with ⟨b, _, h⟩
  have h1 := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.castAddEmb_apply, Fin.natAddEmb_apply] at h1
  omega

private lemma prod_split_union {k n : ℕ} (A : Finset (Fin k)) (B : Finset (Fin n))
    (x : Fin k → Bool) (y : Fin n → Bool) :
    (∏ idx ∈ A.map (Fin.castAddEmb n) ∪ B.map (Fin.natAddEmb k), sgn (Fin.addCases x y idx)) =
    (∏ i ∈ A, sgn (x i)) * (∏ j ∈ B, sgn (y j)) := by
  rw [Finset.prod_union (splitSet_disjoint A B), Finset.prod_map, Finset.prod_map]
  simp [Fin.castAddEmb_apply, Fin.natAddEmb_apply]

private lemma sum_fin_add_fun {k n : ℕ} (F : (Fin (k + n) → Bool) → ℝ) :
    ∑ z : Fin (k + n) → Bool, F z =
    ∑ x : Fin k → Bool, ∑ y : Fin n → Bool, F (Fin.addCases x y) := by
  let e : ((Fin k → Bool) × (Fin n → Bool)) ≃ (Fin (k + n) → Bool) :=
    { toFun := fun p => Fin.addCases p.1 p.2
      invFun := fun z => (fun i => z (Fin.castAdd n i), fun j => z (Fin.natAdd k j))
      left_inv := fun p => by ext i <;> simp
      right_inv := fun z => by
        funext idx
        refine Fin.addCases (fun i => by simp) (fun j => by simp) idx }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type]
  rfl

private lemma sum_finset_add {k n : ℕ} (F : Finset (Fin (k + n)) → ℝ) :
    ∑ S : Finset (Fin (k + n)), F S =
    ∑ A : Finset (Fin k), ∑ B : Finset (Fin n),
      F (A.map (Fin.castAddEmb n) ∪ B.map (Fin.natAddEmb k)) := by
  let e : (Finset (Fin k) × Finset (Fin n)) ≃ Finset (Fin (k + n)) :=
    { toFun := fun p => p.1.map (Fin.castAddEmb n) ∪ p.2.map (Fin.natAddEmb k)
      invFun := fun S =>
        (S.preimage (Fin.castAddEmb n) (Fin.castAddEmb n).injective.injOn,
         S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn)
      left_inv := fun ⟨A, B⟩ => by
        ext i
        · simp only [Finset.mem_preimage, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
            Fin.natAddEmb_apply]
          constructor
          · rintro (⟨a, ha, h⟩ | ⟨b, _, h⟩)
            · exact (Fin.castAdd_injective k n h) ▸ ha
            · have h1 := congrArg Fin.val h
              simp only [Fin.val_natAdd, Fin.val_castAdd] at h1; omega
          · intro hi; exact Or.inl ⟨i, hi, rfl⟩
        · simp only [Finset.mem_preimage, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
            Fin.natAddEmb_apply]
          constructor
          · rintro (⟨a, _, h⟩ | ⟨b, hb, h⟩)
            · have h1 := congrArg Fin.val h
              simp only [Fin.val_natAdd, Fin.val_castAdd] at h1; omega
            · exact (Fin.natAdd_injective n k h) ▸ hb
          · intro hi; exact Or.inr ⟨i, hi, rfl⟩
      right_inv := fun S => by
        ext idx
        refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
        · simp only [Finset.mem_union, Finset.mem_map, Finset.mem_preimage, Fin.castAddEmb_apply,
            Fin.natAddEmb_apply]
          constructor
          · rintro (⟨a, ha, h⟩ | ⟨b, _, h⟩)
            · exact (Fin.castAdd_injective k n h) ▸ ha
            · have h1 := congrArg Fin.val h
              simp only [Fin.val_natAdd, Fin.val_castAdd] at h1; omega
          · intro hi; exact Or.inl ⟨i, hi, rfl⟩
        · simp only [Finset.mem_union, Finset.mem_map, Finset.mem_preimage, Fin.castAddEmb_apply,
            Fin.natAddEmb_apply]
          constructor
          · rintro (⟨a, _, h⟩ | ⟨b, hb, h⟩)
            · have h1 := congrArg Fin.val h
              simp only [Fin.val_natAdd, Fin.val_castAdd] at h1; omega
            · exact (Fin.natAdd_injective n k h) ▸ hb
          · intro hj; exact Or.inr ⟨j, hj, rfl⟩ }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type]
  rfl

private lemma fourier_balance {m : ℕ} (f : (Fin m → Bool) → Bool)
    (A : Finset (Fin 1)) (B : Finset (Fin m)) :
    fourier (fun z : Fin (1 + m) → Bool => xor (z (Fin.castAdd m 0)) (f (fun j => z (Fin.natAdd 1 j))))
      (A.map (Fin.castAddEmb m) ∪ B.map (Fin.natAddEmb 1)) =
    if A = {0} then fourier f B else 0 := by
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier
  rw [sum_fin_add_fun]
  have hterm : ∀ (x : Fin 1 → Bool) (y : Fin m → Bool),
      sgn (xor (Fin.addCases x y (Fin.castAdd m 0)) (f (fun j => Fin.addCases x y (Fin.natAdd 1 j)))) *
        (∏ idx ∈ A.map (Fin.castAddEmb m) ∪ B.map (Fin.natAddEmb 1), sgn (Fin.addCases x y idx)) =
      (sgn (x 0) * ∏ i ∈ A, sgn (x i)) * (sgn (f y) * ∏ j ∈ B, sgn (y j)) := by
    intro x y
    have hy : (fun j => Fin.addCases x y (Fin.natAdd 1 j)) = y := by funext j; simp
    rw [Fin.addCases_left, hy, sgn_xor, prod_split_union]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul_sum]
  have hA : (∑ x : Fin 1 → Bool, sgn (x 0) * ∏ i ∈ A, sgn (x i)) = if A = {0} then 2 else 0 := by
    have h0 : A = ∅ ∨ A = {0} := by
      by_cases hmem : (0 : Fin 1) ∈ A
      · right; ext i; rw [Fin.eq_zero i]; simp [hmem]
      · left; ext i; rw [Fin.eq_zero i]; simp [hmem]
    rcases h0 with rfl | rfl
    · have hne : (∅ : Finset (Fin 1)) ≠ {0} := by simp
      rw [if_neg hne]
      have : ∑ x : Fin 1 → Bool, sgn (x 0) * 1 = ∑ b : Bool, sgn b :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun x => by simp
      simpa [sgn] using this
    · rw [if_pos rfl]
      have : ∑ x : Fin 1 → Bool, sgn (x 0) * sgn (x 0) = ∑ _ : Bool, (1 : ℝ) :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun x => by simp [sgn_sq]
      simpa using this
  rw [hA]
  split_ifs with hA0
  · rw [pow_add, pow_one]; ring
  · ring

private lemma balance_props {m : ℕ} (f : (Fin m → Bool) → Bool) :
    let F : (Fin (1 + m) → Bool) → Bool :=
      fun z => xor (z (Fin.castAdd m 0)) (f (fun j => z (Fin.natAdd 1 j)))
    fourier F ∅ = 0 ∧ spectralEntropy F = spectralEntropy f ∧
      totalInfluence F = 1 + totalInfluence f := by
  intro F
  refine ⟨?_, ?_, ?_⟩
  · have hempty : (∅ : Finset (Fin (1 + m))) =
        (∅ : Finset (Fin 1)).map (Fin.castAddEmb m) ∪ (∅ : Finset (Fin m)).map (Fin.natAddEmb 1) := by
      simp
    rw [hempty, fourier_balance]
    simp
  · conv_lhs => unfold spectralEntropy
    rw [sum_finset_add]
    have hsum : ∀ A : Finset (Fin 1),
        (∑ B : Finset (Fin m),
          fourier F (A.map (Fin.castAddEmb m) ∪ B.map (Fin.natAddEmb 1)) ^ 2 *
            Real.logb 2 (1 / fourier F (A.map (Fin.castAddEmb m) ∪ B.map (Fin.natAddEmb 1)) ^ 2)) =
        if A = {0} then spectralEntropy f else 0 := by
      intro A
      dsimp only [F]
      simp_rw [fourier_balance]
      split_ifs with hA
      · rfl
      · simp
    simp_rw [hsum]; simp
  · conv_lhs => unfold totalInfluence
    rw [sum_finset_add]
    have hsum : ∀ A : Finset (Fin 1),
        (∑ B : Finset (Fin m),
          ((A.map (Fin.castAddEmb m) ∪ B.map (Fin.natAddEmb 1)).card : ℝ) *
            fourier F (A.map (Fin.castAddEmb m) ∪ B.map (Fin.natAddEmb 1)) ^ 2) =
        if A = {0} then 1 + totalInfluence f else 0 := by
      intro A
      dsimp only [F]
      simp_rw [fourier_balance, Finset.card_union_of_disjoint (splitSet_disjoint A _),
        Finset.card_map]
      split_ifs with hA
      · subst hA
        simp only [Finset.card_singleton, Nat.cast_add, Nat.cast_one]
        simp_rw [add_mul, one_mul]
        rw [Finset.sum_add_distrib, parseval f]
        rfl
      · simp
    simp_rw [hsum]; simp

private lemma fourier_gate (k : ℕ) {n : ℕ} (g : (Fin n → Bool) → Bool)
    (A : Finset (Fin k)) (B : Finset (Fin n)) :
    fourier (fun z : Fin (k + n) → Bool =>
        if ∀ i : Fin k, z (Fin.castAdd n i) = false then g (fun j => z (Fin.natAdd k j)) else false)
      (A.map (Fin.castAddEmb n) ∪ B.map (Fin.natAddEmb k)) =
    (if A = ∅ ∧ B = ∅ then 1 else 0) +
      (1 / (2 : ℝ) ^ k) * (fourier g B - if B = ∅ then 1 else 0) := by
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier
  rw [sum_fin_add_fun]
  have hsgn : ∀ (x : Fin k → Bool) (y : Fin n → Bool),
      sgn (if ∀ i : Fin k, Fin.addCases x y (Fin.castAdd n i) = false then
          g (fun j => Fin.addCases x y (Fin.natAdd k j)) else false) =
      1 + (if x = fun _ => false then sgn (g y) - 1 else 0) := by
    intro x y
    have hx : (∀ i : Fin k, Fin.addCases x y (Fin.castAdd n i) = false) ↔ x = fun _ => false := by
      simp [funext_iff]
    have hy : (fun j => Fin.addCases x y (Fin.natAdd k j)) = y := by funext j; simp
    split_ifs with h1 h2 h3
    · rw [hy]; ring
    · exact absurd (hx.mp h1) h2
    · exact absurd (hx.mpr h3) h1
    · simp [sgn]
  simp_rw [hsgn, prod_split_union]
  have hsplit :
      (∑ x : Fin k → Bool, ∑ y : Fin n → Bool,
        (1 + if x = fun _ => false then sgn (g y) - 1 else 0) *
          ((∏ i ∈ A, sgn (x i)) * (∏ j ∈ B, sgn (y j)))) =
      (∑ x : Fin k → Bool, ∏ i ∈ A, sgn (x i)) * (∑ y : Fin n → Bool, ∏ j ∈ B, sgn (y j)) +
      (∑ y : Fin n → Bool, (sgn (g y) - 1) * ∏ j ∈ B, sgn (y j)) := by
    have h1 : ∀ x : Fin k → Bool,
        (∑ y : Fin n → Bool,
          (1 + if x = fun _ => false then sgn (g y) - 1 else 0) *
            ((∏ i ∈ A, sgn (x i)) * (∏ j ∈ B, sgn (y j)))) =
        (∏ i ∈ A, sgn (x i)) * (∑ y : Fin n → Bool, ∏ j ∈ B, sgn (y j)) +
        (if x = fun _ => false then
          ∑ y : Fin n → Bool, (sgn (g y) - 1) * ∏ j ∈ B, sgn (y j) else 0) := by
      intro x
      split_ifs with hx
      · subst hx
        have hpA : (∏ i ∈ A, sgn false) = 1 := by simp [sgn]
        rw [hpA, one_mul]
        simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
      · simp_rw [add_zero, one_mul, Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  rw [hsplit, sum_prod_sgn A, sum_prod_sgn B]
  have hsub :
      (∑ y : Fin n → Bool, (sgn (g y) - 1) * ∏ j ∈ B, sgn (y j)) =
      (∑ y : Fin n → Bool, sgn (g y) * ∏ j ∈ B, sgn (y j)) -
        (if B = ∅ then (2 : ℝ) ^ n else 0) := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, sum_prod_sgn B]
  rw [hsub]
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  by_cases hA : A = ∅ <;> by_cases hB : B = ∅ <;> simp [hA, hB, pow_add] <;> field_simp [h2k, h2n]

private lemma sum_card_powerset (k : ℕ) :
    (∑ A : Finset (Fin k), (A.card : ℝ)) = (k : ℝ) * (2 : ℝ) ^ k / 2 := by
  have hpair :
      2 * (∑ A : Finset (Fin k), (A.card : ℝ)) =
      ∑ A : Finset (Fin k), ((A.card : ℝ) + ((Finset.univ \ A).card : ℝ)) := by
    rw [Finset.sum_add_distrib, two_mul]
    congr 1
    let complEquiv : Finset (Fin k) ≃ Finset (Fin k) :=
      { toFun := fun A => Finset.univ \ A
        invFun := fun A => Finset.univ \ A
        left_inv := fun A => by ext i; simp
        right_inv := fun A => by ext i; simp }
    refine Fintype.sum_equiv complEquiv _ _ fun A => ?_
    have hinv : Finset.univ \ complEquiv A = A := complEquiv.left_inv A
    rw [hinv]
  have hconst : ∀ A : Finset (Fin k), (A.card : ℝ) + ((Finset.univ \ A).card : ℝ) = (k : ℝ) := by
    intro A
    have hcard : A.card + (Finset.univ \ A).card = k := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hcard
  simp_rw [hconst] at hpair
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul] at hpair
  push_cast at hpair
  linarith

private lemma gate_props (k : ℕ) {n : ℕ} (g : (Fin n → Bool) → Bool) :
    let G : (Fin (k + n) → Bool) → Bool :=
      fun z => if ∀ i : Fin k, z (Fin.castAdd n i) = false then
        g (fun j => z (Fin.natAdd k j)) else false
    totalInfluence G = (1 / (2 : ℝ) ^ k) * totalInfluence g +
        ((k : ℝ) / (2 : ℝ) ^ k) * (1 - fourier g ∅) ∧
      (1 / (2 : ℝ) ^ k) * (spectralEntropy g - 1) ≤ spectralEntropy G := by
  intro G
  constructor
  · conv_lhs => unfold totalInfluence
    rw [sum_finset_add, Finset.sum_comm,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    have hB0 :
        (∑ A : Finset (Fin k),
          ((A.map (Fin.castAddEmb n) ∪ (∅ : Finset (Fin n)).map (Fin.natAddEmb k)).card : ℝ) *
            fourier G (A.map (Fin.castAddEmb n) ∪ (∅ : Finset (Fin n)).map (Fin.natAddEmb k)) ^ 2) =
        ((k : ℝ) / (2 : ℝ) ^ (k + 1)) * (1 - fourier g ∅) ^ 2 := by
      have hterm : ∀ A : Finset (Fin k),
          ((A.map (Fin.castAddEmb n) ∪ (∅ : Finset (Fin n)).map (Fin.natAddEmb k)).card : ℝ) *
            fourier G (A.map (Fin.castAddEmb n) ∪ (∅ : Finset (Fin n)).map (Fin.natAddEmb k)) ^ 2 =
          (A.card : ℝ) * ((1 / (2 : ℝ) ^ k) ^ 2 * (1 - fourier g ∅) ^ 2) := by
        intro A
        rw [Finset.card_union_of_disjoint (splitSet_disjoint A _), Finset.card_map, Finset.card_map,
          Finset.card_empty, add_zero, fourier_gate]
        by_cases hA : A = ∅
        · subst hA; simp
        · simp only [hA, false_and, ↓reduceIte, zero_add]; ring
      simp_rw [hterm, ← Finset.sum_mul, sum_card_powerset, pow_succ]
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h2k]
    have hBne :
        (∑ B ∈ Finset.univ.erase (∅ : Finset (Fin n)), ∑ A : Finset (Fin k),
          ((A.map (Fin.castAddEmb n) ∪ B.map (Fin.natAddEmb k)).card : ℝ) *
            fourier G (A.map (Fin.castAddEmb n) ∪ B.map (Fin.natAddEmb k)) ^ 2) =
        (1 / (2 : ℝ) ^ k) * totalInfluence g +
          ((k : ℝ) / (2 : ℝ) ^ (k + 1)) * (1 - fourier g ∅ ^ 2) := by
      have hinner : ∀ B ∈ Finset.univ.erase (∅ : Finset (Fin n)),
          (∑ A : Finset (Fin k),
            ((A.map (Fin.castAddEmb n) ∪ B.map (Fin.natAddEmb k)).card : ℝ) *
              fourier G (A.map (Fin.castAddEmb n) ∪ B.map (Fin.natAddEmb k)) ^ 2) =
          (1 / (2 : ℝ) ^ k) * ((B.card : ℝ) * fourier g B ^ 2) +
            ((k : ℝ) / (2 : ℝ) ^ (k + 1)) * fourier g B ^ 2 := by
        intro B hB
        have hBne0 : B ≠ ∅ := Finset.ne_of_mem_erase hB
        have hterm : ∀ A : Finset (Fin k),
            ((A.map (Fin.castAddEmb n) ∪ B.map (Fin.natAddEmb k)).card : ℝ) *
              fourier G (A.map (Fin.castAddEmb n) ∪ B.map (Fin.natAddEmb k)) ^ 2 =
            ((A.card : ℝ) + (B.card : ℝ)) * ((1 / (2 : ℝ) ^ k) ^ 2 * fourier g B ^ 2) := by
          intro A
          rw [Finset.card_union_of_disjoint (splitSet_disjoint A _), Finset.card_map, Finset.card_map,
            Nat.cast_add, fourier_gate]
          simp only [hBne0, and_false, ↓reduceIte, zero_add, sub_zero]; ring
        simp_rw [hterm, ← Finset.sum_mul, Finset.sum_add_distrib, sum_card_powerset,
          Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
          pow_succ]
        push_cast
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [h2k]
        ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hI : ∑ B ∈ Finset.univ.erase (∅ : Finset (Fin n)), (B.card : ℝ) * fourier g B ^ 2 =
          totalInfluence g := by
        unfold totalInfluence
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]; simp
      have hVar : ∑ B ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourier g B ^ 2 =
          1 - fourier g ∅ ^ 2 := by
        have hp := parseval g
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hp
        linarith
      rw [hI, hVar]
    rw [hB0, hBne, pow_succ]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h2k]
    ring
  · unfold spectralEntropy
    conv_rhs =>
      rw [sum_finset_add, Finset.sum_comm,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    have hB0_nn : 0 ≤ ∑ A : Finset (Fin k),
        fourier G (A.map (Fin.castAddEmb n) ∪ (∅ : Finset (Fin n)).map (Fin.natAddEmb k)) ^ 2 *
          Real.logb 2 (1 / fourier G (A.map (Fin.castAddEmb n) ∪ (∅ : Finset (Fin n)).map (Fin.natAddEmb k)) ^ 2) :=
      Finset.sum_nonneg fun A _ => entropy_term_nonneg (sq_nonneg _) (fourier_sq_le_one G _)
    have hBne_ge :
        (1 / (2 : ℝ) ^ k) * (∑ B ∈ Finset.univ.erase (∅ : Finset (Fin n)),
          fourier g B ^ 2 * Real.logb 2 (1 / fourier g B ^ 2)) ≤
        ∑ B ∈ Finset.univ.erase (∅ : Finset (Fin n)), ∑ A : Finset (Fin k),
          fourier G (A.map (Fin.castAddEmb n) ∪ B.map (Fin.natAddEmb k)) ^ 2 *
            Real.logb 2 (1 / fourier G (A.map (Fin.castAddEmb n) ∪ B.map (Fin.natAddEmb k)) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun B hB => ?_
      have hBne0 : B ≠ ∅ := Finset.ne_of_mem_erase hB
      have hterm : ∀ A : Finset (Fin k),
          fourier G (A.map (Fin.castAddEmb n) ∪ B.map (Fin.natAddEmb k)) ^ 2 *
            Real.logb 2 (1 / fourier G (A.map (Fin.castAddEmb n) ∪ B.map (Fin.natAddEmb k)) ^ 2) =
          ((1 / (2 : ℝ) ^ k) ^ 2 * fourier g B ^ 2) *
            Real.logb 2 (1 / ((1 / (2 : ℝ) ^ k) ^ 2 * fourier g B ^ 2)) := fun A => by
        rw [fourier_gate]
        simp only [hBne0, and_false, ↓reduceIte, zero_add, sub_zero, mul_pow]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      by_cases hg0 : fourier g B = 0
      · simp [hg0]
      · have hpos : 0 < fourier g B ^ 2 := sq_pos_of_ne_zero hg0
        have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hlog : Real.logb 2 (1 / fourier g B ^ 2) ≤
            Real.logb 2 (1 / ((1 / (2 : ℝ) ^ k) ^ 2 * fourier g B ^ 2)) := by
          refine Real.logb_le_logb_of_le (by norm_num) (one_div_pos.mpr hpos) ?_
          have hle : (1 / (2 : ℝ) ^ k) ^ 2 * fourier g B ^ 2 ≤ fourier g B ^ 2 := by
            have h1 : (1 / (2 : ℝ) ^ k) ^ 2 ≤ 1 := by
              have : 1 / (2 : ℝ) ^ k ≤ 1 := (div_le_one h2k).mpr (one_le_pow₀ (by norm_num))
              nlinarith [div_nonneg zero_le_one h2k.le]
            nlinarith
          exact one_div_le_one_div_of_le (by positivity) hle
        have hcoeff : (2 : ℝ) ^ k * ((1 / (2 : ℝ) ^ k) ^ 2 * fourier g B ^ 2) =
            (1 / (2 : ℝ) ^ k) * fourier g B ^ 2 := by field_simp [ne_of_gt h2k]
        rw [← mul_assoc, ← mul_assoc, hcoeff]
        exact mul_le_mul_of_nonneg_left hlog (mul_nonneg (by positivity) (sq_nonneg _))
    have hrem :
        (∑ B : Finset (Fin n), fourier g B ^ 2 * Real.logb 2 (1 / fourier g B ^ 2)) - 1 ≤
        ∑ B ∈ Finset.univ.erase (∅ : Finset (Fin n)),
          fourier g B ^ 2 * Real.logb 2 (1 / fourier g B ^ 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
      linarith [entropy_term_le_one (sq_nonneg (fourier g ∅))]
    have hmul : (1 / (2 : ℝ) ^ k) *
        ((∑ B : Finset (Fin n), fourier g B ^ 2 * Real.logb 2 (1 / fourier g B ^ 2)) - 1) ≤
        (1 / (2 : ℝ) ^ k) * ∑ B ∈ Finset.univ.erase (∅ : Finset (Fin n)),
          fourier g B ^ 2 * Real.logb 2 (1 / fourier g B ^ 2) :=
      mul_le_mul_of_nonneg_left hrem (by positivity)
    linarith

private lemma xorDouble_props {n : ℕ} (g : (Fin n → Bool) → Bool) :
    let D : (Fin (n + n) → Bool) → Bool :=
      fun z => xor (g (fun i => z (Fin.castAdd n i))) (g (fun j => z (Fin.natAdd n j)))
    totalInfluence D = 2 * totalInfluence g ∧ spectralEntropy D = 2 * spectralEntropy g := by
  intro D
  have hfour : ∀ (A B : Finset (Fin n)),
      fourier D (A.map (Fin.castAddEmb n) ∪ B.map (Fin.natAddEmb n)) =
      fourier g A * fourier g B := by
    intro A B
    unfold OMA.S_wpc_entropy_influence_conjecture.fourier
    rw [sum_fin_add_fun]
    have hterm : ∀ (x y : Fin n → Bool),
        sgn (D (Fin.addCases x y)) *
          (∏ idx ∈ A.map (Fin.castAddEmb n) ∪ B.map (Fin.natAddEmb n), sgn (Fin.addCases x y idx)) =
        (sgn (g x) * ∏ i ∈ A, sgn (x i)) * (sgn (g y) * ∏ j ∈ B, sgn (y j)) := by
      intro x y
      have hx : D (Fin.addCases x y) = xor (g x) (g y) := by
        dsimp [D]; simp_rw [Fin.addCases_left, Fin.addCases_right]
      rw [hx, sgn_xor, prod_split_union]; ring
    simp_rw [hterm]
    rw [← Finset.sum_mul_sum, pow_add]; ring
  constructor
  · conv_lhs => unfold totalInfluence
    rw [sum_finset_add]
    simp_rw [Finset.card_union_of_disjoint (splitSet_disjoint _ _), Finset.card_map,
      Nat.cast_add, hfour, mul_pow, add_mul, Finset.sum_add_distrib]
    have h1 : (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        (A.card : ℝ) * (fourier g A ^ 2 * fourier g B ^ 2)) = totalInfluence g := by
      have : ∀ A : Finset (Fin n),
          (∑ B : Finset (Fin n), (A.card : ℝ) * (fourier g A ^ 2 * fourier g B ^ 2)) =
          (A.card : ℝ) * fourier g A ^ 2 := fun A => by
        simp_rw [← mul_assoc, ← Finset.mul_sum, parseval g, mul_one]
      simp_rw [this]; rfl
    have h2 : (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        (B.card : ℝ) * (fourier g A ^ 2 * fourier g B ^ 2)) = totalInfluence g := by
      rw [Finset.sum_comm]
      have : ∀ B : Finset (Fin n),
          (∑ A : Finset (Fin n), (B.card : ℝ) * (fourier g A ^ 2 * fourier g B ^ 2)) =
          (B.card : ℝ) * fourier g B ^ 2 := fun B => by
        have hrew : ∀ A : Finset (Fin n),
            (B.card : ℝ) * (fourier g A ^ 2 * fourier g B ^ 2) =
            fourier g A ^ 2 * ((B.card : ℝ) * fourier g B ^ 2) := fun _ => by ring
        simp_rw [hrew, ← Finset.sum_mul, parseval g, one_mul]
      simp_rw [this]; rfl
    rw [h1, h2]; ring
  · conv_lhs => unfold spectralEntropy
    rw [sum_finset_add]
    have hterm : ∀ A B : Finset (Fin n),
        fourier D (A.map (Fin.castAddEmb n) ∪ B.map (Fin.natAddEmb n)) ^ 2 *
          Real.logb 2 (1 / fourier D (A.map (Fin.castAddEmb n) ∪ B.map (Fin.natAddEmb n)) ^ 2) =
        (fourier g A ^ 2 * Real.logb 2 (1 / fourier g A ^ 2)) * fourier g B ^ 2 +
        fourier g A ^ 2 * (fourier g B ^ 2 * Real.logb 2 (1 / fourier g B ^ 2)) := by
      intro A B
      rw [hfour, mul_pow]
      by_cases hA : fourier g A = 0
      · simp [hA]
      · by_cases hB : fourier g B = 0
        · simp [hB]
        · have hAp : 0 < fourier g A ^ 2 := sq_pos_of_ne_zero hA
          have hBp : 0 < fourier g B ^ 2 := sq_pos_of_ne_zero hB
          have hdiv : 1 / (fourier g A ^ 2 * fourier g B ^ 2) =
              (1 / fourier g A ^ 2) * (1 / fourier g B ^ 2) := by
            field_simp [ne_of_gt hAp, ne_of_gt hBp]
          rw [hdiv, Real.logb_mul (ne_of_gt (one_div_pos.mpr hAp)) (ne_of_gt (one_div_pos.mpr hBp))]
          ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        (fourier g A ^ 2 * Real.logb 2 (1 / fourier g A ^ 2)) * fourier g B ^ 2) =
        spectralEntropy g := by simp_rw [← Finset.mul_sum, parseval g, mul_one]; rfl
    have h2 : (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        fourier g A ^ 2 * (fourier g B ^ 2 * Real.logb 2 (1 / fourier g B ^ 2))) =
        spectralEntropy g := by rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, parseval g, one_mul]; rfl
    rw [h1, h2]; ring

private lemma nat_le_half_pow_two {k : ℕ} (hk : 1 ≤ k) : (k : ℝ) / (2 : ℝ) ^ k ≤ 1 / 2 := by
  have hnat : 2 * k ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      rw [pow_succ']
      omega
  have hreal : (2 : ℝ) * k ≤ (2 : ℝ) ^ k := by exact_mod_cast hnat
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_le_div_iff₀ h2k (by norm_num)]
  linarith

private lemma exists_pow_two_bracket {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, 1 ≤ k ∧ x ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 2 * x := by
  obtain ⟨m, hm⟩ := exists_nat_gt x
  induction m generalizing x with
  | zero => simp only [Nat.cast_zero] at hm; linarith
  | succ m ih =>
    by_cases hx2 : x ≤ 2
    · exact ⟨1, le_rfl, by norm_num; linarith, by norm_num; linarith⟩
    · have hhalf : 1 ≤ x / 2 := by linarith
      have hlt : x / 2 < (m : ℝ) := by
        have hm' : x < (m : ℝ) + 1 := by exact_mod_cast hm
        linarith
      obtain ⟨k, hk1, hlo, hhi⟩ := ih hhalf hlt
      exact ⟨k + 1, by omega, by rw [pow_succ]; linarith, by rw [pow_succ]; linarith⟩

private lemma fei_from_ge_one {C : ℝ}
    (hge : ∀ (n : ℕ) (g : (Fin n → Bool) → Bool), 1 ≤ totalInfluence g →
      spectralEntropy g ≤ C * totalInfluence g) :
    ∀ (n : ℕ) (g : (Fin n → Bool) → Bool), spectralEntropy g ≤ C * totalInfluence g := by
  have hstep : ∀ (r : ℕ) (n : ℕ) (g : (Fin n → Bool) → Bool),
      1 ≤ (2 : ℝ) ^ r * totalInfluence g → spectralEntropy g ≤ C * totalInfluence g := by
    intro r
    induction r with
    | zero => intro n g hg; simpa using hge n g (by simpa using hg)
    | succ r ih =>
      intro n g hg
      let D : (Fin (n + n) → Bool) → Bool :=
        fun z => xor (g (fun i => z (Fin.castAdd n i))) (g (fun j => z (Fin.natAdd n j)))
      obtain ⟨hDI, hDH⟩ := xorDouble_props g
      have h2r : 1 ≤ (2 : ℝ) ^ r * totalInfluence D := by
        rw [hDI]; rw [pow_succ] at hg; linarith
      have hres := ih (n + n) D h2r
      rw [hDH, hDI] at hres
      linarith
  intro n g
  have hInn := totalInfluence_nonneg g
  by_cases hI0 : totalInfluence g = 0
  · rw [spectralEntropy_eq_zero_of_totalInfluence_eq_zero g hI0, hI0, mul_zero]
  · have hIpos : 0 < totalInfluence g := lt_of_le_of_ne hInn (Ne.symm hI0)
    obtain ⟨r, hr⟩ := exists_nat_gt (1 / totalInfluence g)
    have hpow : (r : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    have h1 : 1 ≤ (2 : ℝ) ^ r * totalInfluence g := by
      have := (div_lt_iff₀ hIpos).mp (lt_of_lt_of_le hr hpow)
      linarith
    exact hstep r n g h1

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C, hC_pos, hC⟩ := h2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C₀ : ℝ := 49 * C ^ 2 / Real.log 2
  have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hBal : ∀ (m : ℕ) (F : (Fin m → Bool) → Bool),
      fourier F ∅ = 0 → totalInfluence F ≤ (5 / 2 : ℝ) → spectralEntropy F ≤ C₀ := by
    intro m F hF0 hFI
    set E := 2 + Real.log 2 * spectralEntropy F
    have hE_ge2 : 2 ≤ E := by
      have hH_nn := spectralEntropy_nonneg F
      dsimp [E]; nlinarith
    have hE_pos : 0 < E := by linarith
    have hsqrt_pos : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE_pos
    obtain ⟨ψ, hψ0, hpair, hZ⟩ := exists_gradient_witness m F hF0
    set B := 2 * Real.sqrt E
    have hB_nn : 0 ≤ B := by dsimp [B]; positivity
    have hB_sq : B ^ 2 = 4 * E := by
      dsimp [B]; rw [mul_pow, Real.sq_sqrt hE_pos.le]; ring
    have hZ' : ∀ τ : Finset (Fin m) ≃ Fin (2 ^ m),
        ∑ S : Finset (Fin m),
          ((∑ x : Fin m → Bool, ψ x * ∏ i ∈ S, sgn (x i)) / (2 : ℝ) ^ m) ^ 2 /
            (2 + Real.log (((τ S : ℕ) : ℝ) + 1)) ≤ B ^ 2 := fun τ => by
      rw [hB_sq]; exact hZ τ
    have hCB_nn : 0 ≤ C * B := mul_nonneg hC_pos.le hB_nn
    obtain ⟨u, hu_min, hu_cal⟩ := h1 m ψ (C * B) hCB_nn
    have hu_l1 : (∑ x : Fin m → Bool, |u x|) / (2 : ℝ) ^ m ≤ C * B :=
      hC m ψ B hψ0 hZ' hB_nn u hu_min
    have hcalF := hu_cal F
    have hE_le : E ≤ (7 * C) * Real.sqrt E := by
      have h1' : (C * B) * totalInfluence F ≤ (C * B) * (5 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hFI hCB_nn
      have h2' : C * B + (C * B) * (5 / 2 : ℝ) = (7 * C) * Real.sqrt E := by
        dsimp [B]; ring
      linarith
    have hsqrt_le : Real.sqrt E ≤ 7 * C := by
      have hsq : E = Real.sqrt E * Real.sqrt E := (Real.mul_self_sqrt hE_pos.le).symm
      nlinarith
    have hE_le_sq : E ≤ 49 * C ^ 2 := by
      have hsq : E = Real.sqrt E ^ 2 := (Real.sq_sqrt hE_pos.le).symm
      rw [hsq]
      nlinarith [sq_nonneg (7 * C - Real.sqrt E)]
    dsimp [C₀]
    rw [le_div_iff₀ hlog2_pos]
    dsimp [E] at hE_le_sq
    linarith
  refine ⟨2 * C₀ + 1, fei_from_ge_one ?_⟩
  intro n g hIg
  have hWLOG : ∀ h : (Fin n → Bool) → Bool,
      0 ≤ fourier h ∅ → 1 ≤ totalInfluence h →
      spectralEntropy h ≤ (2 * C₀ + 1) * totalInfluence h := by
    intro h hh0 hIh
    obtain ⟨k, hk1, hlo, hhi⟩ := exists_pow_two_bracket hIh
    let G : (Fin (k + n) → Bool) → Bool :=
      fun z => if ∀ i : Fin k, z (Fin.castAdd n i) = false then
        h (fun j => z (Fin.natAdd k j)) else false
    let F : (Fin (1 + (k + n)) → Bool) → Bool :=
      fun z => xor (z (Fin.castAdd (k + n) 0)) (G (fun j => z (Fin.natAdd 1 j)))
    obtain ⟨hGI, hGH⟩ := gate_props k h
    obtain ⟨hF0, hFH, hFI_eq⟩ := balance_props G
    have hFI : totalInfluence F ≤ (5 / 2 : ℝ) := by
      rw [hFI_eq, hGI]
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hterm1 : (1 / (2 : ℝ) ^ k) * totalInfluence h ≤ 1 := by
        rw [one_div, inv_mul_le_iff₀ h2k, mul_one]; exact hlo
      have hterm2 : ((k : ℝ) / (2 : ℝ) ^ k) * (1 - fourier h ∅) ≤ 1 / 2 := by
        have hk2 := nat_le_half_pow_two hk1
        have hkn : 0 ≤ (k : ℝ) / (2 : ℝ) ^ k := by positivity
        nlinarith
      linarith
    have hFC : spectralEntropy F ≤ C₀ := hBal (1 + (k + n)) F hF0 hFI
    have hFge : (1 / (2 : ℝ) ^ k) * (spectralEntropy h - 1) ≤ spectralEntropy F := by
      rw [hFH]; exact hGH
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hHg : spectralEntropy h - 1 ≤ (2 : ℝ) ^ k * C₀ := by
      have hle : (1 / (2 : ℝ) ^ k) * (spectralEntropy h - 1) ≤ C₀ := le_trans hFge hFC
      rw [one_div, inv_mul_le_iff₀ h2k] at hle
      linarith
    nlinarith
  by_cases hg0 : 0 ≤ fourier g ∅
  · exact hWLOG g hg0 hIg
  · push Not at hg0
    have hnot0 : 0 ≤ fourier (fun x => !(g x)) ∅ := by rw [fourier_not]; linarith
    have hnotI : 1 ≤ totalInfluence (fun x => !(g x)) := by rwa [totalInfluence_not]
    have hres := hWLOG (fun x => !(g x)) hnot0 hnotI
    rwa [spectralEntropy_not, totalInfluence_not] at hres

end OMA.R_wpc_entropy_influence_conjecture_R9
