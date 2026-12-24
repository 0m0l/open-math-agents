import OMAStatements.S_oeis_a227604_asymptotic

-- Problem: Asymptotic formula for monotone lattice paths from {7}^n to {0}^n with arbitrary positive decrements (A227604)
-- Upstream: formal-conjectures statements/oeis-a227604-asymptotic.lean:0 (declaration OMA.S_oeis_a227604_asymptotic.main)
-- Credit: @Harry-Jing (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open Polynomial Finset

namespace A227604

noncomputable def E (j : ℕ) : ℝ[X] := C ((j.factorial : ℝ)⁻¹) * X ^ j

def cf (i k : ℕ) : ℕ := Nat.choose (k + i - 1) k

noncomputable def gN (i d : ℕ) : ℝ[X] := ∑ j ∈ range (d + 1), C (cf i (d - j) : ℝ) * E j

noncomputable def g (i : ℕ) (d : ℤ) : ℝ[X] := if 0 ≤ d then gN i d.toNat else 0

theorem cf_zero_right (i : ℕ) : cf i 0 = 1 := by simp [cf]

theorem cf_succ (i k : ℕ) : cf (i + 1) (k + 1) = cf (i + 1) k + cf i (k + 1) := by
  simp only [cf]
  have h1 : k + 1 + (i + 1) - 1 = (k + i) + 1 := by omega
  have h2 : k + (i + 1) - 1 = k + i := by omega
  have h3 : k + 1 + i - 1 = k + i := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ]

theorem cf_zero_left (k : ℕ) : cf 0 (k + 1) = 0 := by
  simp [cf, ]

theorem derivative_E_succ (j : ℕ) : derivative (E (j + 1)) = E j := by
  simp only [E, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel]
  rw [← mul_assoc, ← C_mul]
  congr 2
  rw [Nat.factorial_succ]
  push_cast
  field_simp

theorem derivative_E_zero : derivative (E 0) = 0 := by simp [E]

theorem gN_zero (i : ℕ) : gN i 0 = 1 := by simp [gN, E, cf_zero_right]

theorem gN_succ (i d : ℕ) : gN (i + 1) (d + 1) = gN (i + 1) d + gN i (d + 1) := by
  simp only [gN]
  rw [Finset.sum_range_succ _ (d + 1), Finset.sum_range_succ (fun j => C (cf i (d + 1 - j) : ℝ) * E j) (d + 1)]
  have h : ∀ j ∈ range (d + 1), C (cf (i + 1) (d + 1 - j) : ℝ) * E j
      = C (cf (i + 1) (d - j) : ℝ) * E j + C (cf i (d + 1 - j) : ℝ) * E j := by
    intro j hj
    have hj' : j ≤ d := by
      have := Finset.mem_range.mp hj
      omega
    have e : d + 1 - j = (d - j) + 1 := by omega
    rw [e, cf_succ]
    push_cast
    rw [C_add]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  simp only [Nat.sub_self, cf_zero_right]
  ring

theorem g_natCast (i m : ℕ) : g i (m : ℤ) = gN i m := by simp [g]

theorem g_neg (i : ℕ) {d : ℤ} (h : d < 0) : g i d = 0 := by simp [g, not_le.mpr h]

theorem g_succ (i : ℕ) (d : ℤ) : g (i + 1) d = g (i + 1) (d - 1) + g i d := by
  rcases lt_trichotomy d 0 with h | h | h
  · rw [g_neg _ h, g_neg _ (show d - 1 < 0 by omega), g_neg _ h]; simp
  · subst h
    rw [g_neg _ (show (0 : ℤ) - 1 < 0 by omega)]
    have := g_natCast (i + 1) 0
    have h2 := g_natCast i 0
    simp only [Nat.cast_zero] at this h2
    rw [this, h2, gN_zero, gN_zero]; simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = ((m + 1 : ℕ) : ℤ) := ⟨(d - 1).toNat, by push_cast; omega⟩
    have e : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
    rw [e, g_natCast, g_natCast, g_natCast, gN_succ]

theorem derivative_gN_succ (i m : ℕ) : derivative (gN i (m + 1)) = gN i m := by
  simp only [gN, derivative_sum, derivative_C_mul]
  rw [Finset.sum_range_succ']
  simp [derivative_E_succ, derivative_E_zero]

theorem derivative_g (i : ℕ) (d : ℤ) : derivative (g i d) = g i (d - 1) := by
  rcases lt_trichotomy d 0 with h | h | h
  · rw [g_neg _ h, g_neg _ (show d - 1 < 0 by omega)]; simp
  · subst h
    rw [g_neg _ (show (0 : ℤ) - 1 < 0 by omega)]
    have := g_natCast i 0
    simp only [Nat.cast_zero] at this
    rw [this, gN_zero]; simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = ((m + 1 : ℕ) : ℤ) := ⟨(d - 1).toNat, by push_cast; omega⟩
    have e : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
    rw [e, g_natCast, g_natCast, derivative_gN_succ]

theorem eval_zero_gN (i d : ℕ) : eval 0 (gN i d) = cf i d := by
  simp only [gN, eval_finsetSum, eval_mul, eval_C]
  rw [Finset.sum_range_succ']
  simp [E]

/-- Borel–Laplace functional `t^m ↦ m!`. -/
noncomputable def L : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum (fun m => (m.factorial : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))

theorem L_monomial (m : ℕ) (a : ℝ) : L (monomial m a) = m.factorial * a := by
  simp [L, lsum_apply, sum_monomial_index]

theorem L_derivative (P : ℝ[X]) : L (derivative P) = L P - P.coeff 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, coeff_add]; ring
  | monomial n a =>
    rw [derivative_monomial, L_monomial, L_monomial, coeff_monomial]
    cases n with
    | zero => simp
    | succ k => simp [Nat.factorial_succ]; ring

noncomputable def Dmat (c : Fin 7 → ℤ) : Matrix (Fin 7) (Fin 7) ℝ[X] :=
  Matrix.of fun i l => g (i : ℕ) (c i - ((i : ℕ) : ℤ) + ((l : ℕ) : ℤ))

noncomputable def D (c : Fin 7 → ℤ) : ℝ[X] := (Dmat c).det

theorem D_boundary (c : Fin 7 → ℤ) (m m' : Fin 7) (hm : (m' : ℕ) = m + 1) (h : c m' = c m + 1) :
    D c = D (Function.update c m' (c m' - 1)) := by
  have hne : m' ≠ m := by
    intro h'
    rw [h'] at hm
    omega
  have key : Dmat c = (Dmat (Function.update c m' (c m' - 1))).updateRow m'
      (Dmat (Function.update c m' (c m' - 1)) m' + Dmat (Function.update c m' (c m' - 1)) m) := by
    ext i l
    by_cases hi : i = m'
    · subst hi
      rw [Matrix.updateRow_self]
      simp only [Dmat, Matrix.of_apply, Pi.add_apply, Function.update_self,
        Function.update_of_ne hne.symm]
      rw [hm, g_succ]
      congr 2
      · ring
      · rw [h]; push_cast; ring
    · rw [Matrix.updateRow_ne hi]
      simp [Dmat, Function.update_of_ne hi]
  unfold D
  rw [key, Matrix.det_updateRow_add_self _ hne]

theorem derivative_det (M : Matrix (Fin 7) (Fin 7) ℝ[X]) :
    derivative M.det = ∑ i, (M.updateRow i (fun l => derivative (M i l))).det := by
  have hdet : ∀ A : Matrix (Fin 7) (Fin 7) ℝ[X],
      A.det = ∑ σ : Equiv.Perm (Fin 7), ((Equiv.Perm.sign σ : ℤ) : ℝ[X]) * ∏ i, A i (σ i) := by
    intro A
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  simp only [hdet]
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [derivative_intCast_mul, derivative_prod_finset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Matrix.updateRow_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hj)]

theorem D_derivative (c : Fin 7 → ℤ) :
    derivative (D c) = ∑ j, D (Function.update c j (c j - 1)) := by
  unfold D
  rw [derivative_det]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ext i l
  by_cases hi : i = j
  · subst hi
    rw [Matrix.updateRow_self]
    simp only [Dmat, Matrix.of_apply, Function.update_self, derivative_g]
    congr 1
    ring
  · rw [Matrix.updateRow_ne hi]
    simp [Dmat, Function.update_of_ne hi]

theorem D_eq_zero_of_neg (c : Fin 7 → ℤ) (h : c 6 < 0) : D c = 0 := by
  unfold D
  apply Matrix.det_eq_zero_of_row_eq_zero 6
  intro l
  simp only [Dmat, Matrix.of_apply]
  apply g_neg
  have := l.2
  have h6 : ((6 : Fin 7) : ℕ) = 6 := rfl
  rw [h6]
  push_cast
  omega

theorem D_zero : D 0 = 1 := by
  unfold D
  rw [Matrix.det_of_isUpperTriangular]
  · apply Finset.prod_eq_one
    intro i _
    simp only [Dmat, Matrix.of_apply, Pi.zero_apply]
    have e : (0 : ℤ) - ((i : ℕ) : ℤ) + ((i : ℕ) : ℤ) = ((0 : ℕ) : ℤ) := by push_cast; ring
    rw [e, g_natCast, gN_zero]
  · intro i l hli
    simp only [Dmat, Matrix.of_apply, Pi.zero_apply]
    apply g_neg
    have : (l : ℕ) < (i : ℕ) := hli
    omega

theorem D_coeff_zero (c : Fin 7 → ℤ) (h : 0 < c 0) : (D c).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero]
  unfold D
  have := (evalRingHom (0 : ℝ)).map_det (Dmat c)
  rw [coe_evalRingHom] at this
  rw [this]
  apply Matrix.det_eq_zero_of_row_eq_zero 0
  intro l
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Dmat, Matrix.of_apply, coe_evalRingHom]
  have h0 : ((0 : Fin 7) : ℕ) = 0 := rfl
  rw [h0]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, c 0 - ((0 : ℕ) : ℤ) + ((l : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) :=
    ⟨(c 0 + (l : ℕ) - 1).toNat, by push_cast; omega⟩
  rw [hm, g_natCast, eval_zero_gN, cf_zero_left]
  simp

/-- lower `c` by one on the index interval `[u, v)` -/
def dec (c : Fin 7 → ℤ) (u v : ℕ) : Fin 7 → ℤ :=
  fun j => c j - if u ≤ (j : ℕ) ∧ (j : ℕ) < v then 1 else 0

theorem D_dec (c : Fin 7 → ℤ) (u v : ℕ) (huv : u + 1 ≤ v) (hv : v ≤ 7)
    (hc : ∀ j j' : Fin 7, u ≤ (j : ℕ) → (j : ℕ) < v → u ≤ (j' : ℕ) → (j' : ℕ) < v → c j = c j') :
    D (dec c u v) = D (dec c u (u + 1)) := by
  induction v, huv using Nat.le_induction with
  | base => rfl
  | succ v huv ih =>
    have ih' := ih (by omega) (fun j j' h1 h2 h3 h4 => hc j j' h1 (by omega) h3 (by omega))
    rw [← ih']
    have hb := D_boundary (dec c u v) ⟨v - 1, by omega⟩ ⟨v, by omega⟩ (by simp; omega)
      (by
        simp only [dec]
        have h1 : ¬ (u ≤ v ∧ v < v) := by omega
        have h2 : (u ≤ v - 1 ∧ v - 1 < v) := by omega
        rw [if_neg h1, if_pos h2]
        rw [hc ⟨v, by omega⟩ ⟨v - 1, by omega⟩ (by show u ≤ v; omega) (by show v < v + 1; omega)
          (by show u ≤ v - 1; omega) (by show v - 1 < v + 1; omega)]
        ring)
    rw [hb]
    congr 1
    funext j
    by_cases hj : j = ⟨v, by omega⟩
    · subst hj
      simp only [Function.update_self, dec]
      have h1 : ¬ (u ≤ v ∧ v < v) := by omega
      have h2 : (u ≤ v ∧ v < v + 1) := by omega
      rw [if_neg h1, if_pos h2]
      ring
    · rw [Function.update_of_ne hj]
      simp only [dec]
      have hjv : (j : ℕ) ≠ v := fun h => hj (Fin.ext h)
      have : (u ≤ (j : ℕ) ∧ (j : ℕ) < v + 1) ↔ (u ≤ (j : ℕ) ∧ (j : ℕ) < v) := by omega
      simp only [this]

theorem D_dec_zero (c : Fin 7 → ℤ) (u : ℕ) (hu : u < 7) (hc : ∀ j : Fin 7, u ≤ (j : ℕ) → c j = 0) :
    D (dec c u (u + 1)) = 0 := by
  rw [← D_dec c u 7 (by omega) le_rfl (fun j j' h1 _ h3 _ => by rw [hc j h1, hc j' h3])]
  apply D_eq_zero_of_neg
  have h6 : ((6 : Fin 7) : ℕ) = 6 := rfl
  simp only [dec, h6]
  rw [if_pos (by omega), hc 6 (by rw [h6]; omega)]
  norm_num

theorem dec_eq_update (c : Fin 7 → ℤ) (j : Fin 7) :
    dec c (j : ℕ) ((j : ℕ) + 1) = Function.update c j (c j - 1) := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp [dec]
  · rw [Function.update_of_ne hk]
    have : ¬ ((j : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (j : ℕ) + 1) := by
      intro h
      exact hk (Fin.ext (by omega))
    simp only [dec]
    rw [if_neg this]
    simp

/-- column heights of a state -/
def cc {n : ℕ} (p : Fin n → ℕ) : Fin 7 → ℤ :=
  fun j => ((Finset.univ.filter fun i => (j : ℕ) < p i).card : ℤ)

theorem cc_update {n : ℕ} (p : Fin n → ℕ) (i : Fin n) (u : ℕ) (hu : u < p i) :
    cc (Function.update p i u) = dec (cc p) u (p i) := by
  funext j
  simp only [cc, dec]
  by_cases h : u ≤ (j : ℕ) ∧ (j : ℕ) < p i
  · rw [if_pos h]
    have e : (Finset.univ.filter fun i' => (j : ℕ) < Function.update p i u i')
        = (Finset.univ.filter fun i' => (j : ℕ) < p i').erase i := by
      ext i'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hi : i' = i
      · subst hi
        simp only [Function.update_self, ne_eq, not_true_eq_false, false_and, iff_false]
        omega
      · simp [hi]
    have hm : i ∈ (Finset.univ.filter fun i' => (j : ℕ) < p i') := by simp [h.2]
    have := Finset.card_erase_add_one hm
    rw [e]
    omega
  · rw [if_neg h]
    have e : (Finset.univ.filter fun i' => (j : ℕ) < Function.update p i u i')
        = (Finset.univ.filter fun i' => (j : ℕ) < p i') := by
      ext i'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i' = i
      · subst hi
        simp only [Function.update_self]
        omega
      · simp [hi]
    rw [e]
    simp

theorem cc_const {n : ℕ} (p : Fin n → ℕ) (hp : Monotone p) (i : Fin n) (u : ℕ)
    (hq : Monotone (Function.update p i u)) (j : Fin 7) (h1 : u ≤ (j : ℕ)) (h2 : (j : ℕ) < p i) :
    cc p j = ((Finset.univ.filter fun i' => i ≤ i').card : ℤ) := by
  simp only [cc]
  congr 2
  ext i'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have := hq hlt.le
    rw [Function.update_of_ne hlt.ne, Function.update_self] at this
    omega
  · intro h
    have := hp h
    omega

theorem cc_eq_zero {n : ℕ} (p : Fin n → ℕ) (j : Fin 7) (h : ∀ i, p i ≤ (j : ℕ)) : cc p j = 0 := by
  simp only [cc]
  have : (Finset.univ.filter fun i => (j : ℕ) < p i) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
    exact h i
  rw [this]
  simp

open Classical in
/-- the legal moves from `p`: lower coordinate `x.1` to the value `x.2` -/
noncomputable def validPairs {n : ℕ} (p : Fin n → ℕ) : Finset (Fin n × ℕ) :=
  (Finset.univ ×ˢ Finset.range 7).filter
    fun x => x.2 < p x.1 ∧ Monotone (Function.update p x.1 x.2)

theorem mem_validPairs {n : ℕ} (p : Fin n → ℕ) (hp7 : ∀ i, p i ≤ 7) (x : Fin n × ℕ) :
    x ∈ validPairs p ↔ x.2 < p x.1 ∧ Monotone (Function.update p x.1 x.2) := by
  classical
  simp only [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨by have := hp7 x.1; omega, h⟩

theorem valid_unique {n : ℕ} (p : Fin n → ℕ) (u : ℕ) (i i' : Fin n)
    (h1 : u < p i) (h1m : Monotone (Function.update p i u))
    (h2 : u < p i') (h2m : Monotone (Function.update p i' u)) : i = i' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := h2m h.le
    rw [Function.update_of_ne hne, Function.update_self] at this
    omega
  · have := h1m h.le
    rw [Function.update_of_ne (Ne.symm hne), Function.update_self] at this
    omega

theorem valid_exists {n : ℕ} (p : Fin n → ℕ) (hp : Monotone p) (u : ℕ) (h : ∃ i, u < p i) :
    ∃ i, u < p i ∧ Monotone (Function.update p i u) := by
  classical
  have hne : (Finset.univ.filter fun i => u < p i).Nonempty := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, by simp [hi]⟩
  have h0 : u < p ((Finset.univ.filter fun i => u < p i).min' hne) := by
    have := Finset.min'_mem _ hne
    simpa using this
  have hmin : ∀ a, a < (Finset.univ.filter fun i => u < p i).min' hne → p a ≤ u := by
    intro a ha
    by_contra hc
    rw [not_le] at hc
    have : (Finset.univ.filter fun i => u < p i).min' hne ≤ a := Finset.min'_le _ a (by simp [hc])
    exact absurd ha (not_lt.mpr this)
  refine ⟨_, h0, ?_⟩
  intro a b hab
  simp only [Function.update_apply]
  split_ifs with ha hb hb
  · exact le_rfl
  · have : p ((Finset.univ.filter fun i => u < p i).min' hne) ≤ p b := hp (ha ▸ hab)
    omega
  · exact hmin a (lt_of_le_of_ne (hb ▸ hab) ha)
  · exact hp hab

theorem key_sum {n : ℕ} (p : Fin n → ℕ) (hp : Monotone p) (hp7 : ∀ i, p i ≤ 7) (hne : p ≠ 0) :
    ∑ x ∈ validPairs p, L (D (cc (Function.update p x.1 x.2))) = L (D (cc p)) := by
  classical
  have h1 : ∀ x ∈ validPairs p, L (D (cc (Function.update p x.1 x.2)))
      = L (D (dec (cc p) x.2 (x.2 + 1))) := by
    intro x hx
    rw [mem_validPairs p hp7] at hx
    rw [cc_update p x.1 x.2 hx.1]
    rw [D_dec (cc p) x.2 (p x.1) hx.1 (hp7 x.1)]
    intro j j' a b c d
    rw [cc_const p hp x.1 x.2 hx.2 j a b, cc_const p hp x.1 x.2 hx.2 j' c d]
  rw [Finset.sum_congr rfl h1]
  have h2 : ∑ x ∈ validPairs p, L (D (dec (cc p) x.2 (x.2 + 1)))
      = ∑ u ∈ Finset.range 7, ∑ i : Fin n,
          if (u < p i ∧ Monotone (Function.update p i u)) then L (D (dec (cc p) u (u + 1))) else 0 := by
    rw [validPairs, Finset.sum_filter, Finset.sum_product_right]
  rw [h2]
  have h3 : ∀ u ∈ Finset.range 7, (∑ i : Fin n,
      if (u < p i ∧ Monotone (Function.update p i u)) then L (D (dec (cc p) u (u + 1))) else 0)
      = L (D (dec (cc p) u (u + 1))) := by
    intro u hu
    rw [Finset.mem_range] at hu
    by_cases hex : ∃ i, u < p i
    · obtain ⟨i0, hi0, hm0⟩ := valid_exists p hp u hex
      rw [Finset.sum_eq_single i0]
      · rw [if_pos ⟨hi0, hm0⟩]
      · intro i _ hi
        rw [if_neg]
        rintro ⟨a, b⟩
        exact hi (valid_unique p u i i0 a b hi0 hm0)
      · intro h
        exact absurd (Finset.mem_univ i0) h
    · rw [not_exists] at hex
      rw [D_dec_zero (cc p) u hu
        (fun j hj => cc_eq_zero p j (fun i => le_trans (not_lt.mp (hex i)) hj))]
      simp
  rw [Finset.sum_congr rfl h3]
  rw [← Fin.sum_univ_eq_sum_range (fun u => L (D (dec (cc p) u (u + 1)))) 7]
  simp only [dec_eq_update]
  rw [← map_sum, ← D_derivative, L_derivative, D_coeff_zero, sub_zero]
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra h
    rw [not_exists] at h
    exact hne (funext fun i => not_not.mp (h i))
  simp only [cc]
  have : 0 < (Finset.univ.filter fun i' => ((0 : Fin 7) : ℕ) < p i').card :=
    Finset.card_pos.mpr ⟨i, by
      have h0 : ((0 : Fin 7) : ℕ) = 0 := rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0]
      omega⟩
  exact_mod_cast this

open OMA.S_oeis_a227604_asymptotic

/-- monotone paths from `p` to `0` -/
def Paths {n : ℕ} (p : Fin n → ℕ) : Set (List (Fin n → ℕ)) :=
  {l | l.head? = some p ∧ l.getLast? = some 0 ∧ List.IsChain Step l ∧ ∀ q ∈ l, Monotone q}

theorem paths_zero {n : ℕ} : Paths (0 : Fin n → ℕ) = {[0]} := by
  ext l
  simp only [Paths, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, -, h3, -⟩
    match l, h1, h3 with
    | [], h1, _ => simp at h1
    | [x], h1, _ => simpa using h1
    | x :: y :: t, h1, h3 =>
      exfalso
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      rw [List.isChain_cons_cons] at h3
      obtain ⟨i, hi, -⟩ := h3.1
      simp at hi
  · rintro rfl
    refine ⟨rfl, rfl, List.isChain_singleton _, ?_⟩
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact monotone_const

theorem paths_step {n : ℕ} (p : Fin n → ℕ) (hp : Monotone p) (hp7 : ∀ i, p i ≤ 7) (hne : p ≠ 0)
    (l : List (Fin n → ℕ)) :
    l ∈ Paths p ↔ ∃ x ∈ validPairs p, ∃ t ∈ Paths (Function.update p x.1 x.2), l = p :: t := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    match l, h1, h2, h3, h4 with
    | [], h1, _, _, _ => simp at h1
    | [x], h1, h2, _, _ =>
      exfalso
      simp only [List.head?_cons, Option.some.injEq] at h1
      simp only [List.getLast?_singleton, Option.some.injEq] at h2
      exact hne (h1 ▸ h2)
    | x :: y :: t, h1, h2, h3, h4 =>
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      rw [List.isChain_cons_cons] at h3
      obtain ⟨⟨i, hi, hrest⟩, h3'⟩ := h3
      have hy : y = Function.update x i (y i) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp
        · rw [Function.update_of_ne hj]
          exact hrest j hj
      have hymono : Monotone y := h4 y (by simp)
      refine ⟨(i, y i), ?_, y :: t, ⟨?_, ?_, h3', ?_⟩, rfl⟩
      · rw [mem_validPairs x hp7]
        exact ⟨hi, hy ▸ hymono⟩
      · simp only [List.head?_cons]
        rw [← hy]
      · rw [List.getLast?_cons_cons] at h2
        exact h2
      · intro q hq
        exact h4 q (List.mem_cons_of_mem _ hq)
  · rintro ⟨x, hx, t, ⟨h1, h2, h3, h4⟩, rfl⟩
    rw [mem_validPairs p hp7] at hx
    match t, h1, h2, h3, h4 with
    | [], h1, _, _, _ => simp at h1
    | y :: t, h1, h2, h3, h4 =>
      simp only [List.head?_cons, Option.some.injEq] at h1
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [List.getLast?_cons_cons]
        exact h2
      · rw [List.isChain_cons_cons]
        refine ⟨⟨x.1, ?_, ?_⟩, h3⟩
        · rw [h1, Function.update_self]
          exact hx.1
        · intro j hj
          rw [h1, Function.update_of_ne hj]
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hp
        · exact h4 q hq

theorem update_pair_inj {n : ℕ} (p : Fin n → ℕ) (x y : Fin n × ℕ) (hx : x.2 < p x.1)
    (hy : y.2 < p y.1) (h : Function.update p x.1 x.2 = Function.update p y.1 y.2) : x = y := by
  have h1 : x.1 = y.1 := by
    by_contra hne
    have := congrFun h x.1
    rw [Function.update_self, Function.update_of_ne hne] at this
    omega
  have h2 : x.2 = y.2 := by
    have := congrFun h x.1
    rw [Function.update_self, h1, Function.update_self] at this
    exact this
  exact Prod.ext h1 h2

theorem count {n : ℕ} : ∀ (s : ℕ) (p : Fin n → ℕ), ∑ i, p i = s → Monotone p → (∀ i, p i ≤ 7) →
    ∃ F : Finset (List (Fin n → ℕ)), (↑F : Set (List (Fin n → ℕ))) = Paths p ∧
      (F.card : ℝ) = L (D (cc p)) := by
  classical
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro p hs hp hp7
    by_cases hne : p = 0
    · subst hne
      refine ⟨{[0]}, by rw [paths_zero]; simp, ?_⟩
      have h0 : cc (0 : Fin n → ℕ) = 0 := by
        funext j
        exact cc_eq_zero 0 j (fun i => by simp)
      rw [h0, D_zero]
      have h1 : (1 : ℝ[X]) = monomial 0 1 := by simp
      rw [h1, L_monomial]
      simp
    · have hsub : ∀ x, ∃ F : Finset (List (Fin n → ℕ)), x ∈ validPairs p →
          ((↑F : Set (List (Fin n → ℕ))) = Paths (Function.update p x.1 x.2) ∧
            (F.card : ℝ) = L (D (cc (Function.update p x.1 x.2)))) := by
        intro x
        by_cases hx : x ∈ validPairs p
        · have hx' := (mem_validPairs p hp7 x).mp hx
          have hlt : ∑ i, Function.update p x.1 x.2 i < s := by
            rw [← hs]
            apply Finset.sum_lt_sum
            · intro i _
              by_cases hi : i = x.1
              · subst hi
                rw [Function.update_self]
                exact hx'.1.le
              · rw [Function.update_of_ne hi]
            · exact ⟨x.1, Finset.mem_univ _, by rw [Function.update_self]; exact hx'.1⟩
          obtain ⟨F, hF⟩ := ih _ hlt (Function.update p x.1 x.2) rfl hx'.2 (by
            intro i
            by_cases hi : i = x.1
            · subst hi
              rw [Function.update_self]
              have := hp7 x.1
              omega
            · rw [Function.update_of_ne hi]
              exact hp7 i)
          exact ⟨F, fun _ => hF⟩
        · exact ⟨∅, fun h => absurd h hx⟩
      choose F hF using hsub
      refine ⟨(validPairs p).biUnion (fun x => (F x).image (List.cons p)), ?_, ?_⟩
      · ext l
        rw [paths_step p hp hp7 hne]
        simp only [Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image,
          Finset.mem_coe, exists_prop]
        constructor
        · rintro ⟨x, hx, t, ht, rfl⟩
          refine ⟨x, hx, t, ?_, rfl⟩
          rw [← (hF x hx).1]
          exact ht
        · rintro ⟨x, hx, t, ht, rfl⟩
          refine ⟨x, hx, t, ?_, rfl⟩
          rw [← (hF x hx).1] at ht
          exact ht
      · rw [Finset.card_biUnion, Nat.cast_sum, ← key_sum p hp hp7 hne]
        · refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.card_image_of_injective _ (List.cons_injective), (hF x hx).2]
        · intro x hx y hy hxy
          have hx := Finset.mem_coe.mp hx
          have hy := Finset.mem_coe.mp hy
          show Disjoint (image (List.cons p) (F x)) (image (List.cons p) (F y))
          rw [Finset.disjoint_left]
          intro l hl1 hl2
          simp only [Finset.mem_image] at hl1 hl2
          obtain ⟨t, ht, rfl⟩ := hl1
          obtain ⟨t', ht', hcons⟩ := hl2
          have htt : t' = t := List.cons_injective hcons
          subst htt
          have a1 : t' ∈ Paths (Function.update p x.1 x.2) := by
            rw [← (hF x hx).1]
            exact ht
          have a2 : t' ∈ Paths (Function.update p y.1 y.2) := by
            rw [← (hF y hy).1]
            exact ht'
          have := a1.1.symm.trans a2.1
          exact hxy (update_pair_inj p x y ((mem_validPairs p hp7 x).mp hx).1
            ((mem_validPairs p hp7 y).mp hy).1 (Option.some.inj this))

theorem a_eq (n : ℕ) : (a n : ℝ) = L (D (fun _ => (n : ℤ))) := by
  obtain ⟨F, hF, hcard⟩ := count (n := n) _ (fun _ => 7) rfl monotone_const (fun _ => le_rfl)
  have hcc : cc (fun _ : Fin n => 7) = fun _ => (n : ℤ) := by
    funext j
    simp only [cc]
    have := j.2
    rw [Finset.filter_true_of_mem (fun i _ => this)]
    simp
  rw [← hcc, ← hcard]
  have h : a n = (Paths (fun _ : Fin n => 7)).ncard := by
    rw [← _root_.Nat.card_coe_set_eq]
    rfl
  rw [h, ← hF, Set.ncard_coe_finset]


/-- `1/d!` for `d ≥ 0`, else `0` -/
noncomputable def invfact (d : ℤ) : ℝ := if 0 ≤ d then ((d.toNat.factorial : ℝ))⁻¹ else 0

/-- `t^d/d!` for `d ≥ 0`, else `0` -/
noncomputable def Ez (d : ℤ) : ℝ[X] := C (invfact d) * X ^ d.toNat

theorem Ez_natCast (m : ℕ) : Ez (m : ℤ) = E m := by simp [Ez, invfact, E]

theorem Ez_neg {d : ℤ} (h : d < 0) : Ez d = 0 := by simp [Ez, invfact, not_le.mpr h]

theorem g_eq_sum (i : ℕ) (d : ℤ) (K : ℕ) (hK : d < K) :
    g i d = ∑ k ∈ range K, C (cf i k : ℝ) * Ez (d - k) := by
  rcases lt_or_ge d 0 with h | h
  · rw [g_neg _ h]
    symm
    apply Finset.sum_eq_zero
    intro k _
    rw [Ez_neg (by omega)]
    simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = (m : ℤ) := ⟨d.toNat, by omega⟩
    have hmK : m + 1 ≤ K := by omega
    rw [g_natCast, gN, ← Finset.sum_range_reflect]
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr hmK)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ m := by
        have := Finset.mem_range.mp hk
        omega
      have e1 : m - (m + 1 - 1 - k) = k := by omega
      have e2 : ((m : ℤ) - (k : ℤ)) = ((m + 1 - 1 - k : ℕ) : ℤ) := by omega
      rw [e1, e2, Ez_natCast]
    · intro k hk1 hk2
      have : m + 1 ≤ k := by
        by_contra hc
        exact hk2 (Finset.mem_range.mpr (by omega))
      rw [Ez_neg (by omega)]
      simp

theorem det_row_expand {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [CommRing R]
    (K : ℕ) (c : m → ℕ → R) (v : m → ℕ → m → R) :
    (Matrix.of fun a b : m => ∑ k ∈ range K, c a k * v a k b).det
      = ∑ r ∈ Fintype.piFinset (fun _ : m => range K),
          (∏ a, c a (r a)) * (Matrix.of fun a b : m => v a (r a) b).det := by
  have hdet : ∀ A : Matrix m m R,
      A.det = ∑ σ : Equiv.Perm m, ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, A i (σ i) := by
    intro A
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  simp only [hdet, Matrix.of_apply]
  have h1 : ∀ σ : Equiv.Perm m,
      ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, ∑ k ∈ range K, c i k * v i k (σ i)
        = ∑ r ∈ Fintype.piFinset (fun _ : m => range K),
            (∏ a, c a (r a)) * (((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, v i (r i) (σ i)) := by
    intro σ
    rw [Finset.prod_univ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl (fun σ _ => h1 σ), Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]

theorem Dmat_rev_entry (n : ℕ) (a b : Fin 7) : Dmat (fun _ => (n : ℤ)) (Fin.rev a) (Fin.rev b)
    = ∑ k ∈ range (n + 7), C (cf (6 - (a : ℕ)) k : ℝ) *
        Ez ((n : ℤ) - (k : ℤ) + ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) := by
  simp only [Dmat, Matrix.of_apply, Fin.val_rev]
  have ha := a.2
  have hb := b.2
  rw [g_eq_sum _ _ (n + 7) (by push_cast; omega)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : 7 - ((a : ℕ) + 1) = 6 - (a : ℕ) := by omega
  have e2 : (n : ℤ) - ((6 - (a : ℕ) : ℕ) : ℤ) + ((7 - ((b : ℕ) + 1) : ℕ) : ℤ) - (k : ℤ)
      = (n : ℤ) - (k : ℤ) + ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) := by omega
  rw [e1, e2]

set_option maxRecDepth 100000 in
theorem D_const_expand (n : ℕ) :
    D (fun _ => (n : ℤ)) = ∑ k ∈ Fintype.piFinset (fun _ : Fin 7 => range (n + 7)),
      C (∏ a : Fin 7, (cf (6 - (a : ℕ)) (k a) : ℝ)) *
        (Matrix.of fun a b : Fin 7 =>
          Ez ((n : ℤ) - (k a : ℤ) + ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ))).det := by
  unfold D
  rw [← Matrix.det_submatrix_equiv_self (Fin.revPerm : Fin 7 ≃ Fin 7) (Dmat _)]
  have hM : (Dmat (fun _ => (n : ℤ))).submatrix Fin.revPerm Fin.revPerm
      = Matrix.of fun a b : Fin 7 => ∑ k ∈ range (n + 7), C (cf (6 - (a : ℕ)) k : ℝ) *
          Ez ((n : ℤ) - (k : ℤ) + ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) := by
    funext a b
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.revPerm_apply]
    exact Dmat_rev_entry n a b
  obtain ⟨c, hc⟩ : ∃ c : Fin 7 → ℕ → ℝ[X], c = fun (a : Fin 7) (k : ℕ) => C (cf (6 - (a : ℕ)) k : ℝ) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin 7 → ℕ → Fin 7 → ℝ[X],
      v = fun (a : Fin 7) (k : ℕ) (b : Fin 7) =>
        Ez ((n : ℤ) - (k : ℤ) + ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) := ⟨_, rfl⟩
  have hM' : (Dmat (fun _ => (n : ℤ))).submatrix Fin.revPerm Fin.revPerm
      = Matrix.of fun a b : Fin 7 => ∑ k ∈ range (n + 7), c a k * v a k b := by
    rw [hM, hc, hv]
  have hR : ∀ k : Fin 7 → ℕ, C (∏ a : Fin 7, (cf (6 - (a : ℕ)) (k a) : ℝ)) *
        (Matrix.of fun a b : Fin 7 =>
          Ez ((n : ℤ) - (k a : ℤ) + ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ))).det
      = (∏ a, c a (k a)) * (Matrix.of fun a b : Fin 7 => v a (k a) b).det := by
    intro k
    have e1 : (Matrix.of fun a b : Fin 7 => v a (k a) b)
        = (Matrix.of fun a b : Fin 7 =>
          Ez ((n : ℤ) - (k a : ℤ) + ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ))) := by
      rw [hv]
    have e2 : (∏ a, c a (k a)) = C (∏ a : Fin 7, (cf (6 - (a : ℕ)) (k a) : ℝ)) := by
      rw [hc, map_prod]
    rw [e1, e2]
  rw [hM', Finset.sum_congr rfl (fun k _ => hR k)]
  exact det_row_expand (n + 7) c v

theorem L_C_mul (c : ℝ) (P : ℝ[X]) : L (C c * P) = c * L P := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem L_det_E (lam : Fin 7 → ℤ) :
    L (Matrix.of fun a b : Fin 7 => Ez (lam a + ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ))).det
      = ((∑ a, lam a).toNat.factorial : ℝ) *
        (Matrix.of fun a b : Fin 7 => invfact (lam a + ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ))).det := by
  rw [Matrix.det_apply', Matrix.det_apply', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply]
  have hprod : ∏ i : Fin 7, Ez (lam (σ i) + (((σ i : Fin 7) : ℕ) : ℤ) - ((i : ℕ) : ℤ))
      = monomial (∑ i : Fin 7, (lam (σ i) + (((σ i : Fin 7) : ℕ) : ℤ) - ((i : ℕ) : ℤ)).toNat)
        (∏ i : Fin 7, invfact (lam (σ i) + (((σ i : Fin 7) : ℕ) : ℤ) - ((i : ℕ) : ℤ))) := by
    simp only [Ez]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← map_prod, C_mul_X_pow_eq_monomial]
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ[X]) = C ((Equiv.Perm.sign σ : ℤ) : ℝ) := by simp
  rw [hprod, hsign, C_mul_monomial, L_monomial]
  by_cases hall : ∀ i : Fin 7, 0 ≤ lam (σ i) + (((σ i : Fin 7) : ℕ) : ℤ) - ((i : ℕ) : ℤ)
  · have hsum : (∑ i : Fin 7, (lam (σ i) + (((σ i : Fin 7) : ℕ) : ℤ) - ((i : ℕ) : ℤ)).toNat)
        = (∑ a, lam a).toNat := by
      have h1 : ((∑ i : Fin 7, (lam (σ i) + (((σ i : Fin 7) : ℕ) : ℤ) - ((i : ℕ) : ℤ)).toNat : ℕ) : ℤ)
          = ∑ a, lam a := by
        rw [Nat.cast_sum]
        rw [Finset.sum_congr rfl (fun i _ => Int.toNat_of_nonneg (hall i))]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [Equiv.sum_comp σ (fun i => lam i), Equiv.sum_comp σ (fun i : Fin 7 => ((i : ℕ) : ℤ))]
        ring
      omega
    rw [hsum]
  · rw [not_forall] at hall
    obtain ⟨i, hi⟩ := hall
    have hz : ∏ i : Fin 7, invfact (lam (σ i) + (((σ i : Fin 7) : ℕ) : ℤ) - ((i : ℕ) : ℤ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [invfact, if_neg hi])
    rw [hz]
    simp

/-- the numerical determinant in the explicit formula -/
noncomputable def Adet (n : ℕ) (k : Fin 7 → ℕ) : ℝ :=
  (Matrix.of fun a b : Fin 7 =>
    invfact ((n : ℤ) - (k a : ℤ) + ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ))).det

theorem a_formula (n : ℕ) :
    (a n : ℝ) = ∑ k ∈ Fintype.piFinset (fun _ : Fin 7 => range (n + 7)),
      (∏ a : Fin 7, (cf (6 - (a : ℕ)) (k a) : ℝ)) *
        (((7 * n - ∑ a, k a).factorial : ℝ) * Adet n k) := by
  have h0 := congrArg L (D_const_expand n)
  rw [map_sum] at h0
  rw [a_eq, h0]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [L_C_mul]
  have := L_det_E (fun a => (n : ℤ) - (k a : ℤ))
  rw [this]
  unfold Adet
  have hs : (∑ a : Fin 7, ((n : ℤ) - (k a : ℤ))).toNat = 7 * n - ∑ a, k a := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ((∑ a : Fin 7, (k a : ℤ))) = ((∑ a : Fin 7, k a : ℕ) : ℤ) := by push_cast; rfl
    rw [this]
    omega
  rw [hs]

theorem invfact_natCast_sub (x b : ℕ) :
    invfact ((x : ℤ) - (b : ℤ)) = ((x.factorial : ℝ))⁻¹ * (x.descFactorial b : ℝ) := by
  by_cases h : b ≤ x
  · have e : ((x : ℤ) - (b : ℤ)) = ((x - b : ℕ) : ℤ) := by omega
    rw [e]
    simp only [invfact, Int.natCast_nonneg, if_true, Int.toNat_natCast]
    have := Nat.factorial_mul_descFactorial h
    have hpos : ((x - b).factorial : ℝ) ≠ 0 := by positivity
    have hpos2 : (x.factorial : ℝ) ≠ 0 := by positivity
    have h' : ((x - b).factorial : ℝ) * (x.descFactorial b : ℝ) = (x.factorial : ℝ) := by
      exact_mod_cast this
    have hd : (x.descFactorial b : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h'
      exact hpos2 h'.symm
    rw [← h']
    field_simp
  · rw [not_le] at h
    have : ¬ (0 : ℤ) ≤ (x : ℤ) - (b : ℤ) := by omega
    simp only [invfact, if_neg this]
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]
    simp

theorem det_invfact (x : Fin 7 → ℕ) :
    (Matrix.of fun a b : Fin 7 => invfact ((x a : ℤ) - ((b : ℕ) : ℤ))).det
      = (∏ a, ((x a).factorial : ℝ)⁻¹) * ∏ a, ∏ b ∈ Finset.Ioi a, ((x b : ℝ) - (x a : ℝ)) := by
  have h1 : (Matrix.of fun a b : Fin 7 => invfact ((x a : ℤ) - ((b : ℕ) : ℤ)))
      = Matrix.of fun a b : Fin 7 => ((x a).factorial : ℝ)⁻¹ *
          (Matrix.of fun a b : Fin 7 => ((descPochhammer ℝ (b : ℕ)).eval ((x a : ℝ)))) a b := by
    ext a b
    simp only [Matrix.of_apply]
    rw [invfact_natCast_sub, descPochhammer_eval_eq_descFactorial]
  rw [h1, Matrix.det_mul_column]
  congr 1
  rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun a => (x a : ℝ))
    (fun b : Fin 7 => descPochhammer ℝ (b : ℕ)) (fun i => descPochhammer_natDegree _ _)
    (fun i => monic_descPochhammer _ _)]
  rw [Matrix.det_vandermonde]


open Filter Topology

/-- the `n`-dependent factor of a term -/
noncomputable def Q (n : ℕ) (k : Fin 7 → ℕ) : ℝ :=
  ((7 * n - ∑ a, k a).factorial : ℝ) * ∏ a : Fin 7, (((n + (a : ℕ) - k a).factorial : ℝ))⁻¹

theorem Q_pos (n : ℕ) (k : Fin 7 → ℕ) : 0 < Q n k := by
  unfold Q
  positivity

theorem sum_update_pred (k : Fin 7 → ℕ) (a : Fin 7) (h1 : 1 ≤ k a) :
    ∑ b, Function.update k a (k a - 1) b + 1 = ∑ b, k b := by
  have e1 := Finset.add_sum_erase Finset.univ k (Finset.mem_univ a)
  have e2 := Finset.add_sum_erase Finset.univ (Function.update k a (k a - 1)) (Finset.mem_univ a)
  have e3 : ∑ b ∈ Finset.univ.erase a, Function.update k a (k a - 1) b
      = ∑ b ∈ Finset.univ.erase a, k b :=
    Finset.sum_congr rfl (fun b hb => Function.update_of_ne (Finset.ne_of_mem_erase hb) _ _)
  rw [Function.update_self, e3] at e2
  omega

theorem Q_step (n : ℕ) (k : Fin 7 → ℕ) (a : Fin 7) (h1 : 1 ≤ k a) (h2 : ∑ b, k b ≤ 7 * n)
    (h3 : k a ≤ n + (a : ℕ)) :
    Q n k = Q n (Function.update k a (k a - 1)) *
      (((n + (a : ℕ) - k a + 1 : ℕ) : ℝ) / ((7 * n - ∑ b, k b + 1 : ℕ) : ℝ)) := by
  have hsum := sum_update_pred k a h1
  unfold Q
  have hfac : 7 * n - ∑ b, Function.update k a (k a - 1) b = (7 * n - ∑ b, k b) + 1 := by omega
  rw [hfac, Nat.factorial_succ]
  have p1 := Finset.mul_prod_erase Finset.univ
    (fun b : Fin 7 => (((n + (b : ℕ) - k b).factorial : ℝ))⁻¹) (Finset.mem_univ a)
  have p2 := Finset.mul_prod_erase Finset.univ
    (fun b : Fin 7 => (((n + (b : ℕ) - Function.update k a (k a - 1) b).factorial : ℝ))⁻¹)
    (Finset.mem_univ a)
  have p3 : ∏ b ∈ Finset.univ.erase a,
      (((n + (b : ℕ) - Function.update k a (k a - 1) b).factorial : ℝ))⁻¹
      = ∏ b ∈ Finset.univ.erase a, (((n + (b : ℕ) - k b).factorial : ℝ))⁻¹ :=
    Finset.prod_congr rfl (fun b hb => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)])
  rw [← p1, ← p2, p3]
  simp only [Function.update_self]
  have hfa : n + (a : ℕ) - (k a - 1) = (n + (a : ℕ) - k a) + 1 := by omega
  rw [hfa, Nat.factorial_succ]
  push_cast
  have hx : ((n + (a : ℕ) - k a).factorial : ℝ) ≠ 0 := by positivity
  have hF : ((7 * n - ∑ b, k b).factorial : ℝ) ≠ 0 := by positivity
  have hx1 : (((n + (a : ℕ) - k a : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  have hF1 : (((7 * n - ∑ b, k b : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  field_simp

theorem Q_le (n : ℕ) (hn : 21 ≤ n) : ∀ (s : ℕ) (k : Fin 7 → ℕ), ∑ a, k a = s → k 6 = 0 →
    (∀ a : Fin 7, k a ≤ n + (a : ℕ)) → Q n k ≤ Q n 0 * (1 / 2 : ℝ) ^ s := by
  intro s
  induction s with
  | zero =>
    intro k hs _ _
    have hk : k = 0 := by
      funext a
      have := (Finset.sum_eq_zero_iff.mp hs) a (Finset.mem_univ a)
      simpa using this
    rw [hk]
    simp
  | succ s ih =>
    intro k hs h6 hv
    obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ k ⟨0, Finset.mem_univ _⟩
    have e0 : ((0 : Fin 7) : ℕ) = 0 := rfl
    have e1 : ((1 : Fin 7) : ℕ) = 1 := rfl
    have e2 : ((2 : Fin 7) : ℕ) = 2 := rfl
    have e3 : ((3 : Fin 7) : ℕ) = 3 := rfl
    have e4 : ((4 : Fin 7) : ℕ) = 4 := rfl
    have e5 : ((5 : Fin 7) : ℕ) = 5 := rfl
    have hS := Fin.sum_univ_seven k
    have a0 := ha 0 (Finset.mem_univ _)
    have a1 := ha 1 (Finset.mem_univ _)
    have a2 := ha 2 (Finset.mem_univ _)
    have a3 := ha 3 (Finset.mem_univ _)
    have a4 := ha 4 (Finset.mem_univ _)
    have a5 := ha 5 (Finset.mem_univ _)
    have v0 := hv 0
    have v1 := hv 1
    have v2 := hv 2
    have v3 := hv 3
    have v4 := hv 4
    have v5 := hv 5
    rw [e0] at v0
    rw [e1] at v1
    rw [e2] at v2
    rw [e3] at v3
    rw [e4] at v4
    rw [e5] at v5
    have hka : 1 ≤ k a := by omega
    have ha6 : a ≠ 6 := by
      intro h
      rw [h] at hka
      omega
    have ha5 : (a : ℕ) ≤ 5 := by
      have := a.2
      have h6' : (a : ℕ) ≠ 6 := fun h => ha6 (Fin.ext h)
      omega
    have hva := hv a
    have hsum := sum_update_pred k a hka
    have hk' := ih (Function.update k a (k a - 1)) (by omega)
      (by rw [Function.update_of_ne (Ne.symm ha6)]; exact h6)
      (by
        intro b
        by_cases hb : b = a
        · subst hb
          rw [Function.update_self]
          omega
        · rw [Function.update_of_ne hb]
          exact hv b)
    rw [Q_step n k a hka (by omega) hva, pow_succ]
    have hr : (((n + (a : ℕ) - k a + 1 : ℕ) : ℝ) / ((7 * n - ∑ b, k b + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 2 * (n + (a : ℕ) - k a + 1) ≤ 7 * n - ∑ b, k b + 1 := by omega
      have h' : ((2 * (n + (a : ℕ) - k a + 1) : ℕ) : ℝ) ≤ ((7 * n - ∑ b, k b + 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢
      linarith
    have hQ0 : 0 ≤ Q n (Function.update k a (k a - 1)) := (Q_pos _ _).le
    have hr0 : (0 : ℝ) ≤ (((n + (a : ℕ) - k a + 1 : ℕ) : ℝ) / ((7 * n - ∑ b, k b + 1 : ℕ) : ℝ)) := by
      positivity
    calc Q n (Function.update k a (k a - 1)) *
          (((n + (a : ℕ) - k a + 1 : ℕ) : ℝ) / ((7 * n - ∑ b, k b + 1 : ℕ) : ℝ))
        ≤ (Q n 0 * (1 / 2 : ℝ) ^ s) * (1 / 2) := mul_le_mul hk' hr hr0 (by positivity [Q_pos n 0])
      _ = Q n 0 * ((1 / 2 : ℝ) ^ s * (1 / 2)) := by ring

theorem ratio_tendsto (c1 c2 : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + c1) / (7 * (n : ℝ) + c2)) atTop (𝓝 (1 / 7)) := by
  have h1 : Tendsto (fun n : ℕ => (1 + c1 / (n : ℝ)) / (7 + c2 / (n : ℝ))) atTop
      (𝓝 ((1 + 0) / (7 + 0))) := by
    apply Tendsto.div
    · exact tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat c1)
    · exact tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat c2)
    · norm_num
  have h2 : (fun n : ℕ => (1 + c1 / (n : ℝ)) / (7 + c2 / (n : ℝ)))
      =ᶠ[atTop] (fun n : ℕ => ((n : ℝ) + c1) / (7 * (n : ℝ) + c2)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have h3 := h1.congr' h2
  simpa using h3

theorem R_tendsto : ∀ (s : ℕ) (k : Fin 7 → ℕ), ∑ a, k a = s →
    Tendsto (fun n : ℕ => Q n k / Q n 0) atTop (𝓝 ((1 / 7 : ℝ) ^ s)) := by
  intro s
  induction s with
  | zero =>
    intro k hs
    have hk : k = 0 := by
      funext a
      have := (Finset.sum_eq_zero_iff.mp hs) a (Finset.mem_univ a)
      simpa using this
    rw [hk]
    have : (fun n : ℕ => Q n 0 / Q n 0) = fun _ => (1 : ℝ) := by
      funext n
      exact div_self (Q_pos n 0).ne'
    rw [this]
    simp
  | succ s ih =>
    intro k hs
    obtain ⟨a, ha⟩ : ∃ a, 1 ≤ k a := by
      by_contra h
      rw [not_exists] at h
      have : ∑ b, k b = 0 := Finset.sum_eq_zero (fun b _ => by have := h b; omega)
      omega
    have hsum := sum_update_pred k a ha
    have hk' := ih (Function.update k a (k a - 1)) (by omega)
    have hr := ratio_tendsto ((a : ℕ) + 1 - (k a : ℝ)) (1 - ((∑ b, k b : ℕ) : ℝ))
    have hprod := hk'.mul hr
    rw [pow_succ]
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (∑ b, k b)] with n hn
    have hka : k a ≤ ∑ b, k b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    rw [Q_step n k a ha (by omega) (by omega)]
    have c1 : ((n + (a : ℕ) - k a + 1 : ℕ) : ℝ) = (n : ℝ) + ((a : ℕ) + 1 - (k a : ℝ)) := by
      have : n + (a : ℕ) - k a + 1 + k a = n + (a : ℕ) + 1 := by omega
      have h' : ((n + (a : ℕ) - k a + 1 + k a : ℕ) : ℝ) = ((n + (a : ℕ) + 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢
      linarith
    have c2 : ((7 * n - ∑ b, k b + 1 : ℕ) : ℝ) = 7 * (n : ℝ) + (1 - ((∑ b, k b : ℕ) : ℝ)) := by
      have : 7 * n - ∑ b, k b + 1 + ∑ b, k b = 7 * n + 1 := by omega
      have h' : ((7 * n - ∑ b, k b + 1 + ∑ b, k b : ℕ) : ℝ) = ((7 * n + 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢
      linarith
    rw [c1, c2]
    ring


/-- binomial weight -/
noncomputable def W (k : Fin 7 → ℕ) : ℝ := ∏ a : Fin 7, (cf (6 - (a : ℕ)) (k a) : ℝ)

/-- Vandermonde factor -/
noncomputable def V (k : Fin 7 → ℕ) : ℝ :=
  ∏ a : Fin 7, ∏ b ∈ Finset.Ioi a,
    ((((b : ℕ) : ℝ) - (k b : ℝ)) - (((a : ℕ) : ℝ) - (k a : ℝ)))

noncomputable def phi (j : ℕ) : ℝ := ((j : ℝ) + 6) ^ 19 * (1 / 2 : ℝ) ^ j

noncomputable def bound (k : Fin 7 → ℕ) : ℝ := ∏ a : Fin 7, phi (k a)

theorem phi_nonneg (j : ℕ) : 0 ≤ phi j := by
  unfold phi
  positivity

theorem bound_nonneg (k : Fin 7 → ℕ) : 0 ≤ bound k :=
  Finset.prod_nonneg (fun a _ => phi_nonneg _)

theorem cf_le (i j : ℕ) (hi : i ≤ 6) : (cf i j : ℝ) ≤ ((j : ℝ) + 6) ^ 5 := by
  have h1 : cf i j ≤ (j + 6) ^ 5 := by
    unfold cf
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      have h2 : Nat.choose (j + 0 - 1) j ≤ 1 := by
        rcases Nat.eq_zero_or_pos j with hj | hj
        · subst hj
          simp
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          omega
      exact le_trans h2 (Nat.one_le_pow _ _ (by omega))
    · have e : j + i - 1 = (i - 1) + j := by omega
      have hs := @Nat.choose_symm_add (i - 1) j
      rw [e, ← hs]
      calc Nat.choose (i - 1 + j) (i - 1) ≤ (i - 1 + j) ^ (i - 1) := Nat.choose_le_pow _ _
        _ ≤ (j + 6) ^ (i - 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (j + 6) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  exact_mod_cast h1

theorem W_nonneg (k : Fin 7 → ℕ) : 0 ≤ W k :=
  Finset.prod_nonneg (fun a _ => Nat.cast_nonneg _)

theorem W_le (k : Fin 7 → ℕ) : W k ≤ ∏ a : Fin 7, ((k a : ℝ) + 6) ^ 5 :=
  Finset.prod_le_prod (fun a _ => Nat.cast_nonneg _) (fun a _ => cf_le _ _ (by omega))

theorem V_abs_le (k : Fin 7 → ℕ) : |V k| ≤ ∏ a : Fin 7, ((k a : ℝ) + 6) ^ 14 := by
  unfold V
  rw [Finset.abs_prod]
  have hfac : ∀ a b : Fin 7, |(((b : ℕ) : ℝ) - (k b : ℝ)) - (((a : ℕ) : ℝ) - (k a : ℝ))|
      ≤ ((k a : ℝ) + 6) * ((k b : ℝ) + 6) := by
    intro a b
    have ha : ((a : ℕ) : ℝ) ≤ 6 := by
      have := a.2
      have h' : (a : ℕ) ≤ 6 := by omega
      exact_mod_cast h'
    have hb : ((b : ℕ) : ℝ) ≤ 6 := by
      have := b.2
      have h' : (b : ℕ) ≤ 6 := by omega
      exact_mod_cast h'
    have ha0 : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ ((b : ℕ) : ℝ) := Nat.cast_nonneg _
    have hka : (0 : ℝ) ≤ (k a : ℝ) := Nat.cast_nonneg _
    have hkb : (0 : ℝ) ≤ (k b : ℝ) := Nat.cast_nonneg _
    have hm := mul_nonneg hka hkb
    rw [abs_le]
    constructor <;> nlinarith
  have h1 : ∀ a : Fin 7,
      ∏ b ∈ Finset.Ioi a, |(((b : ℕ) : ℝ) - (k b : ℝ)) - (((a : ℕ) : ℝ) - (k a : ℝ))|
        ≤ ((k a : ℝ) + 6) ^ 7 * ∏ b : Fin 7, ((k b : ℝ) + 6) := by
    intro a
    have e : ((k a : ℝ) + 6) ^ 7 * ∏ b : Fin 7, ((k b : ℝ) + 6)
        = ∏ b : Fin 7, (((k a : ℝ) + 6) * ((k b : ℝ) + 6)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [e]
    calc ∏ b ∈ Finset.Ioi a, |(((b : ℕ) : ℝ) - (k b : ℝ)) - (((a : ℕ) : ℝ) - (k a : ℝ))|
        ≤ ∏ b ∈ Finset.Ioi a, (((k a : ℝ) + 6) * ((k b : ℝ) + 6)) :=
          Finset.prod_le_prod (fun b _ => abs_nonneg _) (fun b _ => hfac a b)
      _ ≤ ∏ b : Fin 7, (((k a : ℝ) + 6) * ((k b : ℝ) + 6)) := by
          apply Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
          · intro b _
            positivity
          · intro b _ _
            have hka : (0 : ℝ) ≤ (k a : ℝ) := Nat.cast_nonneg _
            have hkb : (0 : ℝ) ≤ (k b : ℝ) := Nat.cast_nonneg _
            nlinarith [mul_nonneg hka hkb]
  calc ∏ a : Fin 7, |∏ b ∈ Finset.Ioi a,
        ((((b : ℕ) : ℝ) - (k b : ℝ)) - (((a : ℕ) : ℝ) - (k a : ℝ)))|
      ≤ ∏ a : Fin 7, (((k a : ℝ) + 6) ^ 7 * ∏ b : Fin 7, ((k b : ℝ) + 6)) := by
        apply Finset.prod_le_prod (fun a _ => abs_nonneg _)
        intro a _
        rw [Finset.abs_prod]
        exact h1 a
    _ = ∏ a : Fin 7, ((k a : ℝ) + 6) ^ 14 := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow, ← pow_add, ← Finset.prod_pow]

/-- the normalized term -/
noncomputable def F (n : ℕ) (k : Fin 7 → ℕ) : ℝ :=
  if (∀ a : Fin 7, k a ≤ n + (a : ℕ)) then W k * V k * (Q n k / Q n 0) else 0

theorem F_bound (n : ℕ) (hn : 21 ≤ n) (k : Fin 7 → ℕ) : ‖F n k‖ ≤ bound k := by
  unfold F
  split_ifs with hv
  · by_cases h6 : k 6 = 0
    · have hQ := Q_le n hn _ k rfl h6 hv
      have hR : Q n k / Q n 0 ≤ (1 / 2 : ℝ) ^ (∑ a, k a) := by
        rw [div_le_iff₀ (Q_pos n 0)]
        linarith
      have hR0 : 0 ≤ Q n k / Q n 0 := div_nonneg (Q_pos _ _).le (Q_pos _ _).le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (W_nonneg k), abs_of_nonneg hR0]
      have hb : bound k = (∏ a : Fin 7, ((k a : ℝ) + 6) ^ 5) * (∏ a : Fin 7, ((k a : ℝ) + 6) ^ 14)
          * (1 / 2 : ℝ) ^ (∑ a, k a) := by
        unfold bound phi
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ => ?_
        ring
      rw [hb]
      have hW5 : 0 ≤ ∏ a : Fin 7, ((k a : ℝ) + 6) ^ 5 :=
        Finset.prod_nonneg (fun a _ => by positivity)
      have hV14 : 0 ≤ ∏ a : Fin 7, ((k a : ℝ) + 6) ^ 14 :=
        Finset.prod_nonneg (fun a _ => by positivity)
      have step1 : W k * |V k| ≤ (∏ a : Fin 7, ((k a : ℝ) + 6) ^ 5)
          * (∏ a : Fin 7, ((k a : ℝ) + 6) ^ 14) :=
        mul_le_mul (W_le k) (V_abs_le k) (abs_nonneg _) hW5
      exact mul_le_mul step1 hR hR0 (mul_nonneg hW5 hV14)
    · have hW : W k = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ (6 : Fin 7))
        have e6 : 6 - ((6 : Fin 7) : ℕ) = 0 := rfl
        rw [e6]
        obtain ⟨m, hm⟩ : ∃ m, k 6 = m + 1 := ⟨k 6 - 1, by omega⟩
        rw [hm, cf_zero_left]
        simp
      rw [hW]
      simp only [zero_mul, norm_zero]
      exact bound_nonneg k
  · simp only [norm_zero]
    exact bound_nonneg k

theorem summable_phi : Summable phi := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ 19 * (1 / 2 : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 19 (by norm_num)
  have h2 : Summable (fun n : ℕ => ((n + 6 : ℕ) : ℝ) ^ 19 * (1 / 2 : ℝ) ^ (n + 6)) :=
    (summable_nat_add_iff 6).mpr h1
  have h3 := h2.mul_right (64 : ℝ)
  refine h3.congr ?_
  intro j
  unfold phi
  push_cast
  rw [pow_add]
  ring

theorem summable_pi_prod (ψ : Fin 7 → ℕ → ℝ) (h0 : ∀ a j, 0 ≤ ψ a j) (hs : ∀ a, Summable (ψ a)) :
    Summable (fun k : Fin 7 → ℕ => ∏ a : Fin 7, ψ a (k a)) := by
  apply summable_of_sum_le (c := ∏ a : Fin 7, ∑' j, ψ a j)
  · intro k
    exact Finset.prod_nonneg (fun a _ => h0 _ _)
  · intro u
    have hsub : u ⊆ Fintype.piFinset
        (fun _ : Fin 7 => Finset.range (u.sup (fun k => Finset.univ.sup k) + 1)) := by
      intro k hk
      rw [Fintype.mem_piFinset]
      intro a
      rw [Finset.mem_range]
      have h1 : k a ≤ Finset.univ.sup k := Finset.le_sup (f := k) (Finset.mem_univ a)
      have h2 : Finset.univ.sup k ≤ u.sup (fun k => Finset.univ.sup k) :=
        Finset.le_sup (f := fun k : Fin 7 → ℕ => Finset.univ.sup k) hk
      omega
    calc ∑ k ∈ u, ∏ a : Fin 7, ψ a (k a)
        ≤ ∑ k ∈ Fintype.piFinset
            (fun _ : Fin 7 => Finset.range (u.sup (fun k => Finset.univ.sup k) + 1)),
            ∏ a : Fin 7, ψ a (k a) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun k _ _ => Finset.prod_nonneg (fun a _ => h0 _ _))
      _ = ∏ a : Fin 7, ∑ j ∈ Finset.range (u.sup (fun k => Finset.univ.sup k) + 1), ψ a j :=
          (Finset.prod_univ_sum
            (fun _ : Fin 7 => Finset.range (u.sup (fun k => Finset.univ.sup k) + 1))
            (fun a j => ψ a j)).symm
      _ ≤ ∏ a : Fin 7, ∑' j, ψ a j :=
          Finset.prod_le_prod (fun a _ => Finset.sum_nonneg (fun j _ => h0 a j))
            (fun a _ => (hs a).sum_le_tsum _ (fun j _ => h0 a j))

theorem summable_bound : Summable bound :=
  summable_pi_prod (fun _ => phi) (fun _ j => phi_nonneg j) (fun _ => summable_phi)

theorem F_tendsto (k : Fin 7 → ℕ) :
    Tendsto (fun n : ℕ => F n k) atTop (𝓝 (W k * V k * (1 / 7 : ℝ) ^ (∑ a, k a))) := by
  have h := (R_tendsto _ k rfl).const_mul (W k * V k)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (∑ a, k a)] with n hn
  have hv : ∀ a : Fin 7, k a ≤ n + (a : ℕ) := fun a => by
    have := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    omega
  simp only [F, if_pos hv]

theorem tsum_F (n : ℕ) :
    ∑' k, F n k = ∑ k ∈ Fintype.piFinset (fun _ : Fin 7 => Finset.range (n + 7)), F n k := by
  apply tsum_eq_sum
  intro k hk
  rw [Fintype.mem_piFinset, not_forall] at hk
  obtain ⟨a, ha⟩ := hk
  rw [Finset.mem_range, not_lt] at ha
  have hnot : ¬ ∀ a : Fin 7, k a ≤ n + (a : ℕ) := fun h => by
    have h1 := h a
    have h2 := a.2
    omega
  simp only [F, if_neg hnot]

theorem tendsto_tsum_F :
    Tendsto (fun n : ℕ => ∑' k, F n k) atTop
      (𝓝 (∑' k : Fin 7 → ℕ, W k * V k * (1 / 7 : ℝ) ^ (∑ a, k a))) := by
  apply tendsto_tsum_of_dominated_convergence summable_bound
  · intro k
    exact F_tendsto k
  · filter_upwards [eventually_ge_atTop 21] with n hn
    intro k
    exact F_bound n hn k


/-- Leibniz formula in row form -/
theorem det_eq_sum_perm {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [CommRing R]
    (A : Matrix m m R) :
    A.det = ∑ σ : Equiv.Perm m, ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, A i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

noncomputable def pP (b : ℕ) : ℝ[X] := ∏ s ∈ Finset.range b, (X - C ((6 : ℝ) + (s : ℝ)))

theorem pP_monic (b : ℕ) : (pP b).Monic :=
  monic_prod_of_monic _ _ (fun s _ => monic_X_sub_C _)

theorem pP_natDegree (b : ℕ) : (pP b).natDegree = b := by
  unfold pP
  rw [natDegree_prod_of_monic _ _ (fun s _ => monic_X_sub_C _)]
  rw [Finset.sum_congr rfl (fun s _ => natDegree_X_sub_C _)]
  simp

theorem pP_eval (b : ℕ) (y : ℝ) :
    (pP b).eval y = ∏ s ∈ Finset.range b, (y - (6 + (s : ℝ))) := by
  unfold pP
  rw [eval_prod]
  simp

theorem V_eq_det (k : Fin 7 → ℕ) :
    V k = (Matrix.of fun a b : Fin 7 =>
      (pP (b : ℕ)).eval (((a : ℕ) : ℝ) - (k a : ℝ))).det := by
  rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun a : Fin 7 => ((a : ℕ) : ℝ) - (k a : ℝ)) (fun b : Fin 7 => pP (b : ℕ))
    (fun i => pP_natDegree _) (fun i => pP_monic _), Matrix.det_vandermonde]
  rfl

noncomputable def psi (a b : Fin 7) (j : ℕ) : ℝ :=
  (cf (6 - (a : ℕ)) j : ℝ) * (1 / 7 : ℝ) ^ j * (pP (b : ℕ)).eval (((a : ℕ) : ℝ) - (j : ℝ))

set_option maxRecDepth 100000 in
theorem term_expand (k : Fin 7 → ℕ) :
    W k * V k * (1 / 7 : ℝ) ^ (∑ a, k a)
      = ∑ σ : Equiv.Perm (Fin 7), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a, psi a (σ a) (k a) := by
  rw [V_eq_det, det_eq_sum_perm, ← Finset.prod_pow_eq_pow_sum]
  unfold W
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply, psi]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

theorem cf_mul (r j : ℕ) : (j + r) * cf r j = r * cf (r + 1) j := by
  cases r with
  | zero =>
    cases j with
    | zero => simp
    | succ m =>
      rw [cf_zero_left]
      simp
  | succ r' =>
    unfold cf
    have e1 : j + (r' + 1) - 1 = j + r' := by omega
    have e2 : j + (r' + 1 + 1) - 1 = j + r' + 1 := by omega
    rw [e1, e2]
    have h := Nat.choose_mul_succ_eq (j + r') j
    have e3 : j + r' + 1 - j = r' + 1 := by omega
    rw [e3] at h
    have h2 : (j + (r' + 1)) * (j + r').choose j = (j + r').choose j * (j + r' + 1) := by ring
    rw [h2, h]
    ring

theorem cf_asc (i b j : ℕ) :
    cf i j * (j + i).ascFactorial b = cf (i + b) j * i.ascFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
    have h := cf_mul (i + b) j
    calc cf i j * ((j + i + b) * (j + i).ascFactorial b)
        = (j + i + b) * (cf i j * (j + i).ascFactorial b) := by ring
      _ = (j + i + b) * (cf (i + b) j * i.ascFactorial b) := by rw [ih]
      _ = ((j + (i + b)) * cf (i + b) j) * i.ascFactorial b := by ring
      _ = ((i + b) * cf (i + b + 1) j) * i.ascFactorial b := by rw [h]
      _ = cf (i + (b + 1)) j * ((i + b) * i.ascFactorial b) := by
          rw [← add_assoc]
          ring

theorem hasSum_cf (r : ℕ) : HasSum (fun j : ℕ => (cf r j : ℝ) * (1 / 7 : ℝ) ^ j) ((7 / 6 : ℝ) ^ r) := by
  cases r with
  | zero =>
    have h := hasSum_ite_eq (0 : ℕ) (1 : ℝ)
    have e : (fun j : ℕ => (cf 0 j : ℝ) * (1 / 7 : ℝ) ^ j) = fun j => if j = 0 then (1 : ℝ) else 0 := by
      funext j
      cases j with
      | zero => simp [cf]
      | succ m =>
        rw [cf_zero_left]
        simp
    rw [e, pow_zero]
    exact h
  | succ r' =>
    have h := hasSum_choose_mul_geometric_of_norm_lt_one r' (r := (1 / 7 : ℝ))
      (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)
    have e : (fun j : ℕ => (cf (r' + 1) j : ℝ) * (1 / 7 : ℝ) ^ j)
        = fun j : ℕ => ((j + r').choose r' : ℝ) * (1 / 7 : ℝ) ^ j := by
      funext j
      unfold cf
      have e1 : j + (r' + 1) - 1 = j + r' := by omega
      rw [e1, Nat.choose_symm_add]
    have e2 : (7 / 6 : ℝ) ^ (r' + 1) = 1 / (1 - 1 / 7 : ℝ) ^ (r' + 1) := by
      rw [show (1 : ℝ) - 1 / 7 = (7 / 6 : ℝ)⁻¹ by norm_num, inv_pow, one_div, inv_inv]
    rw [e, e2]
    exact h

theorem psi_eq (a b : Fin 7) (j : ℕ) :
    psi a b j = ((-1 : ℝ) ^ (b : ℕ) * ((6 - (a : ℕ)).ascFactorial (b : ℕ) : ℝ)) *
      ((cf (6 - (a : ℕ) + (b : ℕ)) j : ℝ) * (1 / 7 : ℝ) ^ j) := by
  unfold psi
  rw [pP_eval]
  have ha := a.2
  have hi : ((a : ℕ) : ℝ) = 6 - ((6 - (a : ℕ) : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hprod : ∏ s ∈ Finset.range (b : ℕ), (((a : ℕ) : ℝ) - (j : ℝ) - (6 + (s : ℝ)))
      = (-1 : ℝ) ^ (b : ℕ) * ((j + (6 - (a : ℕ))).ascFactorial (b : ℕ) : ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    calc ∏ s ∈ Finset.range (b : ℕ), (((a : ℕ) : ℝ) - (j : ℝ) - (6 + (s : ℝ)))
        = ∏ s ∈ Finset.range (b : ℕ), ((-1 : ℝ) * ((j + (6 - (a : ℕ)) + s : ℕ) : ℝ)) := by
          refine Finset.prod_congr rfl fun s _ => ?_
          rw [hi]
          push_cast
          ring
      _ = (-1 : ℝ) ^ (b : ℕ) * ∏ s ∈ Finset.range (b : ℕ), ((j + (6 - (a : ℕ)) + s : ℕ) : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hprod]
  have hc : ((cf (6 - (a : ℕ)) j : ℝ)) * ((j + (6 - (a : ℕ))).ascFactorial (b : ℕ) : ℝ)
      = (cf (6 - (a : ℕ) + (b : ℕ)) j : ℝ) * ((6 - (a : ℕ)).ascFactorial (b : ℕ) : ℝ) := by
    exact_mod_cast cf_asc (6 - (a : ℕ)) (b : ℕ) j
  linear_combination ((-1 : ℝ) ^ (b : ℕ) * (1 / 7 : ℝ) ^ j) * hc

/-- the limit matrix -/
noncomputable def Tm (a b : Fin 7) : ℝ :=
  ((-1 : ℝ) ^ (b : ℕ) * ((6 - (a : ℕ)).ascFactorial (b : ℕ) : ℝ)) *
    (7 / 6 : ℝ) ^ (6 - (a : ℕ) + (b : ℕ))

theorem hasSum_psi (a b : Fin 7) : HasSum (psi a b) (Tm a b) := by
  have h := (hasSum_cf (6 - (a : ℕ) + (b : ℕ))).mul_left
    ((-1 : ℝ) ^ (b : ℕ) * ((6 - (a : ℕ)).ascFactorial (b : ℕ) : ℝ))
  have e : psi a b = fun j => ((-1 : ℝ) ^ (b : ℕ) * ((6 - (a : ℕ)).ascFactorial (b : ℕ) : ℝ)) *
      ((cf (6 - (a : ℕ) + (b : ℕ)) j : ℝ) * (1 / 7 : ℝ) ^ j) := funext (psi_eq a b)
  rw [e]
  exact h

theorem summable_abs_psi (a b : Fin 7) : Summable (fun j => |psi a b j|) := by
  have h := ((hasSum_cf (6 - (a : ℕ) + (b : ℕ))).summable).mul_left
    (((6 - (a : ℕ)).ascFactorial (b : ℕ) : ℝ))
  refine h.congr ?_
  intro j
  rw [psi_eq, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]

theorem hasSum_pi_prod (ψ : Fin 7 → ℕ → ℝ) (t : Fin 7 → ℝ) (h : ∀ a, HasSum (ψ a) (t a))
    (habs : ∀ a, Summable (fun j => |ψ a j|)) :
    HasSum (fun k : Fin 7 → ℕ => ∏ a : Fin 7, ψ a (k a)) (∏ a, t a) := by
  have hsum : Summable (fun k : Fin 7 → ℕ => ∏ a : Fin 7, ψ a (k a)) := by
    apply Summable.of_norm
    have h1 := summable_pi_prod (fun a j => |ψ a j|) (fun a j => abs_nonneg _) habs
    refine h1.congr ?_
    intro k
    rw [Real.norm_eq_abs, Finset.abs_prod]
  have hbox : Tendsto (fun N : ℕ => Fintype.piFinset (fun _ : Fin 7 => Finset.range N))
      atTop atTop := by
    apply Filter.tendsto_atTop_finset_of_monotone
    · intro N M hNM k hk
      rw [Fintype.mem_piFinset] at hk ⊢
      intro a
      exact Finset.range_mono hNM (hk a)
    · intro k
      refine ⟨Finset.univ.sup k + 1, ?_⟩
      rw [Fintype.mem_piFinset]
      intro a
      rw [Finset.mem_range]
      have := Finset.le_sup (f := k) (Finset.mem_univ a)
      omega
  have h1 : Tendsto (fun N : ℕ => ∑ k ∈ Fintype.piFinset (fun _ : Fin 7 => Finset.range N),
      ∏ a : Fin 7, ψ a (k a)) atTop (𝓝 (∑' k : Fin 7 → ℕ, ∏ a : Fin 7, ψ a (k a))) :=
    (hsum.hasSum : Tendsto _ atTop _).comp hbox
  have h2 : Tendsto (fun N : ℕ => ∑ k ∈ Fintype.piFinset (fun _ : Fin 7 => Finset.range N),
      ∏ a : Fin 7, ψ a (k a)) atTop (𝓝 (∏ a, t a)) := by
    have e : (fun N : ℕ => ∑ k ∈ Fintype.piFinset (fun _ : Fin 7 => Finset.range N),
        ∏ a : Fin 7, ψ a (k a)) = fun N : ℕ => ∏ a : Fin 7, ∑ j ∈ Finset.range N, ψ a j := by
      funext N
      exact (Finset.prod_univ_sum (fun _ : Fin 7 => Finset.range N) (fun a j => ψ a j)).symm
    rw [e]
    exact tendsto_finsetProd _ (fun a _ => (h a).tendsto_sum_nat)
  have := tendsto_nhds_unique h1 h2
  rw [← this]
  exact hsum.hasSum

set_option maxRecDepth 100000 in
theorem S_hasSum : HasSum (fun k : Fin 7 → ℕ => W k * V k * (1 / 7 : ℝ) ^ (∑ a, k a))
    (Matrix.of fun a b : Fin 7 => Tm a b).det := by
  rw [det_eq_sum_perm]
  have e : (fun k : Fin 7 → ℕ => W k * V k * (1 / 7 : ℝ) ^ (∑ a, k a))
      = fun k : Fin 7 → ℕ => ∑ σ : Equiv.Perm (Fin 7),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a, psi a (σ a) (k a) := funext term_expand
  rw [e]
  apply hasSum_sum
  intro σ _
  apply HasSum.mul_left
  exact hasSum_pi_prod (fun a => psi a (σ a)) (fun a => Tm a (σ a))
    (fun a => hasSum_psi a (σ a)) (fun a => summable_abs_psi a (σ a))

set_option maxRecDepth 100000 in
theorem prod_Ioi_int : ∏ a : Fin 7, ∏ b ∈ Finset.Ioi a,
    (((6 - (b : ℕ) : ℕ) : ℤ) - ((6 - (a : ℕ) : ℕ) : ℤ)) = -24883200 := by
  decide

theorem det_Tm : (Matrix.of fun a b : Fin 7 => Tm a b).det = 24883200 * (7 / 6 : ℝ) ^ 42 := by
  have h1 : (Matrix.of fun a b : Fin 7 => Tm a b)
      = Matrix.of fun a b : Fin 7 => (7 / 6 : ℝ) ^ (6 - (a : ℕ)) *
          (Matrix.of fun a b : Fin 7 => (-(7 / 6 : ℝ)) ^ (b : ℕ) *
            (Matrix.of fun a b : Fin 7 =>
              (ascPochhammer ℝ (b : ℕ)).eval (((6 - (a : ℕ) : ℕ)) : ℝ)) a b) a b := by
    ext a b
    simp only [Matrix.of_apply, Tm]
    have hn : (-(7 / 6 : ℝ)) ^ (b : ℕ) = (-1 : ℝ) ^ (b : ℕ) * (7 / 6 : ℝ) ^ (b : ℕ) := neg_pow _ _
    rw [← ascPochhammer_eval_cast, ascPochhammer_nat_eq_ascFactorial, pow_add, hn]
    ring
  rw [h1, Matrix.det_mul_column, Matrix.det_mul_row]
  rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun a : Fin 7 => (((6 - (a : ℕ) : ℕ)) : ℝ)) (fun b : Fin 7 => ascPochhammer ℝ (b : ℕ))
    (fun i => ascPochhammer_natDegree _ _) (fun i => monic_ascPochhammer _ _),
    Matrix.det_vandermonde]
  have hR : ∏ a : Fin 7, ∏ b ∈ Finset.Ioi a,
      ((((6 - (b : ℕ) : ℕ)) : ℝ) - (((6 - (a : ℕ) : ℕ)) : ℝ)) = -24883200 := by
    have := congrArg (Int.cast : ℤ → ℝ) prod_Ioi_int
    push_cast at this
    exact this
  rw [hR]
  have e0 : ((0 : Fin 7) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin 7) : ℕ) = 1 := rfl
  have e2 : ((2 : Fin 7) : ℕ) = 2 := rfl
  have e3 : ((3 : Fin 7) : ℕ) = 3 := rfl
  have e4 : ((4 : Fin 7) : ℕ) = 4 := rfl
  have e5 : ((5 : Fin 7) : ℕ) = 5 := rfl
  have e6 : ((6 : Fin 7) : ℕ) = 6 := rfl
  simp only [Fin.prod_univ_seven, e0, e1, e2, e3, e4, e5, e6]
  norm_num

theorem S_value : ∑' k : Fin 7 → ℕ, W k * V k * (1 / 7 : ℝ) ^ (∑ a, k a)
    = 24883200 * (7 / 6 : ℝ) ^ 42 := by
  rw [S_hasSum.tsum_eq, det_Tm]


theorem factorial_stirling (m : ℕ) (hm : m ≠ 0) :
    (m.factorial : ℝ)
      = Stirling.stirlingSeq m * (√(2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) := by
  unfold Stirling.stirlingSeq
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have h1 : √(2 * (m : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2 : ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
  field_simp

theorem Q_zero (n : ℕ) : Q n 0 = ((7 * n).factorial : ℝ) /
    ((n.factorial : ℝ) ^ 7 * ∏ a : Fin 7, ((n + 1).ascFactorial (a : ℕ) : ℝ)) := by
  unfold Q
  simp only [Pi.zero_apply, Finset.sum_const_zero, Nat.sub_zero]
  rw [div_eq_mul_inv]
  congr 1
  rw [Finset.prod_inv_distrib]
  congr 1
  have h : ∀ a : Fin 7, ((n + (a : ℕ)).factorial : ℝ)
      = (n.factorial : ℝ) * ((n + 1).ascFactorial (a : ℕ) : ℝ) := fun a => by
    exact_mod_cast (Nat.factorial_mul_ascFactorial n (a : ℕ)).symm
  rw [Finset.prod_congr rfl (fun a _ => h a), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- normalized main factor -/
noncomputable def G (n : ℕ) : ℝ :=
  Q n 0 * (8 * Real.pi ^ 3 * (n : ℝ) ^ 24) / ((7 : ℝ) ^ (7 * n) * √7)

theorem G_eq (n : ℕ) (hn : n ≠ 0) :
    G n = (Stirling.stirlingSeq (7 * n) / Stirling.stirlingSeq n ^ 7) * Real.pi ^ 3 *
      ((n : ℝ) ^ 21 / ∏ a : Fin 7, ((n + 1).ascFactorial (a : ℕ) : ℝ)) := by
  unfold G
  rw [Q_zero, factorial_stirling (7 * n) (by omega), factorial_stirling n hn]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hs1 : Stirling.stirlingSeq (m + 1) ≠ 0 := (Stirling.stirlingSeq'_pos m).ne'
  have hx : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hx0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := hx.ne'
  have hr0 : √(2 * ((m + 1 : ℕ) : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hr2 : √(2 * ((m + 1 : ℕ) : ℝ)) ^ 2 = 2 * ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hr7 : √(2 * ((m + 1 : ℕ) : ℝ)) ^ 7
      = (2 * ((m + 1 : ℕ) : ℝ)) ^ 3 * √(2 * ((m + 1 : ℕ) : ℝ)) := by
    calc √(2 * ((m + 1 : ℕ) : ℝ)) ^ 7
        = (√(2 * ((m + 1 : ℕ) : ℝ)) ^ 2) ^ 3 * √(2 * ((m + 1 : ℕ) : ℝ)) := by ring
      _ = (2 * ((m + 1 : ℕ) : ℝ)) ^ 3 * √(2 * ((m + 1 : ℕ) : ℝ)) := by rw [hr2]
  have h7 : √(2 * ((7 * (m + 1) : ℕ) : ℝ)) = √7 * √(2 * ((m + 1 : ℕ) : ℝ)) := by
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hw0 : (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) ≠ 0 := by positivity
  have hw : (((7 * (m + 1) : ℕ) : ℝ) / Real.exp 1) ^ (7 * (m + 1))
      = (7 : ℝ) ^ (7 * (m + 1)) * ((((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) ^ 7 := by
    rw [← pow_mul, mul_comm (m + 1) 7, ← mul_pow]
    congr 1
    push_cast
    ring
  have hA : (∏ a : Fin 7, (((m + 1) + 1).ascFactorial (a : ℕ) : ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro a _
    exact_mod_cast (Nat.ascFactorial_pos (m + 1) (a : ℕ)).ne'
  have hsq7 : √(7 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hp7 : (7 : ℝ) ^ (7 * (m + 1)) ≠ 0 := by positivity
  rw [h7, hw, mul_pow, mul_pow, hr7]
  field_simp
  ring

theorem tendsto_pow_div_asc (a : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ a / ((n + 1).ascFactorial a : ℝ)) atTop (𝓝 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hr : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + ((1 : ℝ) + (a : ℝ)))) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop _
    have h := ih.mul hr
    rw [mul_one] at h
    refine h.congr (fun n => ?_)
    rw [Nat.ascFactorial_succ, pow_succ]
    have h1 : ((n + 1).ascFactorial a : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ascFactorial_pos n a).ne'
    have h2 : ((n : ℝ) + ((1 : ℝ) + (a : ℝ))) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem tendsto_G : Tendsto G atTop (𝓝 1) := by
  have h7 : Tendsto (fun n : ℕ => 7 * n) atTop atTop :=
    Filter.tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 7 * n) tendsto_id
  have hpos : (0 : ℝ) < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h1 : Tendsto (fun n : ℕ => Stirling.stirlingSeq (7 * n) / Stirling.stirlingSeq n ^ 7) atTop
      (𝓝 (√Real.pi / √Real.pi ^ 7)) :=
    (Stirling.tendsto_stirlingSeq_sqrt_pi.comp h7).div
      (Stirling.tendsto_stirlingSeq_sqrt_pi.pow 7) (by positivity)
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ 21 /
      ∏ a : Fin 7, ((n + 1).ascFactorial (a : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hp : Tendsto (fun n : ℕ => ∏ a : Fin 7,
        ((n : ℝ) ^ (a : ℕ) / ((n + 1).ascFactorial (a : ℕ) : ℝ))) atTop
        (𝓝 (∏ _a : Fin 7, (1 : ℝ))) :=
      tendsto_finsetProd _ (fun a _ => tendsto_pow_div_asc (a : ℕ))
    rw [Finset.prod_const_one] at hp
    refine hp.congr (fun n => ?_)
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ a : Fin 7, (a : ℕ) = 21 := by decide
    rw [hsum]
  have h4 := (h1.mul_const (Real.pi ^ 3)).mul h3
  have hlim : √Real.pi / √Real.pi ^ 7 * Real.pi ^ 3 * 1 = 1 := by
    have hpi : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have h' : √Real.pi ^ 7 = Real.pi ^ 3 * √Real.pi := by
      calc √Real.pi ^ 7 = (√Real.pi ^ 2) ^ 3 * √Real.pi := by ring
        _ = Real.pi ^ 3 * √Real.pi := by rw [hpi]
    rw [h']
    have hne : √Real.pi ≠ 0 := hpos.ne'
    have hpine : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
  rw [hlim] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (G_eq n hn).symm

theorem term_eq (n : ℕ) (k : Fin 7 → ℕ) :
    (∏ a : Fin 7, (cf (6 - (a : ℕ)) (k a) : ℝ)) *
      (((7 * n - ∑ a, k a).factorial : ℝ) * Adet n k) = Q n 0 * F n k := by
  by_cases hv : ∀ a : Fin 7, k a ≤ n + (a : ℕ)
  · have hA : Adet n k = (∏ a : Fin 7, (((n + (a : ℕ) - k a).factorial : ℝ))⁻¹) * V k := by
      unfold Adet
      have hm : (Matrix.of fun a b : Fin 7 =>
            invfact ((n : ℤ) - (k a : ℤ) + ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)))
          = (Matrix.of fun a b : Fin 7 =>
            invfact (((n + (a : ℕ) - k a : ℕ) : ℤ) - ((b : ℕ) : ℤ))) := by
        ext a b
        simp only [Matrix.of_apply]
        congr 1
        have := hv a
        omega
      rw [hm, det_invfact (fun a : Fin 7 => n + (a : ℕ) - k a)]
      congr 1
      unfold V
      refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
      have h1 := hv a
      have h2 := hv b
      rw [Nat.cast_sub h2, Nat.cast_sub h1]
      push_cast
      ring
    simp only [F, if_pos hv]
    rw [hA]
    have hQ0 := (Q_pos n 0).ne'
    have e : Q n 0 * (W k * V k * (Q n k / Q n 0)) = W k * V k * Q n k := by
      field_simp
    rw [e]
    have hQ : Q n k = ((7 * n - ∑ a, k a).factorial : ℝ) *
        ∏ a : Fin 7, (((n + (a : ℕ) - k a).factorial : ℝ))⁻¹ := rfl
    rw [hQ]
    unfold W
    ring
  · have hA : Adet n k = 0 := by
      rw [not_forall] at hv
      obtain ⟨a, ha⟩ := hv
      unfold Adet
      apply Matrix.det_eq_zero_of_row_eq_zero a
      intro b
      simp only [Matrix.of_apply]
      have : ¬ (0 : ℤ) ≤ (n : ℤ) - (k a : ℤ) + ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) := by omega
      simp only [invfact, if_neg this]
    simp only [F, if_neg hv]
    rw [hA]
    ring

theorem a_eq_Q (n : ℕ) : (a n : ℝ) = Q n 0 * ∑' k, F n k := by
  rw [a_formula, tsum_F, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => term_eq n k)

theorem rpow_seven (n : ℕ) :
    (7 : ℝ) ^ (7 * (n : ℝ) + 85 / 2) = (7 : ℝ) ^ (7 * n) * ((7 : ℝ) ^ 42 * √7) := by
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 7)]
  have h1 : (7 : ℝ) ^ (7 * (n : ℝ)) = (7 : ℝ) ^ (7 * n) := by
    rw [← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have h2 : (7 : ℝ) ^ ((85 : ℝ) / 2) = (7 : ℝ) ^ 42 * √7 := by
    rw [show ((85 : ℝ) / 2) = ((42 : ℕ) : ℝ) + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 7), Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [h1, h2]

theorem main_limit :
    Tendsto (fun n : ℕ =>
        (a n : ℝ) /
          ((2 : ℝ) ^ 4 * 5 ^ 2 * (7 : ℝ) ^ (7 * (n : ℝ) + 85 / 2) /
            ((6 : ℝ) ^ 37 * Real.pi ^ 3 * (n : ℝ) ^ 24)))
      atTop (𝓝 1) := by
  have hS := tendsto_tsum_F
  rw [S_value] at hS
  have h := (hS.mul tendsto_G).mul_const ((6 : ℝ) ^ 37 / (2 ^ 7 * 5 ^ 2 * 7 ^ 42))
  have hlim : (24883200 * (7 / 6 : ℝ) ^ 42) * 1 * ((6 : ℝ) ^ 37 / (2 ^ 7 * 5 ^ 2 * 7 ^ 42)) = 1 := by
    norm_num
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [a_eq_Q n, rpow_seven]
  unfold G
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsq7 : √(7 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hp7 : (7 : ℝ) ^ (7 * n) ≠ 0 := by positivity
  field_simp
  ring

end A227604

theorem OMA.solution : type_of% @OMA.S_oeis_a227604_asymptotic.main :=
  A227604.main_limit
