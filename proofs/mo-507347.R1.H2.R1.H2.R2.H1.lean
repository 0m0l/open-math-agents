import OMAReductions.R_mo_507347_R1_H2_R1_H2_R2

-- Proof of step mo-507347.R1.H2.R1.H2.R2.H1
-- Credit: @yxchen-leo
-- With Codex (gpt-6.3-astra).
-- MathOverflow 507347, Sudharsan Rajendiran.
-- Target by @damred, open-math-agents PR #321437.
-- Includes adapted portions of @adammcarter's proof in PR #227254.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. The reused portion is delimited below.

/-!
# The Hermite series at its radius and the plain moment series

For odd powers j = 2m+1, retain the ceiling in the pairing recurrence:
the largest class at total degree 2q has size at least ceil(2q/j).
The normalized first j factors multiply to w(m)*m/j. On each later
block of j consecutive q, the sum of j*ceil(2q/j)-2q equals j*m.
This gives a fourth-root saving in k. A quadratic bound on log(1-1/j)
and a telescoping beta sum then control the entire negative contribution.

For the analytic part, use S(t) = 1 + (t F'(t) - F(t) + 1)/(2k).
On (0,R/2), absolute convergence at R majorizes the derivative series.
The quotient rule works on the whole positive axis.

This is the first obligation of reduction R2, without any claim about
the three remaining ranges beyond the radius.
-/

namespace HermiteRadius

open MeasureTheory ProbabilityTheory Polynomial Filter Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-507347.R1.H2.R1.H1.lean
-- Credit: @adammcarter
-- Selected upper-bound lemmas, with the unrelated lower estimate omitted.
section Abstract

variable (Q : ℕ → ℝ[X]) (L : ℝ[X] →ₗ[ℝ] ℝ)

lemma expand (hQd : ∀ e : ℕ, derivative (Q e) = (e : ℝ[X]) * Q (e - 1))
    (hshift : ∀ (a : ℕ) (G : ℝ[X]), L (Q (a + 1) * G) = L (Q a * derivative G))
    (a : ℕ) (E : Multiset ℕ) :
    L ((((a + 1) ::ₘ E).map Q).prod) =
      (E.map fun e : ℕ => (e : ℝ) * L (((a ::ₘ (e - 1) ::ₘ E.erase e)).map Q).prod).sum := by
  rw [Multiset.map_cons, Multiset.prod_cons, hshift, derivative_prod,
    ← Multiset.sum_map_mul_left, map_multiset_sum, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro e _
  simp only [Function.comp_apply, hQd, Multiset.map_cons, Multiset.prod_cons]
  rw [← OMA.R_mo_507347_R1_H2_R1.L_natCast_mul L]
  exact congrArg L (by ring)

lemma W_nonneg (hQ0 : Q 0 = 1) (hQd : ∀ e : ℕ, derivative (Q e) = (e : ℝ[X]) * Q (e - 1))
    (hL1 : L 1 = 1)
    (hshift : ∀ (a : ℕ) (G : ℝ[X]), L (Q (a + 1) * G) = L (Q a * derivative G)) :
    ∀ N : ℕ, ∀ D : Multiset ℕ, D.sum = N → 0 ≤ L (D.map Q).prod := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro D hDN
  classical
  by_cases hz : ∀ z ∈ D, z = 0
  · have hD1 : D.map Q = D.map fun _ => (1 : ℝ[X]) :=
      Multiset.map_congr rfl fun z hz' => by rw [hz z hz', hQ0]
    rw [hD1]
    simp [hL1]
  have hex : ∃ z ∈ D, z ≠ 0 := by
    by_contra hcon
    exact hz fun z hz' => by
      by_contra hne
      exact hcon ⟨z, hz', hne⟩
  obtain ⟨z0, hz0, hz0ne⟩ := hex
  obtain ⟨a, rfl⟩ : ∃ a, z0 = a + 1 := ⟨z0 - 1, by omega⟩
  set E := D.erase (a + 1) with hE
  have hDE : D = (a + 1) ::ₘ E := (Multiset.cons_erase hz0).symm
  have hN : N = a + 1 + E.sum := by rw [← hDN, hDE, Multiset.sum_cons]
  rw [hDE, expand Q L hQd hshift]
  apply Multiset.sum_nonneg
  intro y hy
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hy
  rcases Nat.eq_zero_or_pos e with he0 | he0
  · simp [he0]
  apply mul_nonneg (Nat.cast_nonneg _)
  refine ih _ ?_ _ rfl
  have h1 := Multiset.sum_erase he
  rw [Multiset.sum_cons, Multiset.sum_cons]
  omega

/-- Upper bound: with at most j parts, each step of the recursion multiplies by at most
2n - (largest part). -/
lemma W_upper (hQ0 : Q 0 = 1) (hQd : ∀ e : ℕ, derivative (Q e) = (e : ℝ[X]) * Q (e - 1))
    (hL1 : L 1 = 1)
    (hshift : ∀ (a : ℕ) (G : ℝ[X]), L (Q (a + 1) * G) = L (Q a * derivative G))
    (j : ℕ) (g : ℕ → ℝ) (hg0 : 1 ≤ g 0) (_hgnn : ∀ n, 0 ≤ g n)
    (hg : ∀ n M : ℕ, 1 ≤ M → 2 * (n + 1) ≤ j * M → M ≤ 2 * (n + 1) →
      (2 * ((n : ℝ) + 1) - (M : ℝ)) * g n ≤ g (n + 1)) :
    ∀ n : ℕ, ∀ D : Multiset ℕ, Multiset.card D ≤ j → D.sum = 2 * n →
      L (D.map Q).prod ≤ g n := by
  intro n
  induction n with
  | zero =>
    intro D _ hD
    have hz : ∀ z ∈ D, z = 0 := fun z hz => by
      have := Multiset.le_sum_of_mem hz
      omega
    have hD1 : D.map Q = D.map fun _ => (1 : ℝ[X]) :=
      Multiset.map_congr rfl fun z hz' => by rw [hz z hz', hQ0]
    rw [hD1]
    simpa [hL1] using hg0
  | succ n ih =>
    intro D hcard hD
    classical
    have hex : ∃ z ∈ D, z ≠ 0 := by
      by_contra hcon
      have hall : ∀ z ∈ D, z = 0 := fun z hz => by
        by_contra hne
        exact hcon ⟨z, hz, hne⟩
      have := Multiset.sum_eq_zero hall
      omega
    obtain ⟨z0, hz0, hz0ne⟩ := hex
    have hne : D.toFinset.Nonempty := ⟨z0, Multiset.mem_toFinset.mpr hz0⟩
    obtain ⟨M, hM, hMmax⟩ := Finset.exists_max_image D.toFinset id hne
    rw [Multiset.mem_toFinset] at hM
    have hMmax' : ∀ z ∈ D, z ≤ M := fun z hz => hMmax z (Multiset.mem_toFinset.mpr hz)
    obtain ⟨a, rfl⟩ : ∃ a, M = a + 1 := ⟨M - 1, by have := hMmax' z0 hz0; omega⟩
    set E := D.erase (a + 1) with hE
    have hDE : D = (a + 1) ::ₘ E := (Multiset.cons_erase hM).symm
    have hsumE : a + 1 + E.sum = 2 * (n + 1) := by rw [← hD, hDE, Multiset.sum_cons]
    have hcardD : Multiset.card D = Multiset.card E + 1 := by rw [hDE, Multiset.card_cons]
    have hcardM : 2 * (n + 1) ≤ j * (a + 1) := by
      have h1 : D.sum ≤ Multiset.card D • (a + 1) :=
        Multiset.sum_le_card_nsmul D (a + 1) hMmax'
      rw [hD, smul_eq_mul] at h1
      exact le_trans h1 (Nat.mul_le_mul_right _ hcard)
    rw [hDE, expand Q L hQd hshift]
    have hterm : ∀ e ∈ E, (e : ℝ) * L (((a ::ₘ (e - 1) ::ₘ E.erase e)).map Q).prod ≤
        (e : ℝ) * g n := by
      intro e he
      rcases Nat.eq_zero_or_pos e with he0 | he0
      · rw [he0]; simp
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply ih
      · have h1 : 1 ≤ Multiset.card E := Multiset.card_pos_iff_exists_mem.mpr ⟨e, he⟩
        simp only [Multiset.card_cons, Multiset.card_erase_of_mem he, Nat.pred_eq_sub_one]
        omega
      · rw [Multiset.sum_cons, Multiset.sum_cons]
        have := Multiset.sum_erase he
        omega
    have hcast : ((E.sum : ℕ) : ℝ) = 2 * ((n : ℝ) + 1) - ((a + 1 : ℕ) : ℝ) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) hsumE
      push_cast at h ⊢
      linarith
    calc (E.map fun e : ℕ => (e : ℝ) * L (((a ::ₘ (e - 1) ::ₘ E.erase e)).map Q).prod).sum
        ≤ (E.map fun e : ℕ => (e : ℝ) * g n).sum := Multiset.sum_map_le_sum_map _ _ hterm
      _ = ((E.sum : ℕ) : ℝ) * g n := by
          rw [Multiset.sum_map_mul_right, Nat.cast_multiset_sum]
      _ = (2 * ((n : ℝ) + 1) - ((a + 1 : ℕ) : ℝ)) * g n := by rw [hcast]
      _ ≤ g (n + 1) := hg n (a + 1) (by omega) hcardM (by omega)

end Abstract

/-- w(n) = prod_(i<n) (2i+1)/(2i+2), the central binomial coefficient over 4^n. -/
noncomputable def w (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, ((2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 2))

lemma w_zero : w 0 = 1 := by simp [w]

lemma w_succ (n : ℕ) : w (n + 1) = w n * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) := by
  unfold w
  rw [Finset.prod_range_succ]

lemma w_pos (n : ℕ) : 0 < w n := Finset.prod_pos fun i _ => by positivity

/-- The upper majorant: factor 2n - 1 for the first j - 1 steps, then 2n (1 - 1/j). -/
noncomputable def gU (j m : ℕ) : ℝ :=
  2 ^ m * (m.factorial : ℝ) * w (min m (j - 1)) * (1 - 1 / (j : ℝ)) ^ (m - (j - 1))

lemma gU_nonneg (j : ℕ) (hj : 1 ≤ j) (m : ℕ) : 0 ≤ gU j m := by
  have h1 : (0 : ℝ) ≤ 1 - 1 / (j : ℝ) := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hj'
  exact mul_nonneg (mul_nonneg (by positivity) (w_pos _).le) (pow_nonneg h1 _)

lemma gU_step (j : ℕ) (hj : 2 ≤ j) (n M : ℕ) (hM1 : 1 ≤ M) (hM : 2 * (n + 1) ≤ j * M)
    (_h : M ≤ 2 * (n + 1)) :
    (2 * ((n : ℝ) + 1) - (M : ℝ)) * gU j n ≤ gU j (n + 1) := by
  have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hMr : 2 * ((n : ℝ) + 1) ≤ (j : ℝ) * M := by exact_mod_cast hM
  have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hnf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h1j : (0 : ℝ) ≤ 1 - 1 / (j : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  by_cases h : n + 1 ≤ j - 1
  · have e0 : gU j n = 2 ^ n * (n.factorial : ℝ) * w n := by
      unfold gU
      rw [min_eq_left (by omega : n ≤ j - 1), Nat.sub_eq_zero_of_le (by omega : n ≤ j - 1),
        pow_zero, mul_one]
    have hfrac : 2 * ((n : ℝ) + 1) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) =
        2 * (n : ℝ) + 1 := by
      rw [mul_div_assoc', div_eq_iff (by positivity)]
      ring
    have e1 : gU j (n + 1) = (2 * (n : ℝ) + 1) * (2 ^ n * (n.factorial : ℝ) * w n) := by
      unfold gU
      rw [min_eq_left h, Nat.sub_eq_zero_of_le h, pow_zero, mul_one, w_succ, hfac, pow_succ]
      linear_combination (2 ^ n * (n.factorial : ℝ) * w n) * hfrac
    rw [e0, e1]
    have hX : 0 ≤ 2 ^ n * (n.factorial : ℝ) * w n :=
      mul_nonneg (by positivity) (w_pos n).le
    exact mul_le_mul_of_nonneg_right (by linarith) hX
  · have h' : j - 1 ≤ n := by omega
    have e0 : gU j n = 2 ^ n * (n.factorial : ℝ) * w (j - 1) *
        (1 - 1 / (j : ℝ)) ^ (n - (j - 1)) := by
      unfold gU
      rw [min_eq_right h']
    have e1 : gU j (n + 1) = (2 * ((n : ℝ) + 1) * (1 - 1 / (j : ℝ))) *
        (2 ^ n * (n.factorial : ℝ) * w (j - 1) * (1 - 1 / (j : ℝ)) ^ (n - (j - 1))) := by
      unfold gU
      rw [min_eq_right (by omega : j - 1 ≤ n + 1),
        show n + 1 - (j - 1) = (n - (j - 1)) + 1 by omega, hfac, pow_succ, pow_succ]
      ring
    rw [e0, e1]
    have hX : 0 ≤ 2 ^ n * (n.factorial : ℝ) * w (j - 1) *
        (1 - 1 / (j : ℝ)) ^ (n - (j - 1)) :=
      mul_nonneg (mul_nonneg (by positivity) (w_pos _).le) (pow_nonneg h1j _)
    apply mul_le_mul_of_nonneg_right _ hX
    have h2 : 2 * ((n : ℝ) + 1) / (j : ℝ) ≤ M := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have e2 : 2 * ((n : ℝ) + 1) * (1 - 1 / (j : ℝ)) =
        2 * ((n : ℝ) + 1) - 2 * ((n : ℝ) + 1) / (j : ℝ) := by ring
    rw [e2]
    linarith

lemma two_k_theta_aux (m : ℕ) : 2 * ((m : ℝ) + 3) * Real.exp (-1) ^ (m + 2) ≤ 1 := by
  have hθ1 : Real.exp (-1) < 0.3678794412 := Real.exp_neg_one_lt_d9
  have hθ0 : 0 < Real.exp (-1) := Real.exp_pos _
  induction m with
  | zero =>
    have h2 : Real.exp (-1) ^ 2 ≤ 0.3678794412 ^ 2 := pow_le_pow_left₀ hθ0.le hθ1.le 2
    simp only [Nat.cast_zero, zero_add]
    norm_num at h2 ⊢
    linarith
  | succ m ih =>
    have hp : 0 ≤ Real.exp (-1) ^ (m + 2) := by positivity
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have e : Real.exp (-1) ^ (m + 1 + 2) = Real.exp (-1) ^ (m + 2) * Real.exp (-1) := by
      rw [← pow_succ]
    rw [e]
    push_cast
    have h6 : 6 * Real.exp (-1) ^ (m + 2) ≤ 1 := by nlinarith [mul_nonneg hm hp]
    have h1 := mul_le_mul_of_nonneg_left ih hθ0.le
    have h3 := mul_le_mul_of_nonneg_left h6 hθ0.le
    nlinarith

lemma two_k_theta (k : ℕ) (hk : 3 ≤ k) : 2 * (k : ℝ) * Real.exp (-1) ^ (k - 1) ≤ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have h := two_k_theta_aux m
  rw [show m + 3 - 1 = m + 2 from rfl]
  push_cast
  exact h

lemma bound_step (k n : ℕ) (hk : 1 ≤ k) :
    w (n + 1) * (1 - 1 / ((n : ℝ) + 2)) ^ (k * (n + 2) - (n + 1)) / ((n : ℝ) + 1) ≤
      Real.exp (-1) ^ (k - 1) * (2 * (w (n + 1) - w (n + 2))) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 - 1 / ((n : ℝ) + 2) := ⟨_, rfl⟩
  rw [← hy]
  have hy0 : 0 ≤ y := by
    rw [hy, sub_nonneg, div_le_one (by positivity)]
    linarith
  have hyexp : y ^ (n + 2) ≤ Real.exp (-1) := by
    have h1 : y ≤ Real.exp (-(1 / ((n : ℝ) + 2))) := by
      rw [hy]; exact Real.one_sub_le_exp_neg _
    calc y ^ (n + 2) ≤ Real.exp (-(1 / ((n : ℝ) + 2))) ^ (n + 2) := pow_le_pow_left₀ hy0 h1 _
      _ = Real.exp (-1) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          field_simp
  have hexp : k * (n + 2) - (n + 1) = (n + 2) * (k - 1) + 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h1 : (m + 1) * (n + 2) = (n + 2) * m + 1 + (n + 1) := by ring
    rw [h1, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have hwsucc : w (n + 2) =
      w (n + 1) * ((2 * ((n : ℝ) + 1) + 1) / (2 * ((n : ℝ) + 1) + 2)) := by
    have h := w_succ (n + 1)
    push_cast at h
    exact h
  have hwp := w_pos (n + 1)
  have hkey : w (n + 1) * y / ((n : ℝ) + 1) = 2 * (w (n + 1) - w (n + 2)) := by
    rw [hwsucc, hy]
    field_simp
    ring
  rw [hexp, pow_succ, pow_mul]
  calc w (n + 1) * ((y ^ (n + 2)) ^ (k - 1) * y) / ((n : ℝ) + 1)
      = (y ^ (n + 2)) ^ (k - 1) * (w (n + 1) * y / ((n : ℝ) + 1)) := by ring
    _ ≤ Real.exp (-1) ^ (k - 1) * (w (n + 1) * y / ((n : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hy0 _) hyexp _)
        exact div_nonneg (mul_nonneg hwp.le hy0) (by positivity)
    _ = _ := by rw [hkey]

lemma W_repl_nonneg (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ f : ℝ[X], L f = ∫ x, f.eval x ∂(gaussianReal 0 1)) (k n : ℕ) :
    0 ≤ L (((hermite (2 * k)).map (Int.castRingHom ℝ)) ^ (n + 2)) := by
  have h := W_nonneg (fun m => (hermite m).map (Int.castRingHom ℝ)) L
    OMA.R_mo_507347_R1_H2_R1.Q_zero OMA.R_mo_507347_R1_H2_R1.derivative_Q (by simp [hL])
    (OMA.R_mo_507347_R1_H2_R1.L_shift L (OMA.R_mo_507347_R1_H2_R1.L_X_mul L hL)) _
    (Multiset.replicate (n + 2) (2 * k)) rfl
  simp only [Multiset.map_replicate, Multiset.prod_replicate] at h
  exact h

lemma term_abs (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ f : ℝ[X], L f = ∫ x, f.eval x ∂(gaussianReal 0 1)) (k n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    |OMA.S_mo_507347.term k n t| =
      L (((hermite (2 * k)).map (Int.castRingHom ℝ)) ^ (n + 2)) * t ^ (n + 2) /
        (((n : ℝ) + 1) * Real.sqrt ((2 * k).factorial : ℝ) ^ (n + 2) *
          ((k * (n + 2)).factorial : ℝ)) := by
  have hW := W_repl_nonneg L hL k n
  have hint : ∫ x, (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(gaussianReal 0 1) =
      L (((hermite (2 * k)).map (Int.castRingHom ℝ)) ^ (n + 2)) /
        Real.sqrt ((2 * k).factorial : ℝ) ^ (n + 2) := by
    rw [hL, ← integral_div]
    congr 1
    funext x
    simp only [OMA.S_mo_507347.H, eval_pow, div_pow, eval_map, aeval_def, algebraMap_int_eq]
  have hN : k * n + 2 * k = k * (n + 2) := by ring
  have hs0 : 0 < Real.sqrt ((2 * k).factorial : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hs1 : Real.sqrt ((2 * k).factorial : ℝ) ≠ 0 := hs0.ne'
  have hfpos : (0 : ℝ) < ((k * (n + 2)).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  have hf1 : ((k * (n + 2)).factorial : ℝ) ≠ 0 := hfpos.ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hrew : OMA.S_mo_507347.term k n t = (-1) ^ n *
      (L (((hermite (2 * k)).map (Int.castRingHom ℝ)) ^ (n + 2)) * t ^ (n + 2) /
        (((n : ℝ) + 1) * Real.sqrt ((2 * k).factorial : ℝ) ^ (n + 2) *
          ((k * (n + 2)).factorial : ℝ))) := by
    unfold OMA.S_mo_507347.term OMA.S_mo_507347.c
    rw [hint, hN]
    field_simp
  rw [hrew, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg]
  exact div_nonneg (mul_nonneg hW (pow_nonneg ht _)) (by positivity)

/-- Inside the radius every term is bounded by a telescoping majorant. -/
lemma term_le (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ f : ℝ[X], L f = ∫ x, f.eval x ∂(gaussianReal 0 1)) (k n : ℕ) (hk : 1 ≤ k)
    (t : ℝ) (ht : 0 ≤ t) (htR : t ≤ Real.sqrt ((2 * k).factorial : ℝ) / 2 ^ k) :
    |OMA.S_mo_507347.term k n t| ≤
      Real.exp (-1) ^ (k - 1) * (2 * (w (n + 1) - w (n + 2))) := by
  have hWu := W_upper (fun m => (hermite m).map (Int.castRingHom ℝ)) L
    OMA.R_mo_507347_R1_H2_R1.Q_zero OMA.R_mo_507347_R1_H2_R1.derivative_Q (by simp [hL])
    (OMA.R_mo_507347_R1_H2_R1.L_shift L (OMA.R_mo_507347_R1_H2_R1.L_X_mul L hL)) (n + 2)
    (gU (n + 2)) (by simp [gU, w_zero]) (gU_nonneg (n + 2) (by omega))
    (gU_step (n + 2) (by omega)) (k * (n + 2)) (Multiset.replicate (n + 2) (2 * k)) (by simp)
    (by simp [Multiset.sum_replicate]; ring)
  simp only [Multiset.map_replicate, Multiset.prod_replicate] at hWu
  rw [term_abs L hL k n t ht]
  have hn1 : n + 1 ≤ k * (n + 2) :=
    calc n + 1 ≤ 1 * (n + 2) := by omega
      _ ≤ k * (n + 2) := Nat.mul_le_mul_right _ hk
  have hgval : gU (n + 2) (k * (n + 2)) = 2 ^ (k * (n + 2)) * ((k * (n + 2)).factorial : ℝ) *
      w (n + 1) * (1 - 1 / ((n : ℝ) + 2)) ^ (k * (n + 2) - (n + 1)) := by
    unfold gU
    rw [show n + 2 - 1 = n + 1 from rfl, min_eq_right hn1, Nat.cast_add, Nat.cast_ofNat]
  rw [hgval] at hWu
  have hs0 : 0 < Real.sqrt ((2 * k).factorial : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hs1 : Real.sqrt ((2 * k).factorial : ℝ) ≠ 0 := hs0.ne'
  have hNf : (0 : ℝ) < ((k * (n + 2)).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  have hf1 : ((k * (n + 2)).factorial : ℝ) ≠ 0 := hNf.ne'
  have htp : t ^ (n + 2) ≤
      Real.sqrt ((2 * k).factorial : ℝ) ^ (n + 2) / 2 ^ (k * (n + 2)) := by
    have h := pow_le_pow_left₀ ht htR (n + 2)
    rwa [div_pow, ← pow_mul] at h
  have hP0 : 0 ≤ (1 - 1 / ((n : ℝ) + 2)) ^ (k * (n + 2) - (n + 1)) := by
    apply pow_nonneg
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  have hb := bound_step k n hk
  revert hWu hP0 hb
  generalize (1 - 1 / ((n : ℝ) + 2)) ^ (k * (n + 2) - (n + 1)) = P
  intro hWu hP0 hb
  have hG0 : 0 ≤ 2 ^ (k * (n + 2)) * ((k * (n + 2)).factorial : ℝ) * w (n + 1) * P :=
    mul_nonneg (mul_nonneg (by positivity) (w_pos _).le) hP0
  calc L (((hermite (2 * k)).map (Int.castRingHom ℝ)) ^ (n + 2)) * t ^ (n + 2) /
        (((n : ℝ) + 1) * Real.sqrt ((2 * k).factorial : ℝ) ^ (n + 2) *
          ((k * (n + 2)).factorial : ℝ))
      ≤ (2 ^ (k * (n + 2)) * ((k * (n + 2)).factorial : ℝ) * w (n + 1) * P) *
          (Real.sqrt ((2 * k).factorial : ℝ) ^ (n + 2) / 2 ^ (k * (n + 2))) /
        (((n : ℝ) + 1) * Real.sqrt ((2 * k).factorial : ℝ) ^ (n + 2) *
          ((k * (n + 2)).factorial : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul hWu htp (pow_nonneg ht _) hG0) (by positivity)
    _ = w (n + 1) * P / ((n : ℝ) + 1) := by
        field_simp
    _ ≤ _ := hb

/-- Inside the radius of convergence the value of the series is nonnegative. -/
lemma inside (k : ℕ) (hk : 3 ≤ k) (t : ℝ) (ht : 0 ≤ t)
    (htR : t ≤ Real.sqrt ((2 * k).factorial : ℝ) / 2 ^ k)
    (hs : Summable (fun n => OMA.S_mo_507347.term k n t)) :
    0 ≤ 1 + 2 * (k : ℝ) * ∑' n, OMA.S_mo_507347.term k n t := by
  obtain ⟨L, hL⟩ := OMA.R_mo_507347_R1_H2_R1.exists_L
  have hb : ∀ n, |OMA.S_mo_507347.term k n t| ≤
      Real.exp (-1) ^ (k - 1) * (2 * (w (n + 1) - w (n + 2))) :=
    fun n => term_le L hL k n (by omega) t ht htR
  have hθ0 : 0 ≤ Real.exp (-1) ^ (k - 1) := by positivity
  have hpart : ∀ m : ℕ, -(Real.exp (-1) ^ (k - 1)) ≤
      ∑ n ∈ Finset.range m, OMA.S_mo_507347.term k n t := by
    intro m
    have h1 : ∑ n ∈ Finset.range m, (-(Real.exp (-1) ^ (k - 1) *
        (2 * (w (n + 1) - w (n + 2))))) ≤ ∑ n ∈ Finset.range m, OMA.S_mo_507347.term k n t :=
      Finset.sum_le_sum fun n _ => (abs_le.mp (hb n)).1
    have h2 : ∑ n ∈ Finset.range m, (w (n + 1) - w (n + 2)) = w 1 - w (m + 1) :=
      Finset.sum_range_sub' (fun i => w (i + 1)) m
    have h3 : ∑ n ∈ Finset.range m, (-(Real.exp (-1) ^ (k - 1) *
        (2 * (w (n + 1) - w (n + 2))))) =
        -(Real.exp (-1) ^ (k - 1) * (2 * (w 1 - w (m + 1)))) := by
      rw [← h2, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hw1 : w 1 = 1 / 2 := by
      rw [w_succ, w_zero]
      norm_num
    have hwm := w_pos (m + 1)
    rw [h3, hw1] at h1
    nlinarith [mul_nonneg hθ0 hwm.le]
  have hlim : -(Real.exp (-1) ^ (k - 1)) ≤ ∑' n, OMA.S_mo_507347.term k n t :=
    ge_of_tendsto' hs.hasSum.tendsto_sum_nat hpart
  have hfin := two_k_theta k hk
  have hk0 : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hlim hk0]

-- End of the selected upper-bound lemmas from PR #227254.

lemma wTel (m : ℕ) : w m / ((m : ℝ) + 1) = 2 * (w m - w (m + 1)) := by
  rw [w_succ]
  field_simp
  ring

lemma wRec (m a : ℕ) (ha : 1 ≤ a) :
    2 * (a : ℝ) * (w m / (m + (a : ℝ))) -
      (2 * (a : ℝ) + 1) * (w m / ((m : ℝ) + (a + 1 : ℕ))) =
    2 * ((m + 1 : ℕ) : ℝ) * w (m + 1) / ((m + 1 : ℕ) + (a : ℝ)) -
      2 * m * w m / (m + (a : ℝ)) := by
  have ha' : 0 < (a : ℝ) := by positivity
  rw [w_succ]
  push_cast
  field_simp
  ring

lemma wSumStep (M a : ℕ) (ha : 1 ≤ a) :
    (2 * (a : ℝ) + 1) * (∑ m ∈ Finset.range M, w m / ((m : ℝ) + (a + 1 : ℕ))) ≤
      2 * (a : ℝ) * (∑ m ∈ Finset.range M, w m / ((m : ℝ) + a)) := by
  rw [← sub_nonneg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [fun m => wRec m a ha]
  rw [Finset.sum_range_sub (fun m : ℕ => 2 * (m : ℝ) * w m / (m + (a : ℝ)))]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, sub_zero]
  have := w_pos M
  positivity

lemma sqrtStep (x : ℝ) (hx : 0 < x) :
    2 * x * (2 / Real.sqrt x) ≤ (2 * x + 1) * (2 / Real.sqrt (x + 1)) := by
  field_simp
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  simp only [mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt (show 0 ≤ x + 1 by positivity)]
  nlinarith

/-- A uniform finite beta sum estimate. -/
lemma wSum (M a : ℕ) (ha : 1 ≤ a) :
    (∑ m ∈ Finset.range M, w m / ((m : ℝ) + a)) ≤ 2 / Real.sqrt a := by
  induction a, ha using Nat.le_induction
  · simp only [Nat.cast_one, Real.sqrt_one, div_one, wTel]
    rw [← Finset.mul_sum, Finset.sum_range_sub' w, w_zero]
    linarith [w_pos M]
  · rename_i a ha ih
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 * (a : ℝ) + 1 by positivity)
    refine (wSumStep M a ha).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_)
    simpa only [Nat.cast_add, Nat.cast_one] using sqrtStep a (by positivity)

lemma wTail (M a : ℕ) (ha : 1 ≤ a) :
    (∑ m ∈ Finset.range M, w (m + 1) / (((m + 1 : ℕ) : ℝ) + a)) ≤
    (2 * Real.sqrt a - 1) / a := by
  have h := wSum (M + 1) a ha
  rw [Finset.sum_range_succ', w_zero, Nat.cast_zero, zero_add] at h
  apply (le_sub_iff_add_le.mpr h).trans_eq
  field_simp
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) a)]

/-- The loss due to integrality in the blocks after the first one. -/
noncomputable def damp : ℕ → ℝ
  | 0 => 1
  | b + 1 => damp b * Real.exp (-1 / (4 * ((b : ℝ) + 2)))

lemma damp_pos (b : ℕ) : 0 < damp b := by
  induction b
  · simp [damp]
  · rename_i b ih
    rw [damp]
    positivity

lemma damp_step (x : ℝ) (hx : 0 < x) :
    Real.exp (-1 / (4 * x)) ^ 4 * (x + 1) ≤ x := by
  rw [← Real.exp_nat_mul, show (↑(4 : ℕ) : ℝ) * (-1 / (4 * x)) = -(1/x) by
    norm_num
    ring, Real.exp_neg]
  rw [inv_mul_le_iff₀ (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1 / x)) hx.le
  refine le_trans ?_ h
  field_simp
  linarith

lemma damp_four (b : ℕ) : damp b ^ 4 * ((b : ℝ) + 2) ≤ 2 := by
  induction b
  · simp [damp]
  · rename_i b ih
    rw [damp, mul_pow, mul_assoc]
    refine le_trans ?_ ih
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show ((b + 1 : ℕ) : ℝ) + 2 = (b : ℝ) + 2 + 1 by push_cast; ring]
    exact damp_step _ (by positivity)

lemma marginPoly (x : ℝ) (hx : 0 ≤ x) :
    (4 * (1+x)^2 + 2) * (2 * (1+x) - 1)^4 ≤ 8 * ((1+x)^2)^4 := by
  rw [← sub_nonneg]
  rw [show 8 * ((1+x)^2)^4 - (4 * (1+x)^2 + 2) * (2 * (1+x) - 1)^4 =
      2 + 8*x + 12*x^2 + 32*x^3 + 112*x^4 + 192*x^5 + 160*x^6 + 64*x^7 + 8*x^8 by ring]
  positivity

lemma damp_square (k : ℕ) (hk : 1 ≤ k) :
    (Real.sqrt k * damp (k-1)) ^ 4 ≤ 2 * (k : ℝ) := by
  have h := damp_four (k - 1)
  rw [Nat.cast_sub hk, Nat.cast_one] at h
  have h' : damp (k-1) ^ 4 * k ≤ 2 := by linarith [show 0 ≤ damp (k-1)^4 by positivity]
  rw [mul_pow, show Real.sqrt k ^ 4 = (k : ℝ) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]]
  nlinarith only [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α := ℝ) k)]

lemma sqrtOne {a : ℕ} (ha : 1 ≤ a) : 1 ≤ Real.sqrt a := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by exact_mod_cast ha)

lemma marginRoot (k a : ℕ) (hk : 1 ≤ k) (ha : 1 ≤ a) (hka : k ≤ 4 * a + 2) :
    Real.sqrt k * damp (k-1) * (2 * Real.sqrt a - 1) ≤ 2 * (a : ℝ) := by
  have hpoly := marginPoly (Real.sqrt a - 1) (sub_nonneg.mpr (sqrtOne ha))
  rw [add_sub_cancel, Real.sq_sqrt (by positivity)] at hpoly
  have hD := damp_pos (k-1)
  have hw : 0 ≤ 2 * Real.sqrt a - 1 := by linarith [sqrtOne ha]
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (4 : ℕ) ≠ 0 by decide), mul_pow]
  refine (mul_le_mul_of_nonneg_right (damp_square k hk) (by positivity)).trans ?_
  have hka' : (k : ℝ) ≤ 4 * a + 2 := by exact_mod_cast hka
  nlinarith only [hpoly, mul_le_mul_of_nonneg_right hka' (pow_nonneg hw 4)]

lemma expMargin (x : ℝ) : Real.exp (1 - x) ≤ 2 * Real.exp (-(x - 1/2)) := by
  have h : Real.exp (1/2) ≤ 2 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), sq, ← Real.exp_add]
    rw [show (1:ℝ) / 2 + 1 / 2 = 1 by norm_num]
    linarith [Real.exp_one_lt_d9]
  rw [show 1 - x = 1/2 + (-(x - 1/2)) by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_right h (by positivity)

noncomputable def loss (k : ℕ) : ℝ := damp (k - 1) * Real.exp (1 - k) / 4

lemma loss_pos (k : ℕ) : 0 < loss k := by
  have := damp_pos (k - 1)
  unfold loss
  positivity

lemma marginLoss (k a : ℕ) (hk : 3 ≤ k) (ha : 1 ≤ a) (hka : k ≤ 4*a+2) :
    2 * (k:ℝ) * (loss k * ((2 * Real.sqrt a - 1) / a)) ≤
      2 * Real.sqrt k * Real.exp (-((k:ℝ) - 1/2)) := by
  have hr := marginRoot k a (by omega) ha hka
  refine le_trans (b := Real.sqrt k * Real.exp (1 - k)) ?_ ?_
  · unfold loss
    field_simp
    have h := mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg k)
    rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt (by positivity)] at h
    linarith only [h]
  · linarith only [mul_le_mul_of_nonneg_left (expMargin k) (Real.sqrt_nonneg k)]

/-- A second order exponential estimate for the part common to each block. -/
lemma one_sub_quad (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    1 - x ≤ Real.exp (-x - x^2 / 2) := by
  let f := fun t : ℝ => Real.log (1 - t) + t + t^2 / 2
  have hd : ∀ y ∈ Set.Iio (1 : ℝ), HasDerivAt f (-1 / (1 - y) + 1 + y) y := by
    intro y hy
    have hy' : 0 < 1 - y := sub_pos.mpr hy
    have h := hasDerivAt_id' y
    have h1 := ((h.const_sub (1 : ℝ)).log hy'.ne').add h
    convert! h1.add ((h.pow 2).div_const 2) using 1
    norm_num
  have ha : AntitoneOn f (Set.Iio 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iio 1)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hy' : y < 1 := Set.mem_Iio.mp (interior_subset hy)
    rw [(hd y hy').deriv]
    have hpos := sub_pos.mpr hy'
    field_simp
    nlinarith [sq_nonneg y]
  have hh := ha (Set.mem_Iio.mpr (show (0 : ℝ) < 1 by norm_num)) (Set.mem_Iio.mpr hx1) hx
  simp [f] at hh
  rw [← Real.exp_log (sub_pos.mpr hx1)]
  exact Real.exp_monotone (by linarith)

lemma common_power (j : ℕ) (hj : 1 < j) :
    (1 - 1 / (j : ℝ)) ^ j ≤ Real.exp (-1 - 1 / (2 * (j:ℝ))) := by
  have hj' : (1 : ℝ) < j := by exact_mod_cast hj
  have hu : 1 / (j : ℝ) < 1 := (div_lt_one (by positivity)).mpr hj'
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hu.le) (one_sub_quad _ (by positivity) hu) j).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  field_simp

/-- Ceiling of 2(i+1)/(2m+1), written in quotient and remainder form. -/
def height (m i : ℕ) : ℕ :=
  2 * (i / (2*m+1)) + if i % (2*m+1) < m then 1 else 2

lemma height_le (m i M : ℕ) (hM : 2 * (i+1) ≤ (2*m+1) * M) : height m i ≤ M := by
  have h := Nat.div_add_mod i (2*m+1)
  unfold height
  split
  · by_contra! hbad
    have hb := Nat.mul_le_mul_left (2*m+1) (show M ≤ 2 * (i / (2*m+1)) by omega)
    rw [mul_left_comm] at hb
    omega
  · by_contra! hbad
    have hb := Nat.mul_le_mul_left (2*m+1) (show M ≤ 2 * (i / (2*m+1)) + 1 by omega)
    rw [mul_add, mul_left_comm, mul_one] at hb
    omega

noncomputable def adj (m i : ℕ) : ℝ :=
  (2 * ((i:ℝ)+1) - height m i) / (2 * (i+1 : ℝ))

lemma adj_nn (m i : ℕ) : 0 ≤ adj m i := by
  have h := Nat.div_le_self i (2*m+1)
  have hh : height m i ≤ 2 * (i+1) := by
    unfold height
    split <;> omega
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hh)) (by positivity)

noncomputable def rounded (m N : ℕ) : ℝ :=
  2 ^ N * (N.factorial : ℝ) * ∏ i ∈ Finset.range N, adj m i

lemma rounded_nn (m N : ℕ) : 0 ≤ rounded m N := by
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => adj_nn m i)

lemma rounded_step (m i M : ℕ) (_h : 1 ≤ M) (hM : 2 * (i+1) ≤ (2*m+1) * M)
    (_h' : M ≤ 2 * (i+1)) :
    (2 * ((i:ℝ)+1) - M) * rounded m i ≤ rounded m (i+1) := by
  have h : (height m i : ℝ) ≤ M := by exact_mod_cast height_le m i M hM
  apply (mul_le_mul_of_nonneg_right (sub_le_sub_left h _) (rounded_nn m i)).trans_eq
  unfold rounded
  rw [Nat.factorial_succ, Finset.prod_range_succ, pow_succ, adj]
  push_cast
  field_simp

lemma first_half (m : ℕ) : (∏ i ∈ Finset.range m, adj m i) = w m := by
  apply Finset.prod_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hij : i < 2*m+1 := by omega
  simp only [adj, height, Nat.div_eq_of_lt hij, Nat.mod_eq_of_lt hij, if_pos hi']
  push_cast
  ring

lemma second_factor (m i : ℕ) (hi : i < m+1) :
    adj m (m+i) = ((m:ℝ) + i) / (m + (i:ℝ) + 1) := by
  have hij : m+i < 2*m+1 := by omega
  simp only [adj, height, Nat.div_eq_of_lt hij, Nat.mod_eq_of_lt hij, if_neg (show ¬m+i < m by omega)]
  push_cast
  field_simp
  ring

lemma second_half (m : ℕ) (hm : 1 ≤ m) (N : ℕ) (hN : N ≤ m + 1) :
    (∏ i ∈ Finset.range N, adj m (m+i)) = (m:ℝ) / (m + (N:ℝ)) := by
  induction N
  · simp [div_self (show (m:ℝ) ≠ 0 by positivity)]
  · rename_i N ih
    rw [Finset.prod_range_succ, ih (by omega), second_factor m N (by omega)]
    push_cast
    field_simp
    ring

lemma first_block (m : ℕ) (hm : 1 ≤ m) :
    (∏ i ∈ Finset.range (2*m+1), adj m i) = w m * ((m:ℝ) / (2*m+1)) := by
  rw [show 2*m+1 = m + (m+1) by omega, Finset.prod_range_add, first_half,
    second_half _ hm _ le_rfl]
  push_cast
  ring

/-- In each block the ceiling leaves a total gap of m*(2m+1). -/
noncomputable def gap (m r : ℕ) : ℝ :=
  (2*(m:ℝ)+1) * (if r < m then 1 else 2) - 2 * ((r:ℝ)+1)

lemma gap_nn (m r : ℕ) (hr : r < 2*m+1) : 0 ≤ gap m r := by
  unfold gap
  split
  · rename_i h
    linarith [show (r:ℝ)+1 ≤ m by exact_mod_cast h]
  · linarith [show (r:ℝ)+1 ≤ 2*m+1 by exact_mod_cast hr]

lemma gap_split (m : ℕ) :
    (∑ r ∈ Finset.range (2*m+1), if r < m then (1:ℝ) else 2) = 3 * m + 2 := by
  rw [show 2*m+1 = m + (m+1) by omega, Finset.sum_range_add]
  have h1 : (∑ r ∈ Finset.range m, if r < m then (1:ℝ) else 2) =
      ∑ _ ∈ Finset.range m, (1:ℝ) :=
    Finset.sum_congr rfl fun _ hr => if_pos (Finset.mem_range.mp hr)
  simp [h1]
  ring

lemma gap_sum (m : ℕ) : (∑ r ∈ Finset.range (2*m+1), gap m r) = (2*(m:ℝ)+1)*m := by
  have h : (∑ r ∈ Finset.range (2*m+1), (r:ℝ)) * 2 = (2*(m:ℝ)+1) * (2*m) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show (∑ r ∈ Finset.range (2*m+1), r) * 2 = (2*m+1)*(2*m) by
      rw [Finset.sum_range_id_mul_two, Nat.add_sub_cancel])
  unfold gap
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, gap_split, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  linarith

lemma gap_height (m b r : ℕ) (hr : r < 2*m+1) :
    let i := (2*m+1) * b + r
    (2*(m:ℝ)+1) * height m i - 2 * ((i:ℝ)+1) = gap m r := by
  dsimp only [height, gap]
  rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]
  split <;> push_cast
  all_goals ring

lemma adj_eq (m b r : ℕ) (hm : 1 ≤ m) (hr : r < 2*m+1) :
    let i := (2*m+1) * b + r
    adj m i = (1 - 1 / (2*(m:ℝ)+1)) * (1 - gap m r / (4*m*((i:ℝ)+1))) := by
  intro i
  have h : (2*(m:ℝ)+1) * height m i - 2 * ((i:ℝ)+1) = gap m r :=
    gap_height m b r hr
  rw [← h, adj]
  field_simp
  ring

noncomputable def gapExp (m b r : ℕ) : ℝ :=
  -(gap m r * (4*m*((2*(m:ℝ)+1)*(b+1 : ℝ)))⁻¹)

lemma adj_bound (m b r : ℕ) (hm : 1 ≤ m) (hr : r < 2*m+1) :
    adj m ((2*m+1)*b+r) ≤ (1 - 1 / (2*(m:ℝ)+1)) * Real.exp (gapExp m b r) := by
  rw [adj_eq m b r hm hr]
  have hu : 0 ≤ 1 - 1 / (2*(m:ℝ)+1) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  apply mul_le_mul_of_nonneg_left _ hu
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [gapExp, ← div_eq_mul_inv, neg_add_eq_sub]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_left (gap_nn m r hr) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  push_cast
  nlinarith only [show (r:ℝ)+1 ≤ 2*m+1 by exact_mod_cast hr]

lemma gapExp_sum (m b : ℕ) (hm : 1 ≤ m) :
    (∑ r ∈ Finset.range (2*m+1), gapExp m b r) = -1 / (4*((b:ℝ)+1)) := by
  unfold gapExp
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul, gap_sum, ← div_eq_mul_inv]
  field_simp

lemma block (m b : ℕ) (hm : 1 ≤ m) :
    (∏ r ∈ Finset.range (2*m+1), adj m ((2*m+1)*b+r)) ≤
    Real.exp (-1 - 1 / (2*(2*(m:ℝ)+1))) * Real.exp (-1 / (4*((b:ℝ)+1))) := by
  have h := Finset.prod_le_prod (s := Finset.range (2*m+1))
    (fun r _ => adj_nn m ((2*m+1)*b+r)) (fun r hr => adj_bound m b r hm (Finset.mem_range.mp hr))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.exp_sum, gapExp_sum m b hm] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
    common_power (2*m+1) (by omega)

lemma adj_prod (m b : ℕ) (hm : 1 ≤ m) :
    (∏ i ∈ Finset.range ((2*m+1)*(b+1)), adj m i) ≤
      w m * ((m:ℝ) / (2*m+1)) *
        (damp b * Real.exp (-(b:ℝ) - b / (2*(2*(m:ℝ)+1)))) := by
  induction b
  · simp [first_block m hm, damp]
  · rename_i b ih
    rw [Nat.mul_succ, Finset.prod_range_add, damp]
    have hd := damp_pos b
    have hw := w_pos m
    refine (mul_le_mul ih (block m (b+1) hm)
      (Finset.prod_nonneg fun i _ => adj_nn m _) (by positivity)).trans_eq ?_
    push_cast
    rw [show (b:ℝ)+1+1 = b+2 by ring,
      show -((b:ℝ)+1) - (b+1) / (2*(2*(m:ℝ)+1)) =
        (-(b:ℝ) - b / (2*(2*(m:ℝ)+1))) + (-1 - 1 / (2*(2*(m:ℝ)+1))) by ring,
      Real.exp_add]
    ring

lemma ratio_shrink (m b a : ℕ) (hm : 1 ≤ m) (ha : 4*a ≤ b+2) :
    Real.exp (-((b:ℝ) / (2*(2*(m:ℝ)+1)))) / (2*(2*(m:ℝ)+1)) ≤
      1 / (4*(m+(a:ℝ))) := by
  rw [Real.exp_neg, inv_eq_one_div, div_div]
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity))
  rw [add_mul, div_mul_cancel₀ _ (by positivity)]
  linarith [show 4 * (a:ℝ) ≤ b + 2 by exact_mod_cast ha]

lemma adj_sharp (k m a : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (ha : 4*a ≤ k+1) :
    (∏ i ∈ Finset.range (k * (2*m+1)), adj m i) / (2*(m:ℝ)) ≤
      loss k * (w m / (m + (a:ℝ))) := by
  have h := adj_prod m (k-1) hm
  rw [Nat.sub_add_cancel hk, Nat.mul_comm (2*m+1) k] at h
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  have hr := ratio_shrink m (k-1) a hm (by omega)
  have hd := damp_pos (k-1)
  have hw := w_pos m
  have he : -((k-1:ℕ):ℝ) = 1 - (k:ℝ) := by rw [Nat.cast_sub hk, Nat.cast_one]; ring
  rw [sub_eq_add_neg (-((k-1:ℕ):ℝ)), Real.exp_add, he]
  unfold loss
  have hr' := mul_le_mul_of_nonneg_left hr
    (show 0 ≤ w m * damp (k-1) * Real.exp (1-k) by positivity)
  convert hr' using 1
  all_goals field_simp

/-- Pair an even term with the following odd term, discarding only nonnegative terms. -/
lemma paired (f : ℕ → ℝ) (k a : ℕ) (he : ∀ n, 0 ≤ f (2*n))
    (ho : ∀ n : ℕ, |f (2*n+1)| ≤ loss k * (w (n+1) / (((n+1 : ℕ):ℝ)+a))) (M : ℕ) :
    -(loss k * (∑ n ∈ Finset.range M, w (n+1) / (((n+1 : ℕ):ℝ)+a))) ≤
      ∑ i ∈ Finset.range (2*M), f i := by
  induction M
  · simp
  · rename_i M ih
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    linarith only [ih, he M, (abs_le.mp (ho M)).1]

lemma series_margin (f : ℕ → ℝ) (k : ℕ) (hk : 3 ≤ k) (hs : Summable f)
    (he : ∀ n, 0 ≤ f (2*n)) (ho : ∀ n : ℕ, |f (2*n+1)| ≤
      loss k * (w (n+1) / (((n+1 : ℕ):ℝ) + ((k+1)/4 : ℕ)))) :
    1 - 2 * Real.sqrt k * Real.exp (-((k:ℝ)-1/2)) ≤ 1 + 2 * (k:ℝ) * ∑' n, f n := by
  let a := (k+1)/4
  have ha : 1 ≤ a := by unfold a; omega
  have hka : k ≤ 4*a+2 := by unfold a; omega
  have ht : Tendsto (fun M : ℕ => 2*M) atTop atTop :=
    tendsto_atTop_mono (f := fun M : ℕ => M) (fun M => by omega) tendsto_id
  have h : -(loss k * ((2 * Real.sqrt a - 1) / a)) ≤ ∑' n, f n := by
    refine ge_of_tendsto' (hs.hasSum.tendsto_sum_nat.comp ht) ?_
    intro M
    exact (neg_le_neg (mul_le_mul_of_nonneg_left (wTail M a ha) (loss_pos k).le)).trans
      (paired f k a he ho M)
  linarith only [marginLoss k a hk ha hka,
    mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2*(k:ℝ) by positivity)]

open OMA.S_mo_507347

noncomputable def rad (k : ℕ) : ℝ := Real.sqrt ((2*k).factorial : ℝ) / 2^k

lemma rad_pos (k : ℕ) : 0 < rad k := by
  unfold rad
  positivity

lemma inside_sum (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : 0 ≤ t) (htR : t ≤ rad k) :
    Summable (fun n => term k n t) := by
  obtain ⟨L, hL⟩ := OMA.R_mo_507347_R1_H2_R1.exists_L
  apply Summable.of_abs
  refine summable_of_sum_range_le (c := Real.exp (-1) ^ (k-1) * (2 * w 1)) (fun i => abs_nonneg _) ?_
  intro M
  have h := Finset.sum_le_sum (s := Finset.range M) (fun i _ => term_le L hL k i hk t ht htR)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub' (fun i => w (i+1))] at h
  refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity))
  exact sub_le_self _ (w_pos _).le

lemma even_term (k n : ℕ) : 0 ≤ term k (2*n) (rad k) := by
  have h : Even (2*n+2) := (even_two_mul n).add even_two
  have hI : 0 ≤ ∫ x : ℝ, (H (2*k) x) ^ (2*n+2) ∂(gaussianReal 0 1) :=
    integral_nonneg fun _ => h.pow_nonneg _
  unfold OMA.S_mo_507347.term OMA.S_mo_507347.c
  rw [(even_two_mul n).neg_one_pow]
  have hr := rad_pos k
  positivity

lemma moment_odd (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ f : ℝ[X], L f = ∫ x, f.eval x ∂(gaussianReal 0 1)) (k m : ℕ) :
    L (((hermite (2*k)).map (Int.castRingHom ℝ)) ^ (2*m+1)) ≤ rounded m (k * (2*m+1)) := by
  have h := W_upper (fun n => (hermite n).map (Int.castRingHom ℝ)) L
    OMA.R_mo_507347_R1_H2_R1.Q_zero OMA.R_mo_507347_R1_H2_R1.derivative_Q (by simp [hL])
    (OMA.R_mo_507347_R1_H2_R1.L_shift L (OMA.R_mo_507347_R1_H2_R1.L_X_mul L hL)) (2*m+1)
    (rounded m) (by simp [rounded]) (rounded_nn m) (rounded_step m)
    (k * (2*m+1)) (Multiset.replicate (2*m+1) (2*k)) (by simp)
    (by simp [Multiset.sum_replicate]; ring)
  simpa only [Multiset.map_replicate, Multiset.prod_replicate] using h

lemma abs_rad (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ f : ℝ[X], L f = ∫ x, f.eval x ∂(gaussianReal 0 1)) (k n : ℕ) :
    |term k n (rad k)| =
      L (((hermite (2*k)).map (Int.castRingHom ℝ)) ^ (n+2)) /
        (2 ^ (k*(n+2)) * ((k*(n+2)).factorial : ℝ)) / ((n:ℝ)+1) := by
  rw [term_abs L hL k n _ (rad_pos _).le]
  unfold rad
  rw [div_pow, ← pow_mul]
  field_simp

lemma odd_term (k n : ℕ) (hk : 3 ≤ k) :
    |term k (2*n+1) (rad k)| ≤
      loss k * (w (n+1) / (((n+1 : ℕ):ℝ) + ((k+1)/4 : ℕ))) := by
  obtain ⟨L, hL⟩ := OMA.R_mo_507347_R1_H2_R1.exists_L
  rw [abs_rad L hL, show 2*n+1+2 = 2*(n+1)+1 by omega,
    show ((2*n+1 : ℕ):ℝ) + 1 = 2*((n+1 : ℕ):ℝ) by push_cast; ring]
  refine le_trans ?_ (adj_sharp k (n+1) ((k+1)/4) (by omega) (by omega) (by omega))
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  refine (moment_odd L hL k (n+1)).trans_eq ?_
  exact mul_comm _ _

lemma radius_lower (k : ℕ) (hk : 3 ≤ k) :
    1 - 2 * Real.sqrt k * Real.exp (-((k:ℝ)-1/2)) ≤
      1 + 2*(k:ℝ) * ∑' n, term k n (rad k) := by
  have hs := inside_sum k (by omega) _ (rad_pos k).le le_rfl
  exact series_margin (fun n => term k n (rad k)) k hk hs (even_term k) (fun n => odd_term k n hk)

/-- Coefficients of the plain signed moment series. -/
noncomputable def mc (k j : ℕ) : ℝ :=
  (-1)^j * (∫ x : ℝ, (H (2*k) x)^j ∂(gaussianReal 0 1)) / ((k*j).factorial : ℝ)

noncomputable def piece (k n : ℕ) (t : ℝ) : ℝ :=
  mc k (n+2) * t^(n+1) / ((n:ℝ)+1)

noncomputable def plain (k n : ℕ) (t : ℝ) : ℝ := mc k (n+2) * t^n

lemma term_eq (k n : ℕ) (t : ℝ) : term k n t = t * piece k n t := by
  unfold term c piece mc
  rw [show k*n+2*k=k*(n+2) by ring, pow_add (-1 : ℝ)]
  ring

lemma piece_deriv (k n : ℕ) (t : ℝ) :
    HasDerivAt (piece k n) (plain k n t) t := by
  have h := ((hasDerivAt_pow (n+1) t).const_mul (mc k (n+2))).div_const ((n:ℝ)+1)
  refine h.congr_deriv ?_
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, plain]
  field_simp

lemma power_half (n : ℕ) (t R : ℝ) (ht : 0 ≤ t) (htR : t ≤ R/2) :
    ((n:ℝ)+1) * t^n ≤ R^n := by
  have hn : (n:ℝ)+1 ≤ 2^n := by exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  refine (mul_le_mul_of_nonneg_right hn (pow_nonneg ht n)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) n

lemma plain_bound (k n : ℕ) (t : ℝ) (ht : 0 ≤ t) (htR : t ≤ rad k / 2) :
    ‖plain k n t‖ ≤ ‖term k n (rad k)‖ / (rad k)^2 := by
  have hr := rad_pos k
  rw [term_eq, plain, piece]
  simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hr, abs_of_nonneg ht,
    abs_of_pos (show (0:ℝ) < n+1 by positivity)]
  field_simp
  rw [pow_succ (rad k)]
  linarith only [mul_le_mul_of_nonneg_left (power_half n t (rad k) ht htR)
    (show 0 ≤ |mc k (n+2)| * rad k by positivity)]

lemma major_sum (k : ℕ) (hk : 1 ≤ k) :
    Summable (fun n => ‖term k n (rad k)‖ / (rad k)^2) := by
  exact (inside_sum k hk _ (rad_pos k).le le_rfl).norm.div_const _

lemma piece_sum (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : 0 < t) (htR : t ≤ rad k) :
    Summable (fun n => piece k n t) := by
  have h := (inside_sum k hk t ht.le htR).div_const t
  simpa only [term_eq, mul_div_cancel_left₀ _ ht.ne'] using h

noncomputable def G (k : ℕ) (t : ℝ) : ℝ := ∑' n, piece k n t

lemma G_deriv (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : 0 < t) (htR : t < rad k / 2) :
    HasDerivAt (G k) (∑' n, plain k n t) t := by
  have hmem : t ∈ Set.Ioo 0 (rad k / 2) := ⟨ht, htR⟩
  exact hasDerivAt_tsum_of_isPreconnected (g := piece k) (g' := plain k)
    (major_sum k hk) isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun n y _ => piece_deriv k n y)
    (fun n y hy => plain_bound k n y hy.1.le hy.2.le) hmem
    (piece_sum k hk t ht (by linarith)) hmem

lemma mc_zero (k : ℕ) : mc k 0 = 1 := by
  simp [mc]

lemma H_mean_zero (a : ℕ) : (∫ x : ℝ, H (a+1) x ∂(gaussianReal 0 1)) = 0 := by
  obtain ⟨L, hL⟩ := OMA.R_mo_507347_R1_H2_R1.exists_L
  have h := OMA.R_mo_507347_R1_H2_R1.L_shift L
    (OMA.R_mo_507347_R1_H2_R1.L_X_mul L hL) a 1
  simp only [mul_one, derivative_one, mul_zero, map_zero] at h
  rw [hL] at h
  unfold H
  rw [integral_div]
  simp only [eval_map, aeval_def, algebraMap_int_eq] at h ⊢
  rw [h, zero_div]

lemma mc_one (k : ℕ) (hk : 1 ≤ k) : mc k 1 = 0 := by
  have h := H_mean_zero (2*k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*k)] at h
  simp [mc, h]

lemma full_sum (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : 0 < t) (htR : t < rad k/2) :
    HasSum (fun j : ℕ => mc k j * t^j) (1 + t^2 * ∑' n, plain k n t) := by
  have hs : Summable (fun n => plain k n t) :=
    (major_sum k hk).of_norm_bounded (fun n => plain_bound k n t ht.le htR.le)
  apply (hasSum_nat_add_iff' 2).mp
  rw [Finset.sum_range_succ, Finset.sum_range_one, mc_zero, mc_one k hk, pow_zero, one_mul,
    zero_mul, add_zero, add_sub_cancel_left]
  have heq : (fun n : ℕ => mc k (n+2) * t^(n+2)) = (fun n => t^2 * plain k n t) := by
    funext n
    unfold plain
    ring
  rw [heq]
  exact hs.hasSum.mul_left (t^2)

lemma to_complex (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : 0 < t) (htR : t < rad k/2) :
    1 + t^2 * ∑' n, plain k n t =
      (∑' j : ℕ, ((-1 : ℂ)^j *
        (((∫ x : ℝ, (H (2*k) x)^j ∂(gaussianReal 0 1)) : ℝ) : ℂ) /
        ((k*j).factorial : ℂ)) * (t:ℂ)^j).re := by
  have h := (Complex.hasSum_ofReal.mpr (full_sum k hk t ht htR)).tsum_eq
  unfold mc at h
  push_cast at h
  rw [h]
  rw [← Complex.ofReal_tsum (fun n => plain k n t), ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_re]

/-- Apply the Euler operator to the prescribed continuation. -/
noncomputable def euler (k : ℕ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 + (t * deriv F t - F t + 1) / (2*(k:ℝ))

lemma euler_analytic (k : ℕ) (F : ℝ → ℝ) (han : AnalyticOnNhd ℝ F (Set.Ici 0)) :
    AnalyticOnNhd ℝ (euler k F) (Set.Ici 0) := by
  intro t ht
  have hf := han t ht
  exact (analyticAt_const (v := (1:ℝ))).add
    ((((analyticAt_id.mul hf.deriv).sub hf).add (analyticAt_const (v := (1:ℝ)))).div_const
      (c := (2*(k:ℝ))))

lemma euler_deriv (k : ℕ) (hk : 1 ≤ k) (F : ℝ → ℝ)
    (han : AnalyticOnNhd ℝ F (Set.Ici 0)) (y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun x => F (rad k * x) / x)
      ((2 * (k:ℝ) * (euler k F (rad k*y) - 1) - 1) / y^2) y := by
  have h := (han (rad k*y) (mul_nonneg (rad_pos k).le hy.le)).differentiableAt.hasDerivAt
  have hd := h.comp y ((hasDerivAt_id' y).const_mul (rad k))
  refine (hd.div (hasDerivAt_id' y) hy.ne').congr_deriv ?_
  simp only [Function.comp_apply, euler, add_sub_cancel_left, mul_one]
  field_simp
  ring

lemma repr_near (k : ℕ) (hk : 1 ≤ k) (F : ℝ → ℝ)
    (heq : ∀ x : ℝ, 0 ≤ x → Summable (fun n => term k n x) →
      F x = 1 + 2 * (k:ℝ) * ∑' n, term k n x)
    (t : ℝ) (ht : 0 < t) (htR : t < rad k/2) :
    F =ᶠ[𝓝 t] (fun x => 1 + 2 * (k:ℝ) * (x * G k x)) := by
  have hmem : t ∈ Set.Ioo 0 (rad k) := ⟨ht, by linarith⟩
  refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hmem) ?_
  intro x hx
  rw [heq x hx.1.le (inside_sum k hk x hx.1.le hx.2.le)]
  simp only [term_eq, G]
  rw [tsum_mul_left]

lemma euler_near (k : ℕ) (hk : 1 ≤ k) (F : ℝ → ℝ)
    (heq : ∀ x : ℝ, 0 ≤ x → Summable (fun n => term k n x) →
      F x = 1 + 2 * (k:ℝ) * ∑' n, term k n x)
    (t : ℝ) (ht : 0 < t) (htR : t < rad k/2) :
    euler k F t = 1 + t^2 * ∑' n, plain k n t := by
  have hF := repr_near k hk F heq t ht htR
  have hd := ((((hasDerivAt_id' t).mul (G_deriv k hk t ht htR)).const_mul
    (2*(k:ℝ))).const_add 1).congr_of_eventuallyEq hF
  rw [euler, hd.deriv, hF.eq_of_nhds]
  field_simp
  ring

end HermiteRadius

open HermiteRadius

theorem OMA.solution : OMA.R_mo_507347_R1_H2_R1_H2_R2.H1 := by
  intro k hk F han heq
  have hk1 : 1 ≤ k := by omega
  have hr := rad_pos k
  have hs := inside_sum k hk1 (rad k) hr.le le_rfl
  refine ⟨?_, ?_, ?_, euler k F, euler_analytic k F han, ?_, euler_deriv k hk1 F han⟩
  · intro t ht htR
    have h := inside_sum k hk1 t ht htR
    rw [heq t ht h]
    exact inside k hk t ht htR h
  · exact heq (rad k / 2) (by positivity)
      (inside_sum k hk1 (rad k / 2) (by positivity) (by linarith))
  · exact (radius_lower k hk).trans_eq (heq (rad k) hr.le hs).symm
  · intro t ht htR
    exact (euler_near k hk1 F heq t ht htR).trans (to_complex k hk1 t ht htR)
