import OMAReductions.R_mo_507347_R1_H2_R1
import Mathlib

-- Proof of step mo-507347.R1.H2.R1.H1
-- Credit: @adammcarter

/-!
# The Hermite-moment series is nonnegative wherever it converges (MathOverflow 507347)

Step H1 of reduction mo-507347.R1.H2.R1: for k >= 3 and t >= T1, if the series
sum_n (-1)^n c_n t^(n+2) / (kn+2k)! converges, then 1 + 2k * sum >= 0.

Write W(D) for the Gaussian expectation of the product of the Hermite polynomials He_d, d in a
multiset D (the number of perfect matchings of the complete multipartite graph with part sizes
D). Gaussian integration by parts (proved in reduction mo-507347.R1.H2.R1, whose lemmas
exists_L, L_X_mul, L_shift, L_natCast_mul, Q_zero and derivative_Q are reused here) gives, for a
largest part a + 1 of D and E the other parts,

  W(D) = sum over e in E of e * W(a :: (e-1) :: (E - e)),

a sum whose weights add up to (sum of D) - (a + 1).

1. Upper bound. With at most j parts and sum 2n the largest part is at least 2n/j and at least
   1, so each step multiplies by at most min(2n - 1, 2n (1 - 1/j)). For j parts of size 2k this
   gives W <= 2^N N! w(j-1) (1 - 1/j)^(N-j+1), N = kj, w(m) = prod_(i<m) (2i+1)/(2i+2).
   So at the radius R = sqrt((2k)!) / 2^k the n-th term (j = n + 2) is at most
   w(j-1) (1-1/j)^(N-j+1) / (j-1) <= e^(-(k-1)) * 2 (w(j-1) - w(j)), a telescoping sum, and
   the whole series is at most e^(-(k-1)) in absolute value for 0 <= t <= R. As
   2k e^(-(k-1)) <= 1 for k >= 3, the value 1 + 2k * sum is nonnegative there.
2. Lower bound. If all parts are at most 2k and at most half the sum (a property kept by the
   recursion), each step multiplies by at least max(1, 2n - 2k). So W >= 2^(N-k) (N-k)!, the
   n-th term is at least (t/R)^(n+2) / (2^k k^k (n+2)^(k+1)), and for t > R the terms do not
   tend to zero: the series diverges, and there is nothing to prove.
-/

namespace OMA.P_mo_507347_R1_H2_R1_H1

open MeasureTheory ProbabilityTheory Polynomial Filter Topology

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

/-- Lower bound: if every part is at most K and at most half the sum, each step of the
recursion multiplies by at least 2n - (largest part). -/
lemma W_lower (hQ0 : Q 0 = 1) (hQd : ∀ e : ℕ, derivative (Q e) = (e : ℝ[X]) * Q (e - 1))
    (hL1 : L 1 = 1)
    (hshift : ∀ (a : ℕ) (G : ℝ[X]), L (Q (a + 1) * G) = L (Q a * derivative G))
    (K : ℕ) (g : ℕ → ℝ) (hg0 : g 0 ≤ 1)
    (hg : ∀ n M : ℕ, M ≤ K → M ≤ n + 1 →
      g (n + 1) ≤ (2 * ((n : ℝ) + 1) - (M : ℝ)) * g n) :
    ∀ n : ℕ, ∀ D : Multiset ℕ, (∀ x ∈ D, x ≤ K) → (∀ x ∈ D, x ≤ n) → D.sum = 2 * n →
      g n ≤ L (D.map Q).prod := by
  intro n
  induction n with
  | zero =>
    intro D _ hn _
    have hD1 : D.map Q = D.map fun _ => (1 : ℝ[X]) :=
      Multiset.map_congr rfl fun z hz' => by rw [Nat.le_zero.mp (hn z hz'), hQ0]
    rw [hD1]
    simpa [hL1] using hg0
  | succ n ih =>
    intro D hK hn hD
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
    have haK := hK (a + 1) hM
    have han := hn (a + 1) hM
    have hED : ∀ x ∈ E, x ∈ D := fun x hx => by
      rw [hDE]; exact Multiset.mem_cons_of_mem hx
    rw [hDE, expand Q L hQd hshift]
    have hterm : ∀ e ∈ E, (e : ℝ) * g n ≤
        (e : ℝ) * L (((a ::ₘ (e - 1) ::ₘ E.erase e)).map Q).prod := by
      intro e he
      rcases Nat.eq_zero_or_pos e with he0 | he0
      · rw [he0]; simp
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have heM := hMmax' e (hED e he)
      have heK := hK e (hED e he)
      have hsum_e := Multiset.sum_erase he
      apply ih
      · intro x hx
        rcases Multiset.mem_cons.mp hx with hxa | hx
        · omega
        rcases Multiset.mem_cons.mp hx with hxe | hx
        · omega
        · exact hK x (hED x (Multiset.mem_of_mem_erase hx))
      · intro x hx
        rcases Multiset.mem_cons.mp hx with hxa | hx
        · omega
        rcases Multiset.mem_cons.mp hx with hxe | hx
        · omega
        · have h1 := Multiset.le_sum_of_mem hx
          have h2 := hMmax' x (hED x (Multiset.mem_of_mem_erase hx))
          omega
      · rw [Multiset.sum_cons, Multiset.sum_cons]
        omega
    have hcast : ((E.sum : ℕ) : ℝ) = 2 * ((n : ℝ) + 1) - ((a + 1 : ℕ) : ℝ) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) hsumE
      push_cast at h ⊢
      linarith
    calc g (n + 1) ≤ (2 * ((n : ℝ) + 1) - ((a + 1 : ℕ) : ℝ)) * g n := hg n (a + 1) haK han
      _ = ((E.sum : ℕ) : ℝ) * g n := by rw [hcast]
      _ = (E.map fun e : ℕ => (e : ℝ) * g n).sum := by
          rw [Multiset.sum_map_mul_right, Nat.cast_multiset_sum]
      _ ≤ _ := Multiset.sum_map_le_sum_map _ _ hterm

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

/-- The lower minorant: factor 1 for the first k steps, then 2n - 2k. -/
noncomputable def gL (k m : ℕ) : ℝ := 2 ^ (m - k) * ((m - k).factorial : ℝ)

lemma gL_step (k n M : ℕ) (hM : M ≤ 2 * k) (hMn : M ≤ n + 1) :
    gL k (n + 1) ≤ (2 * ((n : ℝ) + 1) - (M : ℝ)) * gL k n := by
  have hMr : (M : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hM
  have hMnr : (M : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hMn
  unfold gL
  by_cases h : n + 1 ≤ k
  · rw [Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le (by omega : n ≤ k)]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · have e : n + 1 - k = (n - k) + 1 := by omega
    have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by rw [Nat.cast_sub (by omega)]
    rw [e, pow_succ, Nat.factorial_succ]
    push_cast
    rw [hnk]
    have hX : 0 ≤ (2 : ℝ) ^ (n - k) * ((n - k).factorial : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right
      (by linarith : 2 * ((n : ℝ) - k + 1) ≤ 2 * ((n : ℝ) + 1) - (M : ℝ)) hX]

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

/-- Every term is bounded below by a power of t / R over a polynomial. -/
lemma term_ge (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ f : ℝ[X], L f = ∫ x, f.eval x ∂(gaussianReal 0 1)) (k n : ℕ) (hk : 1 ≤ k)
    (t : ℝ) (ht : 0 ≤ t) :
    (2 ^ k * t / Real.sqrt ((2 * k).factorial : ℝ)) ^ (n + 2) ≤
      2 ^ k * (k : ℝ) ^ k * ((n : ℝ) + 2) ^ (k + 1) * |OMA.S_mo_507347.term k n t| := by
  have h2k : 2 * k ≤ k * (n + 2) := by
    rw [mul_comm 2 k]
    exact Nat.mul_le_mul_left k (by omega)
  have hWl := W_lower (fun m => (hermite m).map (Int.castRingHom ℝ)) L
    OMA.R_mo_507347_R1_H2_R1.Q_zero OMA.R_mo_507347_R1_H2_R1.derivative_Q (by simp [hL])
    (OMA.R_mo_507347_R1_H2_R1.L_shift L (OMA.R_mo_507347_R1_H2_R1.L_X_mul L hL)) (2 * k)
    (gL k) (by simp [gL]) (gL_step k) (k * (n + 2)) (Multiset.replicate (n + 2) (2 * k))
    (fun x hx => (Multiset.eq_of_mem_replicate hx).le)
    (fun x hx => (Multiset.eq_of_mem_replicate hx).le.trans h2k)
    (by simp [Multiset.sum_replicate]; ring)
  simp only [Multiset.map_replicate, Multiset.prod_replicate] at hWl
  rw [term_abs L hL k n t ht]
  revert hWl
  generalize L (((hermite (2 * k)).map (Int.castRingHom ℝ)) ^ (n + 2)) = W
  intro hWl
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = k * (n + 2) := ⟨_, rfl⟩
  rw [← hNdef] at hWl ⊢
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt ((2 * k).factorial : ℝ) := ⟨_, rfl⟩
  rw [← hsdef]
  have hs0 : 0 < s := by rw [hsdef]; exact Real.sqrt_pos.mpr (by positivity)
  have hs1 : s ≠ 0 := hs0.ne'
  have hNf : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hf1 : (N.factorial : ℝ) ≠ 0 := hNf.ne'
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hkN : k ≤ N := by
    rw [hNdef]
    exact Nat.le_mul_of_pos_right k (by omega)
  have hfac : (N.factorial : ℝ) ≤ ((N - k).factorial : ℝ) * (N : ℝ) ^ k := by
    have h : N.factorial ≤ (N - k).factorial * N ^ k := by
      rw [← Nat.factorial_mul_descFactorial hkN]
      exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow N k)
    exact_mod_cast h
  have e2 : (2 : ℝ) ^ N = 2 ^ k * 2 ^ (N - k) := by
    rw [← pow_add]
    congr 1
    omega
  have eN : (N : ℝ) ^ k = (k : ℝ) ^ k * ((n : ℝ) + 2) ^ k := by
    rw [hNdef]
    push_cast
    rw [mul_pow]
  have h1 : (2 : ℝ) ^ N * (((n : ℝ) + 1) * (N.factorial : ℝ)) ≤
      2 ^ k * (k : ℝ) ^ k * ((n : ℝ) + 2) ^ (k + 1) * W := by
    calc (2 : ℝ) ^ N * (((n : ℝ) + 1) * (N.factorial : ℝ))
        ≤ 2 ^ N * (((n : ℝ) + 2) * (((N - k).factorial : ℝ) * (N : ℝ) ^ k)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (by linarith) hfac (by positivity) (by positivity)
      _ = 2 ^ k * (k : ℝ) ^ k * ((n : ℝ) + 2) ^ (k + 1) * gL k N := by
          rw [e2, eN]
          unfold gL
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hWl (by positivity)
  have hq : 0 ≤ t ^ (n + 2) / s ^ (n + 2) := div_nonneg (pow_nonneg ht _) (by positivity)
  have e3 : (2 ^ k * t / s) ^ (n + 2) = 2 ^ N * (t ^ (n + 2) / s ^ (n + 2)) := by
    rw [div_pow, mul_pow, ← pow_mul, ← hNdef]
    ring
  have e4 : 2 ^ k * (k : ℝ) ^ k * ((n : ℝ) + 2) ^ (k + 1) *
      (W * t ^ (n + 2) / (((n : ℝ) + 1) * s ^ (n + 2) * (N.factorial : ℝ))) =
      (2 ^ k * (k : ℝ) ^ k * ((n : ℝ) + 2) ^ (k + 1) * W) * (t ^ (n + 2) / s ^ (n + 2)) /
        (((n : ℝ) + 1) * (N.factorial : ℝ)) := by
    field_simp
  rw [e3, e4, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h1 hq]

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

/-- Outside the radius of convergence the series diverges. -/
lemma outside (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : 0 ≤ t)
    (htR : Real.sqrt ((2 * k).factorial : ℝ) / 2 ^ k < t) :
    ¬ Summable (fun n => OMA.S_mo_507347.term k n t) := by
  intro hs
  obtain ⟨L, hL⟩ := OMA.R_mo_507347_R1_H2_R1.exists_L
  have hs0 : 0 < Real.sqrt ((2 * k).factorial : ℝ) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = 2 ^ k * t / Real.sqrt ((2 * k).factorial : ℝ) := ⟨_, rfl⟩
  have hx : 1 < x := by
    rw [hxdef, lt_div_iff₀ hs0, one_mul]
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).mp htR
    linarith
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 2 ^ k * (k : ℝ) ^ k := ⟨_, rfl⟩
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hC0 : 0 < C := by
    rw [hCdef]
    exact mul_pos (by positivity) (pow_pos hkr k)
  have hge : ∀ n : ℕ, x ^ (n + 2) ≤
      C * ((n : ℝ) + 2) ^ (k + 1) * |OMA.S_mo_507347.term k n t| := by
    intro n
    rw [hxdef, hCdef]
    exact term_ge L hL k n hk t ht
  have habs0 : Tendsto (fun n => |OMA.S_mo_507347.term k n t|) atTop (𝓝 0) := by
    simpa using hs.tendsto_atTop_zero.abs
  have hu := tendsto_pow_const_div_const_pow_of_one_lt (k + 1) hx
  have hu2 := (tendsto_add_atTop_iff_nat 2).mpr hu
  have hev1 : ∀ᶠ n in atTop, |OMA.S_mo_507347.term k n t| < 1 :=
    habs0.eventually (gt_mem_nhds one_pos)
  have hev2 : ∀ᶠ n : ℕ in atTop, ((n + 2 : ℕ) : ℝ) ^ (k + 1) / x ^ (n + 2) < 1 / C :=
    hu2.eventually (gt_mem_nhds (one_div_pos.mpr hC0))
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  have hxp : 0 < x ^ (n + 2) := pow_pos (by linarith) _
  rw [div_lt_div_iff₀ hxp hC0] at hn2
  push_cast at hn2
  have hpos : 0 < ((n : ℝ) + 2) ^ (k + 1) := by positivity
  nlinarith [mul_lt_mul_of_pos_left hn1 (mul_pos hC0 hpos), hge n]

end OMA.P_mo_507347_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_507347_R1_H2_R1.H1 := by
  intro k hk t htT hs
  have ht : 0 ≤ t := le_trans (by positivity) htT
  rcases le_or_gt t (Real.sqrt ((2 * k).factorial : ℝ) / 2 ^ k) with htR | htR
  · exact OMA.P_mo_507347_R1_H2_R1_H1.inside k hk t ht htR hs
  · exact absurd hs (OMA.P_mo_507347_R1_H2_R1_H1.outside k (by omega) t ht htR)
