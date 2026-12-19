import OMAReductions.R_oeis_a047873_R1

open OMA.S_oeis_a047873

-- Step oeis-a047873.R1.H1: hypothesis H1 of reduction oeis-a047873.R1
-- Credit: @sdphadke
-- H1 := ∀ n : ℕ, 2 ≤ n →     lb n = (t (t n - t (n / 3)) + (n - n / 3 - 1)) / (n - n / 3)
-- The Honaker lower bound lb n = max_{r=1..n-1} ⌈t(t n - t (r-1))/(n-r+1)⌉
-- is maximized at r - 1 = n / 3. Key identity: with u = n - m, v = n + m + 1,
-- 8 * t (t n - t m) = u * v * (u * v + 2), so the m-th term is ⌈v(u v + 2)/8⌉,
-- and v(u v + 2) is maximized at m = n / 3 (its real relaxation
-- (n+m+1)^2 (n-m) has derivative zero at m = (n-1)/3).
-- Proof verified in scratch with inlined defs (kernel-clean, standard axioms);
-- official oma.sh check awaits the R-module build (same bottleneck as Erdos1065).

lemma t_mono {m n : ℕ} (h : m ≤ n) : t m ≤ t n := by
  unfold t
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

-- Core maximizer inequality: g(m) = (n+m+1) * ((n-m)*(n+m+1) + 2) is
-- maximized at m = n / 3. Proved over ℤ by the factorization
-- g(k) - g(m) = (k-m) * B(m), with B decreasing in m, B(k-1) > 0, B(k+1) ≤ 0.
theorem a047873_core_int (N M K R : ℤ) (hN : N = 3 * K + R) (hR0 : 0 ≤ R) (hR3 : R < 3)
    (hM0 : 0 ≤ M) (hMN : M < N) :
    (N + M + 1) * ((N - M) * (N + M + 1) + 2) ≤
      (N + K + 1) * ((N - K) * (N + K + 1) + 2) := by
  have hK0 : (0:ℤ) ≤ K := by omega
  set A : ℤ := N + 1 with hA
  set B : ℤ → ℤ := fun X => (A ^ 2 - 2 * A + 2) - (A + 1) * (K + X)
    - (K ^ 2 + K * X + X ^ 2) with hB
  have hD : (N + K + 1) * ((N - K) * (N + K + 1) + 2)
      - (N + M + 1) * ((N - M) * (N + M + 1) + 2) = (K - M) * B M := by
    simp only [hB, hA]; ring
  rcases lt_trichotomy M K with hlt | heq | hgt
  · have hBexpr : B M = B (K - 1) + (K - 1 - M) * (A + 2 * K + M) := by
      simp only [hB, hA]; ring
    have hBK1 : (0:ℤ) ≤ B (K - 1) := by
      have hval : B (K - 1) = 4 * K * R + 2 * K + R ^ 2 + R + 2 := by
        simp only [hB, hA]; rw [hN]; ring
      rw [hval]
      nlinarith [mul_nonneg hK0 hR0]
    have hBnn : (0:ℤ) ≤ B M := by
      rw [hBexpr]
      have h1 : (0:ℤ) ≤ (K - 1 - M) * (A + 2 * K + M) :=
        mul_nonneg (by omega) (by omega)
      linarith
    have hKM : (0:ℤ) ≤ K - M := by omega
    have hprod : (0:ℤ) ≤ (K - M) * B M := mul_nonneg hKM hBnn
    linarith
  · subst heq; simp
  · have hBexpr : B M = B (K + 1) - (M - K - 1) * (A + 2 * K + M + 2) := by
      simp only [hB, hA]; ring
    have hBK1 : B (K + 1) ≤ 0 := by
      have hval : B (K + 1) = 4 * K * R - 10 * K + R ^ 2 - R - 2 := by
        simp only [hB, hA]; rw [hN]; ring
      rw [hval]
      have hR : R = 0 ∨ R = 1 ∨ R = 2 := by omega
      rcases hR with rfl | rfl | rfl <;> nlinarith
    have hBnp : B M ≤ 0 := by
      rw [hBexpr]
      have h1 : (0:ℤ) ≤ (M - K - 1) * (A + 2 * K + M + 2) :=
        mul_nonneg (by omega) (by omega)
      linarith
    have hKM : K - M ≤ 0 := by omega
    have hprod : (0:ℤ) ≤ (K - M) * B M := mul_nonneg_of_nonpos_of_nonpos hKM hBnp
    linarith

theorem a047873_core (n m : ℕ) (hm : m < n) :
    (n + m + 1) * ((n - m) * (n + m + 1) + 2) ≤
      (n + n / 3 + 1) * ((n - n / 3) * (n + n / 3 + 1) + 2) := by
  have hmn : m ≤ n := le_of_lt hm
  have hkn : n / 3 ≤ n := Nat.div_le_self n 3
  have hN : (n : ℤ) = 3 * ((n / 3 : ℕ) : ℤ) + ((n % 3 : ℕ) : ℤ) := by omega
  have hR0 : (0:ℤ) ≤ ((n % 3 : ℕ) : ℤ) := by positivity
  have hR3 : ((n % 3 : ℕ) : ℤ) < 3 := by
    exact_mod_cast Nat.mod_lt n (by norm_num)
  have hM0 : (0:ℤ) ≤ (m : ℤ) := by positivity
  have hMN : (m : ℤ) < (n : ℤ) := by exact_mod_cast hm
  exact_mod_cast a047873_core_int (n : ℤ) (m : ℤ) ((n / 3 : ℕ) : ℤ)
    ((n % 3 : ℕ) : ℤ) hN hR0 hR3 hM0 hMN

lemma two_mul_sub (n m : ℕ) (h : m ≤ n) :
    2 * (t n - t m) = (n - m) * (n + m + 1) := by
  have hle : t m ≤ t n := t_mono h
  have h1 := OMA.R_oeis_a047873_R1.double_tri n
  have h2 := OMA.R_oeis_a047873_R1.double_tri m
  zify [hle, h]
  have h1z : (2 : ℤ) * (t n : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast h1
  have h2z : (2 : ℤ) * (t m : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by exact_mod_cast h2
  linear_combination h1z - h2z

lemma eight_t (n m : ℕ) (h : m ≤ n) :
    8 * t (t n - t m)
      = (n - m) * (n + m + 1) * ((n - m) * (n + m + 1) + 2) := by
  have h2w := two_mul_sub n m h
  have h3 := OMA.R_oeis_a047873_R1.double_tri (t n - t m)
  calc 8 * t (t n - t m) = 4 * ((t n - t m) * ((t n - t m) + 1)) := by
        rw [← h3]; ring
    _ = (2 * (t n - t m)) * (2 * (t n - t m) + 2) := by ring
    _ = (n - m) * (n + m + 1) * ((n - m) * (n + m + 1) + 2) := by rw [h2w]

lemma term_le (n m : ℕ) (hmn : m ≤ n) (hm : m < n) :
    (t (t n - t m) + (n - m - 1)) / (n - m) ≤
      (t (t n - t (n / 3)) + (n - n / 3 - 1)) / (n - n / 3) := by
  set k := n / 3 with hk
  set C := (t (t n - t k) + (n - k - 1)) / (n - k) with hCdef
  have hk_le : k ≤ n := by omega
  have hu : 0 < n - m := by omega
  have hh : 0 < n - k := by omega
  rw [Nat.div_le_iff_le_mul_add_pred hu]
  have hA : t (t n - t m) ≤ (n - m) * C := by
    have hceil : t (t n - t k) ≤ (n - k) * C := by
      have hmod := Nat.div_add_mod (t (t n - t k) + (n - k - 1)) (n - k)
      rw [← hCdef] at hmod
      have hlt := Nat.mod_lt (t (t n - t k) + (n - k - 1)) hh
      omega
    have hcore : (n + m + 1) * ((n - m) * (n + m + 1) + 2) ≤
        (n + k + 1) * ((n - k) * (n + k + 1) + 2) := a047873_core n m hm
    have h8A := eight_t n m hmn
    have h8B := eight_t n k hk_le
    have hC8 : (n + k + 1) * ((n - k) * (n + k + 1) + 2) ≤ C * 8 := by
      have h1 : ((n + k + 1) * ((n - k) * (n + k + 1) + 2)) * (n - k)
          ≤ (C * 8) * (n - k) := by
        calc ((n + k + 1) * ((n - k) * (n + k + 1) + 2)) * (n - k)
            = (n - k) * ((n + k + 1) * ((n - k) * (n + k + 1) + 2)) := by ring
          _ = 8 * t (t n - t k) := by rw [h8B]; ring
          _ ≤ 8 * ((n - k) * C) := Nat.mul_le_mul_left 8 hceil
          _ = (C * 8) * (n - k) := by ring
      exact Nat.le_of_mul_le_mul_right h1 hh
    have hchain : 8 * t (t n - t m) ≤ 8 * ((n - m) * C) := by
      have e1 : 8 * t (t n - t m)
          = (n - m) * ((n + m + 1) * ((n - m) * (n + m + 1) + 2)) := by
        rw [h8A]; ring
      have e2 : (n - m) * ((n + m + 1) * ((n - m) * (n + m + 1) + 2)) ≤
          (n - m) * ((n + k + 1) * ((n - k) * (n + k + 1) + 2)) :=
        Nat.mul_le_mul_left _ hcore
      have e3 : (n - m) * ((n + k + 1) * ((n - k) * (n + k + 1) + 2)) ≤
          (n - m) * (C * 8) := Nat.mul_le_mul_left _ hC8
      have e4 : (n - m) * (C * 8) = 8 * ((n - m) * C) := by ring
      rw [e1]; exact le_trans (le_trans e2 e3) (le_of_eq e4)
    omega
  omega

theorem OMA.solution : OMA.R_oeis_a047873_R1.H1 := by
  intro n hn
  apply le_antisymm
  · unfold lb
    apply Finset.sup_le
    intro r hr
    rw [Finset.mem_Icc] at hr
    obtain ⟨hr1, hrn⟩ := hr
    have e1 : n - (r - 1) - 1 = n - r := by omega
    have e2 : n - (r - 1) = n - r + 1 := by omega
    rw [← e2, ← e1]
    exact term_le n (r - 1) (by omega) (by omega)
  · have hRHS : (t (t n - t (n / 3)) + (n - n / 3 - 1)) / (n - n / 3)
        = (t (t n - t (n / 3 + 1 - 1)) + (n - (n / 3 + 1))) / (n - (n / 3 + 1) + 1) := by
      have e1 : n / 3 + 1 - 1 = n / 3 := by omega
      have e2 : n - (n / 3 + 1) = n - n / 3 - 1 := by omega
      have e3 : n - (n / 3 + 1) + 1 = n - n / 3 := by omega
      rw [e1, e3, e2]
    rw [hRHS]
    unfold lb
    refine Finset.le_sup (s := Finset.Icc 1 (n - 1))
      (f := fun r => (t (t n - t (r - 1)) + (n - r)) / (n - r + 1))
      (b := n / 3 + 1) ?_
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
