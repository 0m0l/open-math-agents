import OMAReductions.R_Erdos270_erdos_270_variants_monotone_R1_H2_R1

open Filter

private noncomputable def term (f : ℕ → ℕ) (i : ℕ) : ℝ :=
  ((i + 1).factorial : ℝ) / ((i + 1 + f (i + 1)).factorial : ℝ)

private noncomputable def potential (k i : ℕ) : ℝ :=
  ((i + 1).factorial : ℝ) / (((k - 1 : ℕ) : ℝ) * ((i + k).factorial : ℝ))

private theorem potential_nonneg (k i : ℕ) : 0 ≤ potential k i := by
  unfold potential
  positivity

private theorem factorial_step (k i : ℕ) (hk : 2 ≤ k) :
    potential k i - potential k (i + 1) =
      ((i + 1).factorial : ℝ) / ((i + 1 + k).factorial : ℝ) := by
  have hnum : ((i + 1 + 1).factorial : ℝ) =
      ((i : ℝ) + 2) * ((i + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast <;> ring
  have hden : ((i + 1 + k).factorial : ℝ) =
      ((i : ℝ) + k + 1) * ((i + k).factorial : ℝ) := by
    rw [show i + 1 + k = i + k + 1 by omega, Nat.factorial_succ]
    push_cast <;> ring
  unfold potential
  rw [hnum, hden, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hk' : (1 : ℝ) < k := by
    exact_mod_cast (show 1 < k by omega)
  have hk0 : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hk'.ne'
  have hi0 : (i : ℝ) + k + 1 ≠ 0 := by positivity
  have hfac0 : ((i + k).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hk0, hi0, hfac0] <;> ring

private theorem term_nonneg (f : ℕ → ℕ) (i : ℕ) : 0 ≤ term f i := by
  unfold term
  positivity

private theorem partial_bound {f : ℕ → ℕ} (hf : Monotone f) (n : ℕ)
    (hk : 2 ≤ f (n + 1)) (N : ℕ) :
    (∑ i ∈ Finset.range N, term f (n + i)) ≤ potential (f (n + 1)) n := by
  let k := f (n + 1)
  have step (i : ℕ) : term f (n + i) ≤
      potential k (n + i) - potential k (n + (i + 1)) := by
    rw [← Nat.add_assoc, factorial_step k (n + i) hk]
    have hle : ((n + i + 1 + k).factorial : ℝ) ≤
        ((n + i + 1 + f (n + i + 1)).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.add_le_add_left (hf (by omega)) _)
    unfold term
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle
  have hs (m : ℕ) : (∑ i ∈ Finset.range m, term f (n + i)) ≤
      potential k n - potential k (n + m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      linarith [step m]
  exact (hs N).trans (sub_le_self _ (potential_nonneg k (n + N)))

theorem OMA.solution : OMA.R_Erdos270_erdos_270_variants_monotone_R1_H2_R1.H1 := by
  intro f hf hdiv
  change Summable (term f) ∧ ∀ n : ℕ, 2 ≤ f (n + 1) →
    (∑' i, term f (n + i)) ≤ potential (f (n + 1)) n
  obtain ⟨n, hn⟩ := eventually_atTop.1 (tendsto_atTop.1 hdiv 2)
  refine ⟨?_, fun n hn => Real.tsum_le_of_sum_range_le
    (fun i => term_nonneg f (n + i)) (partial_bound hf n hn)⟩
  apply (summable_nat_add_iff n).1
  simpa only [Nat.add_comm] using
    (summable_of_sum_range_le (fun i => term_nonneg f (n + i))
      (partial_bound hf n (hn (n + 1) (Nat.le_succ n))))
