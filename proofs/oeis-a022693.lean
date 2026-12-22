import OMAStatements.S_oeis_a022693

open PowerSeries Finset

open scoped PowerSeries.WithPiTopology

def w (i c : ℕ) : ℤ := (-1 : ℤ) ^ c * (i : ℤ) ^ c

noncomputable def G {R : Type*} [CommSemiring R] [TopologicalSpace R] (f : ℕ → ℕ → R) (k : ℕ) : R⟦X⟧ :=
  1 + ∑' j : ℕ, f (k + 1) (j + 1) • (X : R⟦X⟧) ^ ((k + 1) * (j + 1))

theorem cF (k n : ℕ) : coeff n (G w k) = if (k + 1) ∣ n then w (k + 1) (n / (k + 1)) else 0 := by
  rw [G, map_add, (Nat.Partition.summable_genFun_term w k).map_tsum _
    (WithPiTopology.continuous_coeff _ _)]
  simp only [coeff_smul, coeff_X_pow, coeff_one, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [w]
  by_cases hd : (k + 1) ∣ n
  · obtain ⟨_ | s, rfl⟩ := hd
    · simp at hn
    rw [tsum_eq_single s] <;> simp +contextual [hn, eq_comm]
  · simp [hd, hn, show ∀ j, n ≠ (k + 1) * (j + 1) from fun j h => hd ⟨_, h⟩]

theorem inv (k : ℕ) : (1 + C ((k + 1 : ℕ) : ℤ) * X ^ (k + 1)) * G w k = 1 := by
  ext n
  rw [add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_one, cF, cF]
  by_cases h : k + 1 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp [Nat.add_div_right, w, pow_succ]
    split_ifs <;> ring
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [w]
    simp [h, hn, show ¬(k + 1) ∣ n from fun h' => h (Nat.le_of_dvd (by omega) h')]

theorem uniq (P : ℕ → PowerSeries ℤ) (hP : ∀ N, coeff 0 (P N) = 1) (f g : PowerSeries ℤ)
    (hf : ∀ N, coeff N (P N * f) = if N = 0 then 1 else 0)
    (hg : ∀ N, coeff N (P N * g) = if N = 0 then 1 else 0) (n : ℕ) : coeff n f = coeff n g := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have h := (hf n).trans (hg n).symm
  rw [coeff_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ', sum_range_succ',
    sum_congr rfl fun k hk => by rw [ih (n - (k + 1)) (by simp at hk; omega)]] at h
  simpa [hP] using h

theorem icc (N : ℕ) : ∏ m ∈ Icc 1 N, (1 + C (m : ℤ) * X ^ m : PowerSeries ℤ) =
    ∏ k ∈ range N, (1 + C ((k + 1 : ℕ) : ℤ) * X ^ (k + 1)) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [prod_Icc_succ_top (by omega), ih, prod_range_succ]

theorem hG (N : ℕ) : coeff N ((∏ m ∈ Icc 1 N, (1 + C (m : ℤ) * X ^ m : PowerSeries ℤ)) *
    Nat.Partition.genFun w) = if N = 0 then 1 else 0 := by
  have hlim : ∀ d, ∀ᶠ M in Filter.atTop,
      coeff d (∏ k ∈ range M, G w k) = coeff d (Nat.Partition.genFun w) := fun d => by
    have := ((WithPiTopology.tendsto_iff_coeff_tendsto ℤ _ _ _).1
      (Nat.Partition.hasProd_genFun w) d).comp Filter.tendsto_finset_range
    rwa [nhds_discrete, Filter.tendsto_pure] at this
  obtain ⟨M, hM, hNM⟩ := ((Filter.eventually_all.2 fun i : Fin (N + 1) => hlim i).and
    (Filter.eventually_ge_atTop N)).exists
  have hd : X ^ (N + 1) ∣ ∏ k ∈ Ico N M, G w k - 1 := by
    refine prod_induction _ (fun a => X ^ (N + 1) ∣ a - 1)
      (fun a b ha hb => ?_) (by simp) fun k hk => X_pow_dvd_iff.2 fun m hm => ?_
    · convert dvd_add (dvd_mul_of_dvd_right hb a) ha using 1; ring
    rw [map_sub, cF, coeff_one]
    rcases eq_or_ne m 0 with rfl | h0
    · simp [w]
    rw [if_neg, if_neg h0, sub_zero]
    exact fun h => by have := Nat.le_of_dvd (by omega) h; simp at hk; omega
  have e : ∀ A, coeff N (A * Nat.Partition.genFun w) = coeff N (A * ∏ k ∈ range M, G w k) :=
    fun A => by
      rw [coeff_mul, coeff_mul]
      exact sum_congr rfl fun p hp => by rw [hM ⟨p.2, by have := mem_antidiagonal.1 hp; omega⟩]
  rw [e, icc,
    ← prod_range_mul_prod_Ico (G w) hNM, ← mul_assoc, ← prod_mul_distrib,
    prod_eq_one fun k _ => inv k, one_mul]
  have := X_pow_dvd_iff.1 hd N (by omega)
  rwa [map_sub, coeff_one, sub_eq_zero] at this

theorem OMA.solution : type_of% @OMA.S_oeis_a022693.main := by
  intro f hf n
  rw [uniq _ (fun N => by rw [icc]; simp [coeff_zero_eq_constantCoeff_apply]) f _ hf hG n,
    Nat.Partition.coeff_genFun]
  refine sum_congr rfl fun p _ => ?_
  simp_rw [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply, w]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, Multiset.toFinset_sum_count_eq,
    prod_multiset_count p.parts]
  push_cast
  rfl
