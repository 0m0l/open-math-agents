import OMAStatements.S_mo_156496
import Mathlib

theorem NSQ156 {n : ℕ} (A : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ A) (x : EuclideanSpace ℝ (Fin n)) :
    ‖A.starProjection x‖ ^ 2 = ∑ j, (inner ℝ (b j : EuclideanSpace ℝ (Fin n)) x) ^ 2 := by
  rw [Submodule.starProjection_apply, ← Submodule.coe_norm, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [b.repr_apply_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, Real.norm_eq_abs, sq_abs]

theorem SUM156 {n : ℕ} (A : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∑ i : Fin n, ‖A.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 = (Module.finrank ℝ A : ℝ) := by
  let b := stdOrthonormalBasis ℝ A
  simp only [NSQ156 A b, EuclideanSpace.inner_single_right, one_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ j, ∑ i : Fin n, ((starRingEnd ℝ) ((b j : EuclideanSpace ℝ (Fin n)) i)) ^ 2 = 1 := by
    intro j
    have hn : ‖(b j : EuclideanSpace ℝ (Fin n))‖ = 1 := by
      rw [← Submodule.coe_norm]; exact b.orthonormal.1 j
    have := EuclideanSpace.norm_sq_eq (b j : EuclideanSpace ℝ (Fin n))
    rw [hn] at this
    simp only [Real.norm_eq_abs, sq_abs] at this
    simp only [starRingEnd_apply, star_trivial]
    linarith
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

def Good156 (k n : ℕ) : Prop :=
  ∃ A : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ A = k ∧
    ∀ i : Fin n, ‖A.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 = (k : ℝ) / n

theorem G0_156 (n : ℕ) : Good156 0 n :=
  ⟨⊥, finrank_bot _ _, fun i => by simp [Submodule.starProjection_bot]⟩

theorem Gn_156 (n : ℕ) (hn : 0 < n) : Good156 n n :=
  ⟨⊤, by simp [finrank_top], fun i => by
    rw [Submodule.starProjection_top]
    simp only [ContinuousLinearMap.id_apply, EuclideanSpace.norm_single, norm_one, one_pow]
    field_simp⟩

theorem Gc_156 (k n : ℕ) (hk : k ≤ n) (hn : 0 < n) (h : Good156 k n) : Good156 (n - k) n := by
  obtain ⟨A, hAk, hA⟩ := h
  refine ⟨Aᗮ, ?_, fun i => ?_⟩
  · have := Submodule.finrank_add_finrank_orthogonal A
    rw [finrank_euclideanSpace_fin, hAk] at this
    omega
  · have := Submodule.norm_sq_eq_add_norm_sq_starProjection (EuclideanSpace.single i (1 : ℝ)) A
    rw [hA i, EuclideanSpace.norm_single, norm_one, one_pow] at this
    rw [Nat.cast_sub hk]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    field_simp at this
    linarith

theorem Ge_156 (k m : ℕ) (hm : 0 < m) (h : Good156 k m) : Good156 k (m + k) := by
  classical
  obtain ⟨A', hA'k, hA'⟩ := h
  let b := (stdOrthonormalBasis ℝ A').reindex (finCongr hA'k)
  let u : Fin k → EuclideanSpace ℝ (Fin m) := fun j => (b j : EuclideanSpace ℝ (Fin m))
  have hu : ∀ j l, inner ℝ (u j) (u l) = if j = l then 1 else 0 := by
    intro j l
    simp only [u]
    rw [← Submodule.coe_inner, b.inner_eq_ite]
  set a : ℝ := (m : ℝ) / (m + k) with ha
  set β : ℝ := (k : ℝ) / (m + k) with hβ
  have hmk : (0 : ℝ) < m + k := by positivity
  have ha0 : 0 ≤ a := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hab : a + β = 1 := by rw [ha, hβ]; field_simp
  let w : Fin k → EuclideanSpace ℝ (Fin (m + k)) := fun j => WithLp.toLp 2
    (Fin.addCases (motive := fun _ => ℝ) (fun i1 => Real.sqrt a * u j i1)
      (fun i2 => if i2 = j then Real.sqrt β else 0))
  have hwl : ∀ j (i1 : Fin m), w j (Fin.castAdd k i1) = Real.sqrt a * u j i1 := by
    intro j i1; simp [w]
  have hwr : ∀ j (i2 : Fin k), w j (Fin.natAdd m i2) = if i2 = j then Real.sqrt β else 0 := by
    intro j i2; simp [w]
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro j l
    rw [PiLp.inner_apply, Fin.sum_univ_add]
    simp only [hwl, hwr, RCLike.inner_apply, conj_trivial]
    have e1 : ∑ i1 : Fin m, Real.sqrt a * u l i1 * (Real.sqrt a * u j i1)
        = a * inner ℝ (u j) (u l) := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i1 _ => ?_
      simp only [RCLike.inner_apply, conj_trivial]
      have := Real.mul_self_sqrt ha0
      linear_combination (u l i1 * u j i1) * this
    rw [e1, hu]
    by_cases hjl : j = l
    · subst hjl
      simp only [if_true, mul_one]
      rw [Finset.sum_eq_single j (fun i2 _ hi2 => by simp [hi2]) (by simp)]
      simp only [if_true]
      rw [Real.mul_self_sqrt hβ0, hab]
    · simp only [hjl, if_false, mul_zero, zero_add]
      refine Finset.sum_eq_zero fun i2 _ => ?_
      by_cases h1 : i2 = j
      · subst h1; simp [hjl]
      · simp [h1]
  let A := Submodule.span ℝ ((Finset.univ.image w : Finset _) : Set (EuclideanSpace ℝ (Fin (m + k))))
  let B := OrthonormalBasis.span hw Finset.univ
  refine ⟨A, ?_, fun i => ?_⟩
  · rw [Module.finrank_eq_card_basis B.toBasis]
    simp
  · rw [NSQ156 A B]
    have hB : ∀ j, (B j : EuclideanSpace ℝ (Fin (m + k))) = w j := fun j => OrthonormalBasis.span_apply hw _ j
    simp only [hB]
    rw [Finset.sum_coe_sort Finset.univ (fun j => (inner ℝ (w j) (EuclideanSpace.single i (1:ℝ))) ^ 2)]
    simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    induction i using Fin.addCases with
    | left i1 =>
      simp only [hwl, mul_pow, Real.sq_sqrt ha0, ← Finset.mul_sum]
      have h1 := hA' i1
      rw [NSQ156 A' b] at h1
      simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial] at h1
      simp only [u]
      rw [h1, ha]
      push_cast
      field_simp
    | right i2 =>
      simp only [hwr]
      rw [Finset.sum_eq_single i2 (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
      simp only [if_true]
      rw [Real.sq_sqrt hβ0, hβ]
      push_cast
      ring

theorem Gall_156 : ∀ n, 0 < n → ∀ k, k ≤ n → Good156 k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact G0_156 n
    rcases eq_or_lt_of_le hk with rfl | hkn
    · exact Gn_156 k hn
    by_cases h2 : 2 * k ≤ n
    · have := Ge_156 k (n - k) (by omega) (ih (n - k) (by omega) (by omega) k (by omega))
      rwa [Nat.sub_add_cancel hk] at this
    · have h1 := Ge_156 (n - k) k hk0 (ih k hkn hk0 (n - k) (by omega))
      rw [show k + (n - k) = n by omega] at h1
      have := Gc_156 (n - k) n (by omega) hn h1
      rwa [show n - (n - k) = k by omega] at this

open OMA.S_mo_156496 in
theorem MAIN156 : ∀ n k : ℕ, 0 < n → k ≤ n →
      (∀ A : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ A = k →
          ∑ i : Fin n, ‖A.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 = (k : ℝ) ∧
          Real.sqrt ((k : ℝ) / n) ≤ incoherence A ∧ incoherence A ≤ 1) ∧
      (∃ A : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ A = k ∧
          incoherence A = Real.sqrt ((k : ℝ) / n)) ∧
      (1 ≤ k → ∃ A : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ A = k ∧
          incoherence A = 1) := by
  intro n k hn hk
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hbdd : ∀ A : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      BddAbove (Set.range fun i : Fin n => ‖A.starProjection (EuclideanSpace.single i (1 : ℝ))‖) :=
    fun A => (Set.finite_range _).bddAbove
  have hle1 : ∀ A : Submodule ℝ (EuclideanSpace ℝ (Fin n)), incoherence A ≤ 1 := fun A =>
    ciSup_le fun i => (Submodule.norm_starProjection_apply_le _ _).trans (by simp [EuclideanSpace.norm_single])
  refine ⟨fun A hA => ⟨?_, ?_, hle1 A⟩, ?_, ?_⟩
  · rw [SUM156, hA]
  · have hsum := SUM156 A
    rw [hA] at hsum
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) Finset.univ_nonempty
      (f := fun _ => (k:ℝ)/n) (g := fun i => ‖A.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2)
      (by rw [hsum]; simp; field_simp; rfl)
    calc Real.sqrt (k/n) ≤ Real.sqrt (‖A.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2) :=
          Real.sqrt_le_sqrt hi
      _ = ‖A.starProjection (EuclideanSpace.single i (1 : ℝ))‖ := Real.sqrt_sq (norm_nonneg _)
      _ ≤ incoherence A := le_ciSup (hbdd A) i
  · obtain ⟨A, hA, hAi⟩ := Gall_156 n hn k hk
    refine ⟨A, hA, ?_⟩
    unfold incoherence
    have : ∀ i : Fin n, ‖A.starProjection (EuclideanSpace.single i (1 : ℝ))‖ = Real.sqrt (k / n) := by
      intro i; rw [← hAi i, Real.sqrt_sq (norm_nonneg _)]
    simp only [this, ciSup_const]
  · intro hk1
    let v : Fin k → EuclideanSpace ℝ (Fin n) := fun j => EuclideanSpace.single (Fin.castLE hk j) 1
    have hv : Orthonormal ℝ v := (EuclideanSpace.orthonormal_single).comp _ (Fin.castLE_injective hk)
    refine ⟨Submodule.span ℝ (Set.range v), by rw [finrank_span_eq_card hv.linearIndependent]; simp, ?_⟩
    apply le_antisymm (hle1 _)
    have hmem : EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1:ℝ) ∈ Submodule.span ℝ (Set.range v) :=
      Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
    refine le_trans ?_ (le_ciSup (hbdd _) ⟨0, hn⟩)
    rw [(Submodule.starProjection_eq_self_iff).2 hmem]
    simp [EuclideanSpace.norm_single]
theorem OMA.solution : type_of% @OMA.S_mo_156496.main := by
  exact MAIN156
