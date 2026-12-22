import OMAStatements.S_mo_141318
import Mathlib.Algebra.Polynomial.Roots

namespace OMA.S_mo_141318.Helper

private lemma part1 :
    ∀ (r s : ℕ), s < r → ∀ (B : Fin s → Fin r → ℤ),
      ∃ α : Fin r → ℤ, (∃ i : Fin r, α i ≠ 0) ∧ ∀ j : Fin s, intDot α (B j) = 0 := by
  intro r s hsr B
  induction s generalizing r with
  | zero =>
    exact ⟨fun i => if i.1 = 0 then 1 else 0, ⟨⟨0, hsr⟩, by simp⟩, fun j => j.elim0⟩
  | succ s ih =>
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hsr' : s < r' := by omega
    by_cases h0 : ∃ j₀ : Fin (s + 1), B j₀ 0 ≠ 0
    · obtain ⟨j₀, hc⟩ := h0
      let c : ℤ := B j₀ 0
      let B' : Fin s → Fin r' → ℤ := fun k i =>
        c * B (j₀.succAbove k) i.succ - B (j₀.succAbove k) 0 * B j₀ i.succ
      obtain ⟨β, ⟨i₀, hβ⟩, hdot⟩ := ih r' hsr' B'
      let α : Fin (r' + 1) → ℤ :=
        Fin.cons (- ∑ i : Fin r', β i * B j₀ i.succ) (fun i => c * β i)
      refine ⟨α, ⟨i₀.succ, by simp [α, c, mul_ne_zero hc hβ]⟩, ?_⟩
      intro j
      rcases eq_or_ne j j₀ with rfl | hj
      · simp only [intDot, Fin.sum_univ_succ, α, Fin.cons_zero, Fin.cons_succ]
        have hsum : (∑ i : Fin r', c * β i * B j i.succ) =
            c * ∑ i : Fin r', β i * B j i.succ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hsum]
        change (- ∑ i : Fin r', β i * B j i.succ) * c +
          c * ∑ i : Fin r', β i * B j i.succ = 0
        ring
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp only [intDot, Fin.sum_univ_succ, α, Fin.cons_zero, Fin.cons_succ]
        have hsum : (- ∑ i : Fin r', β i * B j₀ i.succ) * B (j₀.succAbove k) 0 =
            ∑ i : Fin r', -(β i * B j₀ i.succ * B (j₀.succAbove k) 0) := by
          rw [neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
        rw [hsum, ← Finset.sum_add_distrib, ← hdot k]
        exact Finset.sum_congr rfl fun i _ => by
          simp only [B', c]
          ring
    · push Not at h0
      refine ⟨fun i => if i.1 = 0 then 1 else 0, ⟨0, by simp⟩, ?_⟩
      intro j
      simp only [intDot, Fin.sum_univ_succ, Fin.val_zero, ↓reduceIte, one_mul, Fin.val_succ,
        Nat.succ_ne_zero, zero_mul, Finset.sum_const_zero, add_zero]
      exact h0 j

private lemma part2 :
    ∀ (r m : ℕ), 0 < r → ∀ (A : Fin m → Fin r → ℤ),
      (∀ k : Fin m, ∃ i : Fin r, A k i ≠ 0) →
      ∃ v : Fin r → ℤ, IsPrimitiveVec v ∧ ∀ k : Fin m, intDot (A k) v ≠ 0 := by
  intro r m hr A hA
  let P : Fin m → Polynomial ℤ := fun k =>
    ∑ i : Fin r, Polynomial.C (A k i) * Polynomial.X ^ i.1
  have hPne : ∀ k : Fin m, P k ≠ 0 := by
    intro k h0
    obtain ⟨i, hi⟩ := hA k
    have hc : (P k).coeff i.1 = A k i := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm)
        simp [hne]
      · simp
    rw [h0, Polynomial.coeff_zero] at hc
    exact hi hc.symm
  let bad : Finset ℤ := Finset.univ.biUnion fun k => (P k).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨fun i => t ^ i.1, ?_, ?_⟩
  · refine ⟨fun i => if i.1 = 0 then 1 else 0, ?_⟩
    simp only [intDot]
    rw [Finset.sum_eq_single ⟨0, hr⟩]
    · simp
    · intro i _ hi
      have hne : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      simp [hne]
    · simp
  · intro k hk
    have hev : (P k).eval t = intDot (A k) (fun i => t ^ i.1) := by
      simp [P, intDot, Polynomial.eval_finsetSum]
    have hroot : t ∈ (P k).roots :=
      (Polynomial.mem_roots (hPne k)).mpr (by rw [Polynomial.IsRoot, hev, hk])
    exact ht (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Multiset.mem_toFinset.mpr hroot⟩)

private lemma dot_matrix {r : ℕ} (α : Fin r → ℤ) (M : Fin r → Fin r → ℤ)
    (v : Fin r → ℤ) :
    intDot (fun j => ∑ i : Fin r, α i * M i j) v = intDot α (intMatMulVec M v) := by
  simp only [intDot, intMatMulVec]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma part3 :
    ∀ (G : Type) [Group G] (H : Subgroup G) (r s m : ℕ), s < r →
      ∀ (T : MaximalTorusParam G r)
        (B : Fin s → Fin r → ℤ)
        (W : Fin m → Fin r → Fin r → ℤ),
        (∀ k : Fin m, IsUnimodular (W k)) →
        (∀ (v : Fin r → ℤ) (g : G),
          (∀ t : ℝ, g⁻¹ * circleSubgroup T v t * g ∈ H) →
          ∃ k : Fin m, InRationalSpan B (intMatMulVec (W k) v)) →
        ∃ v : Fin r → ℤ,
          IsPrimitiveVec v ∧
          IsFaithfulCircleAction (circleSubgroup T v) ∧
          (∀ d : (G ⧸ H) → (G ⧸ H) → ℝ, IsGInvariantMetric H d →
            ∀ (t : ℝ) (x y : G ⧸ H),
              d (circleSubgroup T v t • x) (circleSubgroup T v t • y) = d x y) ∧
          HasNoFixedPoint H (circleSubgroup T v) := by
  intro G _ H r s m hsr T B W hW hfix
  obtain ⟨α, ⟨i₀, hα⟩, hαB⟩ := part1 r s hsr B
  let A : Fin m → Fin r → ℤ := fun k j => ∑ i : Fin r, α i * W k i j
  have hdot (k : Fin m) (v : Fin r → ℤ) :
      intDot (A k) v = intDot α (intMatMulVec (W k) v) := dot_matrix α (W k) v
  have hAne : ∀ k : Fin m, ∃ j : Fin r, A k j ≠ 0 := by
    intro k
    obtain ⟨N, _, hWN⟩ := hW k
    let e : Fin r → ℤ := fun i => if i = i₀ then 1 else 0
    have he : intDot α e = α i₀ := by
      simp only [intDot, e]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    by_contra hzero
    push Not at hzero
    have h := hdot k (intMatMulVec N e)
    rw [hWN e, he] at h
    exact hα (by simpa [intDot, hzero] using h.symm)
  obtain ⟨v, hv_prim, hv_avoid⟩ := part2 r m (by omega) A hAne
  refine ⟨v, hv_prim, ?_, ?_, ?_⟩
  · constructor
    · intro s₁ s₂
      simp only [circleSubgroup]
      have hadd : (fun i => (s₁ + s₂) * (v i : ℝ)) =
          (fun i => s₁ * (v i : ℝ)) + (fun i => s₂ * (v i : ℝ)) := by
        ext i
        simp [add_mul]
      rw [hadd, T.map_add]
    · intro t
      rw [circleSubgroup, T.ker_eq_int]
      constructor
      · intro ht
        choose z hz using ht
        obtain ⟨u, hu⟩ := hv_prim
        refine ⟨∑ i : Fin r, u i * z i, ?_⟩
        have hu' : (∑ i : Fin r, (u i : ℝ) * (v i : ℝ)) = 1 := by
          simpa [intDot] using congrArg (Int.cast (R := ℝ)) hu
        calc
          t = t * ∑ i : Fin r, (u i : ℝ) * (v i : ℝ) := by rw [hu', mul_one]
          _ = ∑ i : Fin r, (u i : ℝ) * (t * (v i : ℝ)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i : Fin r, (u i : ℝ) * (z i : ℝ) := by
            exact Finset.sum_congr rfl fun i _ => by rw [hz i]
          _ = ((∑ i : Fin r, u i * z i : ℤ) : ℝ) := by push_cast; rfl
      · rintro ⟨z, rfl⟩ i
        exact ⟨z * v i, by push_cast; rfl⟩
  · intro d hd t x y
    exact hd (circleSubgroup T v t) x y
  · intro x
    by_contra hno
    push Not at hno
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hmem : ∀ t : ℝ, g⁻¹ * circleSubgroup T v t * g ∈ H := by
      intro t
      have ht : (g : G ⧸ H) = (↑(circleSubgroup T v t * g) : G ⧸ H) := (hno t).symm
      simpa only [mul_assoc] using QuotientGroup.eq.mp ht
    obtain ⟨k, d, c, hd, hspan⟩ := hfix v g hmem
    have h0 : d * intDot (A k) v = 0 := by
      rw [hdot, intDot, Finset.mul_sum]
      calc
        ∑ i : Fin r, d * (α i * intMatMulVec (W k) v i)
            = ∑ i : Fin r, α i * (d * intMatMulVec (W k) v i) := by
              exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin r, α i * ∑ j : Fin s, c j * B j i := by
              exact Finset.sum_congr rfl fun i _ => by rw [hspan i]
        _ = ∑ j : Fin s, c j * intDot α (B j) := by
              simp only [intDot]
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by simp [hαB]
    exact hv_avoid k ((mul_eq_zero.mp h0).resolve_left hd)

private def pairIndex (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; omega⟩
  invFun i := (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
  left_inv p := by
    have := p.2.2
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv i := Fin.ext (by dsimp; omega)

private lemma pair_cover {n : ℕ} (i : Fin (2 * n)) :
    ∃ k : Fin n, i = pairIndex n (k, 0) ∨ i = pairIndex n (k, 1) := by
  obtain ⟨⟨k, j⟩, rfl⟩ := (pairIndex n).surjective i
  have hj : j = 0 ∨ j = 1 := by
    have h := j.isLt
    rcases (show j.val = 0 ∨ j.val = 1 by omega) with h₀ | h₁
    · exact Or.inl (Fin.ext h₀)
    · exact Or.inr (Fin.ext h₁)
  rcases hj with rfl | rfl
  · exact ⟨k, Or.inl rfl⟩
  · exact ⟨k, Or.inr rfl⟩

private lemma sum_pairs (n : ℕ) (f : Fin (2 * n) → ℝ) :
    (∑ i, f i) = ∑ k : Fin n, (f (pairIndex n (k, 0)) + f (pairIndex n (k, 1))) := by
  rw [← (pairIndex n).sum_comp f, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]

private lemma rotate_even {n : ℕ} (t : ℝ) (x : Fin (2 * n) → ℝ) (k : Fin n) :
    hopfRotation n t x (pairIndex n (k, 0)) =
      Real.cos (2 * Real.pi * t) * x (pairIndex n (k, 0)) -
      Real.sin (2 * Real.pi * t) * x (pairIndex n (k, 1)) := by
  have hp : (pairIndex n (k, 0)).val % 2 = 0 := by
    change (2 * k.val + 0) % 2 = 0
    omega
  rw [hopfRotation, dif_pos hp]
  rfl

private lemma rotate_odd {n : ℕ} (t : ℝ) (x : Fin (2 * n) → ℝ) (k : Fin n) :
    hopfRotation n t x (pairIndex n (k, 1)) =
      Real.sin (2 * Real.pi * t) * x (pairIndex n (k, 0)) +
      Real.cos (2 * Real.pi * t) * x (pairIndex n (k, 1)) := by
  have hp : (pairIndex n (k, 1)).val % 2 ≠ 0 := by
    change (2 * k.val + 1) % 2 ≠ 0
    omega
  have hidx : (⟨(pairIndex n (k, 1)).val - 1, by
      have := (pairIndex n (k, 1)).isLt
      omega⟩ : Fin (2 * n)) = pairIndex n (k, 0) := by
    apply Fin.ext
    change 2 * k.val + 1 - 1 = 2 * k.val + 0
    omega
  rw [hopfRotation, dif_neg hp, hidx]

private lemma hopf_norm_sq (n : ℕ) (t : ℝ) (x : Fin (2 * n) → ℝ) :
    (∑ i : Fin (2 * n), (hopfRotation n t x i) ^ 2) = ∑ i : Fin (2 * n), (x i) ^ 2 := by
  simp only [sum_pairs n, rotate_even, rotate_odd]
  refine Finset.sum_congr rfl fun k _ => ?_
  let a := x (pairIndex n (k, 0))
  let b := x (pairIndex n (k, 1))
  let θ := 2 * Real.pi * t
  change (Real.cos θ * a - Real.sin θ * b) ^ 2 +
    (Real.sin θ * a + Real.cos θ * b) ^ 2 = a ^ 2 + b ^ 2
  calc
    _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (a ^ 2 + b ^ 2) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq, one_mul]

private lemma part4 :
    ∀ (n : ℕ), 0 < n →
      (∀ (t : ℝ) (x y : Fin (2 * n) → ℝ),
        euclidDistSq (hopfRotation n t x) (hopfRotation n t y) = euclidDistSq x y) ∧
      (∀ (t : ℝ) (x : Fin (2 * n) → ℝ),
        (∑ i : Fin (2 * n), (hopfRotation n t x i) ^ 2) = ∑ i : Fin (2 * n), (x i) ^ 2) ∧
      (∀ (x : Fin (2 * n) → ℝ), hopfRotation n 0 x = x) ∧
      (∀ (s t : ℝ) (x : Fin (2 * n) → ℝ),
        hopfRotation n (s + t) x = hopfRotation n s (hopfRotation n t x)) ∧
      (∀ (t : ℝ) (x : Fin (2 * n) → ℝ),
        hopfRotation n (t + 1) x = hopfRotation n t x) ∧
      (∀ (x : Fin (2 * n) → ℝ) (t : ℝ),
        (∑ i : Fin (2 * n), (x i) ^ 2 = 1) →
        hopfRotation n t x = x →
        ∃ z : ℤ, t = (z : ℝ)) := by
  intro n _
  refine ⟨?_, hopf_norm_sq n, ?_, ?_, ?_, ?_⟩
  · intro t x y
    have hdiff (i : Fin (2 * n)) :
        hopfRotation n t x i - hopfRotation n t y i = hopfRotation n t (x - y) i := by
      simp only [hopfRotation]
      split_ifs <;> simp only [Pi.sub_apply] <;> ring
    simpa only [euclidDistSq, hdiff, Pi.sub_apply] using hopf_norm_sq n t (x - y)
  · intro x
    funext i
    unfold hopfRotation
    split_ifs <;> simp
  · intro s t x
    funext i
    have hangle : 2 * Real.pi * (s + t) = 2 * Real.pi * s + 2 * Real.pi * t := by ring
    obtain ⟨k, rfl | rfl⟩ := pair_cover i <;>
      simp only [rotate_even, rotate_odd, hangle, Real.cos_add, Real.sin_add] <;> ring
  · intro t x
    funext i
    have hangle : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
    simp only [hopfRotation, hangle, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro x t hnorm hfix
    have hne : ∃ i : Fin (2 * n), x i ≠ 0 := by
      by_contra hall
      push Not at hall
      simp [hall] at hnorm
    obtain ⟨i, hi⟩ := hne
    obtain ⟨k, hpair⟩ := pair_cover i
    let a := x (pairIndex n (k, 0))
    let b := x (pairIndex n (k, 1))
    let θ := 2 * Real.pi * t
    have hab : a ^ 2 + b ^ 2 ≠ 0 := by
      rcases hpair with rfl | rfl
      · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hi) (sq_nonneg b)).ne'
      · exact (add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hi)).ne'
    have h₀ : Real.cos θ * a - Real.sin θ * b = a := by
      simpa only [rotate_even] using congrFun hfix (pairIndex n (k, 0))
    have h₁ : Real.sin θ * a + Real.cos θ * b = b := by
      simpa only [rotate_odd] using congrFun hfix (pairIndex n (k, 1))
    have hc : Real.cos θ * (a ^ 2 + b ^ 2) = 1 * (a ^ 2 + b ^ 2) := by
      calc
        _ = (Real.cos θ * a - Real.sin θ * b) * a +
            (Real.sin θ * a + Real.cos θ * b) * b := by ring
        _ = _ := by rw [h₀, h₁]; ring
    obtain ⟨z, hz⟩ := (Real.cos_eq_one_iff θ).mp (mul_right_cancel₀ hab hc)
    refine ⟨z, mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_⟩
    exact hz.symm.trans (mul_comm _ _)

private lemma part5 :
    ∀ (n : ℕ) (freq : Fin n → ℤ),
      ∃ x : Fin (2 * n + 1) → ℝ,
        (∑ i : Fin (2 * n + 1), (x i) ^ 2 = 1) ∧
        ∀ t : ℝ, evenSphereRotation n freq t x = x := by
  intro n freq
  let x : Fin (2 * n + 1) → ℝ := fun i => if i.1 = 2 * n then 1 else 0
  refine ⟨x, ?_, ?_⟩
  · rw [Finset.sum_eq_single ⟨2 * n, by omega⟩]
    · simp [x]
    · intro i _ hi
      have hne : i.1 ≠ 2 * n := fun h => hi (Fin.ext h)
      simp [x, hne]
    · simp
  · intro t
    funext i
    unfold evenSphereRotation
    split_ifs with hlt heven
    · have h₀ : i.1 ≠ 2 * n := by omega
      have h₁ : i.1 + 1 ≠ 2 * n := by omega
      simp [x, h₀, h₁]
    · have h₀ : i.1 ≠ 2 * n := by omega
      have h₁ : i.1 - 1 ≠ 2 * n := by omega
      simp [x, h₀, h₁]
    · rfl

end OMA.S_mo_141318.Helper

theorem OMA.solution : type_of% @OMA.S_mo_141318.main :=
  ⟨OMA.S_mo_141318.Helper.part1,
   OMA.S_mo_141318.Helper.part2,
   OMA.S_mo_141318.Helper.part3,
   OMA.S_mo_141318.Helper.part4,
   OMA.S_mo_141318.Helper.part5⟩
