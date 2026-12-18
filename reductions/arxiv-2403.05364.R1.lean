import OMAStatements.S_arxiv_2403_05364
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Reduction of `arxiv-2403.05364` (Newman–Pavelka, Question 12)

Splits the Newman–Pavelka upper-bound conjecture for pure `d`-dimensional simplicial complexes
containing no triangulated `d`-sphere `S^d` (`d ≥ 2`) into two hypotheses:

* `H1`: the `d = 2` case (Brown–Erdős–Sós `O(n^{5/2})` theorem for `S²`-free 2-complexes,
  where `2 + 1 - (2 + 1) / (2^3 - 2) = 5 / 2`).
* `H2`: the `d ≥ 3` case (higher-dimensional Newman–Pavelka conjecture).

Also provides reusable simplicial-complex and sphere-embedding infrastructure:
* `isCompact_realization`: compactness of the geometric realization of any finite complex.
* `exists_homeomorph_sphere_of_continuous_bijection`: any continuous bijection from a
  geometric realization to `S^d` upgrades automatically to a homeomorphism.
* `bipyramid_contains_sphere`: if two distinct poles `u ≠ v` are both coned over every edge
  of an injective cycle `w : Fin (m + 3) → Fin n` disjoint from `{u, v}`, then the complex
  contains a subcomplex whose geometric realization is homeomorphic to `S²`.
-/

namespace OMA.R_arxiv_2403_05364_R1

open scoped BigOperators

/-- Compactness of the geometric realization of any finite simplicial complex. -/
lemma isCompact_realization {n : ℕ} (Y : Finset (Finset (Fin n))) :
    IsCompact {p : Fin n → ℝ | (∀ v, 0 ≤ p v) ∧ (∑ v, p v) = 1 ∧
      ∃ A ∈ Y, ∀ v ∉ A, p v = 0} := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {p : Fin n → ℝ | ∀ v, 0 ≤ p v} := by
      have : {p : Fin n → ℝ | ∀ v, 0 ≤ p v} = ⋂ v : Fin n, {p : Fin n → ℝ | 0 ≤ p v} := by
        ext p; simp
      rw [this]
      exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    have h2 : IsClosed {p : Fin n → ℝ | (∑ v, p v) = 1} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun v _ => continuous_apply v) continuous_const
    have h3 : IsClosed {p : Fin n → ℝ | ∃ A ∈ Y, ∀ v ∉ A, p v = 0} := by
      have : {p : Fin n → ℝ | ∃ A ∈ Y, ∀ v ∉ A, p v = 0} =
          ⋃ A ∈ (Y : Set (Finset (Fin n))),
            ⋂ v : Fin n, ⋂ (_ : v ∉ A), {p : Fin n → ℝ | p v = 0} := by
        ext p; simp
      rw [this]
      exact Y.finite_toSet.isClosed_biUnion fun A _ =>
        isClosed_iInter fun v => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply v) continuous_const
    have heq : {p : Fin n → ℝ | (∀ v, 0 ≤ p v) ∧ (∑ v, p v) = 1 ∧
        ∃ A ∈ Y, ∀ v ∉ A, p v = 0} =
        {p : Fin n → ℝ | ∀ v, 0 ≤ p v} ∩
          ({p : Fin n → ℝ | (∑ v, p v) = 1} ∩
            {p : Fin n → ℝ | ∃ A ∈ Y, ∀ v ∉ A, p v = 0}) := by
      ext p; simp
    rw [heq]
    exact h1.inter (h2.inter h3)
  · intro p hp v _
    exact ⟨hp.1 v, by
      have hle := Finset.single_le_sum (fun w _ => hp.1 w) (Finset.mem_univ v)
      linarith [hp.2.1]⟩

/-- Any continuous bijection from the geometric realization of a finite complex to the
unit `d`-sphere is a homeomorphism. -/
lemma exists_homeomorph_sphere_of_continuous_bijection {n d : ℕ}
    (Y : Finset (Finset (Fin n)))
    (f : ↥{p : Fin n → ℝ | (∀ v, 0 ≤ p v) ∧ (∑ v, p v) = 1 ∧ ∃ A ∈ Y, ∀ v ∉ A, p v = 0} →
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
    (hf_cont : Continuous f) (hf_bij : Function.Bijective f) :
    Nonempty (↥{p : Fin n → ℝ | (∀ v, 0 ≤ p v) ∧ (∑ v, p v) = 1 ∧ ∃ A ∈ Y, ∀ v ∉ A, p v = 0} ≃ₜ
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) := by
  have : CompactSpace
      ↥{p : Fin n → ℝ | (∀ v, 0 ≤ p v) ∧ (∑ v, p v) = 1 ∧ ∃ A ∈ Y, ∀ v ∉ A, p v = 0} :=
    isCompact_iff_compactSpace.mp (isCompact_realization Y)
  exact ⟨hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)⟩

/-! ### Private helpers for the 2-dimensional bipyramid suspension lemma -/

private noncomputable def bipyramidAng (m : ℕ) (k : Fin (m + 3)) : ℝ :=
  2 * Real.pi * (k.val : ℝ) / ((m + 3 : ℕ) : ℝ)

private noncomputable def bipyramidCos (m : ℕ) (k : Fin (m + 3)) : ℝ :=
  Real.cos (bipyramidAng m k)

private noncomputable def bipyramidSin (m : ℕ) (k : Fin (m + 3)) : ℝ :=
  Real.sin (bipyramidAng m k)

private lemma bipyramid_val_one (m : ℕ) : (1 : Fin (m + 3)).val = 1 := by
  change 1 % (m + 3) = 1
  exact Nat.mod_eq_of_lt (by omega)

private lemma bipyramid_ne_add_one {m : ℕ} (k : Fin (m + 3)) : k ≠ k + 1 := by
  intro h
  have h1 : (1 : Fin (m + 3)) = 0 := by
    have := congrArg (fun x : Fin (m + 3) => x - k) h
    simpa using this.symm
  have hval := congrArg Fin.val h1
  rw [bipyramid_val_one m, Fin.val_zero] at hval
  omega

private lemma bipyramidAng_step {m : ℕ} (k : Fin (m + 3)) :
    bipyramidAng m (k + 1) = bipyramidAng m k + 2 * Real.pi / ((m + 3 : ℕ) : ℝ) ∨
    (bipyramidAng m (k + 1) = 0 ∧
      bipyramidAng m k + 2 * Real.pi / ((m + 3 : ℕ) : ℝ) = 2 * Real.pi) := by
  have hm : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have hadd : (k + 1 : Fin (m + 3)).val = (k.val + 1) % (m + 3) := by
    rw [Fin.val_add, bipyramid_val_one m]
  by_cases hlt : k.val + 1 < m + 3
  · left
    have hv : (k + 1 : Fin (m + 3)).val = k.val + 1 := by rw [hadd, Nat.mod_eq_of_lt hlt]
    unfold bipyramidAng
    rw [hv]
    push_cast
    ring
  · right
    have heq : k.val + 1 = m + 3 := by omega
    have hv : (k + 1 : Fin (m + 3)).val = 0 := by rw [hadd, heq, Nat.mod_self]
    unfold bipyramidAng
    rw [hv]
    constructor
    · simp
    · have hkcast : (k.val : ℝ) + 1 = ((m + 3 : ℕ) : ℝ) := by exact_mod_cast heq
      field_simp [hm]
      nlinarith [hkcast]

private lemma bipyramidCos_add_one {m : ℕ} (k : Fin (m + 3)) :
    bipyramidCos m (k + 1) = Real.cos (bipyramidAng m k + 2 * Real.pi / ((m + 3 : ℕ) : ℝ)) := by
  unfold bipyramidCos
  rcases bipyramidAng_step k with h | ⟨h0, h2pi⟩
  · rw [h]
  · rw [h0, h2pi, Real.cos_zero, Real.cos_two_pi]

private lemma bipyramidSin_add_one {m : ℕ} (k : Fin (m + 3)) :
    bipyramidSin m (k + 1) = Real.sin (bipyramidAng m k + 2 * Real.pi / ((m + 3 : ℕ) : ℝ)) := by
  unfold bipyramidSin
  rcases bipyramidAng_step k with h | ⟨h0, h2pi⟩
  · rw [h]
  · rw [h0, h2pi, Real.sin_zero, Real.sin_two_pi]

private lemma bipyramidAng_sub {m : ℕ} (j k : Fin (m + 3)) :
    bipyramidAng m j - bipyramidAng m k =
      2 * Real.pi * ((j - k : Fin (m + 3)).val : ℝ) / ((m + 3 : ℕ) : ℝ) ∨
    bipyramidAng m j - bipyramidAng m k =
      2 * Real.pi * ((j - k : Fin (m + 3)).val : ℝ) / ((m + 3 : ℕ) : ℝ) - 2 * Real.pi := by
  have hm : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsub : (j - k : Fin (m + 3)).val = (m + 3 - k.val + j.val) % (m + 3) := by
    rw [Fin.val_sub]
  by_cases hle : k.val ≤ j.val
  · left
    have hval : (j - k : Fin (m + 3)).val = j.val - k.val := by
      rw [hsub]
      have h1 : m + 3 - k.val + j.val = (m + 3) + (j.val - k.val) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    unfold bipyramidAng
    rw [hval, Nat.cast_sub hle]
    ring
  · right
    have hval : (j - k : Fin (m + 3)).val = m + 3 - k.val + j.val := by
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
    unfold bipyramidAng
    have hcast : ((j - k : Fin (m + 3)).val : ℝ) = ((m + 3 : ℕ) : ℝ) - (k.val : ℝ) + (j.val : ℝ) := by
      have hk : k.val ≤ m + 3 := by omega
      rw [hval]
      push_cast [Nat.cast_sub hk]
      ring
    rw [hcast]
    field_simp [hm]
    ring

private lemma bipyramid_dot_step {m : ℕ} (k : Fin (m + 3)) :
    bipyramidCos m k * bipyramidCos m (k + 1) + bipyramidSin m k * bipyramidSin m (k + 1) =
      Real.cos (2 * Real.pi / ((m + 3 : ℕ) : ℝ)) := by
  rw [bipyramidCos_add_one, bipyramidSin_add_one, bipyramidCos, bipyramidSin]
  rw [← Real.cos_sub]
  have : bipyramidAng m k - (bipyramidAng m k + 2 * Real.pi / ((m + 3 : ℕ) : ℝ)) =
      -(2 * Real.pi / ((m + 3 : ℕ) : ℝ)) := by ring
  rw [this, Real.cos_neg]

private lemma bipyramid_det_step {m : ℕ} (k : Fin (m + 3)) :
    bipyramidCos m k * bipyramidSin m (k + 1) - bipyramidSin m k * bipyramidCos m (k + 1) =
      Real.sin (2 * Real.pi / ((m + 3 : ℕ) : ℝ)) := by
  rw [bipyramidCos_add_one, bipyramidSin_add_one, bipyramidCos, bipyramidSin]
  have h := Real.sin_sub (bipyramidAng m k + 2 * Real.pi / ((m + 3 : ℕ) : ℝ)) (bipyramidAng m k)
  have harg : bipyramidAng m k + 2 * Real.pi / ((m + 3 : ℕ) : ℝ) - bipyramidAng m k =
      2 * Real.pi / ((m + 3 : ℕ) : ℝ) := by ring
  rw [harg] at h
  linarith

private lemma bipyramid_dot_normal {m : ℕ} (k j : Fin (m + 3)) :
    (bipyramidCos m k + bipyramidCos m (k + 1)) * bipyramidCos m j +
      (bipyramidSin m k + bipyramidSin m (k + 1)) * bipyramidSin m j =
      2 * Real.cos (Real.pi * (2 * ((j - k : Fin (m + 3)).val : ℝ) - 1) / ((m + 3 : ℕ) : ℝ)) *
        Real.cos (Real.pi / ((m + 3 : ℕ) : ℝ)) := by
  have h1 : bipyramidCos m k * bipyramidCos m j + bipyramidSin m k * bipyramidSin m j =
      Real.cos (bipyramidAng m j - bipyramidAng m k) := by
    unfold bipyramidCos bipyramidSin
    rw [Real.cos_sub]
    ring
  have h2 : bipyramidCos m (k + 1) * bipyramidCos m j + bipyramidSin m (k + 1) * bipyramidSin m j =
      Real.cos ((bipyramidAng m j - bipyramidAng m k) - 2 * Real.pi / ((m + 3 : ℕ) : ℝ)) := by
    rw [bipyramidCos_add_one, bipyramidSin_add_one, bipyramidCos, bipyramidSin]
    have hsub := Real.cos_sub (bipyramidAng m j)
      (bipyramidAng m k + 2 * Real.pi / ((m + 3 : ℕ) : ℝ))
    have harg : bipyramidAng m j - (bipyramidAng m k + 2 * Real.pi / ((m + 3 : ℕ) : ℝ)) =
        (bipyramidAng m j - bipyramidAng m k) - 2 * Real.pi / ((m + 3 : ℕ) : ℝ) := by ring
    rw [harg] at hsub
    linarith
  have hsum : (bipyramidCos m k + bipyramidCos m (k + 1)) * bipyramidCos m j +
      (bipyramidSin m k + bipyramidSin m (k + 1)) * bipyramidSin m j =
      Real.cos (bipyramidAng m j - bipyramidAng m k) +
        Real.cos ((bipyramidAng m j - bipyramidAng m k) - 2 * Real.pi / ((m + 3 : ℕ) : ℝ)) := by
    linarith
  rw [hsum]
  set r : ℝ := ((j - k : Fin (m + 3)).val : ℝ)
  set M : ℝ := ((m + 3 : ℕ) : ℝ)
  have hcos1 : Real.cos (bipyramidAng m j - bipyramidAng m k) =
      Real.cos (2 * Real.pi * r / M) := by
    rcases bipyramidAng_sub j k with h | h
    · rw [h]
    · rw [h, Real.cos_sub_two_pi]
  have hcos2 : Real.cos ((bipyramidAng m j - bipyramidAng m k) - 2 * Real.pi / M) =
      Real.cos (2 * Real.pi * r / M - 2 * Real.pi / M) := by
    rcases bipyramidAng_sub j k with h | h
    · rw [h]
    · rw [h]
      have : 2 * Real.pi * r / M - 2 * Real.pi - 2 * Real.pi / M =
          (2 * Real.pi * r / M - 2 * Real.pi / M) - 2 * Real.pi := by ring
      rw [this, Real.cos_sub_two_pi]
  rw [hcos1, hcos2]
  set a : ℝ := Real.pi * (2 * r - 1) / M
  set b : ℝ := Real.pi / M
  have ha1 : 2 * Real.pi * r / M = a + b := by
    dsimp [a, b]; ring
  have ha2 : 2 * Real.pi * r / M - 2 * Real.pi / M = a - b := by
    dsimp [a, b]; ring
  rw [ha2, ha1, Real.cos_add, Real.cos_sub]
  ring

private lemma bipyramid_cos_pi_div_pos (m : ℕ) :
    0 < Real.cos (Real.pi / ((m + 3 : ℕ) : ℝ)) := by
  have hm_ge : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 m
  have hpos : 0 < Real.pi / ((m + 3 : ℕ) : ℝ) := by positivity
  have hlt : Real.pi / ((m + 3 : ℕ) : ℝ) < Real.pi / 2 := by
    apply div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩

private lemma bipyramid_dot_normal_eq_of_eq {m : ℕ} (k : Fin (m + 3)) :
    (bipyramidCos m k + bipyramidCos m (k + 1)) * bipyramidCos m k +
      (bipyramidSin m k + bipyramidSin m (k + 1)) * bipyramidSin m k =
      2 * Real.cos (Real.pi / ((m + 3 : ℕ) : ℝ)) ^ 2 := by
  rw [bipyramid_dot_normal k k]
  simp only [sub_self, Fin.val_zero, Nat.cast_zero]
  have harg : Real.pi * (2 * (0 : ℝ) - 1) / ((m + 3 : ℕ) : ℝ) =
      -(Real.pi / ((m + 3 : ℕ) : ℝ)) := by ring
  rw [harg, Real.cos_neg]
  ring

private lemma bipyramid_dot_normal_eq_of_succ {m : ℕ} (k : Fin (m + 3)) :
    (bipyramidCos m k + bipyramidCos m (k + 1)) * bipyramidCos m (k + 1) +
      (bipyramidSin m k + bipyramidSin m (k + 1)) * bipyramidSin m (k + 1) =
      2 * Real.cos (Real.pi / ((m + 3 : ℕ) : ℝ)) ^ 2 := by
  rw [bipyramid_dot_normal k (k + 1)]
  have hsub : ((k + 1 : Fin (m + 3)) - k).val = 1 := by
    rw [add_sub_cancel_left]
    exact bipyramid_val_one m
  rw [hsub]
  have harg : Real.pi * (2 * ((1 : ℕ) : ℝ) - 1) / ((m + 3 : ℕ) : ℝ) =
      Real.pi / ((m + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [harg]
  ring

private lemma bipyramid_dot_normal_lt_of_ne {m : ℕ} {k j : Fin (m + 3)}
    (hjk : j ≠ k) (hjk1 : j ≠ k + 1) :
    (bipyramidCos m k + bipyramidCos m (k + 1)) * bipyramidCos m j +
      (bipyramidSin m k + bipyramidSin m (k + 1)) * bipyramidSin m j <
      2 * Real.cos (Real.pi / ((m + 3 : ℕ) : ℝ)) ^ 2 := by
  rw [bipyramid_dot_normal k j]
  set r : ℕ := (j - k : Fin (m + 3)).val
  have hr_lt : r < m + 3 := (j - k : Fin (m + 3)).isLt
  have hr_ne0 : r ≠ 0 := by
    intro h0
    apply hjk
    have hsub : j - k = 0 := Fin.ext h0
    exact sub_eq_zero.mp hsub
  have hr_ne1 : r ≠ 1 := by
    intro h1
    apply hjk1
    have hsub : j - k = 1 := Fin.ext (h1.trans (bipyramid_val_one m).symm)
    exact eq_add_of_sub_eq' (by simpa [add_comm] using hsub)
  have hr_ge2 : 2 ≤ r := by omega
  have hr_le : r ≤ m + 2 := by omega
  set M : ℝ := ((m + 3 : ℕ) : ℝ)
  have hM_pos : 0 < M := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_pos : 0 < Real.cos (Real.pi / M) := bipyramid_cos_pi_div_pos m
  set x : ℝ := Real.pi * (2 * (r : ℝ) - 1) / M
  have hpm_nonneg : 0 ≤ Real.pi / M := by positivity
  have hpm_lt_x : Real.pi / M < x := by
    dsimp [x]
    have h2r : (1 : ℝ) < 2 * (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge2
      linarith
    have hmul : Real.pi * 1 < Real.pi * (2 * (r : ℝ) - 1) := mul_lt_mul_of_pos_left h2r hpi
    rw [mul_one] at hmul
    exact div_lt_div_of_pos_right hmul hM_pos
  have hx_lt_2pi_sub : x < 2 * Real.pi - Real.pi / M := by
    dsimp [x]
    have h2r : 2 * (r : ℝ) - 1 < 2 * M - 1 := by
      have hnat : r + 1 ≤ m + 3 := by omega
      have hcast : (r : ℝ) + 1 ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast hnat
      have : (r : ℝ) ≤ M - 1 := by dsimp [M]; linarith
      linarith
    have hmul : Real.pi * (2 * (r : ℝ) - 1) < Real.pi * (2 * M - 1) :=
      mul_lt_mul_of_pos_left h2r hpi
    have hdiv : Real.pi * (2 * (r : ℝ) - 1) / M < Real.pi * (2 * M - 1) / M :=
      div_lt_div_of_pos_right hmul hM_pos
    have hrew : Real.pi * (2 * M - 1) / M = 2 * Real.pi - Real.pi / M := by
      field_simp [hM_pos.ne']
    linarith
  have hcos_lt : Real.cos x < Real.cos (Real.pi / M) := by
    by_cases hxpi : x ≤ Real.pi
    · exact Real.strictAntiOn_cos ⟨hpm_nonneg, by linarith⟩ ⟨by linarith, hxpi⟩ hpm_lt_x
    · push Not at hxpi
      have hy : Real.cos x = Real.cos (2 * Real.pi - x) := (Real.cos_two_pi_sub x).symm
      rw [hy]
      exact Real.strictAntiOn_cos
        ⟨hpm_nonneg, by linarith⟩
        ⟨by linarith, by linarith⟩
        (by linarith)
  nlinarith

private lemma bipyramid_dot_normal_le {m : ℕ} (k j : Fin (m + 3)) :
    (bipyramidCos m k + bipyramidCos m (k + 1)) * bipyramidCos m j +
      (bipyramidSin m k + bipyramidSin m (k + 1)) * bipyramidSin m j ≤
      2 * Real.cos (Real.pi / ((m + 3 : ℕ) : ℝ)) ^ 2 := by
  by_cases hjk : j = k
  · subst hjk; exact le_of_eq (bipyramid_dot_normal_eq_of_eq j)
  · by_cases hjk1 : j = k + 1
    · subst hjk1; exact le_of_eq (bipyramid_dot_normal_eq_of_succ k)
    · exact le_of_lt (bipyramid_dot_normal_lt_of_ne hjk hjk1)

private lemma bipyramid_cone_support {m : ℕ} (k₁ k₂ : Fin (m + 3))
    {b₁ c₁ b₂ c₂ : ℝ} (hb₁ : 0 ≤ b₁) (hc₁ : 0 ≤ c₁) (hb₂ : 0 ≤ b₂) (hc₂ : 0 ≤ c₂)
    (hx : b₁ * bipyramidCos m k₁ + c₁ * bipyramidCos m (k₁ + 1) =
      b₂ * bipyramidCos m k₂ + c₂ * bipyramidCos m (k₂ + 1))
    (hy : b₁ * bipyramidSin m k₁ + c₁ * bipyramidSin m (k₁ + 1) =
      b₂ * bipyramidSin m k₂ + c₂ * bipyramidSin m (k₂ + 1)) :
    (k₂ ≠ k₁ → k₂ ≠ k₁ + 1 → b₂ = 0) ∧ (k₂ + 1 ≠ k₁ → k₂ + 1 ≠ k₁ + 1 → c₂ = 0) := by
  set Mval : ℝ := 2 * Real.cos (Real.pi / ((m + 3 : ℕ) : ℝ)) ^ 2
  have hMval_pos : 0 < Mval := by
    have := bipyramid_cos_pi_div_pos m
    positivity
  set d12 := (bipyramidCos m k₁ + bipyramidCos m (k₁ + 1)) * bipyramidCos m k₂ +
      (bipyramidSin m k₁ + bipyramidSin m (k₁ + 1)) * bipyramidSin m k₂
  set d12s := (bipyramidCos m k₁ + bipyramidCos m (k₁ + 1)) * bipyramidCos m (k₂ + 1) +
      (bipyramidSin m k₁ + bipyramidSin m (k₁ + 1)) * bipyramidSin m (k₂ + 1)
  set d21 := (bipyramidCos m k₂ + bipyramidCos m (k₂ + 1)) * bipyramidCos m k₁ +
      (bipyramidSin m k₂ + bipyramidSin m (k₂ + 1)) * bipyramidSin m k₁
  set d21s := (bipyramidCos m k₂ + bipyramidCos m (k₂ + 1)) * bipyramidCos m (k₁ + 1) +
      (bipyramidSin m k₂ + bipyramidSin m (k₂ + 1)) * bipyramidSin m (k₁ + 1)
  have hdot1 : (b₁ + c₁) * Mval = b₂ * d12 + c₂ * d12s := by
    have ha : (bipyramidCos m k₁ + bipyramidCos m (k₁ + 1)) * bipyramidCos m k₁ +
        (bipyramidSin m k₁ + bipyramidSin m (k₁ + 1)) * bipyramidSin m k₁ = Mval :=
      bipyramid_dot_normal_eq_of_eq k₁
    have hb : (bipyramidCos m k₁ + bipyramidCos m (k₁ + 1)) * bipyramidCos m (k₁ + 1) +
        (bipyramidSin m k₁ + bipyramidSin m (k₁ + 1)) * bipyramidSin m (k₁ + 1) = Mval :=
      bipyramid_dot_normal_eq_of_succ k₁
    calc (b₁ + c₁) * Mval
        = b₁ * Mval + c₁ * Mval := by ring
      _ = b₁ * ((bipyramidCos m k₁ + bipyramidCos m (k₁ + 1)) * bipyramidCos m k₁ +
            (bipyramidSin m k₁ + bipyramidSin m (k₁ + 1)) * bipyramidSin m k₁) +
          c₁ * ((bipyramidCos m k₁ + bipyramidCos m (k₁ + 1)) * bipyramidCos m (k₁ + 1) +
            (bipyramidSin m k₁ + bipyramidSin m (k₁ + 1)) * bipyramidSin m (k₁ + 1)) := by
          rw [ha, hb]
      _ = (bipyramidCos m k₁ + bipyramidCos m (k₁ + 1)) *
            (b₁ * bipyramidCos m k₁ + c₁ * bipyramidCos m (k₁ + 1)) +
          (bipyramidSin m k₁ + bipyramidSin m (k₁ + 1)) *
            (b₁ * bipyramidSin m k₁ + c₁ * bipyramidSin m (k₁ + 1)) := by ring
      _ = (bipyramidCos m k₁ + bipyramidCos m (k₁ + 1)) *
            (b₂ * bipyramidCos m k₂ + c₂ * bipyramidCos m (k₂ + 1)) +
          (bipyramidSin m k₁ + bipyramidSin m (k₁ + 1)) *
            (b₂ * bipyramidSin m k₂ + c₂ * bipyramidSin m (k₂ + 1)) := by rw [hx, hy]
      _ = b₂ * d12 + c₂ * d12s := by dsimp [d12, d12s]; ring
  have hdot2 : (b₂ + c₂) * Mval = b₁ * d21 + c₁ * d21s := by
    have ha : (bipyramidCos m k₂ + bipyramidCos m (k₂ + 1)) * bipyramidCos m k₂ +
        (bipyramidSin m k₂ + bipyramidSin m (k₂ + 1)) * bipyramidSin m k₂ = Mval :=
      bipyramid_dot_normal_eq_of_eq k₂
    have hb : (bipyramidCos m k₂ + bipyramidCos m (k₂ + 1)) * bipyramidCos m (k₂ + 1) +
        (bipyramidSin m k₂ + bipyramidSin m (k₂ + 1)) * bipyramidSin m (k₂ + 1) = Mval :=
      bipyramid_dot_normal_eq_of_succ k₂
    calc (b₂ + c₂) * Mval
        = b₂ * Mval + c₂ * Mval := by ring
      _ = b₂ * ((bipyramidCos m k₂ + bipyramidCos m (k₂ + 1)) * bipyramidCos m k₂ +
            (bipyramidSin m k₂ + bipyramidSin m (k₂ + 1)) * bipyramidSin m k₂) +
          c₂ * ((bipyramidCos m k₂ + bipyramidCos m (k₂ + 1)) * bipyramidCos m (k₂ + 1) +
            (bipyramidSin m k₂ + bipyramidSin m (k₂ + 1)) * bipyramidSin m (k₂ + 1)) := by
          rw [ha, hb]
      _ = (bipyramidCos m k₂ + bipyramidCos m (k₂ + 1)) *
            (b₂ * bipyramidCos m k₂ + c₂ * bipyramidCos m (k₂ + 1)) +
          (bipyramidSin m k₂ + bipyramidSin m (k₂ + 1)) *
            (b₂ * bipyramidSin m k₂ + c₂ * bipyramidSin m (k₂ + 1)) := by ring
      _ = (bipyramidCos m k₂ + bipyramidCos m (k₂ + 1)) *
            (b₁ * bipyramidCos m k₁ + c₁ * bipyramidCos m (k₁ + 1)) +
          (bipyramidSin m k₂ + bipyramidSin m (k₂ + 1)) *
            (b₁ * bipyramidSin m k₁ + c₁ * bipyramidSin m (k₁ + 1)) := by rw [← hx, ← hy]
      _ = b₁ * d21 + c₁ * d21s := by dsimp [d21, d21s]; ring
  have hd12 : d12 ≤ Mval := bipyramid_dot_normal_le k₁ k₂
  have hd12s : d12s ≤ Mval := bipyramid_dot_normal_le k₁ (k₂ + 1)
  have hd21 : d21 ≤ Mval := bipyramid_dot_normal_le k₂ k₁
  have hd21s : d21s ≤ Mval := bipyramid_dot_normal_le k₂ (k₁ + 1)
  have hle1 : (b₁ + c₁) * Mval ≤ (b₂ + c₂) * Mval := by
    have h1 := mul_le_mul_of_nonneg_left hd12 hb₂
    have h2 := mul_le_mul_of_nonneg_left hd12s hc₂
    linarith
  have hle2 : (b₂ + c₂) * Mval ≤ (b₁ + c₁) * Mval := by
    have h1 := mul_le_mul_of_nonneg_left hd21 hb₁
    have h2 := mul_le_mul_of_nonneg_left hd21s hc₁
    linarith
  have heq : b₂ * (Mval - d12) + c₂ * (Mval - d12s) = 0 := by linarith
  have hterm1 : 0 ≤ b₂ * (Mval - d12) := mul_nonneg hb₂ (sub_nonneg.mpr hd12)
  have hterm2 : 0 ≤ c₂ * (Mval - d12s) := mul_nonneg hc₂ (sub_nonneg.mpr hd12s)
  constructor
  · intro h1 h2
    have hlt : d12 < Mval := bipyramid_dot_normal_lt_of_ne h1 h2
    have hzero : b₂ * (Mval - d12) = 0 := by linarith
    rcases mul_eq_zero.mp hzero with hb0 | hdiff0
    · exact hb0
    · linarith
  · intro h1 h2
    have hlt : d12s < Mval := bipyramid_dot_normal_lt_of_ne h1 h2
    have hzero : c₂ * (Mval - d12s) = 0 := by linarith
    rcases mul_eq_zero.mp hzero with hc0 | hdiff0
    · exact hc0
    · linarith

private lemma bipyramid_linind {m : ℕ} (k : Fin (m + 3)) {a b : ℝ}
    (hx : a * bipyramidCos m k + b * bipyramidCos m (k + 1) = 0)
    (hy : a * bipyramidSin m k + b * bipyramidSin m (k + 1) = 0) :
    a = 0 ∧ b = 0 := by
  have hsin_pos : 0 < Real.sin (2 * Real.pi / ((m + 3 : ℕ) : ℝ)) := by
    have hm_ge : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 m
    have hpos : 0 < 2 * Real.pi / ((m + 3 : ℕ) : ℝ) := by positivity
    have hlt : 2 * Real.pi / ((m + 3 : ℕ) : ℝ) < Real.pi := by
      have hle : 2 * Real.pi / ((m + 3 : ℕ) : ℝ) ≤ 2 * Real.pi / 3 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hm_ge
      linarith [Real.pi_pos]
    exact Real.sin_pos_of_pos_of_lt_pi hpos hlt
  have hdet := bipyramid_det_step k
  have ha_mul : a * Real.sin (2 * Real.pi / ((m + 3 : ℕ) : ℝ)) = 0 := by
    calc a * Real.sin (2 * Real.pi / ((m + 3 : ℕ) : ℝ))
        = a * (bipyramidCos m k * bipyramidSin m (k + 1) -
            bipyramidSin m k * bipyramidCos m (k + 1)) := by rw [← hdet]
      _ = bipyramidSin m (k + 1) * (a * bipyramidCos m k + b * bipyramidCos m (k + 1)) -
          bipyramidCos m (k + 1) * (a * bipyramidSin m k + b * bipyramidSin m (k + 1)) := by ring
      _ = 0 := by rw [hx, hy]; ring
  have hb_mul : b * Real.sin (2 * Real.pi / ((m + 3 : ℕ) : ℝ)) = 0 := by
    calc b * Real.sin (2 * Real.pi / ((m + 3 : ℕ) : ℝ))
        = b * (bipyramidCos m k * bipyramidSin m (k + 1) -
            bipyramidSin m k * bipyramidCos m (k + 1)) := by rw [← hdet]
      _ = bipyramidCos m k * (a * bipyramidSin m k + b * bipyramidSin m (k + 1)) -
          bipyramidSin m k * (a * bipyramidCos m k + b * bipyramidCos m (k + 1)) := by ring
      _ = 0 := by rw [hx, hy]; ring
  constructor
  · exact (mul_eq_zero.mp ha_mul).resolve_right (ne_of_gt hsin_pos)
  · exact (mul_eq_zero.mp hb_mul).resolve_right (ne_of_gt hsin_pos)

private noncomputable def bipyramidPos {n m : ℕ} (u v : Fin n) (w : Fin (m + 3) → Fin n)
    (x : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  if x = u then !₂[0, 0, 1]
  else if x = v then !₂[0, 0, -1]
  else if h : ∃ k : Fin (m + 3), w k = x then
    !₂[bipyramidCos m h.choose, bipyramidSin m h.choose, 0]
  else 0

private noncomputable def bipyramidMap {n m : ℕ} (u v : Fin n) (w : Fin (m + 3) → Fin n)
    (p : Fin n → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ∑ x : Fin n, p x • bipyramidPos u v w x

private lemma bipyramidPos_u {n m : ℕ} (u v : Fin n) (w : Fin (m + 3) → Fin n) :
    bipyramidPos u v w u = !₂[0, 0, 1] := by
  simp [bipyramidPos]

private lemma bipyramidPos_v {n m : ℕ} {u v : Fin n} (huv : u ≠ v) (w : Fin (m + 3) → Fin n) :
    bipyramidPos u v w v = !₂[0, 0, -1] := by
  simp [bipyramidPos, huv.symm]

private lemma bipyramidPos_w {n m : ℕ} {u v : Fin n} {w : Fin (m + 3) → Fin n}
    (hw_inj : Function.Injective w) (hw_u : ∀ k, w k ≠ u) (hw_v : ∀ k, w k ≠ v)
    (k : Fin (m + 3)) :
    bipyramidPos u v w (w k) = !₂[bipyramidCos m k, bipyramidSin m k, 0] := by
  have hex : ∃ j : Fin (m + 3), w j = w k := ⟨k, rfl⟩
  have hch : hex.choose = k := hw_inj hex.choose_spec
  simp only [bipyramidPos, hw_u k, hw_v k, ↓reduceIte, hex, ↓reduceDIte, hch]

private lemma piLp_sum_apply {α : Type*} {d : ℕ} (s : Finset α)
    (f : α → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, (f a) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma bipyramidMap_coord0 {n m : ℕ} {u v : Fin n} {w : Fin (m + 3) → Fin n}
    (hw_inj : Function.Injective w) (hw_u : ∀ k, w k ≠ u) (hw_v : ∀ k, w k ≠ v)
    (p : Fin n → ℝ) :
    bipyramidMap u v w p 0 = ∑ k : Fin (m + 3), p (w k) * bipyramidCos m k := by
  unfold bipyramidMap
  rw [piLp_sum_apply]
  have hsub : (Finset.univ.image w : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ h => hw_inj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PiLp.smul_apply, smul_eq_mul, bipyramidPos_w hw_inj hw_u hw_v k]
    rfl
  · intro x _ hx
    rw [PiLp.smul_apply, smul_eq_mul]
    have hnot : ¬ ∃ k : Fin (m + 3), w k = x := by
      rintro ⟨k, rfl⟩
      exact hx (Finset.mem_image_of_mem w (Finset.mem_univ k))
    by_cases hxu : x = u
    · subst hxu; rw [bipyramidPos_u]; simp
    · by_cases hxv : x = v
      · subst hxv; simp [bipyramidPos, hxu]
      · simp [bipyramidPos, hxu, hxv, hnot]

private lemma bipyramidMap_coord1 {n m : ℕ} {u v : Fin n} {w : Fin (m + 3) → Fin n}
    (hw_inj : Function.Injective w) (hw_u : ∀ k, w k ≠ u) (hw_v : ∀ k, w k ≠ v)
    (p : Fin n → ℝ) :
    bipyramidMap u v w p 1 = ∑ k : Fin (m + 3), p (w k) * bipyramidSin m k := by
  unfold bipyramidMap
  rw [piLp_sum_apply]
  have hsub : (Finset.univ.image w : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ h => hw_inj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PiLp.smul_apply, smul_eq_mul, bipyramidPos_w hw_inj hw_u hw_v k]
    rfl
  · intro x _ hx
    rw [PiLp.smul_apply, smul_eq_mul]
    have hnot : ¬ ∃ k : Fin (m + 3), w k = x := by
      rintro ⟨k, rfl⟩
      exact hx (Finset.mem_image_of_mem w (Finset.mem_univ k))
    by_cases hxu : x = u
    · subst hxu; rw [bipyramidPos_u]; simp
    · by_cases hxv : x = v
      · subst hxv; simp [bipyramidPos, hxu]
      · simp [bipyramidPos, hxu, hxv, hnot]

private lemma bipyramidMap_coord2 {n m : ℕ} {u v : Fin n} (huv : u ≠ v)
    {w : Fin (m + 3) → Fin n} (p : Fin n → ℝ) :
    bipyramidMap u v w p 2 = p u - p v := by
  unfold bipyramidMap
  rw [piLp_sum_apply]
  have hsub : ({u, v} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair huv]
    rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      bipyramidPos_u, bipyramidPos_v huv]
    change p u * 1 + p v * (-1) = p u - p v
    ring
  · intro x _ hx
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [PiLp.smul_apply, smul_eq_mul]
    by_cases hex : ∃ k : Fin (m + 3), w k = x
    · simp [bipyramidPos, hx.1, hx.2, hex]
    · simp [bipyramidPos, hx.1, hx.2, hex]

private lemma bipyramid_norm_pos {n m : ℕ} {u v : Fin n} (huv : u ≠ v)
    {w : Fin (m + 3) → Fin n} (hw_inj : Function.Injective w)
    (hw_u : ∀ k, w k ≠ u) (hw_v : ∀ k, w k ≠ v)
    {p : Fin n → ℝ} (hp_nonneg : ∀ x, 0 ≤ p x) (hp_sum : (∑ x, p x) = 1)
    {pole : Fin n} (hpole : pole = u ∨ pole = v) (k : Fin (m + 3))
    (hsupp : ∀ x ∉ ({pole, w k, w (k + 1)} : Finset (Fin n)), p x = 0) :
    0 < ‖bipyramidMap u v w p‖ := by
  have hk_ne : k ≠ k + 1 := bipyramid_ne_add_one k
  have hwk_ne : w k ≠ w (k + 1) := fun h => hk_ne (hw_inj h)
  have hpole_wk : pole ≠ w k := by
    rcases hpole with rfl | rfl
    · exact (hw_u k).symm
    · exact (hw_v k).symm
  have hpole_wk1 : pole ≠ w (k + 1) := by
    rcases hpole with rfl | rfl
    · exact (hw_u (k + 1)).symm
    · exact (hw_v (k + 1)).symm
  have hsum3 : p pole + p (w k) + p (w (k + 1)) = 1 := by
    rw [← hp_sum]
    have hsub : ({pole, w k, w (k + 1)} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun x _ hx => hsupp x hx)]
    rw [Finset.sum_insert (by simp [hpole_wk, hpole_wk1]), Finset.sum_pair hwk_ne]
    ring
  have hsupp_w : ∀ j : Fin (m + 3), j ≠ k → j ≠ k + 1 → p (w j) = 0 := by
    intro j hjk hjk1
    apply hsupp (w j)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, fun h => hjk (hw_inj h), fun h => hjk1 (hw_inj h)⟩
    rcases hpole with rfl | rfl
    · exact hw_u j
    · exact hw_v j
  have h0 : bipyramidMap u v w p 0 =
      p (w k) * bipyramidCos m k + p (w (k + 1)) * bipyramidCos m (k + 1) := by
    rw [bipyramidMap_coord0 hw_inj hw_u hw_v p]
    rw [← Finset.sum_subset (Finset.subset_univ ({k, k + 1} : Finset (Fin (m + 3))))]
    · rw [Finset.sum_pair hk_ne]
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [hsupp_w j hj.1 hj.2, zero_mul]
  have h1 : bipyramidMap u v w p 1 =
      p (w k) * bipyramidSin m k + p (w (k + 1)) * bipyramidSin m (k + 1) := by
    rw [bipyramidMap_coord1 hw_inj hw_u hw_v p]
    rw [← Finset.sum_subset (Finset.subset_univ ({k, k + 1} : Finset (Fin (m + 3))))]
    · rw [Finset.sum_pair hk_ne]
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [hsupp_w j hj.1 hj.2, zero_mul]
  have h2sq : (bipyramidMap u v w p 2) ^ 2 = (p pole) ^ 2 := by
    rw [bipyramidMap_coord2 huv p]
    rcases hpole with rfl | rfl
    · have hv0 : p v = 0 := hsupp v (by simp [huv.symm, (hw_v k).symm, (hw_v (k + 1)).symm])
      rw [hv0, sub_zero]
    · have hu0 : p u = 0 := hsupp u (by simp [huv, (hw_u k).symm, (hw_u (k + 1)).symm])
      rw [hu0, zero_sub, neg_sq]
  have hnsq : ‖bipyramidMap u v w p‖ ^ 2 =
      (p (w k)) ^ 2 + (p (w (k + 1))) ^ 2 +
        2 * p (w k) * p (w (k + 1)) * Real.cos (2 * Real.pi / ((m + 3 : ℕ) : ℝ)) +
        (p pole) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h0, h1, h2sq]
    have hck : bipyramidCos m k ^ 2 + bipyramidSin m k ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hck1 : bipyramidCos m (k + 1) ^ 2 + bipyramidSin m (k + 1) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hdot := bipyramid_dot_step k
    calc (p (w k) * bipyramidCos m k + p (w (k + 1)) * bipyramidCos m (k + 1)) ^ 2 +
          (p (w k) * bipyramidSin m k + p (w (k + 1)) * bipyramidSin m (k + 1)) ^ 2 +
          p pole ^ 2
        = p (w k) ^ 2 * (bipyramidCos m k ^ 2 + bipyramidSin m k ^ 2) +
          p (w (k + 1)) ^ 2 * (bipyramidCos m (k + 1) ^ 2 + bipyramidSin m (k + 1) ^ 2) +
          2 * p (w k) * p (w (k + 1)) *
            (bipyramidCos m k * bipyramidCos m (k + 1) +
              bipyramidSin m k * bipyramidSin m (k + 1)) +
          p pole ^ 2 := by ring
      _ = p (w k) ^ 2 + p (w (k + 1)) ^ 2 +
          2 * p (w k) * p (w (k + 1)) * Real.cos (2 * Real.pi / ((m + 3 : ℕ) : ℝ)) +
          p pole ^ 2 := by rw [hck, hck1, hdot]; ring
  have hcos_ge : -(1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi / ((m + 3 : ℕ) : ℝ)) := by
    have hm_ge : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 m
    have h2pi_le : 2 * Real.pi / ((m + 3 : ℕ) : ℝ) ≤ 2 * Real.pi / 3 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hm_ge
    have hcos_ant := Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ h2pi_le
    have hcos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    linarith
  have hnsq_pos : 0 < ‖bipyramidMap u v w p‖ ^ 2 := by
    set a := p pole
    set b := p (w k)
    set c := p (w (k + 1))
    have ha : 0 ≤ a := hp_nonneg pole
    have hb : 0 ≤ b := hp_nonneg (w k)
    have hc : 0 ≤ c := hp_nonneg (w (k + 1))
    have hbc : 0 ≤ b * c := mul_nonneg hb hc
    have hge : b ^ 2 + c ^ 2 - b * c + a ^ 2 ≤ ‖bipyramidMap u v w p‖ ^ 2 := by
      nlinarith
    have hid : 20 * (b ^ 2 + c ^ 2 - b * c + a ^ 2) - 4 * (a + b + c) ^ 2 =
        15 * (b - c) ^ 2 + (4 * a - (b + c)) ^ 2 := by ring
    nlinarith [sq_nonneg (b - c), sq_nonneg (4 * a - (b + c))]
  have hne : ‖bipyramidMap u v w p‖ ≠ 0 := by
    intro h0; rw [h0] at hnsq_pos; norm_num at hnsq_pos
  exact lt_of_le_of_ne (norm_nonneg _) hne.symm

private lemma bipyramid_surj_horiz {m : ℕ} (x y : ℝ) (hxy : ¬ (x = 0 ∧ y = 0)) :
    ∃ (k : Fin (m + 3)) (B C : ℝ), 0 ≤ B ∧ 0 ≤ C ∧
      B * bipyramidCos m k + C * bipyramidCos m (k + 1) = x ∧
      B * bipyramidSin m k + C * bipyramidSin m (k + 1) = y := by
  set c : ℂ := ⟨x, y⟩
  have hc_ne : c ≠ 0 := by
    intro hc0
    exact hxy ⟨congrArg Complex.re hc0, congrArg Complex.im hc0⟩
  set r : ℝ := ‖c‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hc_ne
  set φ : ℝ := if 0 ≤ c.arg then c.arg else c.arg + 2 * Real.pi
  have hφ_nonneg : 0 ≤ φ := by
    dsimp [φ]
    split_ifs with h
    · exact h
    · linarith [Complex.neg_pi_lt_arg c, Real.pi_pos]
  have hφ_lt : φ < 2 * Real.pi := by
    dsimp [φ]
    split_ifs with h
    · linarith [Complex.arg_le_pi c, Real.pi_pos]
    · linarith
  have hcos_φ : r * Real.cos φ = x := by
    have h1 : r * Real.cos c.arg = x := Complex.norm_mul_cos_arg c
    dsimp [φ]
    split_ifs
    · exact h1
    · rw [Real.cos_add_two_pi]; exact h1
  have hsin_φ : r * Real.sin φ = y := by
    have h1 : r * Real.sin c.arg = y := Complex.norm_mul_sin_arg c
    dsimp [φ]
    split_ifs
    · exact h1
    · rw [Real.sin_add_two_pi]; exact h1
  set M : ℝ := ((m + 3 : ℕ) : ℝ)
  have hM_pos : 0 < M := by positivity
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  set t : ℝ := M * φ / (2 * Real.pi)
  have ht_nonneg : 0 ≤ t := by positivity
  have ht_lt : t < M := by
    dsimp [t]
    rw [div_lt_iff₀ h2pi_pos]
    exact mul_lt_mul_of_pos_left hφ_lt hM_pos
  set kNat : ℕ := Nat.floor t
  have hk_lt : kNat < m + 3 := by
    have h1 : (kNat : ℝ) < ((m + 3 : ℕ) : ℝ) := lt_of_le_of_lt (Nat.floor_le ht_nonneg) ht_lt
    exact_mod_cast h1
  let k : Fin (m + 3) := ⟨kNat, hk_lt⟩
  have hang_le : bipyramidAng m k ≤ φ := by
    unfold bipyramidAng
    change 2 * Real.pi * (kNat : ℝ) / M ≤ φ
    have hfl : (kNat : ℝ) ≤ M * φ / (2 * Real.pi) := Nat.floor_le ht_nonneg
    rw [div_le_iff₀ hM_pos]
    rw [le_div_iff₀ h2pi_pos] at hfl
    linarith
  set δ : ℝ := 2 * Real.pi / M
  have hφ_lt_step : φ < bipyramidAng m k + δ := by
    unfold bipyramidAng
    change φ < 2 * Real.pi * (kNat : ℝ) / M + 2 * Real.pi / M
    have hfl : M * φ / (2 * Real.pi) < (kNat : ℝ) + 1 := Nat.lt_floor_add_one t
    rw [div_lt_iff₀ h2pi_pos] at hfl
    have hrew : 2 * Real.pi * (kNat : ℝ) / M + 2 * Real.pi / M =
        2 * Real.pi * ((kNat : ℝ) + 1) / M := by ring
    rw [hrew, lt_div_iff₀ hM_pos]
    linarith
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_pi : δ < Real.pi := by
    have hm_ge : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 m
    have hle : 2 * Real.pi / M ≤ 2 * Real.pi / 3 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hm_ge
    linarith [Real.pi_pos]
  have hsinδ_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi
  set α : ℝ := φ - bipyramidAng m k
  set β : ℝ := δ - α
  have hα_nonneg : 0 ≤ α := sub_nonneg.mpr hang_le
  have hα_lt : α < δ := sub_lt_iff_lt_add'.mpr hφ_lt_step
  have hβ_pos : 0 < β := sub_pos.mpr hα_lt
  have hsinα_nonneg : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα_nonneg (by linarith)
  have hsinβ_nonneg : 0 ≤ Real.sin β :=
    Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hβ_pos) (by linarith)
  refine ⟨k, r * Real.sin β / Real.sin δ, r * Real.sin α / Real.sin δ,
    by positivity, by positivity, ?_, ?_⟩
  · rw [bipyramidCos_add_one, bipyramidCos, ← hcos_φ]
    have hφ_eq : φ = bipyramidAng m k + α := by dsimp [α]; ring
    have hδ_eq : 2 * Real.pi / ((m + 3 : ℕ) : ℝ) = δ := rfl
    rw [hφ_eq, hδ_eq]
    have hβ_eq : β = δ - α := rfl
    rw [hβ_eq, Real.sin_sub, Real.cos_add, Real.cos_add]
    field_simp [hsinδ_pos.ne']
    ring
  · rw [bipyramidSin_add_one, bipyramidSin, ← hsin_φ]
    have hφ_eq : φ = bipyramidAng m k + α := by dsimp [α]; ring
    have hδ_eq : 2 * Real.pi / ((m + 3 : ℕ) : ℝ) = δ := rfl
    rw [hφ_eq, hδ_eq]
    have hβ_eq : β = δ - α := rfl
    rw [hβ_eq, Real.sin_sub, Real.sin_add, Real.sin_add]
    field_simp [hsinδ_pos.ne']
    ring

/-- Bipyramid suspension lemma (`d = 2`): if two distinct poles `u ≠ v` are both coned over
every edge of an injective cycle `w : Fin (m + 3) → Fin n` disjoint from `{u, v}`, then the
downward-closed complex `X` contains a triangulated 2-sphere. -/
lemma bipyramid_contains_sphere {n m : ℕ} (X : Finset (Finset (Fin n)))
    (hX : ∀ A ∈ X, ∀ B ⊆ A, B ∈ X)
    (u v : Fin n) (huv : u ≠ v)
    (w : Fin (m + 3) → Fin n) (hw_inj : Function.Injective w)
    (hw_u : ∀ k, w k ≠ u) (hw_v : ∀ k, w k ≠ v)
    (hu_tri : ∀ k : Fin (m + 3), ({u, w k, w (k + 1)} : Finset (Fin n)) ∈ X)
    (hv_tri : ∀ k : Fin (m + 3), ({v, w k, w (k + 1)} : Finset (Fin n)) ∈ X) :
    ∃ Y : Finset (Finset (Fin n)), Y ⊆ X ∧ (∀ A ∈ Y, ∀ B ⊆ A, B ∈ Y) ∧
      Nonempty (↥{p : Fin n → ℝ | (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧
        ∃ A ∈ Y, ∀ x ∉ A, p x = 0} ≃ₜ
        ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  classical
  let T : Finset (Finset (Fin n)) :=
    (Finset.univ.image fun k : Fin (m + 3) => ({u, w k, w (k + 1)} : Finset (Fin n))) ∪
    (Finset.univ.image fun k : Fin (m + 3) => ({v, w k, w (k + 1)} : Finset (Fin n)))
  let Y : Finset (Finset (Fin n)) := T.biUnion Finset.powerset
  have hT_sub : T ⊆ X := by
    intro A hA
    simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hA
    rcases hA with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact hu_tri k
    · exact hv_tri k
  have hY_sub : Y ⊆ X := by
    intro B hB
    simp only [Y, Finset.mem_biUnion, Finset.mem_powerset] at hB
    rcases hB with ⟨A, hA, hBA⟩
    exact hX A (hT_sub hA) B hBA
  have hY_dc : ∀ A ∈ Y, ∀ B ⊆ A, B ∈ Y := by
    intro A hA B hBA
    simp only [Y, Finset.mem_biUnion, Finset.mem_powerset] at hA ⊢
    rcases hA with ⟨F, hF, hAF⟩
    exact ⟨F, hF, hBA.trans hAF⟩
  let R : Set (Fin n → ℝ) :=
    {p : Fin n → ℝ | (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧ ∃ A ∈ Y, ∀ x ∉ A, p x = 0}
  have hR_face : ∀ p ∈ R, ∃ pole : Fin n, (pole = u ∨ pole = v) ∧ ∃ k : Fin (m + 3),
      ∀ x ∉ ({pole, w k, w (k + 1)} : Finset (Fin n)), p x = 0 := by
    intro p hp
    rcases hp.2.2 with ⟨A, hA, hsupp⟩
    simp only [Y, Finset.mem_biUnion, Finset.mem_powerset] at hA
    rcases hA with ⟨F, hF, hAF⟩
    simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hF
    rcases hF with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨u, Or.inl rfl, k, fun x hx => hsupp x fun hxA => hx (hAF hxA)⟩
    · exact ⟨v, Or.inr rfl, k, fun x hx => hsupp x fun hxA => hx (hAF hxA)⟩
  have hnorm_pos : ∀ p : ↥R, 0 < ‖bipyramidMap u v w p.1‖ := by
    intro p
    rcases hR_face p.1 p.2 with ⟨pole, hpole, k, hsupp⟩
    exact bipyramid_norm_pos huv hw_inj hw_u hw_v p.2.1 p.2.2.1 hpole k hsupp
  let Φ : ↥R → ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun p =>
    ⟨(‖bipyramidMap u v w p.1‖)⁻¹ • bipyramidMap u v w p.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hnorm_pos p)), inv_mul_cancel₀ (ne_of_gt (hnorm_pos p))]⟩
  have hΦ_cont : Continuous Φ := by
    have hmap_cont : Continuous fun p : ↥R => bipyramidMap u v w p.1 := by
      unfold bipyramidMap
      exact continuous_finsetSum Finset.univ fun x _ =>
        ((continuous_apply x).comp continuous_subtype_val).smul continuous_const
    exact Continuous.subtype_mk
      ((hmap_cont.norm.inv₀ fun p => ne_of_gt (hnorm_pos p)).smul hmap_cont) _
  have hΦ_inj : Function.Injective Φ := by
    intro p₁ p₂ hEq
    have hvec : (‖bipyramidMap u v w p₁.1‖)⁻¹ • bipyramidMap u v w p₁.1 =
        (‖bipyramidMap u v w p₂.1‖)⁻¹ • bipyramidMap u v w p₂.1 :=
      congrArg Subtype.val hEq
    set lam : ℝ := ‖bipyramidMap u v w p₁.1‖ / ‖bipyramidMap u v w p₂.1‖
    have hlam_pos : 0 < lam := div_pos (hnorm_pos p₁) (hnorm_pos p₂)
    have hscale : bipyramidMap u v w p₁.1 = lam • bipyramidMap u v w p₂.1 := by
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => ‖bipyramidMap u v w p₁.1‖ • z) hvec
      simp only [smul_smul, mul_inv_cancel₀ (ne_of_gt (hnorm_pos p₁)), one_smul] at h1
      simpa only [lam, div_eq_mul_inv] using h1
    rcases hR_face p₁.1 p₁.2 with ⟨pole₁, hpole₁, k₁, hsupp₁⟩
    rcases hR_face p₂.1 p₂.2 with ⟨pole₂, hpole₂, k₂, hsupp₂⟩
    have huv1 : p₁.1 u = 0 ∨ p₁.1 v = 0 := by
      rcases hpole₁ with rfl | rfl
      · right; exact hsupp₁ v (by simp [huv.symm, (hw_v k₁).symm, (hw_v (k₁ + 1)).symm])
      · left; exact hsupp₁ u (by simp [huv, (hw_u k₁).symm, (hw_u (k₁ + 1)).symm])
    have huv2 : p₂.1 u = 0 ∨ p₂.1 v = 0 := by
      rcases hpole₂ with rfl | rfl
      · right; exact hsupp₂ v (by simp [huv.symm, (hw_v k₂).symm, (hw_v (k₂ + 1)).symm])
      · left; exact hsupp₂ u (by simp [huv, (hw_u k₂).symm, (hw_u (k₂ + 1)).symm])
    have hc2 : p₁.1 u - p₁.1 v = lam * (p₂.1 u - p₂.1 v) := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) hscale
      rw [bipyramidMap_coord2 huv, PiLp.smul_apply, smul_eq_mul, bipyramidMap_coord2 huv] at this
      exact this
    have hu_eq : p₁.1 u = lam * p₂.1 u := by
      rcases huv1 with hu1 | hv1 <;> rcases huv2 with hu2 | hv2 <;>
        nlinarith [p₁.2.1 u, p₁.2.1 v, p₂.2.1 u, p₂.2.1 v]
    have hv_eq : p₁.1 v = lam * p₂.1 v := by
      rcases huv1 with hu1 | hv1 <;> rcases huv2 with hu2 | hv2 <;>
        nlinarith [p₁.2.1 u, p₁.2.1 v, p₂.2.1 u, p₂.2.1 v]
    have hsupp_w1 : ∀ j : Fin (m + 3), j ≠ k₁ → j ≠ k₁ + 1 → p₁.1 (w j) = 0 := by
      intro j hj1 hj2
      apply hsupp₁ (w j)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, fun h => hj1 (hw_inj h), fun h => hj2 (hw_inj h)⟩
      rcases hpole₁ with rfl | rfl
      · exact hw_u j
      · exact hw_v j
    have hsupp_w2 : ∀ j : Fin (m + 3), j ≠ k₂ → j ≠ k₂ + 1 → p₂.1 (w j) = 0 := by
      intro j hj1 hj2
      apply hsupp₂ (w j)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, fun h => hj1 (hw_inj h), fun h => hj2 (hw_inj h)⟩
      rcases hpole₂ with rfl | rfl
      · exact hw_u j
      · exact hw_v j
    have h0eq : ∑ j : Fin (m + 3), p₁.1 (w j) * bipyramidCos m j =
        ∑ j : Fin (m + 3), (lam * p₂.1 (w j)) * bipyramidCos m j := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) hscale
      rw [bipyramidMap_coord0 hw_inj hw_u hw_v, PiLp.smul_apply, smul_eq_mul,
        bipyramidMap_coord0 hw_inj hw_u hw_v, Finset.mul_sum] at h
      simpa only [mul_assoc] using h
    have h1eq : ∑ j : Fin (m + 3), p₁.1 (w j) * bipyramidSin m j =
        ∑ j : Fin (m + 3), (lam * p₂.1 (w j)) * bipyramidSin m j := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) hscale
      rw [bipyramidMap_coord1 hw_inj hw_u hw_v, PiLp.smul_apply, smul_eq_mul,
        bipyramidMap_coord1 hw_inj hw_u hw_v, Finset.mul_sum] at h
      simpa only [mul_assoc] using h
    have hsum_w1_cos : ∑ j : Fin (m + 3), p₁.1 (w j) * bipyramidCos m j =
        p₁.1 (w k₁) * bipyramidCos m k₁ + p₁.1 (w (k₁ + 1)) * bipyramidCos m (k₁ + 1) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({k₁, k₁ + 1} : Finset (Fin (m + 3))))]
      · rw [Finset.sum_pair (bipyramid_ne_add_one k₁)]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [hsupp_w1 j hj.1 hj.2, zero_mul]
    have hsum_w1_sin : ∑ j : Fin (m + 3), p₁.1 (w j) * bipyramidSin m j =
        p₁.1 (w k₁) * bipyramidSin m k₁ + p₁.1 (w (k₁ + 1)) * bipyramidSin m (k₁ + 1) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({k₁, k₁ + 1} : Finset (Fin (m + 3))))]
      · rw [Finset.sum_pair (bipyramid_ne_add_one k₁)]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [hsupp_w1 j hj.1 hj.2, zero_mul]
    have hsum_w2_cos : ∑ j : Fin (m + 3), (lam * p₂.1 (w j)) * bipyramidCos m j =
        (lam * p₂.1 (w k₂)) * bipyramidCos m k₂ +
          (lam * p₂.1 (w (k₂ + 1))) * bipyramidCos m (k₂ + 1) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({k₂, k₂ + 1} : Finset (Fin (m + 3))))]
      · rw [Finset.sum_pair (bipyramid_ne_add_one k₂)]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [hsupp_w2 j hj.1 hj.2, mul_zero, zero_mul]
    have hsum_w2_sin : ∑ j : Fin (m + 3), (lam * p₂.1 (w j)) * bipyramidSin m j =
        (lam * p₂.1 (w k₂)) * bipyramidSin m k₂ +
          (lam * p₂.1 (w (k₂ + 1))) * bipyramidSin m (k₂ + 1) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({k₂, k₂ + 1} : Finset (Fin (m + 3))))]
      · rw [Finset.sum_pair (bipyramid_ne_add_one k₂)]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [hsupp_w2 j hj.1 hj.2, mul_zero, zero_mul]
    have hcone := bipyramid_cone_support k₁ k₂
      (p₁.2.1 (w k₁)) (p₁.2.1 (w (k₁ + 1)))
      (mul_nonneg (le_of_lt hlam_pos) (p₂.2.1 (w k₂)))
      (mul_nonneg (le_of_lt hlam_pos) (p₂.2.1 (w (k₂ + 1))))
      (by linarith) (by linarith)
    have hsupp2_in_k1 : ∀ j : Fin (m + 3), j ≠ k₁ → j ≠ k₁ + 1 → lam * p₂.1 (w j) = 0 := by
      intro j hj1 hj2
      by_cases hjk2 : j = k₂
      · subst hjk2; exact hcone.1 hj1 hj2
      · by_cases hjk2s : j = k₂ + 1
        · subst hjk2s; exact hcone.2 hj1 hj2
        · rw [hsupp_w2 j hjk2 hjk2s, mul_zero]
    have hsum_w2_k1_cos : ∑ j : Fin (m + 3), (lam * p₂.1 (w j)) * bipyramidCos m j =
        (lam * p₂.1 (w k₁)) * bipyramidCos m k₁ +
          (lam * p₂.1 (w (k₁ + 1))) * bipyramidCos m (k₁ + 1) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({k₁, k₁ + 1} : Finset (Fin (m + 3))))]
      · rw [Finset.sum_pair (bipyramid_ne_add_one k₁)]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [hsupp2_in_k1 j hj.1 hj.2, zero_mul]
    have hsum_w2_k1_sin : ∑ j : Fin (m + 3), (lam * p₂.1 (w j)) * bipyramidSin m j =
        (lam * p₂.1 (w k₁)) * bipyramidSin m k₁ +
          (lam * p₂.1 (w (k₁ + 1))) * bipyramidSin m (k₁ + 1) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({k₁, k₁ + 1} : Finset (Fin (m + 3))))]
      · rw [Finset.sum_pair (bipyramid_ne_add_one k₁)]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [hsupp2_in_k1 j hj.1 hj.2, zero_mul]
    have hli := bipyramid_linind k₁
      (a := p₁.1 (w k₁) - lam * p₂.1 (w k₁))
      (b := p₁.1 (w (k₁ + 1)) - lam * p₂.1 (w (k₁ + 1)))
      (by linarith) (by linarith)
    have hw_all_eq : ∀ j : Fin (m + 3), p₁.1 (w j) = lam * p₂.1 (w j) := by
      intro j
      by_cases hj1 : j = k₁
      · subst hj1; linarith [hli.1]
      · by_cases hj2 : j = k₁ + 1
        · subst hj2; linarith [hli.2]
        · rw [hsupp_w1 j hj1 hj2, hsupp2_in_k1 j hj1 hj2]
    have hall : ∀ x : Fin n, p₁.1 x = lam * p₂.1 x := by
      intro x
      by_cases hxu : x = u
      · subst hxu; exact hu_eq
      · by_cases hxv : x = v
        · subst hxv; exact hv_eq
        · by_cases hex : ∃ j : Fin (m + 3), w j = x
          · rcases hex with ⟨j, rfl⟩; exact hw_all_eq j
          · have h10 : p₁.1 x = 0 := by
              apply hsupp₁ x
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨?_, fun h => hex ⟨k₁, h.symm⟩, fun h => hex ⟨k₁ + 1, h.symm⟩⟩
              rcases hpole₁ with rfl | rfl
              · exact hxu
              · exact hxv
            have h20 : p₂.1 x = 0 := by
              apply hsupp₂ x
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨?_, fun h => hex ⟨k₂, h.symm⟩, fun h => hex ⟨k₂ + 1, h.symm⟩⟩
              rcases hpole₂ with rfl | rfl
              · exact hxu
              · exact hxv
            rw [h10, h20, mul_zero]
    have hlam1 : lam = 1 := by
      have hs1 : (∑ x : Fin n, p₁.1 x) = 1 := p₁.2.2.1
      have hs2 : (∑ x : Fin n, p₂.1 x) = 1 := p₂.2.2.1
      have hss : (∑ x : Fin n, p₁.1 x) = lam * (∑ x : Fin n, p₂.1 x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => hall x
      rw [hs1, hs2, mul_one] at hss
      exact hss.symm
    apply Subtype.ext
    ext x
    rw [hall x, hlam1, one_mul]
  have hΦ_surj : Function.Surjective Φ := by
    intro ⟨q, hq⟩
    have hqnorm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq
    have hqsq : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 = 1 := by
      have h := EuclideanSpace.real_norm_sq_eq q
      rw [hqnorm, one_pow, Fin.sum_univ_three] at h
      linarith
    set x := q 0
    set y := q 1
    set z := q 2
    by_cases hxy : x = 0 ∧ y = 0
    · have hzsq : z ^ 2 = 1 := by nlinarith [hxy.1, hxy.2, hqsq]
      rcases sq_eq_one_iff.mp hzsq with hz1 | hzm1
      · let p : Fin n → ℝ := fun t => if t = u then 1 else 0
        have hp_mem : p ∈ R := by
          refine ⟨fun t => by dsimp [p]; split_ifs <;> norm_num, by dsimp [p]; simp, ?_⟩
          refine ⟨{u, w 0, w (0 + 1)}, ?_, ?_⟩
          · simp only [Y, Finset.mem_biUnion, Finset.mem_powerset]
            refine ⟨{u, w 0, w (0 + 1)}, ?_, Finset.Subset.rfl⟩
            simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            exact Or.inl ⟨0, rfl⟩
          · intro t ht
            dsimp [p]
            rw [if_neg]
            intro htu; subst htu; exact ht (by simp)
        refine ⟨⟨p, hp_mem⟩, Subtype.ext ?_⟩
        have hLp : bipyramidMap u v w p = q := by
          ext i
          fin_cases i
          · change bipyramidMap u v w p 0 = x
            rw [bipyramidMap_coord0 hw_inj hw_u hw_v, hxy.1]
            exact Finset.sum_eq_zero fun k _ => by simp [p, hw_u k]
          · change bipyramidMap u v w p 1 = y
            rw [bipyramidMap_coord1 hw_inj hw_u hw_v, hxy.2]
            exact Finset.sum_eq_zero fun k _ => by simp [p, hw_u k]
          · change bipyramidMap u v w p 2 = z
            rw [bipyramidMap_coord2 huv, hz1]
            simp [p, huv.symm]
        show (‖bipyramidMap u v w p‖)⁻¹ • bipyramidMap u v w p = q
        rw [hLp, hqnorm, inv_one, one_smul]
      · let p : Fin n → ℝ := fun t => if t = v then 1 else 0
        have hp_mem : p ∈ R := by
          refine ⟨fun t => by dsimp [p]; split_ifs <;> norm_num, by dsimp [p]; simp, ?_⟩
          refine ⟨{v, w 0, w (0 + 1)}, ?_, ?_⟩
          · simp only [Y, Finset.mem_biUnion, Finset.mem_powerset]
            refine ⟨{v, w 0, w (0 + 1)}, ?_, Finset.Subset.rfl⟩
            simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            exact Or.inr ⟨0, rfl⟩
          · intro t ht
            dsimp [p]
            rw [if_neg]
            intro htv; subst htv; exact ht (by simp)
        refine ⟨⟨p, hp_mem⟩, Subtype.ext ?_⟩
        have hLp : bipyramidMap u v w p = q := by
          ext i
          fin_cases i
          · change bipyramidMap u v w p 0 = x
            rw [bipyramidMap_coord0 hw_inj hw_u hw_v, hxy.1]
            exact Finset.sum_eq_zero fun k _ => by simp [p, hw_v k]
          · change bipyramidMap u v w p 1 = y
            rw [bipyramidMap_coord1 hw_inj hw_u hw_v, hxy.2]
            exact Finset.sum_eq_zero fun k _ => by simp [p, hw_v k]
          · change bipyramidMap u v w p 2 = z
            rw [bipyramidMap_coord2 huv, hzm1]
            simp [p, huv]
        show (‖bipyramidMap u v w p‖)⁻¹ • bipyramidMap u v w p = q
        rw [hLp, hqnorm, inv_one, one_smul]
    · obtain ⟨k, B, C, hB_nonneg, hC_nonneg, hBC_cos, hBC_sin⟩ :=
        bipyramid_surj_horiz (m := m) x y hxy
      set A : ℝ := |z|
      have hA_nonneg : 0 ≤ A := abs_nonneg z
      set S : ℝ := A + B + C
      have hS_pos : 0 < S := by
        have hS_nonneg : 0 ≤ S := by linarith
        have hS_ne : S ≠ 0 := by
          intro hS0
          have hB0 : B = 0 := by linarith
          have hC0 : C = 0 := by linarith
          have hx0 : x = 0 := by rw [← hBC_cos, hB0, hC0]; ring
          have hy0 : y = 0 := by rw [← hBC_sin, hB0, hC0]; ring
          exact hxy ⟨hx0, hy0⟩
        exact lt_of_le_of_ne hS_nonneg hS_ne.symm
      let pole : Fin n := if 0 ≤ z then u else v
      have hpole_disj : pole = u ∨ pole = v := by
        dsimp [pole]; split_ifs <;> simp
      have hpole_wk : pole ≠ w k := by
        rcases hpole_disj with h | h <;> rw [h]
        · exact (hw_u k).symm
        · exact (hw_v k).symm
      have hpole_wk1 : pole ≠ w (k + 1) := by
        rcases hpole_disj with h | h <;> rw [h]
        · exact (hw_u (k + 1)).symm
        · exact (hw_v (k + 1)).symm
      have hwk_ne : w k ≠ w (k + 1) := fun h => bipyramid_ne_add_one k (hw_inj h)
      let p : Fin n → ℝ := fun s =>
        if s = pole then A / S
        else if s = w k then B / S
        else if s = w (k + 1) then C / S
        else 0
      have hp_pole : p pole = A / S := by simp [p]
      have hp_wk : p (w k) = B / S := by simp [p, hpole_wk.symm]
      have hp_wk1 : p (w (k + 1)) = C / S := by simp [p, hpole_wk1.symm, hwk_ne.symm]
      have hp_supp : ∀ s ∉ ({pole, w k, w (k + 1)} : Finset (Fin n)), p s = 0 := by
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        simp [p, hs.1, hs.2.1, hs.2.2]
      have hp_nonneg : ∀ s, 0 ≤ p s := by
        intro s
        dsimp [p]
        split_ifs <;> positivity
      have hp_sum : (∑ s : Fin n, p s) = 1 := by
        have hsub : ({pole, w k, w (k + 1)} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub (fun s _ hs => hp_supp s hs)]
        rw [Finset.sum_insert (by simp [hpole_wk, hpole_wk1]), Finset.sum_pair hwk_ne,
          hp_pole, hp_wk, hp_wk1]
        have : A / S + (B / S + C / S) = (A + B + C) / S := by ring
        rw [this, div_self hS_pos.ne']
      have hp_mem : p ∈ R := by
        refine ⟨hp_nonneg, hp_sum, {pole, w k, w (k + 1)}, ?_, hp_supp⟩
        simp only [Y, Finset.mem_biUnion, Finset.mem_powerset]
        refine ⟨{pole, w k, w (k + 1)}, ?_, Finset.Subset.rfl⟩
        simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        dsimp [pole]
        split_ifs
        · exact Or.inl ⟨k, rfl⟩
        · exact Or.inr ⟨k, rfl⟩
      have hLp : bipyramidMap u v w p = S⁻¹ • q := by
        ext i
        fin_cases i
        · change bipyramidMap u v w p 0 = S⁻¹ * x
          rw [bipyramidMap_coord0 hw_inj hw_u hw_v p]
          rw [← Finset.sum_subset (Finset.subset_univ ({k, k + 1} : Finset (Fin (m + 3))))]
          · rw [Finset.sum_pair (bipyramid_ne_add_one k), hp_wk, hp_wk1, ← hBC_cos]
            ring
          · intro j _ hj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            have h0 : p (w j) = 0 := by
              apply hp_supp (w j)
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨?_, fun h => hj.1 (hw_inj h), fun h => hj.2 (hw_inj h)⟩
              rcases hpole_disj with h | h <;> rw [h]
              · exact hw_u j
              · exact hw_v j
            rw [h0, zero_mul]
        · change bipyramidMap u v w p 1 = S⁻¹ * y
          rw [bipyramidMap_coord1 hw_inj hw_u hw_v p]
          rw [← Finset.sum_subset (Finset.subset_univ ({k, k + 1} : Finset (Fin (m + 3))))]
          · rw [Finset.sum_pair (bipyramid_ne_add_one k), hp_wk, hp_wk1, ← hBC_sin]
            ring
          · intro j _ hj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            have h0 : p (w j) = 0 := by
              apply hp_supp (w j)
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨?_, fun h => hj.1 (hw_inj h), fun h => hj.2 (hw_inj h)⟩
              rcases hpole_disj with h | h <;> rw [h]
              · exact hw_u j
              · exact hw_v j
            rw [h0, zero_mul]
        · change bipyramidMap u v w p 2 = S⁻¹ * z
          rw [bipyramidMap_coord2 huv p]
          by_cases hz0 : 0 ≤ z
          · have hpu : p u = A / S := by
              have : pole = u := by simp [pole, hz0]
              rw [← this, hp_pole]
            have hpv : p v = 0 := by
              apply hp_supp v
              have : pole = u := by simp [pole, hz0]
              simp [this, huv.symm, (hw_v k).symm, (hw_v (k + 1)).symm]
            rw [hpu, hpv, sub_zero]
            dsimp [A]
            rw [abs_of_nonneg hz0]
            ring
          · push Not at hz0
            have hpv : p v = A / S := by
              have : pole = v := by simp [pole, not_le.mpr hz0]
              rw [← this, hp_pole]
            have hpu : p u = 0 := by
              apply hp_supp u
              have : pole = v := by simp [pole, not_le.mpr hz0]
              simp [this, huv, (hw_u k).symm, (hw_u (k + 1)).symm]
            rw [hpu, hpv, zero_sub]
            dsimp [A]
            rw [abs_of_neg hz0]
            ring
      refine ⟨⟨p, hp_mem⟩, Subtype.ext ?_⟩
      show (‖bipyramidMap u v w p‖)⁻¹ • bipyramidMap u v w p = q
      rw [hLp, norm_smul, hqnorm, mul_one, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hS_pos), inv_inv, smul_smul,
        mul_inv_cancel₀ hS_pos.ne', one_smul]
  exact ⟨Y, hY_sub, hY_dc,
    exists_homeomorph_sphere_of_continuous_bijection Y Φ hΦ_cont ⟨hΦ_inj, hΦ_surj⟩⟩

/-! ### Hypotheses and main reduction -/

/-- Hypothesis 1 (`d = 2`): Brown–Erdős–Sós `O(n^{5/2})` upper bound for pure 2-dimensional
simplicial complexes with no triangulated 2-sphere. -/
def H1 : Prop :=
  ∃ (C : ℝ) (N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ X : Finset (Finset (Fin n)),
      (∀ A ∈ X, ∀ B ⊆ A, B ∈ X) →
      (∀ v : Fin n, {v} ∈ X) →
      (∀ A ∈ X, ∃ F ∈ X, A ⊆ F ∧ F.card = 3) →
      (¬ ∃ Y : Finset (Finset (Fin n)), Y ⊆ X ∧ (∀ A ∈ Y, ∀ B ⊆ A, B ∈ Y) ∧
        Nonempty (↥{p : Fin n → ℝ | (∀ v, 0 ≤ p v) ∧ (∑ v, p v) = 1 ∧
          ∃ A ∈ Y, ∀ v ∉ A, p v = 0} ≃ₜ
          ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) →
      ((X.filter fun A => A.card = 3).card : ℝ) ≤ C * (n : ℝ) ^ ((5 : ℝ) / 2)

/-- Hypothesis 2 (`d ≥ 3`): higher-dimensional Newman–Pavelka upper-bound conjecture
for pure `d`-dimensional simplicial complexes with no triangulated `d`-sphere. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧
      ∀ n : ℕ, N ≤ n → ∀ X : Finset (Finset (Fin n)),
        (∀ A ∈ X, ∀ B ⊆ A, B ∈ X) →
        (∀ v : Fin n, {v} ∈ X) →
        (∀ A ∈ X, ∃ F ∈ X, A ⊆ F ∧ F.card = d + 1) →
        (¬ ∃ Y : Finset (Finset (Fin n)), Y ⊆ X ∧ (∀ A ∈ Y, ∀ B ⊆ A, B ∈ Y) ∧
          Nonempty (↥{p : Fin n → ℝ | (∀ v, 0 ≤ p v) ∧ (∑ v, p v) = 1 ∧
            ∃ A ∈ Y, ∀ v ∉ A, p v = 0} ≃ₜ
            ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) →
        ((X.filter fun A => A.card = d + 1).card : ℝ) ≤
          C * (n : ℝ) ^ ((d : ℝ) + 1 - ((d : ℝ) + 1) / ((2 : ℝ) ^ (d + 1) - 2))

/-- Main reduction combining the `d = 2` case (`H1`) and the `d ≥ 3` case (`H2`). -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2403_05364.main := by
  intro h1 h2 d hd
  by_cases hd2 : d = 2
  · subst hd2
    rcases h1 with ⟨C, N, hC, hbound⟩
    refine ⟨C, N, hC, fun n hn X hdc hv hpure hns => ?_⟩
    have hexp : ((2 : ℝ) + 1 - ((2 : ℝ) + 1) / ((2 : ℝ) ^ (2 + 1) - 2)) = (5 : ℝ) / 2 := by
      norm_num
    rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, hexp]
    exact hbound n hn X hdc hv hpure hns
  · exact h2 d (by omega)

end OMA.R_arxiv_2403_05364_R1
