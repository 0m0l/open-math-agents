import OMAStatements.S_mo_464189

/-! Credit: @bigdegenenergy -/

namespace OMA.R_mo_464189_R1

open OMA.S_mo_464189 (ZerosAt)

/-- The open critical strip has a zero-free band just above the real axis. -/
def H1 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → IsEmpty (ZerosAt t)

/-- At and above a positive cutoff with a zero-free band below it, zeros at
one height are unique. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → (∀ t : ℝ, 0 < t → t < ε → IsEmpty (ZerosAt t)) →
    ∀ t : ℝ, ε ≤ t → ∀ z w : ZerosAt t, z = w

/-- At and above such a cutoff, every zero in the open strip is simple. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → (∀ t : ℝ, 0 < t → t < ε → IsEmpty (ZerosAt t)) →
    ∀ t : ℝ, ε ≤ t → ∀ z : ZerosAt t, deriv riemannZeta z.val ≠ 0

/-- Bound the portion of the strip up to height one by a compact disk.
Adjoining one to the positive ordinates in that disk gives a nonempty finite
set whose minimum is a suitable cutoff. -/
theorem zeroFreeBand : H1 := by
  classical
  let S := Metric.closedBall (0 : ℂ) 2 ∩ riemannZetaZeros
  have hS : S.Finite :=
    (isCompact_closedBall (0 : ℂ) 2).inter_riemannZetaZeros_finite
  let A : Set ℝ := insert 1 (Complex.im '' (S ∩ {s : ℂ | 0 < s.im}))
  have hA : A.Finite := (hS.inter_of_left _).image Complex.im |>.insert 1
  have h1 : (1 : ℝ) ∈ hA.toFinset := by
    apply hA.mem_toFinset.mpr
    exact Set.mem_insert _ _
  let ε := hA.toFinset.min' ⟨1, h1⟩
  have hεA : ε ∈ A := hA.mem_toFinset.mp (Finset.min'_mem _ _)
  have hε : 0 < ε := by
    rcases Set.mem_insert_iff.mp hεA with he | he
    · rw [he]
      exact zero_lt_one
    · obtain ⟨s, hs, heq⟩ := he
      rw [← heq]
      exact hs.2
  have hε₁ : ε ≤ 1 := Finset.min'_le _ _ h1
  refine ⟨ε, hε, ?_⟩
  intro t ht htε
  refine ⟨fun z => ?_⟩
  have hre : 0 < z.val.re := z.property.1
  have hre₁ : z.val.re < 1 := z.property.2.1
  have him : z.val.im = t := z.property.2.2.1
  have hball : z.val ∈ Metric.closedBall (0 : ℂ) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (Complex.norm_le_abs_re_add_abs_im z.val).trans
    rw [abs_of_pos hre, him, abs_of_pos ht]
    linarith
  have htA : t ∈ A :=
    Set.mem_insert_of_mem _
      ⟨z.val, ⟨⟨hball, mem_riemannZetaZeros.mpr z.property.2.2.2⟩,
        show 0 < z.val.im from him.symm ▸ ht⟩, him⟩
  have hle : ε ≤ t := Finset.min'_le _ _ (hA.mem_toFinset.mpr htA)
  exact (not_lt_of_ge hle) htε

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_464189.main := by
  rintro ⟨ε, hε, hband⟩ hunique hsimple t ht
  rcases lt_or_ge t ε with hlow | hhigh
  · exact ⟨fun z _ => (hband t ht hlow).false z |>.elim,
      fun z => (hband t ht hlow).false z |>.elim⟩
  · exact ⟨hunique ε hε hband t hhigh, hsimple ε hε hband t hhigh⟩

end OMA.R_mo_464189_R1
