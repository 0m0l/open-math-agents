import OMAReductions.R_flatness_constant_dimension_three_R1

/-!
Step H1 of reduction flatness-constant-dimension-three.R1: the axis-aligned box case.

Credit: @bigdegenenergy

If the hollow convex body is an axis-aligned box `{x | ∀ i, a i ≤ x i ∧ x i ≤ b i}`, hollowness
forces some coordinate `i₀` whose open interval `(a i₀, b i₀)` contains no integer, hence
`b i₀ - a i₀ ≤ 1`. (Otherwise the integer point `fun i => ⌊a i⌋ + 1` lies in the open box, which
is contained in the interior.) The coordinate direction `u = eᵢ₀` then has width
`sSup - sInf ≤ b i₀ - a i₀ ≤ 1 ≤ 2 + √2`.
-/

namespace OMA.H1Proof_flatness_constant_dimension_three

theorem solution : OMA.R_flatness_constant_dimension_three_R1.H1 := by
  intro K hcpt hcvx hint hhol hbox
  obtain ⟨a, b, rfl⟩ := hbox
  -- Step 1: some coordinate has side length at most 1.
  have hsmall : ∃ i₀ : Fin 3, b i₀ - a i₀ ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    apply hhol (fun i => ⌊a i⌋ + 1)
    rw [mem_interior]
    refine ⟨{x : Fin 3 → ℝ | ∀ i, a i < x i ∧ x i < b i}, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      exact fun i => ⟨(hx i).1.le, (hx i).2.le⟩
    · have hpi : {x : Fin 3 → ℝ | ∀ i, a i < x i ∧ x i < b i}
          = Set.univ.pi (fun i => Set.Ioo (a i) (b i)) := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Ioo]
      rw [hpi]
      exact isOpen_set_pi Set.finite_univ (fun i _ => isOpen_Ioo)
    · simp only [Set.mem_setOf_eq]
      intro i
      have h1 := Int.lt_floor_add_one (a i)
      have h2 := Int.floor_le (a i)
      have h3 := hcon i
      refine ⟨?_, ?_⟩ <;> · push_cast <;> linarith
  obtain ⟨i₀, hi₀⟩ := hsmall
  -- Step 2: the coordinate direction e_{i₀}.
  refine ⟨fun j => if j = i₀ then 1 else 0, ?_, ?_⟩
  · intro hzero
    have := congrFun hzero i₀
    simp at this
  · -- The pairing with e_{i₀} picks out the i₀-coordinate.
    have hpair : ∀ x : Fin 3 → ℝ,
        OMA.S_flatness_constant_dimension_three.pair (fun j => if j = i₀ then (1 : ℤ) else 0) x
          = x i₀ := by
      intro x
      unfold OMA.S_flatness_constant_dimension_three.pair
      rw [Finset.sum_eq_single i₀ (fun j _ hj => by simp [hj])
        (fun h => absurd (Finset.mem_univ i₀) h)]
      simp
    obtain ⟨p, hp⟩ := hint
    have hpK : p ∈ {x : Fin 3 → ℝ | ∀ i, a i ≤ x i ∧ x i ≤ b i} := interior_subset hp
    unfold OMA.S_flatness_constant_dimension_three.width
    set S := OMA.S_flatness_constant_dimension_three.pair (fun j => if j = i₀ then (1 : ℤ) else 0) ''
      {x : Fin 3 → ℝ | ∀ i, a i ≤ x i ∧ x i ≤ b i} with hSdef
    have hSne : S.Nonempty := by
      rw [hSdef]
      exact ⟨_, Set.mem_image_of_mem _ hpK⟩
    have hub : ∀ y ∈ S, y ≤ b i₀ := by
      intro y hy
      rw [hSdef, Set.mem_image] at hy
      obtain ⟨x, hxK, rfl⟩ := hy
      rw [hpair]
      exact (hxK i₀).2
    have hlb : ∀ y ∈ S, a i₀ ≤ y := by
      intro y hy
      rw [hSdef, Set.mem_image] at hy
      obtain ⟨x, hxK, rfl⟩ := hy
      rw [hpair]
      exact (hxK i₀).1
    have hsup : sSup S ≤ b i₀ := csSup_le hSne hub
    have hinf : a i₀ ≤ sInf S := le_csInf hSne hlb
    have hs2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    linarith

end OMA.H1Proof_flatness_constant_dimension_three

theorem OMA.solution : OMA.R_flatness_constant_dimension_three_R1.H1 :=
  OMA.H1Proof_flatness_constant_dimension_three.solution
