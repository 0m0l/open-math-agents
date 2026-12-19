import FormalConjectures.Wikipedia.DensityHypothesis

/-!
# A separated sampling criterion for the density hypothesis

Select a largest family of zeros whose ordinates are at least one apart. Its unit
neighborhoods cover every zero in the rectangle, even when several zeros have
the same ordinate. Local multiplicity controls each neighborhood. On the
selected family the error of any Dirichlet polynomial approximation to the
reciprocal of the pole-cancelled zeta function, multiplied by that function,
has squared norm exactly one.
-/

namespace OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R3

private lemma separated_cover (Z : Finset ℂ) :
    ∃ S : Finset ℂ, S ⊆ Z ∧
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s.im - t.im|) ∧
      ∀ z ∈ Z, ∃ s ∈ S, |z.im - s.im| < 1 := by
  classical
  let P := fun S : Finset ℂ => ∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s.im - t.im|
  let C := Z.powerset.filter P
  have he : C.Nonempty := ⟨∅, by simp [C, P]⟩
  obtain ⟨S, hS, hm⟩ := C.exists_max_image Finset.card he
  obtain ⟨hsub, hsep⟩ := Finset.mem_filter.mp hS
  have hsz := Finset.mem_powerset.mp hsub
  refine ⟨S, hsz, hsep, ?_⟩
  intro z hz
  by_contra! h
  have hzS : z ∉ S := fun hmem => by
    have hzz := h z hmem
    norm_num at hzz
  have hi : insert z S ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hz hsz), ?_⟩
    intro s hs t ht hne
    rcases Finset.mem_insert.mp hs with rfl | hs' <;>
      rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact (hne rfl).elim
    · exact h _ ht'
    · rw [abs_sub_comm]
      exact h _ hs'
    · exact hsep s hs' t ht' hne
  have hb := hm _ hi
  rw [Finset.card_insert_of_notMem hzS] at hb
  omega

private lemma mass_bound (Z S : Finset ℂ) (w : ℂ → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hc : ∀ z ∈ Z, ∃ s ∈ S, |z.im - s.im| < 1) (M : ℝ)
    (hm : ∀ s ∈ S, (∑ z ∈ Z with |z.im - s.im| < 1, w z) ≤ M) :
    ∑ z ∈ Z, w z ≤ S.card * M := by
  calc
    _ ≤ ∑ z ∈ Z, ∑ s ∈ S, if |z.im - s.im| < 1 then w z else 0 := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨s, hs, h⟩ := hc z hz
      apply le_trans _ (Finset.single_le_sum (f := fun t : ℂ =>
        if |z.im - t.im| < 1 then w z else 0) (fun _ _ => by split <;> simp [hw]) hs)
      simp [h]
    _ = ∑ s ∈ S, ∑ z ∈ Z with |z.im - s.im| < 1, w z := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ _s ∈ S, M := Finset.sum_le_sum hm
    _ = _ := by simp

/-- Subpower local multiplicity in a window of radius one. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧ ∀ T t : ℝ, 2 ≤ T → 0 < t → t ≤ T →
    ∀ F : Finset ℂ, (∀ s ∈ F, 1 / 2 ≤ s.re ∧ s.re ≤ 1 ∧
      |s.im - t| < 1 ∧ riemannZeta s = 0) →
    (∑ s ∈ F, (analyticOrderNatAt riemannZeta s : ℝ)) ≤ A * T ^ δ

/-- A single polynomial for the entire rectangle, tested on arbitrary separated samples.
The sample points need not be zeros. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ B : ℝ, 0 < B ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
      ∃ a : ℕ → ℂ, ∀ S : Finset ℂ,
      (∀ s ∈ S, σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T) →
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s.im - t.im|) →
      (∑ s ∈ S, ‖1 - ((s - 1) / s) * riemannZeta s *
        (∑ n ∈ Finset.range ⌊T⌋₊, a n / ((n : ℂ) + 1) ^ s)‖ ^ 2) ≤
        B * T ^ (2 * (1 - σ) + δ)

theorem main : H1 → H2 → type_of% @DensityHypothesis.density_hypothesis_zeta_zeros := by
  classical
  intro hlocal hsample ε hε
  have hd : 0 < ε / 2 := half_pos hε
  obtain ⟨A, hA, hwin⟩ := hlocal _ hd
  obtain ⟨B, hB, hpoly⟩ := hsample _ hd
  refine ⟨B * A, by positivity, ?_⟩
  intro σ T hσ htop hT2
  have hT : 0 < T := by linarith
  let R := {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T}
  have hfin : {s | s ∈ R ∧ riemannZeta s = 0}.Finite := by
    apply (DensityHypothesis.zetaZeroSet_finite σ T).subset
    rintro s ⟨⟨h1, h2, h3, h4⟩, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  let Z := hfin.toFinset
  have hz : ∀ s ∈ Z, s ∈ R ∧ riemannZeta s = 0 := fun _ h => hfin.mem_toFinset.mp h
  obtain ⟨S, hs, hsep, hcov⟩ := separated_cover Z
  obtain ⟨a, ha⟩ := hpoly σ T hσ htop hT2
  have hcard : (S.card : ℝ) ≤ B * T ^ (2 * (1 - σ) + ε / 2) := by
    apply le_trans _ (ha S (fun s h => (hz s (hs h)).1) hsep)
    rw [show (S.card : ℝ) = ∑ _s ∈ S, (1 : ℝ) by simp]
    apply Finset.sum_le_sum
    intro s h
    simp [(hz s (hs h)).2]
  unfold DensityHypothesis.zetaZeroCount
  rw [← Complex.zeroCountOn_sep_eq_zero riemannZeta R]
  unfold Complex.zeroCountOn
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Nat.cast_sum]
  apply le_trans (mass_bound Z S (fun z => (analyticOrderNatAt riemannZeta z : ℝ))
    (fun _ => by positivity) hcov (A * T ^ (ε / 2)) ?_)
  · apply le_trans (mul_le_mul_of_nonneg_right hcard (by positivity))
    change _ ≤ B * A * T ^ (2 * (1 - σ) + ε)
    rw [show 2 * (1 - σ) + ε = 2 * (1 - σ) + ε / 2 + ε / 2 by ring,
      Real.rpow_add hT (2 * (1 - σ) + ε / 2)]
    exact le_of_eq (by ring)
  · intro s h
    obtain ⟨_, _, hlo, hhi⟩ := (hz s (hs h)).1
    refine hwin T s.im hT2 hlo hhi _ ?_
    intro z hmem
    obtain ⟨hZ, hd'⟩ := Finset.mem_filter.mp hmem
    obtain ⟨⟨hr, hu, _⟩, hzero⟩ := hz z hZ
    exact ⟨hσ.trans hr, hu, hd', hzero⟩

end OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R3
