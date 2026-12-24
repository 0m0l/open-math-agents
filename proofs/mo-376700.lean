import OMAStatements.S_mo_376700

open OMA.S_mo_376700

namespace OMA.P_mo_376700

lemma fibre_eq_span_column {r s : ℕ} {A : Fin (s+1) → V r}
    {i : Fin (s+1)} (hi : A i ≠ 0) {L : Submodule ℂ (V r)}
    (hL : L ∈ fibre A) : L = Submodule.span ℂ {A i} := by
  obtain ⟨⟨v, _, rfl⟩, hcols⟩ := hL
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hcols i)
  have hc0 : c ≠ 0 := by
    intro hz
    apply hi
    simpa [hz] using hc.symm
  rw [← hc, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc0)]

lemma stalk_nontrivial (r s : ℕ) (j : ℤ) :
    Nontrivial (stalk r s j) ↔
      ∃ i : ℕ, i ≤ r ∧ j = 2*(i : ℤ) - ((r : ℤ)+s+1) := by
  constructor
  · intro h
    letI := h
    obtain ⟨f, g, hfg⟩ := exists_pair_ne (stalk r s j)
    have hcell : Nonempty {i : Fin (r+1) // 2*(i.val : ℤ) = (r : ℤ)+s+1+j} := by
      by_contra hn
      apply hfg
      funext i
      exact (hn ⟨i⟩).elim
    obtain ⟨⟨i, hi⟩⟩ := hcell
    have hlt := i.isLt
    exact ⟨i.val, by omega, by omega⟩
  · rintro ⟨i, hi, hj⟩
    let cell : {a : Fin (r+1) // 2*(a.val : ℤ) = (r : ℤ)+s+1+j} :=
      ⟨⟨i, by omega⟩, by change 2*(i : ℤ) = (r : ℤ)+s+1+j; omega⟩
    refine ⟨⟨(fun _ => 1), (fun _ => 0), ?_⟩⟩
    intro h
    exact one_ne_zero (congrFun h cell)

lemma costalk_nontrivial (r s : ℕ) (j : ℤ) :
    Nontrivial (costalk r s j) ↔
      ∃ i : ℕ, i ≤ r ∧ j = (r : ℤ)+s+1 - 2*(i : ℤ) := by
  change Nontrivial (Module.Dual ℂ (stalk r s (-j))) ↔ _
  rw [Module.nontrivial_dual_iff ℂ, stalk_nontrivial]
  constructor <;> rintro ⟨i, hi, hj⟩ <;> exact ⟨i, hi, by omega⟩

end OMA.P_mo_376700

open OMA.P_mo_376700

theorem OMA.solution : type_of% @OMA.S_mo_376700.main := by
  intro r s hr hrs
  refine ⟨?_, ?_, by omega, stalk_nontrivial r s, costalk_nontrivial r s, ?_⟩
  · ext L
    simp [fibre]
  · intro A hA hne
    obtain ⟨L, hL⟩ := hne
    have hcol : ∃ i, A i ≠ 0 := by
      by_contra hn
      apply hA
      funext i
      by_contra hi
      exact hn ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hcol
    exact ⟨L, hL, fun L' hL' =>
      (fibre_eq_span_column hi hL').trans (fibre_eq_span_column hi hL).symm⟩
  · intro k
    let d : ℤ := (r : ℤ)+s+1
    have hs₀ : Nontrivial (stalk r s (-d)) :=
      (stalk_nontrivial r s _).mpr ⟨0, Nat.zero_le r, by dsimp [d]; omega⟩
    have hs₁ : Nontrivial (stalk r s (2-d)) :=
      (stalk_nontrivial r s _).mpr ⟨1, hr, rfl⟩
    have hc₀ : Nontrivial (costalk r s d) :=
      (costalk_nontrivial r s _).mpr ⟨0, Nat.zero_le r, by dsimp [d]; omega⟩
    have hc₁ : Nontrivial (costalk r s (d-2)) :=
      (costalk_nontrivial r s _).mpr ⟨1, hr, rfl⟩
    constructor
    · by_cases h : -d = k
      · exact ⟨2-d, by omega, hs₁⟩
      · exact ⟨-d, h, hs₀⟩
    · by_cases h : d = k
      · exact ⟨d-2, by omega, hc₁⟩
      · exact ⟨d, h, hc₀⟩
