import OMAStatements.S_mo_293805

/-!
Source: https://mathoverflow.net/questions/293805
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: algebraic model of Thomason inverting the Bott element. For a commutative ring R and an element b, the kernel of the localization map R -> R[1/b] is exactly the b-power torsion; this is the exact measure of what is lost in passing from a ring of K-groups to its Bott-inverted (etale) version in degree-wise algebra. No K-theory spectra, no etale cohomology and no long exact sequence are formalized.
-/

open OMA.S_mo_293805

theorem OMA.solution : type_of% @OMA.S_mo_293805.main := by
  intro R _ b x
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers b)]
  constructor
  · rintro ⟨⟨_, n, rfl⟩, h⟩
    exact ⟨n, h⟩
  · rintro ⟨n, h⟩
    exact ⟨⟨b ^ n, n, rfl⟩, h⟩
