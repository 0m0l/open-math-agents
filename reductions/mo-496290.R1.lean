import OMAStatements.S_mo_496290

namespace OMA.R_mo_496290_R1

open OMA.S_mo_496290 (IsCollineation IsTransitivePair IsLenzBarlottiTypeI6)

-- Credit: @bigdegenenergy

/-- The point-transitive special case is excluded. -/
def H1 : Prop :=
  ∀ (P L : Type) [Membership P L] [Configuration.ProjectivePlane P L],
    (∀ p q : P, ∃ (σ : P ≃ P) (τ : L ≃ L), IsCollineation σ τ ∧ σ p = q) →
    ¬ IsLenzBarlottiTypeI6 P L

/-- The remaining construction problem: a type I.6 plane with more than one point orbit. -/
def H2 : Prop :=
  ∃ (P L : Type) (_ : Membership P L) (_ : Configuration.ProjectivePlane P L),
    IsLenzBarlottiTypeI6 P L ∧
      ¬ (∀ p q : P, ∃ (σ : P ≃ P) (τ : L ≃ L), IsCollineation σ τ ∧ σ p = q)

/-- Conjugation by a collineation carries transitive pairs to transitive pairs. -/
lemma transport_pair {P L : Type} [Membership P L]
    {σ : P ≃ P} {τ : L ≃ L} (h : IsCollineation σ τ)
    {p : P} {A : L} (hpA : IsTransitivePair p A) : IsTransitivePair (σ p) (τ A) := by
  have back (z : P) (M : L) : σ.symm z ∈ τ.symm M ↔ z ∈ M := by
    simpa using (h (σ.symm z) (τ.symm M)).symm
  intro x y hxp hxA hyp hyA hline
  obtain ⟨M, hpM, hxM, hyM⟩ := hline
  have hx : σ.symm x ≠ p := by
    intro e
    apply hxp
    simpa using congrArg σ e
  have hy : σ.symm y ≠ p := by
    intro e
    apply hyp
    simpa using congrArg σ e
  have hxa : σ.symm x ∉ A := fun hm => hxA (by simpa using (h _ _).mpr hm)
  have hya : σ.symm y ∉ A := fun hm => hyA (by simpa using (h _ _).mpr hm)
  have hpm : p ∈ τ.symm M := by simpa using (back (σ p) M).mpr hpM
  obtain ⟨u, v, huv, hu, hv, hxy⟩ :=
    hpA (σ.symm x) (σ.symm y) hx hxa hy hya
      ⟨τ.symm M, hpm, (back x M).mpr hxM, (back y M).mpr hyM⟩
  refine ⟨(σ.symm.trans u).trans σ, (τ.symm.trans v).trans τ, ?_, ?_, ?_, ?_⟩
  · intro z N
    change σ (u (σ.symm z)) ∈ τ (v (τ.symm N)) ↔ z ∈ N
    exact (h _ _).trans ((huv _ _).trans (back z N))
  · intro z hz
    have hza : σ.symm z ∈ A := by simpa using (back z (τ A)).mpr hz
    change σ (u (σ.symm z)) = z
    rw [hu _ hza, Equiv.apply_symm_apply]
  · intro N hN
    have hpN : p ∈ τ.symm N := by simpa using (back (σ p) N).mpr hN
    change τ (v (τ.symm N)) = N
    rw [hv _ hpN, Equiv.apply_symm_apply]
  · change σ (u (σ.symm x)) = y
    rw [hxy, Equiv.apply_symm_apply]

/-- H1 holds: the distinguished point is not a centre, but another point on its line is. -/
theorem point_transitive_excluded : H1 := by
  intro P L inc plane hpoint hi6
  obtain ⟨A, c, F, hc, _, _, hs, hfig⟩ := hi6
  obtain ⟨z, hz⟩ := Configuration.Nondegenerate.exists_point (P := P) A
  have hcz : c ≠ z := fun e => hz (e ▸ hc)
  obtain ⟨hcM, hzM⟩ := Configuration.ProjectivePlane.mkLine_ax (L := L) hcz
  have hMA : Configuration.ProjectivePlane.mkLine (L := L) hcz ≠ A :=
    fun e => hz (e ▸ hzM)
  obtain ⟨p, hpA, hpc, _⟩ := hs _ hcM hMA
  have hp : IsTransitivePair p (F p) := (hfig p (F p)).mpr ⟨hpA, hpc, rfl⟩
  obtain ⟨σ, τ, hσ, hσp⟩ := hpoint p c
  have hcentre : IsTransitivePair c (τ (F p)) := hσp ▸ transport_pair hσ hp
  exact ((hfig c _).mp hcentre).2.1 rfl

-- The forward implication uses H1 to show that the remaining case loses no witnesses.
-- The backward implication simply forgets the extra orbit information.
theorem main : H1 → H2 → type_of% @OMA.S_mo_496290.main := by
  intro h1 h2
  have hexact : (∃ (P L : Type) (_ : Membership P L) (_ : Configuration.ProjectivePlane P L),
      IsLenzBarlottiTypeI6 P L) ↔ H2 := by
    constructor
    · rintro ⟨P, L, inc, plane, hI6⟩
      exact ⟨P, L, inc, plane, hI6, fun hpoint => h1 P L hpoint hI6⟩
    · rintro ⟨P, L, inc, plane, hI6, _⟩
      exact ⟨P, L, inc, plane, hI6⟩
  exact hexact.mpr h2

end OMA.R_mo_496290_R1
