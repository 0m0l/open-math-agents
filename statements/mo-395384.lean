import Mathlib

/-!
# Relating `CP^{n+m+1}` to a product `CP^n × CP^m × [0,1]` collapsed at the two ends
Source: https://mathoverflow.net/questions/395384
The asker writes a unit vector of `ℂ^{n+m}` as `(u, w)` and considers the map
`[(u,w)] ↦ [[u], [w], |u|²]` into `(CP^{n-1} × CP^{m-1} × [0,1]) / ~`, where `CP^{n-1}` is
collapsed at `0` and `CP^{m-1}` at `1`.  They ask whether this is well known and note that it is
neither injective (the relative phase of `u` and `w` is lost) nor smooth.

Here (with `CP^n = Projectivization ℂ (Fin (n+1) → ℂ)`, quotient topology, and the Euclidean
norm squared `nsq u = ∑ |u_i|²`, normalised so that `t = |u|²/(|u|²+|w|²)`), the claim is: the map
`φ` is well defined and CONTINUOUS into the quotient space, SURJECTIVE, given by the stated formulas
(and at `u = 0` or `w = 0` by the collapsed formulas), and its fibres are EXACTLY the orbits of the
circle action `[(u,w)] ↦ [(θ u, w)]`, `|θ| = 1` (the relative phase).
-/

namespace OMA.S_mo_395384

/-- The classical topology on a complex projective space: the quotient topology of the nonzero
vectors. -/
noncomputable instance (ι : Type) : TopologicalSpace (Projectivization ℂ (ι → ℂ)) :=
  TopologicalSpace.coinduced
    (Projectivization.mk' ℂ : {v : ι → ℂ // v ≠ 0} → Projectivization ℂ (ι → ℂ)) inferInstance

/-- Squared Euclidean norm. -/
noncomputable def nsq {ι : Type} [Fintype ι] (u : ι → ℂ) : ℝ := ∑ i, ‖u i‖ ^ 2

/-- `t = |u|² / (|u|² + |w|²)` as a point of `[0,1]`. -/
noncomputable def tt {A B : Type} [Fintype A] [Fintype B] (u : A → ℂ) (w : B → ℂ) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨nsq u / (nsq u + nsq w), by
    have h1 : 0 ≤ nsq u := Finset.sum_nonneg fun i _ => by positivity
    have h2 : 0 ≤ nsq w := Finset.sum_nonneg fun i _ => by positivity
    exact ⟨div_nonneg h1 (add_nonneg h1 h2), div_le_one_of_le₀ (by linarith) (add_nonneg h1 h2)⟩⟩

/-- `CP^n × CP^m × [0,1]`. -/
abbrev Y (n m : ℕ) : Type :=
  Projectivization ℂ (Fin (n + 1) → ℂ) × (Projectivization ℂ (Fin (m + 1) → ℂ) × Set.Icc (0 : ℝ) 1)

/-- The relation collapsing `CP^n` at `t = 0` and `CP^m` at `t = 1`. -/
def collapse (n m : ℕ) : Setoid (Y n m) where
  r x y := x.2.2 = y.2.2 ∧ (x.2.2 = 0 ∨ x.1 = y.1) ∧ (x.2.2 = 1 ∨ x.2.1 = y.2.1)
  iseqv := by
    refine ⟨fun x => ⟨rfl, Or.inr rfl, Or.inr rfl⟩, ?_, ?_⟩
    · rintro x y ⟨h1, h2, h3⟩
      refine ⟨h1.symm, ?_, ?_⟩
      · rcases h2 with h | h
        · exact Or.inl (h1 ▸ h)
        · exact Or.inr h.symm
      · rcases h3 with h | h
        · exact Or.inl (h1 ▸ h)
        · exact Or.inr h.symm
    · rintro x y z ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
      refine ⟨h1.trans k1, ?_, ?_⟩
      · rcases h2 with h | h
        · exact Or.inl h
        · rcases k2 with k | k
          · exact Or.inl (h1 ▸ k)
          · exact Or.inr (h.trans k)
      · rcases h3 with h | h
        · exact Or.inl h
        · rcases k3 with k | k
          · exact Or.inl (h1 ▸ k)
          · exact Or.inr (h.trans k)

theorem main : ∀ n m : ℕ,
    ∃ φ : Projectivization ℂ (Fin (n + 1) ⊕ Fin (m + 1) → ℂ) → Quotient (collapse n m),
      Continuous φ ∧ Function.Surjective φ ∧
      -- the asker's formula where both parts are nonzero
      (∀ (u : Fin (n + 1) → ℂ) (w : Fin (m + 1) → ℂ) (hu : u ≠ 0) (hw : w ≠ 0)
          (h : Sum.elim u w ≠ 0),
        φ (Projectivization.mk ℂ (Sum.elim u w) h) =
          Quotient.mk (collapse n m)
            (Projectivization.mk ℂ u hu, Projectivization.mk ℂ w hw, tt u w)) ∧
      -- the collapsed ends
      (∀ (u : Fin (n + 1) → ℂ) (hu : u ≠ 0) (h : Sum.elim u (0 : Fin (m + 1) → ℂ) ≠ 0)
          (b : Projectivization ℂ (Fin (m + 1) → ℂ)),
        φ (Projectivization.mk ℂ (Sum.elim u 0) h) =
          Quotient.mk (collapse n m) (Projectivization.mk ℂ u hu, b, 1)) ∧
      (∀ (w : Fin (m + 1) → ℂ) (hw : w ≠ 0) (h : Sum.elim (0 : Fin (n + 1) → ℂ) w ≠ 0)
          (a : Projectivization ℂ (Fin (n + 1) → ℂ)),
        φ (Projectivization.mk ℂ (Sum.elim 0 w) h) =
          Quotient.mk (collapse n m) (a, Projectivization.mk ℂ w hw, 0)) ∧
      -- the fibres of `φ` are exactly the orbits of the relative phase circle
      (∀ (v v' : Fin (n + 1) ⊕ Fin (m + 1) → ℂ) (hv : v ≠ 0) (hv' : v' ≠ 0),
        φ (Projectivization.mk ℂ v hv) = φ (Projectivization.mk ℂ v' hv') ↔
          ∃ θ c : ℂ, ‖θ‖ = 1 ∧ c ≠ 0 ∧
            (∀ a, v' (Sum.inl a) = c * θ * v (Sum.inl a)) ∧ (∀ b, v' (Sum.inr b) = c * v (Sum.inr b))) := by
  sorry

end OMA.S_mo_395384
