import OMAStatements.S_mo_311818

open OMA.S_mo_311818
open scoped BigOperators
open scoped Classical

namespace OMA.P_mo_311818

open Representation

variable {G : Type} [Group G] [Fintype G]
variable {U W : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

noncomputable def weight (r : Representation ℂ G U) : ℂ :=
  (Module.finrank ℂ U : ℂ) / (Fintype.card G : ℂ)

noncomputable def Q (r : Representation ℂ G U) : (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun f g := ∑ x : G, (weight r * r.character x⁻¹) * f (g * x)
  map_add' f h := by ext g; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by ext g; simp [Finset.mul_sum, mul_left_comm]

set_option maxHeartbeats 800000 in
lemma central (r : Representation ℂ G U) (s : Representation ℂ G W)
    [s.IsIrreducible] [r.IsIrreducible] :
    (∑ x : G, (weight r * r.character x⁻¹) • s x : W →ₗ[ℂ] W) =
      if Nonempty (r.Equiv s) then LinearMap.id else 0 := by
  classical
  let T : W →ₗ[ℂ] W := ∑ x : G, (weight r * r.character x⁻¹) • s x
  have comm (g : G) (v : W) : T (s g v) = s g (T v) := by
    simp only [T, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      ← Module.End.mul_apply, ← map_mul]
    refine Fintype.sum_equiv ((Equiv.mulLeft g⁻¹).trans (Equiv.mulRight g)) _ _ ?_
    intro x
    change (weight r * r.character x⁻¹) • s (x * g) v =
      (weight r * r.character (g⁻¹ * x * g)⁻¹) • s (g * (g⁻¹ * x * g)) v
    have ha : (g⁻¹ * x * g)⁻¹ = g⁻¹ * x⁻¹ * g := by group
    have hc : r.character (g⁻¹ * x⁻¹ * g) = r.character x⁻¹ := by
      simpa only [inv_inv] using r.char_conj x⁻¹ g⁻¹
    rw [ha, hc]
    congr 3
    group
  let A := T.intertwiningMap_of_isIntertwiningMap s s comm
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := s)).2 A
  have hT : T = c • LinearMap.id := by
    have h := congrArg (fun a : IntertwiningMap s s => a.toLinearMap) hc
    exact h.symm
  have hcard : (Nat.card G : ℂ) ≠ 0 := by
    rw [← Fintype.card_eq_nat_card]; exact_mod_cast Fintype.card_ne_zero
  letI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hcard
  have horth := s.char_orthonormal r
  have htrace : LinearMap.trace ℂ W T =
      weight r * ∑ x : G, s.character x * r.character x⁻¹ := by
    simp only [T, map_sum, map_smul, Representation.character, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have htr := congrArg (LinearMap.trace ℂ W) hT
  rw [htrace, map_smul, LinearMap.trace_id, smul_eq_mul] at htr
  rw [← Fintype.card_eq_nat_card] at horth
  have hh : weight r * ∑ x : G, s.character x * r.character x⁻¹ =
      (Module.finrank ℂ U : ℂ) * (if Nonempty (r.Equiv s) then 1 else 0) := by
    rw [weight, div_eq_mul_inv, mul_assoc, horth]
  rw [hh] at htr
  change T = _
  by_cases hzero : Module.finrank ℂ W = 0
  · haveI : Subsingleton W := Module.finrank_zero_iff.mp hzero
    exact Subsingleton.elim _ _
  have hn : (Module.finrank ℂ W : ℂ) ≠ 0 := by exact_mod_cast hzero
  split_ifs at htr ⊢ with he
  · obtain ⟨e⟩ := he
    have hr := e.toLinearEquiv.finrank_eq
    rw [hr] at htr
    simp only [mul_one] at htr
    have : c = 1 := by apply (mul_right_cancel₀ hn); simpa using htr.symm
    simp [hT, this]
  · have : c = 0 := by simpa [hn] using htr.symm
    simp [hT, this]

lemma Q_coeff (r : Representation ℂ G U) (s : Representation ℂ G W)
    [r.IsIrreducible] [s.IsIrreducible] (f : G → ℂ) (hf : f ∈ coeff s) :
    Q r f = if Nonempty (r.Equiv s) then f else 0 := by
  classical
  let L : (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
    if Nonempty (r.Equiv s) then LinearMap.id else 0
  have h : Q r f = L f := by
    apply LinearMap.eqOn_span _ hf
    rintro _ ⟨v, φ, rfl⟩
    ext g
    change (∑ x : G, (weight r * r.character x⁻¹) * φ (s (g * x) v)) = _
    have ht : (∑ x : G, (weight r * r.character x⁻¹) * φ (s (g * x) v)) =
        φ (s g ((∑ x : G, (weight r * r.character x⁻¹) • s x : W →ₗ[ℂ] W) v)) := by
      simp [map_mul, Module.End.mul_apply, LinearMap.sum_apply, map_sum, map_smul]
    rw [ht, central r s]
    by_cases he : Nonempty (r.Equiv s) <;> simp [L, he]
  by_cases he : Nonempty (r.Equiv s) <;> simpa [L, he] using h

lemma char_mem (r : Representation ℂ G U) (a : G) :
    (fun g => r.character (a⁻¹ * g)) ∈ coeff r := by
  classical
  let b := Module.finBasis ℂ U
  have h : (fun g => r.character (a⁻¹ * g)) =
      ∑ k, (fun g => (b.coord k ∘ₗ r a⁻¹) (r g (b k))) := by
    ext g
    simp [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace,
      LinearMap.toMatrix_apply, map_mul, Module.End.mul_apply, Module.Basis.coord_apply]
  rw [h]
  exact Submodule.sum_mem _ fun k _ => Submodule.subset_span ⟨b k, b.coord k ∘ₗ r a⁻¹, rfl⟩

end OMA.P_mo_311818

open OMA.P_mo_311818 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_311818.main := by
  classical
  intro G _ _ ι _ V _ _ _ ρ hirr hne
  let P : (G × G → ℂ) →ₗ[ℂ] (G × G → ℂ) :=
    { toFun := fun F p => ∑ i, ∑ x : G, ∑ y : G,
        (weight (ρ i)) ^ 2 * (ρ i).character x⁻¹ * (ρ i).character y⁻¹ * F (p.1 * x, p.2 * y)
      map_add' := by intros; ext p; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intros; ext p; simp [Finset.mul_sum, mul_left_comm] }
  have hp (f h : G → ℂ) : P (prod f h) =
      ∑ i, prod (Q (ρ i) f) (Q (ρ i) h) := by
    ext p
    change (∑ i, ∑ x : G, ∑ y : G, _) = _
    simp only [Finset.sum_apply, prod, Q, LinearMap.coe_mk, AddHom.coe_mk]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  have hQ (i j : ι) (f : G → ℂ) (hf : f ∈ coeff (ρ j)) :
      Q (ρ i) f = if i = j then f else 0 := by
    haveI := hirr i
    haveI := hirr j
    rw [Q_coeff _ _ _ hf]
    by_cases e : i = j
    · subst j
      simp [show Nonempty ((ρ i).Equiv (ρ i)) from ⟨Representation.Equiv.refl _⟩]
    · simp [e, hne i j e]
  have hfix (i : ι) (f h : G → ℂ) (hf : f ∈ coeff (ρ i)) (hh : h ∈ coeff (ρ i)) :
      P (prod f h) = prod f h := by
    rw [hp, Finset.sum_eq_single i]
    · simp [hQ i i f hf, hQ i i h hh]
    · intro j _ hj
      funext p
      simp [hQ j i f hf, hj, prod]
    · simp
  have hrange (F : G × G → ℂ) : P F ∈ tied ρ := by
    have h : P F = ∑ i, ∑ a : G, ∑ b : G, ((weight (ρ i)) ^ 2 * F (a,b)) •
        prod (fun g => (ρ i).character (a⁻¹ * g)) (fun g => (ρ i).character (b⁻¹ * g)) := by
      ext p
      change (∑ i, ∑ x : G, ∑ y : G, _) = _
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, prod]
      apply Finset.sum_congr rfl
      intro i _
      apply Fintype.sum_equiv (Equiv.mulLeft p.1)
      intro x
      apply Fintype.sum_equiv (Equiv.mulLeft p.2)
      intro y
      simp only [Equiv.coe_mulLeft, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      ring
    rw [h]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun a _ =>
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨i, _, _, char_mem _ _, char_mem _ _, rfl⟩
  refine ⟨P, fun F p => rfl, ?_, hrange, hfix, ?_⟩
  · apply LinearMap.ext
    intro F
    change P (P F) = P F
    have h : P (P F) = (LinearMap.id : (G × G → ℂ) →ₗ[ℂ] (G × G → ℂ)) (P F) := by
      apply LinearMap.eqOn_span _ (hrange F)
      rintro _ ⟨i, f, h, hf, hh, rfl⟩
      exact hfix i f h hf hh
    exact h
  · intro i j hij f h hf hh
    rw [hp]
    apply Finset.sum_eq_zero
    intro k _
    rw [hQ k i f hf, hQ k j h hh]
    by_cases e : k = i
    · subst k
      ext p
      simp [hij, prod]
    · ext p
      simp [e, prod]
