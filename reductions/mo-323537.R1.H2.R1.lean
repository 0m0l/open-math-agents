import OMAReductions.R_mo_323537_R1

-- Reduction mo-323537.R1.H2.R1 of step mo-323537.R1.H2
-- Credit: @treybeathard-jpg

noncomputable section
namespace OMA.R_mo_323537_R1_H2_R1

private theorem sections {X : Type} [MetricSpace X] (n : ℕ)
    (C : Type) [Group C] [TopologicalSpace C] [CompactSpace C]
    (φ : (Multiplicative (EuclideanSpace ℝ (Fin n)) × C) →* (X ≃ᵢ X))
    (o : X)
    (horbit : IsOpenQuotientMap (fun g => φ g o))
    (hstab : IsCompact {g | φ g o = o}) :
    ∃ (q : X → EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin n) → X ≃ᵢ X),
      UniformContinuous q ∧ IsCompact {x | q x = 0} ∧
        (∀ v x, q (s v x) = v + q x) ∧
        ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ v w, dist v w < δ →
          ∀ x, q x = 0 → dist x ((s v).symm (s w x)) < ε := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let G := Multiplicative E × C
  let p : G → E := fun g => g.1.toAdd
  have hp : Continuous p := continuous_fst
  have hp_mul (g h : G) : p (g * h) = p g + p h := rfl
  have hp_inv (g : G) : p g⁻¹ = -p g := rfl
  have hkill (g : G) (hg : φ g o = o) : p g = 0 := by
    have hbound := (hstab.image hp).isBounded
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hbound
    have hfixed (m : ℕ) : φ (g ^ m) o = o := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, map_mul, IsometryEquiv.mul_apply, hg, ih]
    by_contra hn
    have hpos : 0 < ‖p g‖ := norm_pos_iff.mpr hn
    obtain ⟨m, hm⟩ := exists_nat_gt (R / ‖p g‖)
    have hb : p (g ^ m) ∈ Metric.closedBall (0 : E) R :=
      hR ⟨g ^ m, hfixed m, rfl⟩
    have hpow (k : ℕ) : p (g ^ k) = k • p g := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, hp_mul, ih, succ_nsmul]
    have hb' : ‖m • p g‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right, hpow] using hb
    rw [RCLike.norm_nsmul ℝ, nsmul_eq_mul] at hb'
    exact (not_lt_of_ge hb') ((div_lt_iff₀ hpos).mp hm)
  have hsame (g h : G) (heq : φ g o = φ h o) : p g = p h := by
    have hf : φ (h⁻¹ * g) o = o := by
      rw [map_mul, IsometryEquiv.mul_apply, heq, map_inv, IsometryEquiv.inv_apply_self]
    have hh := hkill (h⁻¹ * g) hf
    rw [hp_mul, hp_inv, neg_add_eq_zero] at hh
    exact hh.symm
  let q : X → E := fun x => p (Classical.choose (horbit.surjective x))
  have hq (g : G) : q (φ g o) = p g :=
    hsame _ _ (Classical.choose_spec (horbit.surjective (φ g o)))
  have hact (g : G) (x : X) : q (φ g x) = p g + q x := by
    obtain ⟨h, rfl⟩ := horbit.surjective x
    rw [← IsometryEquiv.mul_apply, ← map_mul, hq, hp_mul, hq]
  have hqc : Continuous q :=
    horbit.continuous_comp_iff.mp ((show (q ∘ fun g => φ g o) = p from funext hq).symm ▸ hp)
  have hqu : UniformContinuous q := by
    refine Metric.uniformContinuous_iff.mpr ?_
    intro ε hε
    obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp (hqc.continuousAt (x := o)) ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x y hxy
    obtain ⟨g, rfl⟩ := horbit.surjective x
    let z := (φ g)⁻¹ y
    have hz : φ g z = y := IsometryEquiv.apply_inv_self (φ g) y
    have hdist : dist z o < δ := by
      rw [← (φ g).isometry.dist_eq, hz, dist_comm]
      exact hxy
    have hε' := hc hdist
    rw [← hz, hact g o, hact g z, dist_add_left, dist_comm]
    exact hε'
  let s : E → X ≃ᵢ X := fun v => φ (Multiplicative.ofAdd v, 1)
  have hK : IsCompact {x | q x = 0} := by
    have he : {x | q x = 0} = Set.range (fun c : C => φ (1, c) o) := by
      ext x
      constructor
      · intro hx
        obtain ⟨g, rfl⟩ := horbit.surjective x
        change q (φ g o) = 0 at hx
        rw [hq] at hx
        have hg : g.1 = 1 := hx
        exact ⟨g.2, by rw [← hg]⟩
      · rintro ⟨c, rfl⟩
        exact hq (1, c)
    rw [he]
    exact isCompact_range (horbit.continuous.comp (continuous_const.prodMk continuous_id))
  refine ⟨q, s, hqu, hK, fun v x => hact (Multiplicative.ofAdd v, 1) x, ?_⟩
  intro ε hε
  have hscont : Continuous (fun u : E => s u o) :=
    horbit.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨δ, hδ, hmove⟩ := Metric.continuousAt_iff.mp
    (hscont.continuousAt (x := 0)) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro v w hvw x _
  have hdist : dist (w - v) 0 < δ := by
    rw [dist_zero_right, ← dist_eq_norm, dist_comm]
    exact hvw
  have hm := hmove hdist
  have hso : s 0 o = o := by
    change φ (1 : G) o = o
    simp
  rw [hso, dist_comm] at hm
  have hinv : (s v).symm * s w = s (w - v) := by
    change (s v)⁻¹ * s w = s (w - v)
    unfold s
    rw [← map_inv, ← map_mul]
    congr 1
    apply Prod.ext
    · change -v + w = w - v
      abel
    · simp
  obtain ⟨g, rfl⟩ := horbit.surjective x
  rw [← IsometryEquiv.mul_apply, hinv]
  have hcomm : s (w - v) * φ g = φ g * s (w - v) := by
    unfold s
    rw [← map_mul, ← map_mul]
    congr 1
    apply Prod.ext
    · exact mul_comm _ _
    · simp
  rw [← IsometryEquiv.mul_apply, hcomm, IsometryEquiv.mul_apply,
    (φ g).isometry.dist_eq]
  exact hm

/-- For a nonempty proper metric space, small-displacement generators yield a connected
locally compact SIN group of isometries with a compact stabilizer and an open orbit map.
The conjugation-invariant neighborhood condition is the defining SIN property. -/
def H1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [ProperSpace X] [Nonempty X],
    (∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ x y : X,
      ∃ f ∈ Subgroup.closure {f : X ≃ᵢ X | ∀ z, dist z (f z) < ε}, dist (f x) y < δ) →
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G)
      (_ : IsTopologicalGroup G) (_ : T2Space G) (_ : LocallyCompactSpace G)
      (_ : ConnectedSpace G) (φ : G →* (X ≃ᵢ X)) (o : X),
      IsOpenQuotientMap (fun g => φ g o) ∧ IsCompact {g | φ g o = o} ∧
      (∀ U : Set G, IsOpen U → 1 ∈ U →
        ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧ V ⊆ U ∧
          ∀ g v : G, v ∈ V → g * v * g⁻¹ ∈ V)

/-- Freudenthal–Weil splitting for a connected locally compact SIN group. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [ConnectedSpace G],
    (∀ U : Set G, IsOpen U → 1 ∈ U →
      ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧ V ⊆ U ∧
        ∀ g v : G, v ∈ V → g * v * g⁻¹ ∈ V) →
    ∃ (n : ℕ) (C : Type) (_ : Group C) (_ : TopologicalSpace C)
      (_ : IsTopologicalGroup C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C),
      Nonempty (G ≃ₜ* Multiplicative (EuclideanSpace ℝ (Fin n)) × C)

theorem main : H1 → H2 → OMA.R_mo_323537_R1.H2 := by
  classical
  intro h1 h2 X _ _ hx
  cases isEmpty_or_nonempty X with
  | inl himpty =>
    let instEmpty := himpty
    refine ⟨0, fun _ => 0, fun _ => 1, uniformContinuous_const, ?_, ?_, ?_⟩
    · have he : ({x : X | (fun _ : X => (0 : EuclideanSpace ℝ (Fin 0))) x = 0}) = ∅ :=
        Set.eq_empty_of_isEmpty _
      exact he.symm ▸ isCompact_empty
    · intro v x
      exact isEmptyElim x
    · intro ε hε
      exact ⟨1, zero_lt_one, fun _ _ _ x => isEmptyElim x⟩
  | inr hnonempty =>
    let instHnonempty := hnonempty
    obtain ⟨G, groupG, topG, contG, t2G, lcG, connG, φ, o, horbit, hstab, hsin⟩ := h1 X hx
    let instGroupG := groupG
    let instTopG := topG
    let instContG := contG
    let instT2G := t2G
    let instLcG := lcG
    let instConnG := connG
    obtain ⟨n, C, groupC, topC, _, _, cptC, _, ⟨e⟩⟩ := h2 G hsin
    let instGroupC := groupC
    let instTopC := topC
    let instCptC := cptC
    let ψ := φ.comp e.symm.toMulEquiv.toMonoidHom
    have hhome : IsOpenQuotientMap e.symm :=
      ⟨e.symm.surjective, e.symm.toHomeomorph.continuous, e.symm.toHomeomorph.isOpenMap⟩
    have hcomp : IsOpenQuotientMap (fun g => ψ g o) := horbit.comp hhome
    have hstab' : IsCompact {g | ψ g o = o} := by
      have he : {g | ψ g o = o} = e '' {g | φ g o = o} := by
        ext g
        change φ (e.symm g) o = o ↔ ∃ x, φ x o = o ∧ e x = g
        constructor
        · intro hg
          exact ⟨e.symm g, hg, e.apply_symm_apply g⟩
        · rintro ⟨x, hx, rfl⟩
          simpa using hx
      rw [he]
      exact hstab.image e.toHomeomorph.continuous
    obtain ⟨q, s, hq, hzero, hshift, hmove⟩ := sections n C ψ o hcomp hstab'
    exact ⟨n, q, s, hq, hzero, hshift, hmove⟩

end OMA.R_mo_323537_R1_H2_R1
