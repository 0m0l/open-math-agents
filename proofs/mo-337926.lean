import OMAStatements.S_mo_337926
import Mathlib

/-!
The diagonal action is a conjugation of a complex number by a unit, hence just reindexing.
So a realized representation is a permutation representation (the transported standard basis
is permuted), and conversely a permuted basis gives module data with trivial comparisons.
A nontrivial finite group has the sum-zero part of its regular representation, a nonzero
representation without invariant vectors; a permutation representation always has one
(the sum of the basis vectors). For rank one, the comparisons divided by their norms give
the required circle-valued cochain (the norms cancel since the associator has norm one), and
a circle-valued cochain gives rank-one module data.
-/

open OMA.S_mo_337926 in
theorem OMA.solution : type_of% @OMA.S_mo_337926.main := by
  classical
  intro G _ _
  have hdiag : ∀ (ω : Associator G) (n : ℕ) (M : ModuleData G ω n) (g : G) (f : Fin n → ℂ)
      (i : Fin n), diagonal M g f i = f (M.action g⁻¹ i) := by
    intro ω n M g f i
    rw [diagonal, mul_right_comm, Units.inv_mul, one_mul]
  refine (fun P1 => ⟨P1, ?p2, ?p3⟩) ?p1
  case p1 =>
    intro V _ _ _ ρ
    constructor
    · rintro ⟨n, M, e, he⟩
      let b : Module.Basis (Fin n) ℂ V := (Pi.basisFun ℂ (Fin n)).map e.symm
      refine ⟨n, b, M.action, fun g i => e.injective (funext fun j => ?_)⟩
      rw [he, hdiag]
      simp only [b, Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
      rw [map_inv]
      by_cases h : j = M.action g i
      · subst h
        rw [Equiv.Perm.coe_inv, Equiv.symm_apply_apply, Pi.single_eq_same, Pi.single_eq_same]
      · have h1 : (M.action g)⁻¹ j ≠ i := fun h' => h (by
          rw [← h', Equiv.Perm.coe_inv, Equiv.apply_symm_apply])
        rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h]
    · rintro ⟨n, b, p, hp⟩
      let M : ModuleData G (untwisted G) n :=
        { action := p
          compare := fun _ _ _ => 1
          one_left := fun _ _ => rfl
          one_right := fun _ _ => rfl
          pentagon := by
            intro g h k i
            simp only [untwisted, map_one, mul_one] }
      refine ⟨n, M, b.equivFun, fun g v i => ?_⟩
      rw [hdiag]
      have key : (b.coord i).comp (ρ g) = b.coord (M.action g⁻¹ i) := by
        refine b.ext fun j => ?_
        rw [LinearMap.comp_apply, hp, Module.Basis.coord_apply, Module.Basis.coord_apply,
          Module.Basis.repr_self, Module.Basis.repr_self]
        show (Finsupp.single (p g j) (1 : ℂ)) i = (Finsupp.single j (1 : ℂ)) (p g⁻¹ i)
        rw [map_inv]
        by_cases h : j = (p g)⁻¹ i
        · subst h
          rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_same]
        · have h1 : i ≠ p g j := fun h' => h (by
            rw [h', Equiv.Perm.coe_inv, Equiv.symm_apply_apply])
          rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne (Ne.symm h)]
      have h2 := LinearMap.congr_fun key v
      rw [LinearMap.comp_apply, Module.Basis.coord_apply, Module.Basis.coord_apply] at h2
      rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply]
      exact h2
  case p2 =>
    constructor
    · intro hall
      by_contra hns
      rw [not_subsingleton_iff_nontrivial] at hns
      obtain ⟨g0, hg0⟩ := exists_ne (1 : G)
      let _ : Fintype G := Fintype.ofFinite G
      let W : Submodule ℂ (G → ℂ) :=
        { carrier := {f | ∑ x, f x = 0}
          add_mem' := fun {a b} ha hb => by
            show ∑ x, (a x + b x) = 0
            rw [Finset.sum_add_distrib, show ∑ x, a x = 0 from ha,
              show ∑ x, b x = 0 from hb, add_zero]
          zero_mem' := by
            show ∑ _x : G, (0 : ℂ) = 0
            exact Finset.sum_const_zero
          smul_mem' := fun c a ha => by
            show ∑ x, c * a x = 0
            rw [← Finset.mul_sum, show ∑ x, a x = 0 from ha, mul_zero] }
      let ρW : Representation ℂ G W :=
        { toFun := fun g =>
            { toFun := fun f => ⟨fun x => f.1 (g⁻¹ * x), by
                show ∑ x, f.1 (g⁻¹ * x) = 0
                exact (Equiv.sum_comp (Equiv.mulLeft g⁻¹) f.1).trans
                  (show ∑ x, f.1 x = 0 from f.2)⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          map_one' := by
            refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
            show f.1 (1⁻¹ * x) = f.1 x
            rw [inv_one, one_mul]
          map_mul' := fun g h => by
            refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
            show f.1 ((g * h)⁻¹ * x) = f.1 (h⁻¹ * (g⁻¹ * x))
            rw [mul_inv_rev, mul_assoc] }
      have hinv : ∀ w : W, (∀ g, ρW g w = w) → w = 0 := by
        intro w hw
        have hc : ∀ x, w.1 x = w.1 1 := fun x => by
          have := congrFun (congrArg Subtype.val (hw x)) x
          rw [← this]
          show w.1 (x⁻¹ * x) = w.1 1
          rw [inv_mul_cancel]
        have hs : ∑ x, w.1 x = 0 := w.2
        have hs' : ∑ _x : G, w.1 1 = 0 := by
          rw [← hs]
          exact Finset.sum_congr rfl fun x _ => (hc x).symm
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs'
        have h1 : w.1 1 = 0 :=
          (mul_eq_zero.1 hs').resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
        exact Subtype.ext (funext fun x => (hc x).trans h1)
      let w0 : W := ⟨Pi.single 1 1 - Pi.single g0 1, by
        show ∑ x, (Pi.single 1 1 - Pi.single g0 1 : G → ℂ) x = 0
        simp⟩
      have hw0 : w0 ≠ 0 := fun h => by
        have : (Pi.single 1 1 - Pi.single g0 1 : G → ℂ) 1 = 0 :=
          congrFun (congrArg Subtype.val h) 1
        rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hg0.symm, sub_zero] at this
        exact one_ne_zero this
      obtain ⟨n, b, p, hp⟩ := (P1 W ρW).1 (hall W ρW)
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        have := b.sum_repr w0
        rw [Fin.sum_univ_zero] at this
        exact hw0 this.symm
      · let v : W := ∑ i, b i
        have hv : ∀ g, ρW g v = v := fun g => by
          calc ρW g (∑ i, b i) = ∑ i, ρW g (b i) := map_sum _ _ _
            _ = ∑ i, b (p g i) := Finset.sum_congr rfl fun i _ => hp g i
            _ = ∑ i, b i := Equiv.sum_comp (p g) b
        have hv0 : v = 0 := hinv v hv
        have := (Fintype.linearIndependent_iff.1 b.linearIndependent (fun _ => (1 : ℂ))
          (by simp only [one_smul]; exact hv0)) ⟨0, hn⟩
        exact one_ne_zero this
    · intro hG V _ _ _ ρ
      apply (P1 V ρ).2
      exact ⟨Module.finrank ℂ V, Module.finBasis ℂ V, 1, fun g i => by
        rw [Subsingleton.elim g 1]
        simp⟩
  case p3 =>
    intro ω
    refine ⟨⟨?_, ?_⟩, fun n M g f i => hdiag ω n M g f i⟩
    · rintro ⟨M⟩
      let a : G → G → ℂ := fun g h => ((M.compare g h 0 : ℂˣ) : ℂ)
      have hp : ∀ g h k, a g h * a (g * h) k = (ω.value g h k : ℂ) * (a h k * a g (h * k)) := by
        intro g h k
        have := congrArg Units.val (M.pentagon g h k 0)
        rw [Subsingleton.elim (M.action k 0) 0] at this
        simp only [Units.val_mul, Circle.toUnits_apply, Units.val_mk0] at this
        exact this
      let c : G → G → Circle := fun g h =>
        (⟨a g h / ((‖a g h‖ : ℝ) : ℂ), mem_sphere_zero_iff_norm.2 (by
          rw [norm_div, Complex.norm_real, norm_norm,
            div_self (norm_ne_zero_iff.2 (Units.ne_zero (M.compare g h 0)))])⟩ :
          Submonoid.unitSphere ℂ)
      refine ⟨c, fun h => ?_, fun g => ?_, fun g h k => ?_⟩
      · apply Circle.ext
        show a 1 h / ((‖a 1 h‖ : ℝ) : ℂ) = ((1 : Circle) : ℂ)
        have : a 1 h = 1 := by simp only [a, M.one_left, Units.val_one]
        rw [this, norm_one, Complex.ofReal_one, div_one, Circle.coe_one]
      · apply Circle.ext
        show a g 1 / ((‖a g 1‖ : ℝ) : ℂ) = ((1 : Circle) : ℂ)
        have : a g 1 = 1 := by simp only [a, M.one_right, Units.val_one]
        rw [this, norm_one, Complex.ofReal_one, div_one, Circle.coe_one]
      · apply Circle.ext
        show a g h / ((‖a g h‖ : ℝ) : ℂ) * (a (g * h) k / ((‖a (g * h) k‖ : ℝ) : ℂ)) =
          (ω.value g h k : ℂ) * (a h k / ((‖a h k‖ : ℝ) : ℂ) *
            (a g (h * k) / ((‖a g (h * k)‖ : ℝ) : ℂ)))
        have hpk := hp g h k
        have hnr : ‖a g h‖ * ‖a (g * h) k‖ = ‖a h k‖ * ‖a g (h * k)‖ := by
          have := congrArg norm hpk
          rw [norm_mul, norm_mul, norm_mul, Circle.norm_coe, one_mul] at this
          exact this
        have hn : ((‖a g h‖ : ℝ) : ℂ) * ((‖a (g * h) k‖ : ℝ) : ℂ) =
            ((‖a h k‖ : ℝ) : ℂ) * ((‖a g (h * k)‖ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hnr]
        rw [div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc, hpk, hn]
    · rintro ⟨c, hc1, hc2, hc3⟩
      exact ⟨{ action := 1
               compare := fun g h _ => Circle.toUnits (c g h)
               one_left := fun h _ => by
                 show Circle.toUnits (c 1 h) = 1
                 rw [hc1, map_one]
               one_right := fun g _ => by
                 show Circle.toUnits (c g 1) = 1
                 rw [hc2, map_one]
               pentagon := fun g h k _ => by
                 show Circle.toUnits (c g h) * Circle.toUnits (c (g * h) k) =
                   Circle.toUnits (ω.value g h k) *
                     (Circle.toUnits (c h k) * Circle.toUnits (c g (h * k)))
                 rw [← map_mul Circle.toUnits (c g h) (c (g * h) k), hc3, map_mul, map_mul] }⟩
