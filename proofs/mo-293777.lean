import OMAStatements.S_mo_293777
import Mathlib

-- Problem: mo-293777
-- Upstream: https://mathoverflow.net/questions/293777
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_293777
open OMA.S_mo_293777

lemma ft (A : Type) : IsFiniteType A ↔ Finite A := by
  constructor
  · rintro ⟨_, f, h⟩
    exact Finite.of_surjective f h
  · intro h
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
    exact ⟨n, e.symm, e.symm.surjective⟩

lemma fg (A : Type) [AddCommGroup A] : IsFinitelyGenerated A ↔ Module.Finite ℤ A := by
  constructor
  · rintro ⟨_, f, h⟩
    exact Module.Finite.of_surjective f.toIntLinearMap h
  · intro h
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' ℤ A
    exact ⟨n, f.toAddMonoidHom, hf⟩

lemma extensionFG {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (i : A →+ B) (p : B →+ C) (h : IsShortExact i p) [Module.Finite ℤ C] :
    IsFinitelyGenerated B ↔ IsFinitelyGenerated A := by
  rw [fg, fg]
  constructor
  · intro hb
    exact Module.Finite.of_injective i.toIntLinearMap h.1
  · intro ha
    exact Module.Finite.of_exact (f := i.toIntLinearMap) (g := p.toIntLinearMap) h.2.2 h.2.1

variable {P : Type} {deg : P → ℕ}

lemma eff (pos : ∀ v, 0 < deg v)
    (bound : ∀ d : ℕ, ∃ S : Finset P, ∀ v, deg v ≤ d → v ∈ S)
    (d : ℕ) : IsFiniteType (EffDiv deg d) := by
  classical
  obtain ⟨S, hS⟩ := bound d
  have limits (D : EffDiv deg d) (v : P) : D.1 v ≤ (d : ℤ) ∧ (v ∉ S → D.1 v = 0) := by
    by_cases hz : D.1 v = 0
    · simp [hz]
    have hp := D.2.1 v
    have hv := pos v
    have ht : D.1 v * (deg v : ℤ) ≤ (d : ℤ) := by
      refine le_trans ?_ D.2.2.le
      change _ ≤ ∑ w ∈ D.1.support, D.1 w * (deg w : ℤ)
      exact Finset.single_le_sum (f := fun w => D.1 w * (deg w : ℤ))
        (fun w _ => mul_nonneg (D.2.1 w) (by positivity)) (Finsupp.mem_support_iff.mpr hz)
    have h1 : (1 : ℤ) ≤ D.1 v := by omega
    have h2 : (1 : ℤ) ≤ deg v := by omega
    refine ⟨by nlinarith, fun h => False.elim (h (hS v ?_))⟩
    exact_mod_cast (show (deg v : ℤ) ≤ d by nlinarith)
  let f : EffDiv deg d → (↥S → Set.Icc (0 : ℤ) d) :=
    fun D v => ⟨D.1 v, D.2.1 v, (limits D v).1⟩
  apply (ft _).mpr
  apply Finite.of_injective f
  intro D E he
  apply Subtype.ext
  apply Finsupp.ext
  intro v
  by_cases hv : v ∈ S
  · exact congrArg Subtype.val (congrFun he ⟨v, hv⟩)
  · exact ((limits D v).2 hv).trans ((limits E v).2 hv).symm

lemma zeroFinite (R : PrincipalSubgroup deg) (v : P) (hv : 0 < deg v)
    (g : ℕ) (rr : HasRiemannRochBound R g) (hf : ∀ d, IsFiniteType (EffDiv deg d)) :
    Finite (PicardZero R) := by
  classical
  let d := g * deg v
  let q : (P →₀ ℤ) → PicardGroup R := Quotient.mk (linEquivSetoid R)
  let a := q (Finsupp.single v (g : ℤ))
  have ha : picDegree R a = (d : ℤ) := by
    change divDegree deg (Finsupp.single v (g : ℤ)) = _
    change (Finsupp.single v (g : ℤ)).sum (fun w n => n * (deg w : ℤ)) = _
    simp [d]
  have rep (x : PicardZero R) : ∃ E : EffDiv deg d, q E.1 = x.1 + a := by
    obtain ⟨D, hD⟩ : ∃ D, q D = x.1 + a := Quotient.exists_rep _
    have hd : divDegree deg D = (d : ℤ) := by
      change picDegree R (q D) = _
      rw [hD, map_add, x.2, zero_add, ha]
    have hg : g ≤ d := Nat.le_mul_of_pos_right g hv
    obtain ⟨E, he, hm⟩ := rr D (by rw [hd]; exact_mod_cast hg)
    have h := R.deg_eq_zero hm
    rw [map_sub, sub_eq_zero] at h
    exact ⟨⟨E, he, h.symm.trans hd⟩, (show q D = q E from Quotient.sound hm).symm.trans hD⟩
  choose f h using rep
  have := (ft _).mp (hf d)
  apply Finite.of_injective f
  intro x y he
  exact Subtype.ext (add_right_cancel ((h x).symm.trans (by rw [he, h])))

lemma splitPic (R : PrincipalSubgroup deg) (v : P) (hv : 0 < deg v) :
    ∃ e : PicardGroup R, ∀ x : PicardGroup R,
      ∃ (k : ℤ) (t : PicardZero R),
        x = k • e + t.1 ∧ ∀ k' t', x = k' • e + t'.1 → k' = k ∧ t' = t := by
  let p := picDegree R
  obtain ⟨b, hb⟩ := IsAddCyclic.exists_generator (α := p.range)
  obtain ⟨e, he⟩ := b.property
  have gen (x : PicardGroup R) : ∃ k : ℤ, k * p e = p x := by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hb (p.rangeRestrict x))
    refine ⟨k, ?_⟩
    rw [he]
    have hh : k • b.val = p x := congrArg Subtype.val hk
    simpa using hh
  have hn : p e ≠ 0 := by
    let a : PicardGroup R := Quotient.mk (linEquivSetoid R) (Finsupp.single v 1)
    have ha : p a = (deg v : ℤ) := by
      change divDegree deg (Finsupp.single v 1) = _
      change (Finsupp.single v (1 : ℤ)).sum (fun w n => n * (deg w : ℤ)) = _
      simp
    obtain ⟨k, hk⟩ := gen a
    intro hz
    rw [hz, mul_zero, ha] at hk
    omega
  refine ⟨e, fun x => ?_⟩
  obtain ⟨k, hk⟩ := gen x
  have ht : p (x - k • e) = 0 := by rw [map_sub, map_zsmul, zsmul_eq_mul, Int.cast_id, hk, sub_self]
  refine ⟨k, ⟨x - k • e, ht⟩, (add_sub_cancel _ _).symm, ?_⟩
  intro m t h
  have hm : m = k := by
    apply mul_right_cancel₀ hn
    rw [hk, h, map_add, map_zsmul, zsmul_eq_mul, Int.cast_id, show p t.1 = 0 from t.2, add_zero]
  subst m
  exact ⟨rfl, Subtype.ext (show t.1 = x - k • e by rw [h, add_sub_cancel_left])⟩

end OMA.Aux_mo_293777

open OMA.Aux_mo_293777 OMA.S_mo_293777

theorem OMA.solution : type_of% @OMA.S_mo_293777.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B C _ _ _ i p h hc
    have := (fg _).mp hc
    exact extensionFG i p h
  · intro A B C X Y _ _ _ _ i p j l h hj hx hl hy
    have := (ft _).mp hx
    have ha := Finite.of_injective j hj
    have := (fg _).mp hy
    have := Module.Finite.of_injective l.toIntLinearMap hl
    exact ⟨(ft _).mpr ha, (extensionFG i p h).mpr ((fg _).mpr Module.Finite.of_finite)⟩
  · intro P deg R pos bound
    have hf := eff pos bound
    refine ⟨hf, ?_⟩
    intro v g rr
    have hz := zeroFinite R v (pos v) g rr hf
    refine ⟨(ft _).mpr hz, ?_, splitPic R v (pos v)⟩
    let i : PicardZero R →+ PicardGroup R :=
      { toFun := fun x => x.1
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let p := picDegree R
    have hs : IsShortExact i p.rangeRestrict := by
      refine ⟨fun _ _ h => Subtype.ext h, p.rangeRestrict_surjective, ?_⟩
      intro b
      constructor
      · intro h
        exact ⟨⟨b, congrArg Subtype.val h⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact Subtype.ext a.2
    have := Module.Finite.of_injective p.range.subtype.toIntLinearMap p.range.subtype_injective
    exact (extensionFG i _ hs).mpr ((fg _).mpr Module.Finite.of_finite)
