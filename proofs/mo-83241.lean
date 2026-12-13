import OMAStatements.S_mo_83241
import Mathlib

theorem Y83241_frob {k R : Type} [Field k] [CommRing R] [Algebra k R] (p : ℕ) [Fact p.Prime]
    [CharP k p] (a b : R) : (a + b) ^ p = a ^ p + b ^ p ∧ (a - b) ^ p = a ^ p - b ^ p := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · haveI := charP_of_injective_algebraMap (algebraMap k R).injective p
    exact ⟨add_pow_char .., sub_pow_char ..⟩

def Y83241_E (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    OMA.S_mo_83241.PointsEquiv k p where
  equiv R _ _ :=
    { toFun := fun x => ⟨1 + x.1, by
        rw [(Y83241_frob (k := k) p 1 x.1).1, one_pow, x.2, add_zero]⟩
      invFun := fun y => ⟨y.1 - 1, by
        rw [(Y83241_frob (k := k) p y.1 1).2, one_pow, y.2, sub_self]⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }
  natural R S _ _ _ _ f x := by
    simp

noncomputable def Y83241_L (B : Type) [CommRing B] [Algebra (ZMod 2) B] (w : B) (hw : w * w = 0) :
    DualNumber (ZMod 2) →ₐ[ZMod 2] B :=
  DualNumber.lift ⟨(Algebra.ofId _ _, w), hw, fun _ => Commute.all _ _⟩

theorem Y83241_part2 : ¬ ∃ E : OMA.S_mo_83241.PointsEquiv (ZMod 2) 2, OMA.S_mo_83241.RespectsLaw E := by
  rintro ⟨E, hE⟩
  have hε : (DualNumber.eps : DualNumber (ZMod 2)) ^ 2 = 0 := by rw [sq, DualNumber.eps_mul_eps]
  set e := (E.equiv (DualNumber (ZMod 2)) ⟨DualNumber.eps, hε⟩).val with he
  have he2 : e ^ 2 = 1 := (E.equiv (DualNumber (ZMod 2)) ⟨_, hε⟩).property
  have hfst : e.fst = 1 := by
    have := congrArg TrivSqZeroExt.fst he2
    rw [sq, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_one] at this
    revert this; generalize e.fst = a; revert a; decide
  have nat : ∀ (B : Type) [CommRing B] [Algebra (ZMod 2) B] (w : B) (hw : w ^ 2 = 0),
      (E.equiv B ⟨w, hw⟩).val = 1 + algebraMap (ZMod 2) B e.snd * w := by
    intro B _ _ w hw
    have hw' : w * w = 0 := by rw [← sq]; exact hw
    have h1 := E.natural (DualNumber (ZMod 2)) B (Y83241_L B w hw') ⟨DualNumber.eps, hε⟩
    have h2 : (E.equiv B ⟨w, hw⟩).val =
        (E.equiv B ⟨(Y83241_L B w hw') DualNumber.eps, by
          rw [← map_pow, hε, map_zero]⟩).val := by
      congr 2
      simp [Y83241_L]
    rw [h2, ← h1]
    simp only [Y83241_L, DualNumber.lift_apply_apply, ← he, hfst, map_one]
    rfl
  by_cases hb : e.snd = 0
  · have h0 := nat (DualNumber (ZMod 2)) 0 (by simp)
    have h1 := nat (DualNumber (ZMod 2)) DualNumber.eps hε
    rw [hb, map_zero, zero_mul, add_zero] at h1
    rw [mul_zero, add_zero] at h0
    have hinj := (E.equiv (DualNumber (ZMod 2))).injective (Subtype.ext (h0.trans h1.symm))
    have := congrArg (fun z : OMA.S_mo_83241.Alpha 2 (DualNumber (ZMod 2)) =>
      TrivSqZeroExt.snd z.val) hinj
    simp at this
  · have hb1 : e.snd = 1 := by revert hb; generalize e.snd = b; revert b; decide
    let x : DualNumber (DualNumber (ZMod 2)) := TrivSqZeroExt.inl DualNumber.eps
    let y : DualNumber (DualNumber (ZMod 2)) := DualNumber.eps
    have hx : x ^ 2 = 0 := by
      simp only [x, sq, ← TrivSqZeroExt.inl_mul, DualNumber.eps_mul_eps, TrivSqZeroExt.inl_zero]
    have hy : y ^ 2 = 0 := by simp only [y, sq, DualNumber.eps_mul_eps]
    have h2 : (2 : DualNumber (DualNumber (ZMod 2))) = 0 := by
      have : (2 : ZMod 2) = 0 := by decide
      rw [show (2 : DualNumber (DualNumber (ZMod 2))) = algebraMap (ZMod 2) _ 2 from
        (map_ofNat _ 2).symm, this,
        map_zero]
    have hz : (x + y) ^ 2 = 0 := by
      have : (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
      rw [this, hx, hy, h2]; simp
    have hlaw := hE _ ⟨x, hx⟩ ⟨y, hy⟩ ⟨x + y, hz⟩ rfl
    rw [nat, nat, nat, hb1, map_one, one_mul, one_mul, one_mul] at hlaw
    have hxy : x * y = 0 := by linear_combination -hlaw
    have := congrArg (fun z => TrivSqZeroExt.snd (TrivSqZeroExt.snd z)) hxy
    simp [x, y] at this

theorem OMA.solution : type_of% @OMA.S_mo_83241.main :=
  ⟨fun k _ p _ _ => ⟨Y83241_E k p⟩, Y83241_part2⟩
