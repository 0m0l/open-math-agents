import OMAStatements.S_mo_464098
import Mathlib

open AlgebraicGeometry AlgebraicGeometry.AffineSpace CategoryTheory Limits OMA.S_mo_464098
noncomputable section
universe u
variable {k : Type u} [Field k] {S : Scheme.{u}}

private abbrev fstG (k : Type u) [Field k] := pullback.fst (Ga k ↘ Base k) (A3 k ↘ Base k)

private abbrev sndX (k : Type u) [Field k] := pullback.snd (Ga k ↘ Base k) (A3 k ↘ Base k)

private abbrev valG (f : S ⟶ Ga k) := f.appTop (coord (Base k) PUnit.unit)

private abbrev valX (f : S ⟶ A3 k) (i : ULift.{u} (Fin 3)) := f.appTop (coord (Base k) i)

private lemma cv {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : Γ(C, ⊤)) : f.appTop (g.appTop x) = (f ≫ g).appTop x := rfl

private lemma evalv {A B C : Scheme.{u}} {n : Type u} (f : A ⟶ B) (g : B ⟶ C) (v : n → Γ(B, ⊤)) (i : n) : (f ≫ homOfVector g v).appTop (coord C i) = f.appTop (v i) := by rw [← cv, homOfVector_appTop_coord]

private def bad (k : Type u) [Field k] : GaAction k where
  act := homOfVector (sndX k ≫ A3 k ↘ Base k) fun i => if i.down = 0 then valX (sndX k) i + valG (fstG k) else (1 + valG (fstG k)) * valX (sndX k) i
  is_over := by simp
  unital := by
    apply hom_ext
    · simp only [Category.assoc, homOfVector_over, zeroTimesId, sndX, pullback.lift_snd_assoc, Category.id_comp]
    · intro i
      rw [evalv]
      by_cases h : i.down = 0 <;> simp only [h, ↓reduceIte, valX, valG, map_add, map_mul, map_one, cv, zeroTimesId, sndX, fstG, pullback.lift_snd, pullback.lift_fst, gaZero, evalv, map_zero, add_zero, one_mul]

private lemma badfree : (bad k).IsFree := by
  constructor
  intro Z a b h
  have hx := congrArg (fun f => f ≫ pullback.snd _ _) h
  have hy := congrArg (fun f => f ≫ pullback.fst _ _) h
  simp only [shear, Category.assoc, pullback.lift_snd, pullback.lift_fst] at hx hy
  change a ≫ sndX k = b ≫ sndX k at hx
  change a ≫ (bad k).act = b ≫ (bad k).act at hy
  refine pullback.hom_ext ?_ hx
  apply hom_ext
  · simpa [Category.assoc, pullback.condition] using congrArg (fun f => f ≫ A3 k ↘ Base k) hx
  · intro i
    cases i
    have e := congrArg (fun f => valX f ⟨0⟩) hy
    simp only [bad, valX, evalv, valG, if_pos rfl, map_add, cv] at e
    have d := congrArg (fun f => valX f ⟨0⟩) hx
    dsimp only [valX] at d
    simp only [ite_true, map_add, cv] at e
    rw [d] at e
    exact add_left_cancel e

private lemma contrary : ¬ (type_of% @OMA.S_mo_464098.main.{u}) := by
  intro H
  let K := AlgebraicClosure (ULift.{u} (ZMod 2))
  obtain ⟨φ,hφ,e⟩ := H K (by rw [ringChar.eq K 2]; decide) (bad K) badfree
  letI := hφ.1
  let p (a : Γ(Base K, ⊤)) : Base K ⟶ GaTimesA3 K := pullback.lift (homOfVector (𝟙 _) (fun _ => -1)) (homOfVector (𝟙 _) (fun i : ULift.{u} (Fin 3) => if i.down = 1 then a else 0)) (by simp)
  have same : p 0 ≫ (bad K).act = p 1 ≫ (bad K).act := by
    apply hom_ext
    · simp only [bad, Category.assoc, homOfVector_over, p, sndX, pullback.lift_snd_assoc]
    · intro i
      by_cases hi : i.down = 0 <;> simp only [bad, evalv, hi, ↓reduceIte, valX, valG, map_add, map_mul, map_one, cv, p, sndX, fstG, pullback.lift_snd, pullback.lift_fst, homOfVector_appTop_coord, add_neg_cancel, zero_mul] <;> simp [hi]
  have eqn := congrArg (fun f => f ≫ φ) same
  simp only [Category.assoc, e] at eqn
  have hx : p 0 ≫ sndX K ≫ φ = p 1 ≫ sndX K ≫ φ := by
    apply hom_ext
    · simp only [Category.assoc, hφ.2, p, sndX, pullback.lift_snd_assoc, homOfVector_over]
    · intro i
      have q := congrArg (fun f => valX f i) eqn
      dsimp only [valX] at q
      rw [← Category.assoc, ← Category.assoc (p 1)] at q
      simp only [translationAction, evalv] at q
      by_cases hi : i.down = 0 <;> simp only [hi, ↓reduceIte, map_add, cv, Category.assoc, idTimes, pullback.map, pullback.lift_snd, pullback.lift_fst, Category.comp_id, p, add_left_inj, sndX] at q ⊢ <;> exact q
  rw [← Category.assoc, ← Category.assoc, cancel_mono] at hx
  have q := congrArg (fun f => valX f ⟨1⟩) hx
  simp only [valX, p, sndX, pullback.lift_snd, homOfVector_appTop_coord, if_pos rfl] at q
  change (0 : Γ(Base K, ⊤)) = 1 at q
  have z := congrArg (fun x => (Scheme.ΓSpecIso (.of K)).hom x) q
  norm_num at z

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464098.main) := contrary

end
