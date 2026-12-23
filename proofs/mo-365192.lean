import OMAStatements.S_mo_365192

open OMA.S_mo_365192
open Matrix Polynomial CategoryTheory Simplicial

namespace OMA.P_mo_365192

def w {R : Type} [CommRing R] (t : R) : SL R :=
  ⟨!![1-t^2, 2*t-t^3; -t, 1-t^2], by
    rw [Matrix.det_fin_two_of]
    ring⟩

lemma w_zero {R : Type} [CommRing R] : w (0 : R) = 1 := by
  apply Subtype.ext
  simp [w, Matrix.one_fin_two]

lemma w_one_sq {R : Type} [CommRing R] : w (1 : R) * w 1 = signSL := by
  apply Subtype.ext
  change (!![1-(1:R)^2, 2*1-1^3; -1, 1-1^2] *
    !![1-(1:R)^2, 2*1-1^3; -1, 1-1^2]) = -(1 : Matrix (Fin 2) (Fin 2) R)
  rw [Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

lemma w_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (t : R) : Matrix.SpecialLinearGroup.map f (w t) = w (f t) := by
  apply Subtype.ext
  ext i j
  change f ((w t).val i j) = (w (f t)).val i j
  fin_cases i <;> fin_cases j <;> simp [w, map_ofNat]

def path {R : Type} [CommRing R] (t : R) (g : C₂) : SL R :=
  if g = 1 then 1 else w t * w t

def bcat {M N : Type} [Monoid M] [Monoid N] (f : M →* N) :
    Cat.of (SingleObj M) ⟶ Cat.of (SingleObj N) :=
  (SingleObj.mapHom M N f).toCatHom

lemma bmap_inj {M N : Type} [Monoid M] [Monoid N] {f g : M →* N}
    (h : bmap f = bmap g) : f = g := by
  have h' : nerveFunctor.map (bcat f) = nerveFunctor.map (bcat g) := h
  have h'' := nerveFunctor.map_injective h'
  apply (SingleObj.mapHom M N).injective
  exact congrArg Cat.Hom.toFunctor h''

lemma bmap_surj {M N : Type} [Monoid M] [Monoid N] (h : B M ⟶ B N) :
    ∃ f : M →* N, bmap f = h := by
  let F : Cat.of (SingleObj M) ⟶ Cat.of (SingleObj N) := nerveFunctor.preimage h
  refine ⟨(SingleObj.mapHom M N).symm F.toFunctor, ?_⟩
  change nerveMap (SingleObj.mapHom M N ((SingleObj.mapHom M N).symm F.toFunctor)) = h
  have hF := (SingleObj.mapHom M N).apply_symm_apply (show SingleObj M ⥤ SingleObj N from F.toFunctor)
  exact (congrArg (fun T : SingleObj M ⥤ SingleObj N => nerveMap T) hF).trans (nerveFunctor.map_preimage (X := Cat.of (SingleObj M)) (Y := Cat.of (SingleObj N)) h)

lemma bmap_comp {M N P : Type} [Monoid M] [Monoid N] [Monoid P]
    (f : M →* N) (g : N →* P) : bmap (g.comp f) = bmap f ≫ bmap g := by
  change nerveFunctor.map (bcat (g.comp f)) = _
  exact nerveFunctor.map_comp (bcat f) (bcat g)

lemma entry_sq (A : SL ℚ[X]) (h : A * A = 1) :
    A.val 0 0 = 1 ∨ A.val 0 0 = -1 := by
  have hm : A.val * A.val = 1 := congrArg Subtype.val h
  have ha := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ[X] => M 0 0) hm
  have hb := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ[X] => M 0 1) hm
  change _ = _ at ha hb
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at ha hb
  have hd := A.prop
  rw [Matrix.det_fin_two] at hd
  have ht : A.val 0 0 * (A.val 0 0 + A.val 1 1) = 2 := by
    linear_combination ha + hd
  have htn : A.val 0 0 + A.val 1 1 ≠ 0 := by
    intro he
    rw [he, mul_zero] at ht
    norm_num at ht
  have hb' : A.val 0 1 * (A.val 0 0 + A.val 1 1) = 0 := by
    linear_combination hb
  have hz := (mul_eq_zero.mp hb').resolve_right htn
  rw [hz, zero_mul, add_zero] at ha
  have hp : (A.val 0 0 - 1) * (A.val 0 0 + 1) = 0 := by
    linear_combination ha
  rcases mul_eq_zero.mp hp with hp | hp
  · left
    linear_combination hp
  · right
    linear_combination hp

end OMA.P_mo_365192

open OMA.P_mo_365192

theorem OMA.solution : type_of% @OMA.S_mo_365192.main := by
  constructor
  · refine ⟨⟨fun R _ _ t g => path t g, ?_, ?_, ?_⟩⟩
    · intro R _ _
      funext g
      simp [path, w_zero]
    · intro R _ _
      funext g
      simp [path, endSign, w_one_sq]
    · intro R S _ _ _ _ f t g
      by_cases h : g = 1 <;> simp [path, h, w_map]
  · rintro ⟨H⟩
    letI : Algebra.Smooth ℚ ℚ[X] := {}
    letI : Algebra.Smooth ℚ ℚ := {}
    obtain ⟨f, hf⟩ := bmap_surj (H.atParameter ℚ[X] X)
    have he (t : ℚ) : bmap ((Matrix.SpecialLinearGroup.map (Polynomial.evalRingHom t)).comp f) =
        H.atParameter ℚ t := by
      rw [bmap_comp, hf]
      simpa using H.natural ℚ[X] ℚ (Polynomial.evalRingHom t) X
    have h0 := bmap_inj ((he 0).trans (H.zero ℚ))
    have h1 := bmap_inj ((he 1).trans (H.one ℚ))
    have hg : gen * gen = 1 := by decide
    have hs : f gen * f gen = 1 := by rw [← map_mul, hg, map_one]
    have h0' := congrArg (fun k : C₂ →* SL ℚ => (k gen).val 0 0) h0
    have h1' := congrArg (fun k : C₂ →* SL ℚ => (k gen).val 0 0) h1
    have h0'' : Polynomial.eval 0 ((f gen).val 0 0) = 1 := by
      change Polynomial.eval 0 ((f gen).val 0 0) = (1 : SL ℚ).val 0 0 at h0'
      simpa using h0'
    have h1'' : Polynomial.eval 1 ((f gen).val 0 0) = -1 := by
      have hn : gen ≠ 1 := by decide
      change Polynomial.eval 1 ((f gen).val 0 0) = (endSign ℚ gen).val 0 0 at h1'
      simpa [endSign, hn, signSL] using h1'
    rcases entry_sq (f gen) hs with h | h
    · rw [h] at h1''
      norm_num at h1''
    · rw [h] at h0''
      norm_num at h0''
