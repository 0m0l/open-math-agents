import OMAStatements.S_mo_504608
import Mathlib

-- Problem: mo-504608
-- Upstream: https://mathoverflow.net/questions/504608
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_504608
open OMA.S_mo_504608

variable {g : ℕ} {R : Type} [CommRing R]

abbrev V (R : Type) (g : ℕ) := (Fin g → R) × (Fin g → R)

def a (R : Type) [CommRing R] (i : Fin g) : V R g :=
  (fun j => if j = i then 1 else 0, fun _ => 0)

def b (R : Type) [CommRing R] (i : Fin g) : V R g :=
  (fun _ => 0, fun j => if j = i then 1 else 0)

def coords (f : V R g →ₗ[R] R) : V R g :=
  (fun i => f (b R i), fun i => -f (a R i))

lemma expansion (f : V R g →ₗ[R] R) (y : V R g) :
    (∑ i, ((coords f).1 i * y.2 i - (coords f).2 i * y.1 i)) = f y := by
  have h : (∑ i : Fin g, (y.1 i • a R i + y.2 i • b R i)) = y := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, a, b, mul_ite]
  conv => rhs; rw [← h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coords, map_add, map_smul, smul_eq_mul]
  ring

lemma recover (x : V R g) (f : V R g →ₗ[R] R)
    (h : ∀ y, f y = ∑ i, (x.1 i * y.2 i - x.2 i * y.1 i)) :
    coords f = x := by
  ext i <;> simp [coords, h, a, b, mul_ite]

lemma bijZ (g : ℕ) : Function.Bijective (poincareMu g) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun f => coords f.toIntLinearMap, fun x => ?_, fun f => ?_⟩
  · exact recover x (poincareMu g x).toIntLinearMap (fun _ => rfl)
  · ext y : 1
    exact expansion f.toIntLinearMap y

lemma bijR (g : ℕ) : Function.Bijective (sympDualR g) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨coords, fun x => recover x _ (fun _ => rfl), fun f => ?_⟩
  refine LinearMap.ext fun y => ?_
  exact expansion f y

lemma integral (g : ℕ) (φ : RealH1Cohom g) :
    φ ∈ integralDualSubgroup g ↔ ∃ x : Lattice g, sympDualR g (embedLattice g x) = φ := by
  constructor
  · intro h
    have ha (i : Fin g) : ∃ n : ℤ, φ (a ℝ i) = n := by
      simpa [embedLattice, a, apply_ite] using h (a ℤ i)
    have hb (i : Fin g) : ∃ n : ℤ, φ (b ℝ i) = n := by
      simpa [embedLattice, b, apply_ite] using h (b ℤ i)
    choose m hm using ha
    choose n hn using hb
    have he : embedLattice g (n, fun i => -m i) = coords φ := by
      ext i <;> simp [embedLattice, coords, hm, hn]
    refine ⟨(n, fun i => -m i), ?_⟩
    rw [he]
    refine LinearMap.ext fun y => ?_
    exact expansion φ y
  · rintro ⟨x, rfl⟩ y
    refine ⟨sympFormZ g x y, ?_⟩
    change sympFormR g _ _ = _
    simp [sympFormR, embedLattice, sympFormZ]

lemma torus (g : ℕ) : ∃ Φ : JacTorus g ≃+ DualJacTorus g,
    ∀ v : RealH1 g, Φ (QuotientAddGroup.mk v) = QuotientAddGroup.mk (sympDualR g v) := by
  let e := AddEquiv.ofBijective (sympDualR g).toAddMonoidHom (bijR g)
  have he : (latticeSubgroup g).map e.toAddMonoidHom = integralDualSubgroup g := by
    ext φ
    rw [integral]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨QuotientAddGroup.congr _ _ e he, fun _ => rfl⟩

lemma half : halfPeriod1 ≠ 0 := by
  unfold halfPeriod1
  rw [Ne, QuotientAddGroup.eq_zero_iff]
  rintro ⟨x, hx⟩
  have h : (x.1 0 : ℝ) = 1 / 2 := congrArg (fun v : RealH1 1 => v.1 0) hx
  have h' : x.1 0 * 2 = 1 := by exact_mod_cast (show (x.1 0 : ℝ) * 2 = 1 by linarith)
  omega

end OMA.Aux_mo_504608

open OMA.S_mo_504608 OMA.Aux_mo_504608

theorem OMA.solution : type_of% @OMA.S_mo_504608.main := by
  refine ⟨?_, bijZ, integral, torus, ?_, ?_, ⟨half, ?_, ?_⟩, ?_⟩
  · intro g x y
    constructor
    · simp [sympFormZ, mul_comm]
    · unfold sympFormZ
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
  · intro X g u c D h
    suffices abelJacobiExt (fun p => u p + c) D =
        abelJacobiExt u D + divDeg D • c by simpa [h] using this
    clear h
    induction D using Finsupp.induction with
    | zero => simp
    | single_add p n D _ _ ih =>
      rw [map_add, map_add, map_add, ih, add_zsmul]
      simp only [abelJacobiExt, divDeg, Finsupp.liftAddHom_apply_single,
        AddMonoidHom.id_apply, zmultiplesHom_apply, zsmul_add]
      exact add_add_add_comm _ _ _ _
  · intro X g u p d hp
    have hd : divDeg (Finsupp.single p d) = d := by simp [divDeg]
    refine ⟨{
      toFun := fun D => ⟨D.val + Finsupp.single p d, by rw [map_add, D.property, hd, zero_add]⟩
      invFun := fun D => ⟨D.val - Finsupp.single p d, by rw [map_sub, D.property, hd, sub_self]⟩
      left_inv := fun D => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun D => Subtype.ext (sub_add_cancel _ _) }, ?_⟩
    intro D
    change abelJacobiExt u (D.val + Finsupp.single p d) = _
    rw [map_add]
    simp [abelJacobiExt, hp]
  · unfold halfPeriod1
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff]
    refine ⟨(fun _ => 1, fun _ => 0), ?_⟩
    ext i <;> norm_num [embedLattice]
  · obtain ⟨e, he⟩ := torus 1
    rw [← he]
    exact fun h => half (e.injective (h.trans (map_zero e).symm))
  · change sympFormZ 1 _ _ = 1 ∧ sympFormZ 2 _ _ = 1
    norm_num [sympFormZ]
