import OMAStatements.S_mo_248241
import Mathlib

-- Problem: mo-248241
-- Upstream: https://mathoverflow.net/questions/248241
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_248241
namespace OMA.Aux_mo_248241
variable {K : Type} [Field K]

lemma extendMap (c : K →+* K) (z : RatFunc K) (hz : Transcendental K z) :
    ∃ s : RatFunc K →+* RatFunc K,
      (∀ a, s (rfC K a) = rfC K (c a)) ∧ s (rfX K) = z ∧
      ∀ p : Polynomial K, s (algebraMap (Polynomial K) (RatFunc K) p) =
        Polynomial.eval₂ ((rfC K).comp c) z p := by
  let f := Polynomial.eval₂RingHom ((rfC K).comp c) z
  have hi : Function.Injective f := by
    intro p q h
    apply Polynomial.map_injective c c.injective
    apply transcendental_iff_injective.mp hz
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_map]
    exact h
  let d := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective f hi
  refine ⟨RatFunc.liftRingHom f d, ?_, ?_, RatFunc.liftRingHom_algebraMap f d⟩
  · intro a
    change RatFunc.liftRingHom f d (RatFunc.C a) = _
    rw [RatFunc.liftRingHom_C]
    simp [f]
  · rw [rfX, RatFunc.liftRingHom_algebraMap]
    simp [f]

lemma uniq {s t : RatFunc K →+* RatFunc K}
    (hc : ∀ a, s (rfC K a) = t (rfC K a)) (hx : s (rfX K) = t (rfX K)) : s = t := by
  let f := algebraMap (Polynomial K) (RatFunc K)
  have he : s.comp f = t.comp f := Polynomial.ringHom_ext (fun a => by
    simp only [RingHom.comp_apply, f, RatFunc.algebraMap_C]
    exact hc a) hx
  have hp (p) : s (f p) = t (f p) := DFunLike.congr_fun he p
  apply RingHom.ext
  intro r
  rw [← RatFunc.num_div_denom r, map_div₀, map_div₀, hp, hp]

lemma decomp (s : K →+* K) (i : K) (hs : ∀ a, s (s a) = a)
    (hi : i * i = -1) (si : s i = -i) (ht : (2 : K) ≠ 0) (r : K) :
    ∃ a b, s a = a ∧ s b = b ∧ r = a + i * b ∧
      ∀ x y, s x = x → s y = y → r = x + i * y → x = a ∧ y = b := by
  have hn : i ≠ 0 := by intro h; simp [h] at hi
  refine ⟨(r + s r) / 2, (r - s r) / (2 * i), ?_, ?_, ?_, ?_⟩
  · rw [map_div₀, map_add, hs, map_ofNat, add_comm]
  · rw [map_div₀, map_sub, hs, map_mul, si, map_ofNat, mul_neg, div_neg, ← neg_div, neg_sub]
  · field_simp
    ring
  · intro x y sx sy e
    rw [e, map_add, map_mul, sx, sy, si]
    constructor <;> field_simp <;> ring

lemma transInv (h : Transcendental K (rfX K)) : Transcendental K (-(rfX K)⁻¹) := by
  intro e
  apply h
  simpa using e.neg.inv

lemma conic (s : K →+* K) (i t : K) (hi : i * i = -1) (si : s i = -i)
    (ht : (2 : K) ≠ 0) (st : s t = -t⁻¹) (prod : t * s t = -1) :
    let x := (t - t⁻¹) / 2
    let y := i * (t + t⁻¹) / 2
    s x = x ∧ s y = y ∧ x * x + y * y + 1 = 0 ∧ x - i * y = t ∧ x + i * y = s t := by
  intro x y
  have a : x - i * y = t := by
    unfold x y
    generalize t⁻¹ = u
    field_simp
    linear_combination -(t + u) * hi
  have b : x + i * y = s t := by
    unfold x y
    rw [st]
    generalize t⁻¹ = u
    field_simp
    linear_combination (t + u) * hi
  refine ⟨?_, ?_, ?_, a, b⟩
  · unfold x
    rw [map_div₀, map_sub, map_inv₀, st, inv_neg, inv_inv, map_ofNat]
    ring
  · unfold y
    rw [map_div₀, map_mul, map_add, map_inv₀, st, inv_neg, inv_inv, si, map_ofNat]
    ring
  · have e : (x - i * y) * (x + i * y) = -1 := by rw [a, b, prod]
    linear_combination e + y ^ 2 * hi

end OMA.Aux_mo_248241

open OMA.Aux_mo_248241

theorem OMA.solution : type_of% @OMA.S_mo_248241.main := by
  intro K _ c i cc hi ci hn
  have ht : (2 : K) ≠ 0 := by
    intro e
    apply hn 1 0 (map_one c) (map_zero c)
    linear_combination e
  have tr : Transcendental K (rfX K) := RatFunc.transcendental_X
  have inv (s : RatFunc K →+* RatFunc K) (sc : ∀ a, s (rfC K a) = rfC K (c a))
      (sx : s (s (rfX K)) = rfX K) : ∀ r, s (s r) = r := by
    have e : s.comp s = RingHom.id _ := uniq (fun a => by
      rw [RingHom.comp_apply, sc, sc, cc, RingHom.id_apply]) sx
    exact fun r => DFunLike.congr_fun e r
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨s, sc, sx, sp⟩ := extendMap c _ (transInv tr)
    have ss := inv s sc (by rw [sx, map_neg, map_inv₀, sx, inv_neg, inv_inv, neg_neg])
    have prod : rfX K * s (rfX K) = -1 := by
      rw [sx, mul_neg, mul_inv_cancel₀ (show rfX K ≠ 0 from RatFunc.X_ne_zero)]
    have ii : rfC K i * rfC K i = -1 := by rw [← map_mul, hi, map_neg, map_one]
    have si : s (rfC K i) = -rfC K i := by rw [sc, ci, map_neg]
    have two : (2 : RatFunc K) ≠ 0 := by
      rw [← map_ofNat (rfC K) 2]
      exact (map_ne_zero (rfC K)).mpr ht
    refine ⟨s, sc, sx, prod, ss, ?_, ?_, decomp s _ ss ii si two, ?_⟩
    · intro f g _
      rw [map_div₀, sp, sp]
    · intro u uc ux
      exact uniq (fun a => (uc a).trans (sc a).symm) (ux.trans sx.symm)
    · rw [map_ofNat]
      exact conic s _ _ ii si two sx prod
  · obtain ⟨s, sc, sx, _⟩ := extendMap c _ tr
    refine ⟨s, sc, sx, inv s sc (by rw [sx, sx]), ?_⟩
    rw [sx, ← sq]
    intro e
    apply tr.pow (show 0 < 2 by norm_num)
    rw [e]
    exact isAlgebraic_one.neg
  · dsimp [matMul2, matConj2, matScale2]
    constructor
    · simp
    · rintro ⟨⟨⟨a,b⟩,d,e⟩, l, det, _, eq⟩
      simp only [Prod.mk.injEq, mul_zero, mul_one, mul_neg, zero_add, add_zero] at eq
      obtain ⟨⟨ab,ba⟩,_⟩ := eq
      have ha : a ≠ 0 := by
        intro h
        simp [h] at ab
        simp [h, ab] at det
      have norm : l * c l = -1 := by
        apply mul_right_cancel₀ ha
        rw [ab, map_mul, cc, ← mul_assoc] at ba
        exact ba.symm.trans (by ring)
      obtain ⟨x,y,hx,hy,hxy,_⟩ := decomp c i cc hi ci ht l
      apply hn x y hx hy
      rw [hxy, map_add, map_mul, hx, hy, ci] at norm
      linear_combination norm + y ^ 2 * hi
