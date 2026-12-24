import OMAStatements.S_mo_345656
import Mathlib

-- Problem: mo-345656
-- Upstream: https://mathoverflow.net/questions/345656
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_345656
open OMA.S_mo_345656
abbrev M := Matrix (Fin 2) (Fin 2) ℚ
def integral (x : M) := ∃ z : Matrix (Fin 2) (Fin 2) ℤ, ∀ i j, (z i j : ℚ) = x i j

lemma imul {x y : M} (h : integral x) (k : integral y) : integral (x*y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a*b, fun i j => by simp [Matrix.mul_apply, ha, hb]⟩

lemma clearD (x : M) : ∃ n : ℕ, n ≠ 0 ∧ integral ((n : ℚ) • x) := by
  let f := fun p : Fin 2 × Fin 2 => (x p.1 p.2).den
  let n := ∏ p, f p
  refine ⟨n, Finset.prod_ne_zero_iff.mpr (fun p _ => Rat.den_ne_zero _), ?_⟩
  have H (i j : Fin 2) : ∃ z : ℤ, (z : ℚ) = (n : ℚ) * x i j := by
    have d : (x i j).den ∣ n := Finset.dvd_prod_of_mem f (Finset.mem_univ (i,j))
    obtain ⟨m,hm⟩ := d
    refine ⟨(m : ℤ) * (x i j).num, ?_⟩
    rw [hm, Nat.cast_mul, mul_comm _ (m : ℚ), mul_assoc, Rat.den_mul_eq_num]
    simp
  choose z hz using H
  exact ⟨Matrix.of z, hz⟩

lemma pos (g r : M) (_ : g*r = 1) (hr : r*g = 1) : IsCommensurableSL2Z g r := by
  obtain ⟨m,hm,hg⟩ := clearD g
  obtain ⟨n,hn,hR⟩ := clearD r
  let d := n*m
  have hd : d ≠ 0 := mul_ne_zero hn hm
  let : NeZero d := ⟨hd⟩
  let S := {x : M // IsSL2Z x}
  choose z hz using fun a : S => a.property.1
  let col := fun a : S => fun i j : Fin 2 => (z a i j : ZMod d)
  let E := Fintype.equivFin (Fin 2 → Fin 2 → ZMod d)
  refine ⟨_, fun a => E (col a), ?_⟩
  intro a b hab
  have he := E.injective hab
  have H (i j : Fin 2) : ∃ k : ℤ, z b i j - z a i j = (d : ℤ)*k := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
    rw [Int.cast_sub, sub_eq_zero]
    exact congrFun (congrFun he.symm i) j
  choose w hw using H
  let W : M := Matrix.of fun i j => (w i j : ℚ)
  have diff : b.val - a.val = (d : ℚ) • W := by
    ext i j
    simpa [hz, W] using congrArg (fun t : ℤ => (t : ℚ)) (hw i j)
  let A := a.val.adjugate
  have ai : integral A := by
    refine ⟨(z a).adjugate, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.adjugate_fin_two, hz]
  have da : a.val.det = 1 := by rw [Matrix.det_fin_two]; exact a.property.2
  have db : b.val.det = 1 := by rw [Matrix.det_fin_two]; exact b.property.2
  have al : A*a.val = 1 := by simp [A, Matrix.adjugate_mul, da]
  have ar : a.val*A = 1 := by simp [A, Matrix.mul_adjugate, da]
  have dc : (A*b.val).det = 1 := by
    simpa [Matrix.det_mul, da, db] using congrArg Matrix.det al
  refine ⟨A*b.val, ⟨imul ai b.property.1, by rw [det2, ← Matrix.det_fin_two]; exact dc⟩,
    by rw [← mul_assoc, ar, one_mul], ?_, ?_⟩
  · have wi : integral W := ⟨Matrix.of w, fun _ _ => rfl⟩
    obtain ⟨u,hu⟩ := imul (imul (imul hR ai) wi) hg
    have eq : r*(A*b.val)*g = 1 + ((n : ℚ) • r)*A*W*((m : ℚ) • g) := by
      have t : A*b.val = 1 + A*((d : ℚ) • W) := by
        rw [← diff, mul_sub, al]; abel
      rw [t, mul_add, add_mul, mul_one, hr]
      simp only [d, Nat.cast_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_assoc]
      rw [mul_comm (n : ℚ)]
    rw [eq]
    refine ⟨1+u, fun i j => ?_⟩
    simp [Matrix.one_apply, hu]
  · rw [det2, ← Matrix.det_fin_two, Matrix.det_mul, Matrix.det_mul, dc, mul_one,
        ← Matrix.det_mul, hr, Matrix.det_one]

lemma negCase {K : Type} [Field K] (x : K)
    (hx : ∀ m : ℤ, m ≠ 0 → ∀ k : ℤ, (m : K)*x ≠ (k : K)) :
    ¬ IsCommensurableSL2Z !![1,x;0,1] !![1,-x;0,1] := by
  rintro ⟨N,f,h⟩
  let L : ℤ → {a : Matrix (Fin 2) (Fin 2) K // IsSL2Z a} :=
    fun m => ⟨!![1,0;(m : K),1], ⟨!![1,0;m,1], by
      intro i j
      fin_cases i <;> fin_cases j <;> simp⟩, by simp [det2]⟩
  obtain ⟨m,n,hmn,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i => f (L i))
  obtain ⟨c,_,hc,⟨z,hz⟩,_⟩ := h (L m) (L n) he
  have a := congrArg (fun t : Matrix (Fin 2) (Fin 2) K => t 0 0) hc
  have b := congrArg (fun t : Matrix (Fin 2) (Fin 2) K => t 1 0) hc
  simp [L, Matrix.mul_apply, Fin.sum_univ_two] at a b
  have e := hz 0 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, a] at e
  apply hx (m-n) (sub_ne_zero.mpr hmn) (z 0 0 - 1)
  push_cast
  rw [a, mul_one] at b
  rw [e, ← b]
  ring

end OMA.Aux_mo_345656

open OMA.S_mo_345656 OMA.Aux_mo_345656

theorem OMA.solution : type_of% @OMA.S_mo_345656.main := by
  refine ⟨OMA.Aux_mo_345656.pos, ?_, ?_⟩
  · intro K _ x hx g r
    have hg : g = !![1,x;0,1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [g]
    have hr : r = !![1,-x;0,1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [r]
    rw [hg, hr]
    refine ⟨by simp [det2], ?_, ?_, negCase x hx⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  intro K A _ _ _ q hq U T w ht hw hu
  subst U
  let e := sphericalIdem q T
  let P := heckeOpP q T w
  have dual : (w*T*w - q • (1:A))*(w*T*w + 1) = 0 := by
    have l : w*T*w - q • (1:A) = w*(T-q • (1:A))*w := by
      rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hw]
    have r : w*T*w + 1 = w*(T+1)*w := by
      rw [mul_add, add_mul, mul_one, hw]
    rw [l, r, mul_assoc (w * _), ← mul_assoc w (w * (T+1)), ← mul_assoc w w,
      hw, one_mul, ← mul_assoc, mul_assoc w (T - _), ht, mul_zero, zero_mul]
  have te : T*e = q • e := by
    rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero, add_comm T] at ht
    unfold e sphericalIdem
    rw [mul_smul_comm, ht, smul_comm]
  have et : e*T = q • e := by
    rw [← te]
    unfold e sphericalIdem
    rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one]
  have ee : e*e = e := by
    calc
      _ = (q+1)⁻¹ • ((1+T)*e) := smul_mul_assoc _ _ _
      _ = e := by rw [add_mul, one_mul, te, add_comm e, ← show (q+1) • e = q • e + e by rw [add_smul, one_smul], inv_smul_smul₀ hq]
  have ep : e*P = P := by
    change e*((q+1) • (e*w*e)) = (q+1) • (e*w*e)
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, ee]
  have pe : P*e = P := by
    change ((q+1) • (e*w*e))*e = (q+1) • (e*w*e)
    rw [smul_mul_assoc, mul_assoc, ee]
  have pp : P*P = heckeOpPrimP2 q (w*T*w) T + e + q • e := by
    have pw : P*w*e = e + e*(w*T*w)*e := by
      have u : P = e*w*(1+T) := by
        change (q+1) • (e*w*((q+1)⁻¹ • (1+T))) = _
        rw [mul_smul_comm, smul_inv_smul₀ hq]
      rw [u, mul_add, mul_one, add_mul, add_mul, mul_assoc e w w, hw, mul_one, ee,
        mul_assoc e w T, mul_assoc e (w*T) w]
    change P*((q+1) • (e*w*e)) = (q+1) • (e*(w*T*w)*e) + e + q • e
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, pe, pw, smul_add, add_smul q 1 e, one_smul]
    abel
  refine ⟨dual, ee, te, et, pp, ?_, ?_, ?_⟩
  · rw [heckeOpPow, heckeOpPow, heckeOpPow]
    change P*P - q • e = _
    rw [pp, add_sub_cancel_right]
  · change ∀ k, e * heckeOpPow q T w k = _ ∧ heckeOpPow q T w k * e = _ ∧
      P * heckeOpPow q T w k = heckeOpPow q T w k * P
    intro k
    induction k using Nat.twoStepInduction with
    | zero => rw [heckeOpPow]; exact ⟨ee, ee, pe.trans ep.symm⟩
    | one => rw [heckeOpPow]; exact ⟨ep, pe, rfl⟩
    | more k a b =>
      rw [heckeOpPow]
      change e * (P * _ - _) = _ ∧ (P * _ - _) * e = _ ∧ P * (P * _ - _) = _
      refine ⟨?_, ?_, ?_⟩
      · rw [mul_sub, ← mul_assoc, ep, mul_smul_comm, a.1]
      · rw [sub_mul, mul_assoc, b.2.1, smul_mul_assoc, a.2.1]
      · rw [mul_sub, sub_mul, mul_assoc, mul_smul_comm, smul_mul_assoc, a.2.2, b.2.2]
  · intro f hf ft fw
    have fe : f (sphericalIdem q T) = 1 := by
      rw [sphericalIdem, hf, map_add, map_one, ft, add_comm (1:K), inv_mul_cancel₀ hq]
    have fp : f (heckeOpP q T w) = q+1 := by
      simp [heckeOpP, hf, fe, fw]
    refine ⟨by simp [ft, fw], fe, ?_⟩
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp [heckeOpPow, fe]
    | one => simp [heckeOpPow, fp, Finset.sum_range_succ, add_comm]
    | more k a b =>
      rw [heckeOpPow, map_sub, map_mul, hf, fp, a, b,
        Finset.sum_range_succ _ (k+2), Finset.sum_range_succ _ (k+1), pow_succ q (k+1)]
      ring
