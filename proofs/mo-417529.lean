import OMAStatements.S_mo_417529
import Mathlib
-- Credit: @pankajarm

namespace OMA.X317w3C

open OMA.S_mo_417529

def form {K : Type} [Field K] (v00 v01 v02 v10 v11 v12 v20 v21 v22 : Vec3 K) (x y : Vec3 K) : Vec3 K :=
  (x.1 * y.1 * v00.1 + x.1 * y.2.1 * v01.1 + x.1 * y.2.2 * v02.1 + x.2.1 * y.1 * v10.1 + x.2.1 * y.2.1 * v11.1 + x.2.1 * y.2.2 * v12.1 + x.2.2 * y.1 * v20.1 + x.2.2 * y.2.1 * v21.1 + x.2.2 * y.2.2 * v22.1,
   x.1 * y.1 * v00.2.1 + x.1 * y.2.1 * v01.2.1 + x.1 * y.2.2 * v02.2.1 + x.2.1 * y.1 * v10.2.1 + x.2.1 * y.2.1 * v11.2.1 + x.2.1 * y.2.2 * v12.2.1 + x.2.2 * y.1 * v20.2.1 + x.2.2 * y.2.1 * v21.2.1 + x.2.2 * y.2.2 * v22.2.1,
   x.1 * y.1 * v00.2.2 + x.1 * y.2.1 * v01.2.2 + x.1 * y.2.2 * v02.2.2 + x.2.1 * y.1 * v10.2.2 + x.2.1 * y.2.1 * v11.2.2 + x.2.1 * y.2.2 * v12.2.2 + x.2.2 * y.1 * v20.2.2 + x.2.2 * y.2.1 * v21.2.2 + x.2.2 * y.2.2 * v22.2.2)

lemma expand {K : Type} [Field K] (B : Vec3 K → Vec3 K → Vec3 K) (hB : IsBilinear B)
    (x y : Vec3 K) : B x y = form (B ePlus ePlus) (B ePlus eCartan) (B ePlus eMinus) (B eCartan ePlus) (B eCartan eCartan) (B eCartan eMinus) (B eMinus ePlus) (B eMinus eCartan) (B eMinus eMinus) x y := by
  obtain ⟨h1, h2, h3, h4⟩ := hB
  have hx : x = vAdd (vSmul x.1 ePlus) (vAdd (vSmul x.2.1 eCartan) (vSmul x.2.2 eMinus)) := by
    obtain ⟨a, b, c⟩ := x
    simp [vAdd, vSmul, ePlus, eCartan, eMinus]
  have hy : y = vAdd (vSmul y.1 ePlus) (vAdd (vSmul y.2.1 eCartan) (vSmul y.2.2 eMinus)) := by
    obtain ⟨a, b, c⟩ := y
    simp [vAdd, vSmul, ePlus, eCartan, eMinus]
  conv_lhs => rw [hx, hy]
  simp only [h1, h2, h3, h4]
  simp only [form, vAdd, vSmul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

lemma uniq {K : Type} [Field K] (q : K) (B : Vec3 K → Vec3 K → Vec3 K)
    (n0 : q ≠ 0) (n1 : q ^ 2 - 1 ≠ 0) (n2 : q ^ 2 + 1 ≠ 0) (n3 : q ^ 4 + q ^ 2 + 1 ≠ 0)
    (hB : IsBilinear B) (hEq : IsUqEquivariant q B) :
    ∃ lam : K, ∀ x y, B x y = vSmul lam (qBracket q x y) := by
  obtain ⟨hK, hE, hF⟩ := hEq
  have ex := expand B hB
  refine ⟨(B eCartan ePlus).1 / (q ^ 2 + 1), fun x y => ?_⟩
  rw [ex x y]
  have rE11 := hE eCartan eCartan
  rw [ex (actE q eCartan) (actK q eCartan), ex eCartan (actE q eCartan)] at rE11
  have rE20 := hE eMinus ePlus
  rw [ex (actE q eMinus) (actK q ePlus), ex eMinus (actE q ePlus)] at rE20
  have rE21 := hE eMinus eCartan
  rw [ex (actE q eMinus) (actK q eCartan), ex eMinus (actE q eCartan)] at rE21
  have rE22 := hE eMinus eMinus
  rw [ex (actE q eMinus) (actK q eMinus), ex eMinus (actE q eMinus)] at rE22
  have rF00 := hF ePlus ePlus
  rw [ex (actF q ePlus) ePlus, ex (actKInv q ePlus) (actF q ePlus)] at rF00
  have rF01 := hF ePlus eCartan
  rw [ex (actF q ePlus) eCartan, ex (actKInv q ePlus) (actF q eCartan)] at rF01
  have rK00 := hK ePlus ePlus
  rw [ex (actK q ePlus) (actK q ePlus)] at rK00
  have rK01 := hK ePlus eCartan
  rw [ex (actK q ePlus) (actK q eCartan)] at rK01
  have rK02 := hK ePlus eMinus
  rw [ex (actK q ePlus) (actK q eMinus)] at rK02
  have rK10 := hK eCartan ePlus
  rw [ex (actK q eCartan) (actK q ePlus)] at rK10
  have rK11 := hK eCartan eCartan
  rw [ex (actK q eCartan) (actK q eCartan)] at rK11
  have rK12 := hK eCartan eMinus
  rw [ex (actK q eCartan) (actK q eMinus)] at rK12
  have rK20 := hK eMinus ePlus
  rw [ex (actK q eMinus) (actK q ePlus)] at rK20
  have rK21 := hK eMinus eCartan
  rw [ex (actK q eMinus) (actK q eCartan)] at rK21
  have rK22 := hK eMinus eMinus
  rw [ex (actK q eMinus) (actK q eMinus)] at rK22
  have rE110 := congrArg (fun v : Vec3 K => v.1) rE11
  have rE200 := congrArg (fun v : Vec3 K => v.1) rE20
  have rE211 := congrArg (fun v : Vec3 K => v.2.1) rE21
  have rE222 := congrArg (fun v : Vec3 K => v.2.2) rE22
  have rF000 := congrArg (fun v : Vec3 K => v.1) rF00
  have rF011 := congrArg (fun v : Vec3 K => v.2.1) rF01
  have rK000 := congrArg (fun v : Vec3 K => v.1) rK00
  have rK001 := congrArg (fun v : Vec3 K => v.2.1) rK00
  have rK002 := congrArg (fun v : Vec3 K => v.2.2) rK00
  have rK011 := congrArg (fun v : Vec3 K => v.2.1) rK01
  have rK012 := congrArg (fun v : Vec3 K => v.2.2) rK01
  have rK020 := congrArg (fun v : Vec3 K => v.1) rK02
  have rK022 := congrArg (fun v : Vec3 K => v.2.2) rK02
  have rK101 := congrArg (fun v : Vec3 K => v.2.1) rK10
  have rK102 := congrArg (fun v : Vec3 K => v.2.2) rK10
  have rK110 := congrArg (fun v : Vec3 K => v.1) rK11
  have rK112 := congrArg (fun v : Vec3 K => v.2.2) rK11
  have rK120 := congrArg (fun v : Vec3 K => v.1) rK12
  have rK121 := congrArg (fun v : Vec3 K => v.2.1) rK12
  have rK200 := congrArg (fun v : Vec3 K => v.1) rK20
  have rK202 := congrArg (fun v : Vec3 K => v.2.2) rK20
  have rK210 := congrArg (fun v : Vec3 K => v.1) rK21
  have rK211 := congrArg (fun v : Vec3 K => v.2.1) rK21
  have rK220 := congrArg (fun v : Vec3 K => v.1) rK22
  have rK221 := congrArg (fun v : Vec3 K => v.2.1) rK22
  have rK222 := congrArg (fun v : Vec3 K => v.2.2) rK22
  clear ex hK hE hF hB rE11 rE20 rE21 rE22 rF00 rF01 rK00 rK01 rK02 rK10 rK11 rK12 rK20 rK21 rK22
  generalize B ePlus ePlus = v00 at *
  generalize B ePlus eCartan = v01 at *
  generalize B ePlus eMinus = v02 at *
  generalize B eCartan ePlus = v10 at *
  generalize B eCartan eCartan = v11 at *
  generalize B eCartan eMinus = v12 at *
  generalize B eMinus ePlus = v20 at *
  generalize B eMinus eCartan = v21 at *
  generalize B eMinus eMinus = v22 at *
  obtain ⟨a000, a001, a002⟩ := v00
  obtain ⟨a010, a011, a012⟩ := v01
  obtain ⟨a020, a021, a022⟩ := v02
  obtain ⟨a100, a101, a102⟩ := v10
  obtain ⟨a110, a111, a112⟩ := v11
  obtain ⟨a120, a121, a122⟩ := v12
  obtain ⟨a200, a201, a202⟩ := v20
  obtain ⟨a210, a211, a212⟩ := v21
  obtain ⟨a220, a221, a222⟩ := v22
  simp only [form, actK, actKInv, actE, actF, vAdd, ePlus, eCartan, eMinus] at rE110 rE200 rE211 rE222 rF000 rF011 rK000 rK001 rK002 rK011 rK012 rK020 rK022 rK101 rK102 rK110 rK112 rK120 rK121 rK200 rK202 rK210 rK211 rK220 rK221 rK222
  have z000 : a000 = 0 := by
    have h : (1)*(q)*(q)*(q^2 - 1) * a000 = 0 := by
      linear_combination (norm := (field_simp; ring_nf)) (1) * rK000
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) n0) n0) n1)
  have z001 : a001 = 0 := by
    have h : (1)*(q^2 - 1)*(q^2 + 1) * a001 = 0 := by
      linear_combination (norm := (field_simp; ring_nf)) (1) * rK001
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) n1) n2)
  have z002 : a002 = 0 := by
    have h : (1)*(q^2 - 1)*(q^4 + q^2 + 1) * a002 = 0 := by
      linear_combination (norm := (field_simp; ring_nf)) (q^2) * rK002
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) n1) n3)
  have z011 : a011 = 0 := by
    have h : (1)*(q^2 - 1) * a011 = 0 := by
      linear_combination (norm := (field_simp; ring_nf)) (1) * rK011
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (by norm_num) n1)
  have z012 : a012 = 0 := by
    have h : (1)*(q^2 - 1)*(q^2 + 1) * a012 = 0 := by
      linear_combination (norm := (field_simp; ring_nf)) (q^2) * rK012
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) n1) n2)
  have z020 : a020 = 0 := by
    have h : (-1)*(q^2 - 1) * a020 = 0 := by
      linear_combination (norm := (field_simp; ring_nf)) (1) * rK020
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (by norm_num) n1)
  have z022 : a022 = 0 := by
    have h : (1)*(q^2 - 1) * a022 = 0 := by
      linear_combination (norm := (field_simp; ring_nf)) (q^2) * rK022
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (by norm_num) n1)
  have z101 : a101 = 0 := by
    have h : (1)*(q^2 - 1) * a101 = 0 := by
      linear_combination (norm := (field_simp; ring_nf)) (1) * rK101
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (by norm_num) n1)
  have z102 : a102 = 0 := by
    have h : (1)*(q^2 - 1)*(q^2 + 1) * a102 = 0 := by
      linear_combination (norm := (field_simp; ring_nf)) (q^2) * rK102
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) n1) n2)
  have z110 : a110 = 0 := by
    have h : (-1)*(q^2 - 1) * a110 = 0 := by
      linear_combination (norm := (field_simp; ring_nf)) (1) * rK110
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (by norm_num) n1)
  have z112 : a112 = 0 := by
    have h : (1)*(q^2 - 1) * a112 = 0 := by
      linear_combination (norm := (field_simp; ring_nf)) (q^2) * rK112
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (by norm_num) n1)
  have z120 : a120 = 0 := by
    have h : (-1)*(q^2 - 1)*(q^2 + 1) * a120 = 0 := by
      linear_combination (norm := (field_simp; ring_nf)) (q^2) * rK120
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) n1) n2)
  have z121 : a121 = 0 := by
    have h : (-1)*(q^2 - 1) * a121 = 0 := by
      linear_combination (norm := (field_simp; ring_nf)) (q^2) * rK121
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (by norm_num) n1)
  have z200 : a200 = 0 := by
    have h : (-1)*(q^2 - 1) * a200 = 0 := by
      linear_combination (norm := (field_simp; ring_nf)) (1) * rK200
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (by norm_num) n1)
  have z202 : a202 = 0 := by
    have h : (1)*(q^2 - 1) * a202 = 0 := by
      linear_combination (norm := (field_simp; ring_nf)) (q^2) * rK202
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (by norm_num) n1)
  have z210 : a210 = 0 := by
    have h : (-1)*(q^2 - 1)*(q^2 + 1) * a210 = 0 := by
      linear_combination (norm := (field_simp; ring_nf)) (q^2) * rK210
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) n1) n2)
  have z211 : a211 = 0 := by
    have h : (-1)*(q^2 - 1) * a211 = 0 := by
      linear_combination (norm := (field_simp; ring_nf)) (q^2) * rK211
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (by norm_num) n1)
  have z220 : a220 = 0 := by
    have h : (-1)*(q^2 - 1)*(q^4 + q^2 + 1) * a220 = 0 := by
      linear_combination (norm := (field_simp; ring_nf)) (q^4) * rK220
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) n1) n3)
  have z221 : a221 = 0 := by
    have h : (-1)*(q^2 - 1)*(q^2 + 1) * a221 = 0 := by
      linear_combination (norm := (field_simp; ring_nf)) (q^4) * rK221
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) n1) n2)
  have z222 : a222 = 0 := by
    have h : (-1)*(q^2 - 1) * a222 = 0 := by
      linear_combination (norm := (field_simp; ring_nf)) (q^4) * rK222
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (by norm_num) n1)
  have f010 : a010 = -a100*q^2 := by
    linear_combination (norm := (field_simp; ring_nf)) (q^2) * rF000
  have f111 : a111 = -a100*q^2 + a100 := by
    linear_combination (norm := (field_simp; ring_nf)) (-q/(q^2 + 1)) * rE110 + (1) * f010
  have f201 : a201 = a100*q^3/(q^2 + 1) := by
    linear_combination (norm := (field_simp; ring_nf)) (-q/(q^2 + 1)) * rE200
  have f021 : a021 = -a100*q^3/(q^2 + 1) := by
    linear_combination (norm := (field_simp; ring_nf)) (q^3/(q^2 + 1)) * rF011 + (q^3/(q^2 + 1)) * f010 + (-q^3/(q^2 + 1)) * f111
  have f212 : a212 = a100 := by
    linear_combination (norm := (field_simp; ring_nf)) (-1) * rE211 + (1) * f111 + ((q^2 + 1)/q) * f201
  have f122 : a122 = -a100*q^2 := by
    linear_combination (norm := (field_simp; ring_nf)) (q^2) * rE222 + (-q^2) * f212
  subst z000 z001 z002 z011 z012 z020 z022 z101 z102 z110 z112 z120 z121 z200 z202 z210 z211 z220 z221 z222 f010 f111 f201 f021 f212 f122
  simp only [form, vSmul, qBracket]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> field_simp <;> ring


lemma rows {K : Type} [Field K] (q a b c v1 v2 v3 : K) :
    qBracket q (a, b, c) (v1, v2, v3) = vZero ↔
      ((q^2+1)*b*v1 - q^2*(q^2+1)*a*v2 = 0 ∧
       q^3*c*v1 + (1-q^4)*b*v2 - q^3*a*v3 = 0 ∧
       (q^2+1)*c*v2 - q^2*(q^2+1)*b*v3 = 0) := by
  simp only [qBracket, vZero, Prod.mk.injEq]

lemma ne_vZero {K : Type} [Field K] (a b c : K) :
    ((a, b, c) : Vec3 K) ≠ vZero ↔ (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) := by
  simp only [vZero, ne_eq, Prod.mk.injEq]
  tauto

lemma line {K : Type} [Field K] (x v : Vec3 K) (hx : x ≠ vZero) (h : WedgeZero x v) :
    ∃ t : K, v = vSmul t x := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  rcases (ne_vZero a b c).1 hx with ha | hb | hc
  · refine ⟨v1 / a, ?_⟩
    simp only [vSmul, Prod.mk.injEq]
    refine ⟨by field_simp, ?_, ?_⟩
    · field_simp; linear_combination h1
    · field_simp; linear_combination h2
  · refine ⟨v2 / b, ?_⟩
    simp only [vSmul, Prod.mk.injEq]
    refine ⟨?_, by field_simp, ?_⟩
    · field_simp; linear_combination -h1
    · field_simp; linear_combination h3
  · refine ⟨v3 / c, ?_⟩
    simp only [vSmul, Prod.mk.injEq]
    refine ⟨?_, ?_, by field_simp⟩
    · field_simp; linear_combination -h2
    · field_simp; linear_combination -h3

lemma wedge {K : Type} [Field K] (q : K) (x u v : Vec3 K) (n0 : q ≠ 0) (n2 : q ^ 2 + 1 ≠ 0)
    (hx : x ≠ vZero) (hu : qBracket q x u = vZero) (hv : qBracket q x v = vZero) :
    WedgeZero u v := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨v1, v2, v3⟩ := v
  rw [rows] at hu hv
  obtain ⟨hu1, hu2, hu3⟩ := hu
  obtain ⟨hv1, hv2, hv3⟩ := hv
  simp only [WedgeZero]
  have nq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 n0
  have nq3 : q ^ 3 ≠ 0 := pow_ne_zero 3 n0
  by_cases hb : b = 0
  · subst hb
    by_cases ha : a = 0
    · subst ha
      have hc : c ≠ 0 := by
        rcases (ne_vZero 0 0 c).1 hx with h | h | h <;> simp_all
      have eu2 : u2 = 0 := by
        have : ((q^2+1) * c) * u2 = 0 := by linear_combination hu3
        exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero n2 hc)
      have ev2 : v2 = 0 := by
        have : ((q^2+1) * c) * v2 = 0 := by linear_combination hv3
        exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero n2 hc)
      have eu1 : u1 = 0 := by
        have : (q^3 * c) * u1 = 0 := by linear_combination hu2
        exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero nq3 hc)
      have ev1 : v1 = 0 := by
        have : (q^3 * c) * v1 = 0 := by linear_combination hv2
        exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero nq3 hc)
      subst eu2 ev2 eu1 ev1
      simp
    · have eu2 : u2 = 0 := by
        have : (-(q^2 * (q^2+1) * a)) * u2 = 0 := by linear_combination hu1
        exact (mul_eq_zero.1 this).resolve_left (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero nq2 n2) ha))
      have ev2 : v2 = 0 := by
        have : (-(q^2 * (q^2+1) * a)) * v2 = 0 := by linear_combination hv1
        exact (mul_eq_zero.1 this).resolve_left (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero nq2 n2) ha))
      subst eu2 ev2
      refine ⟨by ring, ?_, by ring⟩
      have eu : a * u3 = c * u1 := by
        have : q^3 * (c * u1 - a * u3) = 0 := by linear_combination hu2
        have := (mul_eq_zero.1 this).resolve_left nq3
        linear_combination -this
      have ev : a * v3 = c * v1 := by
        have : q^3 * (c * v1 - a * v3) = 0 := by linear_combination hv2
        have := (mul_eq_zero.1 this).resolve_left nq3
        linear_combination -this
      have : a * (u1 * v3 - u3 * v1) = 0 := by linear_combination u1 * ev - v1 * eu
      exact (mul_eq_zero.1 this).resolve_left ha
  · have e1 : ∀ w1 w2 : K, (q^2+1)*b*w1 - q^2*(q^2+1)*a*w2 = 0 → b * w1 = q^2 * a * w2 := by
      intro w1 w2 h
      have : (q^2+1) * (b * w1 - q^2 * a * w2) = 0 := by linear_combination h
      have := (mul_eq_zero.1 this).resolve_left n2
      linear_combination this
    have e3 : ∀ w2 w3 : K, (q^2+1)*c*w2 - q^2*(q^2+1)*b*w3 = 0 → q^2 * b * w3 = c * w2 := by
      intro w2 w3 h
      have : (q^2+1) * (c * w2 - q^2 * b * w3) = 0 := by linear_combination h
      have := (mul_eq_zero.1 this).resolve_left n2
      linear_combination -this
    have eu1 := e1 u1 u2 hu1
    have ev1 := e1 v1 v2 hv1
    have eu3 := e3 u2 u3 hu3
    have ev3 := e3 v2 v3 hv3
    refine ⟨?_, ?_, ?_⟩
    · have : b * (u1 * v2 - u2 * v1) = 0 := by linear_combination v2 * eu1 - u2 * ev1
      exact (mul_eq_zero.1 this).resolve_left hb
    · have : (q^2 * b^2) * (u1 * v3 - u3 * v1) = 0 := by
        linear_combination (q^2 * b * v3) * eu1 + (q^2 * a * u2) * ev3 - (b * v1) * eu3 - (c * u2) * ev1
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero nq2 (pow_ne_zero 2 hb))
    · have : (q^2 * b) * (u2 * v3 - u3 * v2) = 0 := by linear_combination u2 * ev3 - v2 * eu3
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero nq2 hb)

lemma brSmul {K : Type} [Field K] (q t : K) (x g : Vec3 K) :
    qBracket q x (vSmul t g) = vSmul t (qBracket q x g) := by
  simp only [qBracket, vSmul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

lemma kerLine {K : Type} [Field K] (q : K) (x g : Vec3 K) (n0 : q ≠ 0) (n2 : q ^ 2 + 1 ≠ 0)
    (hx : x ≠ vZero) (hg : g ≠ vZero) (hgk : qBracket q x g = vZero) (v : Vec3 K) :
    qBracket q x v = vZero ↔ ∃ t : K, v = vSmul t g := by
  constructor
  · intro hv
    exact line g v hg (wedge q x g v n0 n2 hx hgk hv)
  · rintro ⟨t, rfl⟩
    rw [brSmul, hgk]
    simp [vSmul, vZero]

lemma selfBr {K : Type} [Field K] (q : K) (x : Vec3 K) :
    qBracket q x x = vSmul (-(q ^ 4 - 1) * x.2.1) x := by
  simp only [qBracket, vSmul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

lemma twistKer {K : Type} [Field K] (q a b c : K) (hcone : a * c * q = b ^ 2) :
    qBracket q (a, b, c) (twistedKerGen q (a, b, c)) = vZero := by
  simp only [twistedKerGen]
  rw [rows]
  refine ⟨by ring, by linear_combination (q^2 * (q^4 - 1)) * hcone, by ring⟩

lemma L4b {K : Type} [Field K] (q : K) (hq : q ≠ 0) (h2 : q ^ 2 + 1 ≠ 0) (x : Vec3 K) :
    (∀ v : Vec3 K, qBracket q x v = vZero) ↔ x = vZero := by
  constructor
  · intro h
    obtain ⟨a, b, c⟩ := x
    have h1 := h (1, 0, 0)
    have h3 := h (0, 0, 1)
    rw [rows] at h1 h3
    obtain ⟨h11, h12, -⟩ := h1
    obtain ⟨-, h32, -⟩ := h3
    have hb : b = 0 := by
      have : (q^2+1) * b = 0 := by linear_combination h11
      exact (mul_eq_zero.1 this).resolve_left h2
    have hc : c = 0 := by
      have : q^3 * c = 0 := by linear_combination h12
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 3 hq)
    have ha : a = 0 := by
      have : q^3 * a = 0 := by linear_combination -h32
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 3 hq)
    simp [vZero, ha, hb, hc]
  · rintro rfl v
    simp [qBracket, vZero]

lemma L4c {K : Type} [Field K] (q : K) (hq : q ≠ 0) (h21 : q ^ 2 ≠ 1) (h2 : q ^ 2 + 1 ≠ 0)
    (x : Vec3 K) :
    (∀ v : Vec3 K, qBracket q x v = vZero → v = vZero) ↔
      (x.2.1 ≠ 0 ∧ x.1 * x.2.2 * q ≠ x.2.1 ^ 2) := by
  have n1 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h21
  have n4 : q ^ 4 - 1 ≠ 0 := by
    have : q ^ 4 - 1 = (q ^ 2 - 1) * (q ^ 2 + 1) := by ring
    rw [this]; exact mul_ne_zero n1 h2
  obtain ⟨a, b, c⟩ := x
  simp only
  constructor
  · intro h
    have hb : b ≠ 0 := by
      intro hb
      by_cases hx : ((a, b, c) : Vec3 K) = vZero
      · have := h (1, 0, 0) (by rw [hx]; simp [qBracket, vZero])
        simp [vZero] at this
      · apply hx
        apply h
        rw [selfBr]
        simp [hb, vSmul, vZero]
    refine ⟨hb, fun hcone => ?_⟩
    have := h _ (twistKer q a b c hcone)
    simp only [twistedKerGen, vZero, Prod.mk.injEq] at this
    exact mul_ne_zero hb (pow_ne_zero 2 hq) this.2.1
  · rintro ⟨hb, hcone⟩ ⟨v1, v2, v3⟩ hv
    rw [rows] at hv
    obtain ⟨hv1, hv2, hv3⟩ := hv
    have eu1 : b * v1 = q^2 * a * v2 := by
      have : (q^2+1) * (b * v1 - q^2 * a * v2) = 0 := by linear_combination hv1
      have := (mul_eq_zero.1 this).resolve_left h2
      linear_combination this
    have eu3 : q^2 * b * v3 = c * v2 := by
      have : (q^2+1) * (c * v2 - q^2 * b * v3) = 0 := by linear_combination hv3
      have := (mul_eq_zero.1 this).resolve_left h2
      linear_combination -this
    have hv2' : (q^2 * (q^4 - 1) * (a * c * q - b^2)) * v2 = 0 := by
      linear_combination (q^2*b) * hv2 - (q^5*c) * eu1 + (q^3*a) * eu3
    have e2 : v2 = 0 := (mul_eq_zero.1 hv2').resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq) n4) (sub_ne_zero.2 hcone))
    subst e2
    have e1 : v1 = 0 := by
      have : b * v1 = 0 := by linear_combination eu1
      exact (mul_eq_zero.1 this).resolve_left hb
    have e3 : v3 = 0 := by
      have : (q^2 * b) * v3 = 0 := by linear_combination eu3
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (pow_ne_zero 2 hq) hb)
    subst e1 e3
    rfl

lemma L4d {K : Type} [Field K] (q : K) (hq : q ≠ 0) (h2 : q ^ 2 + 1 ≠ 0) (x : Vec3 K)
    (hx : x ≠ vZero) (hb : x.2.1 = 0) (v : Vec3 K) :
    qBracket q x v = vZero ↔ ∃ t : K, v = vSmul t x := by
  refine kerLine q x x hq h2 hx hx ?_ v
  rw [selfBr]
  obtain ⟨a, b, c⟩ := x
  simp only at hb
  simp [hb, vSmul, vZero]

lemma L4e {K : Type} [Field K] (q : K) (hq : q ≠ 0) (h21 : q ^ 2 ≠ 1) (h2 : q ^ 2 + 1 ≠ 0)
    (x : Vec3 K) (hb : x.2.1 ≠ 0) (hcone : x.1 * x.2.2 * q = x.2.1 ^ 2) :
    twistedKerGen q x ≠ vZero ∧
        qBracket q x x ≠ vZero ∧
        ∀ v : Vec3 K, qBracket q x v = vZero ↔ ∃ t : K, v = vSmul t (twistedKerGen q x) := by
  have n1 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h21
  have n4 : q ^ 4 - 1 ≠ 0 := by
    have : q ^ 4 - 1 = (q ^ 2 - 1) * (q ^ 2 + 1) := by ring
    rw [this]; exact mul_ne_zero n1 h2
  obtain ⟨a, b, c⟩ := x
  simp only at hb hcone
  have hx : ((a, b, c) : Vec3 K) ≠ vZero := (ne_vZero a b c).2 (Or.inr (Or.inl hb))
  have hg : twistedKerGen q (a, b, c) ≠ vZero := by
    simp only [twistedKerGen, ne_eq, vZero, Prod.mk.injEq, not_and]
    intro _ h
    exact absurd h (mul_ne_zero hb (pow_ne_zero 2 hq))
  refine ⟨hg, ?_, kerLine q _ _ hq h2 hx hg (twistKer q a b c hcone)⟩
  rw [selfBr]
  simp only [vSmul, ne_eq, vZero, Prod.mk.injEq, not_and]
  intro _ h
  exact absurd h (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 n4) hb) hb)

theorem fin :
    (∀ (K : Type) [Field K] (q : K), q ≠ 0 →
      IsBilinear (qBracket q) ∧ IsUqEquivariant q (qBracket q)) ∧
    (∀ (K : Type) [Field K] (q : K) (B : Vec3 K → Vec3 K → Vec3 K),
      q ≠ 0 → q ^ 2 + 1 ≠ 0 → q ^ 2 ≠ 1 → q ^ 4 ≠ 1 → q ^ 4 + q ^ 2 + 1 ≠ 0 →
      IsBilinear B → IsUqEquivariant q B →
        ∃ lam : K, ∀ x y, B x y = vSmul lam (qBracket q x y)) ∧
    (∀ (K : Type) [CommRing K] (q : K) (x : Vec3 K),
      detAd q x = -(q ^ 2 * (q ^ 2 - 1) * (q ^ 2 + 1) ^ 3 * x.2.1 *
        (x.1 * x.2.2 * q - x.2.1 ^ 2))) ∧
    (∀ (K : Type) [Field K] (q : K) (x u v : Vec3 K),
      q ≠ 0 → q ^ 2 + 1 ≠ 0 → x ≠ vZero →
      qBracket q x u = vZero → qBracket q x v = vZero →
        WedgeZero u v) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      (∀ x y : Vec3 K, vAdd (qBracket (1 : K) x y) (qBracket (1 : K) y x) = vZero) ∧
      (∀ x y z : Vec3 K,
        vAdd (vAdd (qBracket (1 : K) x (qBracket (1 : K) y z))
                   (qBracket (1 : K) y (qBracket (1 : K) z x)))
             (qBracket (1 : K) z (qBracket (1 : K) x y)) = vZero) ∧
      (∀ x : Vec3 K, detAd (1 : K) x = 0) ∧
      (∀ x : Vec3 K, x ≠ vZero →
        ∀ v : Vec3 K, qBracket (1 : K) x v = vZero ↔ ∃ t : K, v = vSmul t x)) ∧
    (∀ (K : Type) [Field K] (q : K), q ≠ 0 → q ^ 2 ≠ 1 → q ^ 2 + 1 ≠ 0 →
      (∀ x : Vec3 K, qBracket q x x = vSmul (-(q ^ 4 - 1) * x.2.1) x) ∧
      (∀ x : Vec3 K, (∀ v : Vec3 K, qBracket q x v = vZero) ↔ x = vZero) ∧
      (∀ x : Vec3 K,
        (∀ v : Vec3 K, qBracket q x v = vZero → v = vZero) ↔
          (x.2.1 ≠ 0 ∧ x.1 * x.2.2 * q ≠ x.2.1 ^ 2)) ∧
      (∀ x : Vec3 K, x ≠ vZero → x.2.1 = 0 →
        ∀ v : Vec3 K, qBracket q x v = vZero ↔ ∃ t : K, v = vSmul t x) ∧
      (∀ x : Vec3 K, x.2.1 ≠ 0 → x.1 * x.2.2 * q = x.2.1 ^ 2 →
        twistedKerGen q x ≠ vZero ∧
        qBracket q x x ≠ vZero ∧
        ∀ v : Vec3 K, qBracket q x v = vZero ↔ ∃ t : K, v = vSmul t (twistedKerGen q x)) ∧
      (∀ v : Vec3 K, qBracket q (eCartan : Vec3 K) v = vZero → v = vZero) ∧
      (∀ v : Vec3 K, qBracket q (ePlus : Vec3 K) v = vZero ↔ ∃ t : K, v = vSmul t ePlus) ∧
      (qBracket q (1, q, q) (1, q, q) ≠ vZero ∧
        ∀ v : Vec3 K, qBracket q (1, q, q) v = vZero ↔
          ∃ t : K, v = vSmul t (twistedKerGen q (1, q, q))) ∧
      (∀ v : Vec3 K, qBracket q (eMinus : Vec3 K) v = vZero ↔ ∃ t : K, v = vSmul t eMinus)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ q hq
    refine ⟨⟨fun u1 u2 v => ?_, fun c u v => ?_, fun u v1 v2 => ?_, fun c u v => ?_⟩,
      fun x y => ?_, fun x y => ?_, fun x y => ?_⟩ <;>
      simp only [qBracket, vAdd, vSmul, actK, actE, actF, actKInv, Prod.mk.injEq] <;>
      refine ⟨by field_simp <;> ring, by field_simp <;> ring, by field_simp <;> ring⟩
  · intro K _ q B hq h2 h21 _ h6 hB hE
    exact uniq q B hq (sub_ne_zero.2 h21) h2 h6 hB hE
  · intro K _ q x
    simp only [detAd]
    ring
  · intro K _ q x u v hq h2 hx hu hv
    exact wedge q x u v hq h2 hx hu hv
  · intro K _ h2
    refine ⟨fun x y => ?_, fun x y z => ?_, fun x => ?_, fun x hx v => ?_⟩
    · simp only [qBracket, vAdd, vZero, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring⟩
    · simp only [qBracket, vAdd, vZero, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring⟩
    · simp only [detAd]
      ring
    · have h2' : (1 : K) ^ 2 + 1 ≠ 0 := by norm_num; exact h2
      refine kerLine 1 x x one_ne_zero h2' hx hx ?_ v
      rw [selfBr]
      simp [vSmul, vZero]
  · intro K _ q hq h21 h2
    refine ⟨selfBr q, L4b q hq h2, L4c q hq h21 h2, L4d q hq h2, L4e q hq h21 h2, ?_, ?_, ?_, ?_⟩
    · exact (L4c q hq h21 h2 eCartan).2 ⟨by simp [eCartan], by simp [eCartan]⟩
    · exact L4d q hq h2 ePlus (by simp [ePlus, vZero]) (by simp [ePlus])
    · have := L4e q hq h21 h2 (1, q, q) hq (by ring)
      exact ⟨this.2.1, this.2.2⟩
    · exact L4d q hq h2 eMinus (by simp [eMinus, vZero]) (by simp [eMinus])

end OMA.X317w3C

theorem OMA.solution : type_of% @OMA.S_mo_417529.main := OMA.X317w3C.fin
