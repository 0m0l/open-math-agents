import OMAStatements.S_mo_29258
import Mathlib.Tactic

open OMA.S_mo_29258

namespace OMA.P_mo_29258

@[local simp] theorem eqE {x y : Eisenstein} :
    x = y ↔ x.a = y.a ∧ x.b = y.b := by
  cases x
  cases y
  exact Iff.of_eq (Eisenstein.mk.injEq ..)

instance : CommRing Eisenstein where
  zero := zeroE
  one := oneE
  add := addE
  neg := negE
  sub := subE
  mul := mulE
  nsmul := @nsmulRec Eisenstein ⟨zeroE⟩ ⟨addE⟩
  zsmul := @zsmulRec Eisenstein ⟨zeroE⟩ ⟨addE⟩ ⟨negE⟩ (@nsmulRec Eisenstein ⟨zeroE⟩ ⟨addE⟩)
  add_assoc x y z := by
    change addE (addE x y) z = addE x (addE y z)
    exact eqE.mpr ⟨add_assoc .., add_assoc ..⟩
  zero_add x := by
    change addE zeroE x = x
    simp [addE, zeroE]
  add_zero x := by
    change addE x zeroE = x
    simp [addE, zeroE]
  add_comm x y := by
    change addE x y = addE y x
    exact eqE.mpr ⟨add_comm .., add_comm ..⟩
  neg_add_cancel x := by
    change addE (negE x) x = zeroE
    simp [addE, negE, zeroE]
  sub_eq_add_neg x y := by
    change subE x y = addE x (negE y)
    simp [addE, negE, subE, sub_eq_add_neg]
  mul_assoc x y z := by
    change mulE (mulE x y) z = mulE x (mulE y z)
    rw [eqE]
    constructor <;> dsimp [mulE] <;> ring
  one_mul x := by
    change mulE oneE x = x
    simp [mulE, oneE]
  mul_one x := by
    change mulE x oneE = x
    simp [mulE, oneE]
  zero_mul x := by
    change mulE zeroE x = zeroE
    simp [mulE, zeroE]
  mul_zero x := by
    change mulE x zeroE = zeroE
    simp [mulE, zeroE]
  left_distrib x y z := by
    change mulE x (addE y z) = addE (mulE x y) (mulE x z)
    rw [eqE]
    constructor <;> dsimp [mulE, addE] <;> ring
  right_distrib x y z := by
    change mulE (addE x y) z = addE (mulE x z) (mulE y z)
    rw [eqE]
    constructor <;> dsimp [mulE, addE] <;> ring
  mul_comm x y := by
    change mulE x y = mulE y x
    rw [eqE]
    constructor <;> dsimp [mulE] <;> ring

theorem norm_mul (x y : Eisenstein) : normE (x*y) = normE x * normE y := by
  change normE (mulE x y) = _
  simp [mulE, normE]
  ring

theorem unit_norm (x : Eisenstein) : IsUnitE x ↔ normE x = 1 := by
  constructor
  · rintro ⟨y, hy⟩
    have h : normE x * normE y = 1 := by rw [← norm_mul, show x*y = oneE from hy]; rfl
    have p (z : Eisenstein) : 0 ≤ normE z := by
      unfold normE
      nlinarith [sq_nonneg (z.a - z.b), sq_nonneg z.a, sq_nonneg z.b]
    have hx := p x
    have hy' := p y
    have hpos : 1 ≤ normE y := by
      by_contra! hn
      have hz : normE y = 0 := by omega
      norm_num [hz] at h
    nlinarith [mul_nonneg hx (show 0 ≤ normE y - 1 by omega)]
  · intro h
    refine ⟨conjE x, ?_⟩
    simp [mulE, conjE, oneE, normE] at h ⊢
    constructor <;> linarith

theorem unit_list (x : Eisenstein) : IsUnitE x ↔ ∃ u : Unit6, u.toE = x := by
  rw [unit_norm]
  constructor
  · intro h
    unfold normE at h
    have ha : -1 ≤ x.a ∧ x.a ≤ 1 := by
      constructor <;> by_contra! hn <;>
        nlinarith [sq_nonneg (x.a - 2*x.b), sq_nonneg (x.a - 2), sq_nonneg (x.a + 2)]
    have hb : -1 ≤ x.b ∧ x.b ≤ 1 := by
      constructor <;> by_contra! hn <;>
        nlinarith [sq_nonneg (x.b - 2*x.a), sq_nonneg (x.b - 2), sq_nonneg (x.b + 2)]
    obtain ⟨ha₁,ha₂⟩ := ha
    obtain ⟨hb₁,hb₂⟩ := hb
    interval_cases xa : x.a using ha₁, ha₂ <;> interval_cases xb : x.b using hb₁, hb₂ <;>
      try norm_num [xa, xb] at h <;>
      first | exact ⟨.u1, eqE.mpr ⟨xa.symm, xb.symm⟩⟩
            | exact ⟨.uNeg1, eqE.mpr ⟨xa.symm, xb.symm⟩⟩
            | exact ⟨.uW, eqE.mpr ⟨xa.symm, xb.symm⟩⟩
            | exact ⟨.uNegW, eqE.mpr ⟨xa.symm, xb.symm⟩⟩
            | exact ⟨.uW2, eqE.mpr ⟨xa.symm, xb.symm⟩⟩
            | exact ⟨.uNegW2, eqE.mpr ⟨xa.symm, xb.symm⟩⟩
  · rintro ⟨u, rfl⟩
    cases u <;> decide

theorem mod_three (x y : Eisenstein) :
    CongMod threeE x y ↔ x.a % 3 = y.a % 3 ∧ x.b % 3 = y.b % 3 := by
  simp only [CongMod, DividesE, eqE, threeE, mulE, subE]
  simp only [zero_mul, sub_zero, add_zero]
  constructor
  · rintro ⟨k, ha, hb⟩
    omega
  · rintro ⟨ha, hb⟩
    refine ⟨⟨(x.a-y.a)/3, (x.b-y.b)/3⟩, ?_, ?_⟩ <;> dsimp <;> omega

theorem cop_pi (x : Eisenstein) : CoprimeToPi x ↔ (x.a + x.b) % 3 ≠ 0 := by
  have hmod : DividesE piE x ↔ (x.a + x.b) % 3 = 0 := by
    constructor
    · rintro ⟨k, hk⟩
      simp [eqE, mulE, piE] at hk
      omega
    · intro h
      let d := (x.a + x.b) / 3
      refine ⟨⟨x.a - d, d⟩, ?_⟩
      simp [eqE, mulE, piE, d]
      omega
  exact not_congr hmod

theorem primary_exists (x : Eisenstein) (hx : CoprimeToPi x) :
    ∃ u : Unit6, IsPrimary (mulE u.toE x) ∧
      ∀ v : Unit6, IsPrimary (mulE v.toE x) → v = u := by
  rw [cop_pi] at hx
  have hm : ∃ u : Unit6, x.a % 3 = (negE (conjE u.toE)).a % 3 ∧
      x.b % 3 = (negE (conjE u.toE)).b % 3 := by
    have ha : x.a % 3 = 0 ∨ x.a % 3 = 1 ∨ x.a % 3 = 2 := by omega
    have hb : x.b % 3 = 0 ∨ x.b % 3 = 1 ∨ x.b % 3 = 2 := by omega
    rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;> try omega
    · exact ⟨.uNegW2, by norm_num [Unit6.toE, negE, conjE, ha, hb]⟩
    · exact ⟨.uW2, by norm_num [Unit6.toE, negE, conjE, ha, hb]⟩
    · exact ⟨.uNeg1, by norm_num [Unit6.toE, negE, conjE, ha, hb]⟩
    · exact ⟨.uW, by norm_num [Unit6.toE, negE, conjE, ha, hb]⟩
    · exact ⟨.u1, by norm_num [Unit6.toE, negE, conjE, ha, hb]⟩
    · exact ⟨.uNegW, by norm_num [Unit6.toE, negE, conjE, ha, hb]⟩
  obtain ⟨u, hu⟩ := hm
  have iffE (v : Unit6) : IsPrimary (mulE v.toE x) ↔
      x.a % 3 = (negE (conjE v.toE)).a % 3 ∧ x.b % 3 = (negE (conjE v.toE)).b % 3 := by
    unfold IsPrimary
    rw [mod_three]
    cases v <;> simp [Unit6.toE, negE, conjE, mulE, twoE] <;> omega
  refine ⟨u, (iffE u).2 hu, ?_⟩
  intro v hv
  have hv' := (iffE v).1 hv
  cases u <;> cases v <;> norm_num [Unit6.toE, negE, conjE] at hu hv' ⊢ <;> omega

theorem lift_cong (x : Eisenstein) (k : Fin 3) : CongMod threeE (liftModPiCube x k) x := by
  refine ⟨⟨k.val, 0⟩, ?_⟩
  simp [eqE, liftModPiCube, addE, mulE, threeE, subE]
  ring

theorem lift_dist (x : Eisenstein) (i j : Fin 3)
    (h : CongMod piCubeE (liftModPiCube x i) (liftModPiCube x j)) : i = j := by
  obtain ⟨z, hz⟩ := h
  norm_num [eqE, piCubeE, piE, mulE, liftModPiCube, addE, subE, threeE] at hz
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem lift_cover (x y : Eisenstein) (h : CongMod threeE y x) :
    ∃ k : Fin 3, CongMod piCubeE y (liftModPiCube x k) := by
  obtain ⟨⟨a,b⟩, h⟩ := h
  let k : Fin 3 := ⟨((a+b)%3).toNat, by omega⟩
  let d := (a+b)/3
  refine ⟨k, ⟨a - k.val - 2*d, a - k.val - d⟩, ?_⟩
  simp [eqE, mulE, threeE, subE] at h
  norm_num [eqE, piCubeE, piE, mulE, liftModPiCube, addE, subE, threeE, d, k]
  constructor <;> omega

theorem crt (q r beta gamma : Eisenstein) (h : CoprimeE q r) :
    ∃ alpha : Eisenstein, CongMod q alpha beta ∧ CongMod r alpha gamma ∧
      ∀ other, CongMod q other beta → CongMod r other gamma → CongMod (mulE q r) other alpha := by
  obtain ⟨s,t,ht⟩ := h
  change s*q + t*r = 1 at ht
  let alpha := beta + q*s*(gamma-beta)
  refine ⟨alpha, ⟨s*(gamma-beta), ?_⟩, ⟨t*(beta-gamma), ?_⟩, ?_⟩
  · change q*(s*(gamma-beta)) = alpha-beta
    dsimp [alpha]
    ring
  · change r*(t*(beta-gamma)) = alpha-gamma
    dsimp [alpha]
    linear_combination (beta-gamma)*ht
  · rintro other ⟨a,ha⟩ ⟨b,hb⟩
    change q*a = other-beta at ha
    change r*b = other-gamma at hb
    refine ⟨t*(a-s*(gamma-beta)) + s*(b-t*(beta-gamma)), ?_⟩
    change (q*r)*_ = other-alpha
    dsimp [alpha]
    linear_combination (other-beta-q*s*(gamma-beta))*ht + t*r*ha + s*q*hb -
      s*q*(beta-gamma)*ht

theorem cop_cube (q : Eisenstein) (h : CoprimeE q threeE) : CoprimeE q piCubeE := by
  obtain ⟨s,t,ht⟩ := h
  change s*q + t*threeE = 1 at ht
  let z : Eisenstein := ⟨1, 2⟩
  have hz : piCubeE*z = threeE*threeE := by decide
  refine ⟨s*(1+t*threeE), t*t*z, ?_⟩
  change s*(1+t*threeE)*q + t*t*z*piCubeE = 1
  calc
    _ = s*(1+t*threeE)*q + t*t*(piCubeE*z) := by ring
    _ = 1 := by rw [hz]; linear_combination (1+t*threeE)*ht

theorem cong_chain {m x y z : Eisenstein} (h : CongMod m x y) (j : CongMod m y z) :
    CongMod m x z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := j
  change m*a = x-y at ha
  change m*b = y-z at hb
  refine ⟨a+b, ?_⟩
  change m*(a+b) = x-z
  linear_combination ha + hb

theorem cong_flip {m x y : Eisenstein} (h : CongMod m x y) : CongMod m y x := by
  obtain ⟨a,ha⟩ := h
  change m*a = x-y at ha
  refine ⟨-a, ?_⟩
  change m*(-a) = y-x
  linear_combination -ha

theorem lower_three {x y : Eisenstein} (h : CongMod piCubeE x y) : CongMod threeE x y := by
  obtain ⟨a,ha⟩ := h
  change piCubeE*a = x-y at ha
  have hp : piCubeE = threeE * (⟨-1,-2⟩ : Eisenstein) := by decide
  refine ⟨(⟨-1,-2⟩ : Eisenstein)*a, ?_⟩
  change threeE*(_*a) = x-y
  simpa only [← mul_assoc, ← hp] using ha

theorem density (L : PrimeDensityLaw) (q beta : Eisenstein)
    (h : CoprimeE q threeE) (hb : CoprimeE beta q) :
    (∀ u : Unit6, ∃ alpha : Eisenstein,
      CongMod q alpha beta ∧ CongMod threeE alpha (mulE u.toE twoE) ∧
      6 * L.dens (mulE q threeE) alpha = L.dens q beta) ∧
    (∃ a0 a1 a2 : Eisenstein,
      CongMod q a0 beta ∧ IsPrimary a0 ∧ CongMod q a1 beta ∧ IsPrimary a1 ∧
      CongMod q a2 beta ∧ IsPrimary a2 ∧
      ¬ CongMod piCubeE a0 a1 ∧ ¬ CongMod piCubeE a0 a2 ∧ ¬ CongMod piCubeE a1 a2 ∧
      6 * (L.dens (mulE q piCubeE) a0 + L.dens (mulE q piCubeE) a1 +
        L.dens (mulE q piCubeE) a2) = L.dens q beta) := by
  constructor
  · intro u
    obtain ⟨a,ha,hg,-⟩ := crt q threeE beta (mulE u.toE twoE) h
    refine ⟨a,ha,hg,L.refine_three q beta _ h hb ?_ a ha hg⟩
    rw [cop_pi]
    cases u <;> decide
  · let g := liftModPiCube twoE
    have hh (k : Fin 3) : CoprimeToPi (g k) := by
      rw [cop_pi]
      fin_cases k <;> decide
    choose a ha hg using fun k : Fin 3 => (crt q piCubeE beta (g k) (cop_cube q h))
    have hm (i j : Fin 3) (hn : i ≠ j) : ¬ CongMod piCubeE (a i) (a j) :=
      fun hh' => hn (lift_dist twoE i j (cong_chain (cong_flip (hg i).1) (cong_chain hh' (hg j).1)))
    have hp (i : Fin 3) : IsPrimary (a i) :=
      cong_chain (lower_three (hg i).1) (lift_cong twoE i)
    have hd (i : Fin 3) := L.refine_piCube q beta (g i) h hb (hh i) (a i) (ha i) (hg i).1
    refine ⟨a 0,a 1,a 2,ha 0,hp 0,ha 1,hp 1,ha 2,hp 2,hm 0 1 (by decide),
      hm 0 2 (by decide),hm 1 2 (by decide),?_⟩
    have h0 := hd 0
    have h1 := hd 1
    have h2 := hd 2
    omega

theorem conj_mul (x y : Eisenstein) : conjE (mulE x y) = mulE (conjE x) (conjE y) := by
  rw [eqE]
  constructor <;> simp [mulE, conjE] <;> ring

theorem conj_sub (x y : Eisenstein) : conjE (subE x y) = subE (conjE x) (conjE y) := by
  rw [eqE]
  constructor <;> simp [subE, conjE] <;> ring

@[local simp] theorem conj_conj (x : Eisenstein) : conjE (conjE x) = x := by
  simp [conjE]

theorem conj_norm (x : Eisenstein) : normE (conjE x) = normE x := by
  simp [normE, conjE] <;> ring

theorem conj_mod (q beta x : Eisenstein) (hq : IsRealE q) (hb : IsRealE beta) :
    CongMod q x beta ↔ CongMod q (conjE x) beta := by
  have fix (y : Eisenstein) (hy : IsRealE y) : conjE y = y := by
    change y.b = 0 at hy
    simp [eqE, conjE, hy]
  have f (y : Eisenstein) (h : CongMod q y beta) : CongMod q (conjE y) beta := by
    obtain ⟨k,hk⟩ := h
    refine ⟨conjE k, ?_⟩
    simpa only [conj_mul, conj_sub, fix q hq, fix beta hb] using congrArg conjE hk
  exact ⟨f x, fun h => by simpa using f (conjE x) h⟩

end OMA.P_mo_29258

open OMA.P_mo_29258

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_29258.main := by
  refine ⟨rfl, ?_, ⟨rfl,rfl,?_⟩, unit_norm, unit_list, ?_, ?_, ?_, primary_exists, ?_,
    fun q beta gamma => crt q threeE beta gamma, density, ?_, ?_, ?_⟩
  · intro x y
    refine ⟨add_neg_cancel _, mul_comm _ _, norm_mul x y, ?_, ?_,
      conj_conj x, conj_mul x y, conj_norm x⟩
    · unfold normE
      nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg (x.a-x.b)]
    · simp only [normE, eqE, zeroE]
      constructor
      · intro h
        have ha : x.a*x.a = 0 := by
          nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg (x.a-x.b)]
        have hb : x.b*x.b = 0 := by
          nlinarith [sq_nonneg x.a, sq_nonneg x.b, sq_nonneg (x.a-x.b)]
        exact ⟨(mul_eq_zero.mp ha).elim id id, (mul_eq_zero.mp hb).elim id id⟩
      · rintro ⟨ha,hb⟩
        simp [ha,hb]
  · intro x
    have h : mulE piE piE = threeE * (⟨0,-1⟩ : Eisenstein) := by decide
    have e : (⟨0,-1⟩ : Eisenstein) * ⟨1,1⟩ = 1 := by decide
    constructor <;> rintro ⟨k,hk⟩
    · refine ⟨(⟨1,1⟩ : Eisenstein)*k, ?_⟩
      change threeE * ⟨0,-1⟩ * (⟨1,1⟩ * k) = x
      change threeE*k = x at hk
      calc
        _ = threeE * ((⟨0,-1⟩ : Eisenstein) * ⟨1,1⟩) * k := by ring
        _ = x := by simpa only [e, mul_one] using hk
    · refine ⟨(⟨0,-1⟩ : Eisenstein)*k, ?_⟩
      change threeE * (⟨0,-1⟩ * k) = x
      rw [← mul_assoc, ← h]
      exact hk
  · intro u v h
    cases u <;> cases v <;> simp_all [Unit6.toE, eqE]
  · intro x hx u v h
    rw [eqE] at h
    have hn : ¬ (x.a = 0 ∧ x.b = 0) := fun he => hx (eqE.mpr he)
    cases u <;> cases v <;> first | rfl | exfalso; simp [Unit6.toE, mulE] at h <;> omega
  · intro u v h
    rw [mod_three] at h
    cases u <;> cases v <;> first | rfl | exfalso; norm_num [Unit6.toE] at h
  · intro x hx
    refine ⟨fun k => ⟨?_, lift_cong x k⟩, lift_dist x, lift_cover x⟩
    rw [cop_pi] at hx ⊢
    simp [liftModPiCube, addE, mulE, threeE]
    omega
  · intro x hx
    simp [IsNonRealAssociate] at hx
    simp [InUpperHalfPlane, InLowerHalfPlane, mulE, Unit6.toE]
    omega
  · intro q beta x hq hb
    refine ⟨?_, conj_mod threeE twoE x rfl rfl, conj_mod q beta x hq hb, conj_norm x⟩
    simp [InUpperHalfPlane, InLowerHalfPlane, conjE]
  · intro r1 r2 h
    unfold dirichletUnitRank
    omega
