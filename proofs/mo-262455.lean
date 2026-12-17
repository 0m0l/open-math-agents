import OMAStatements.S_mo_262455

open scoped BigOperators
open OMA.S_mo_262455

private def leftWord : Word := ![0, 1, 1]
private def rightWord : Word := ![1, 1, 0]

private theorem map_quadratic {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (g : Gen → A) (i : Fin 2) (w : Word) :
    f (quadraticCoeff g i w) = quadraticCoeff (f ∘ g) i w := by
  unfold quadraticCoeff
  dsimp only
  split_ifs <;> simp only [Function.comp_apply, map_zero, map_one, map_sub, map_neg]

private theorem map_defect {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (s : ℤ) (g : Gen → A) (r : Relation) :
    f (defect s g r) = defect s (f ∘ g) r := by
  cases r
  case quadratic i w =>
    unfold defect
    rw [map_mul, map_sub, map_mul, map_quadratic]
    rfl
  case orthogonal =>
    unfold defect
    dsimp only
    split_ifs <;> simp only [Function.comp_apply, map_sub, map_mul, map_zero]
  case mixedLeft =>
    unfold defect
    dsimp only
    split_ifs <;> simp only [Function.comp_apply, map_sub, map_mul, map_zero, map_intCast]
  case mixedRight =>
    unfold defect
    dsimp only
    split_ifs <;> simp only [Function.comp_apply, map_add, map_sub, map_mul, map_zero, map_intCast]
  all_goals
    unfold defect
    dsimp only
    simp only [Function.comp_apply, map_zero, map_one, map_add, map_sub, map_mul, map_sum, map_intCast]

private theorem defining_relations (s : ℤ) (r : Relation) :
    defect s (named s) r = 0 := by
  let π := RingQuot.mkAlgHom Coeff (definingRelation s)
  change defect s (π.toRingHom ∘ FreeAlgebra.ι Coeff) r = 0
  rw [← map_defect π.toRingHom s]
  have h : definingRelation s (defect s (FreeAlgebra.ι Coeff) r) 0 := ⟨r, rfl, rfl⟩
  exact (RingQuot.mkAlgHom_rel Coeff h).trans (map_zero π)

private theorem loop_square {A : Type*} [Ring A] (a b p q u v w k : A)
    (hpa : p * a = a * q) (hqa : q * (a * p) = a * p)
    (hqb : q * b = b * q) (hbb : b * b * q = 0)
    (haa : a * a * q = (u - v) * q)
    (hfar : b * u = u * b) (hmix : b * v * q = w * b * q + k * q) :
    (a * b * a * p) * (a * b * a * p) = -(a * k * b * a * p) := by
  have hbqb : b * q * b = 0 := by
    calc
      b * q * b = b * (q * b) := by noncomm_ring
      _ = b * (b * q) := by rw [hqb]
      _ = 0 := by rwa [← mul_assoc]
  have hmid : b * (u - v) * q * b = -(k * b * q) := by
    calc
      b * (u - v) * q * b = (b * u) * q * b - (b * v * q) * b := by noncomm_ring
      _ = (u * b) * q * b - (w * b * q + k * q) * b := by rw [hfar, hmix]
      _ = (u - w) * (b * q * b) - k * (q * b) := by noncomm_ring
      _ = -(k * b * q) := by rw [hbqb, hqb]; simp [mul_assoc]
  calc
    (a * b * a * p) * (a * b * a * p) = a * b * a * (p * a) * b * a * p := by
      noncomm_ring
    _ = a * b * (a * a * q) * b * a * p := by rw [hpa]; noncomm_ring
    _ = a * (b * (u - v) * q * b) * (a * p) := by rw [haa]; noncomm_ring
    _ = a * (-(k * b * q)) * (a * p) := by rw [hmid]
    _ = -(a * k * b * (q * (a * p))) := by noncomm_ring
    _ = -(a * k * b * a * p) := by rw [hqa]; noncomm_ring

private theorem changed_zero : named 1 (.idem alternating) = 0 := by
  let a := named 1 (.cross 0)
  let b := named 1 (.cross 1)
  let u := named 1 (.dot 0)
  let v := named 1 (.dot 1)
  let w := named 1 (.dot 2)
  let p := named 1 (.idem alternating)
  let q := named 1 (.idem leftWord)
  let r := named 1 (.idem rightWord)
  have hpp : p * p = p := by
    simpa [defect, p, sub_eq_zero] using defining_relations 1 (.orthogonal alternating alternating)
  have sa : swap 0 alternating = leftWord := by decide
  have sb : swap 1 alternating = rightWord := by decide
  have sq0 : swap 0 leftWord = alternating := by decide
  have sq1 : swap 1 leftWord = leftWord := by decide
  have sr0 : swap 0 rightWord = rightWord := by decide
  have sr1 : swap 1 rightWord = alternating := by decide
  have hap : a * p = q * a := by
    simpa [defect, sa, a, p, q, sub_eq_zero] using defining_relations 1 (.crossIdem 0 alternating)
  have hbp : b * p = r * b := by
    simpa [defect, sb, b, p, r, sub_eq_zero] using defining_relations 1 (.crossIdem 1 alternating)
  have hpa : p * a = a * q := by
    symm
    simpa [defect, sq0, a, p, q, sub_eq_zero] using defining_relations 1 (.crossIdem 0 leftWord)
  have hpb : p * b = b * r := by
    symm
    simpa [defect, sr1, b, p, r, sub_eq_zero] using defining_relations 1 (.crossIdem 1 rightWord)
  have hqb : q * b = b * q := by
    symm
    simpa [defect, sq1, b, q, sub_eq_zero] using defining_relations 1 (.crossIdem 1 leftWord)
  have hra : r * a = a * r := by
    symm
    simpa [defect, sr0, a, r, sub_eq_zero] using defining_relations 1 (.crossIdem 0 rightWord)
  have hqap : q * (a * p) = a * p := by
    rw [← mul_assoc, ← hap, mul_assoc, hpp]
  have hrbp : r * (b * p) = b * p := by
    rw [← mul_assoc, ← hbp, mul_assoc, hpp]
  have habfar : a * w = w * a := by
    simpa [defect, farIndex, a, w, sub_eq_zero] using defining_relations 1 (.far 0)
  have hbafar : b * u = u * b := by
    simpa [defect, farIndex, b, u, sub_eq_zero] using defining_relations 1 (.far 1)
  have hbb : b * b * q = 0 := by
    simpa [defect, quadraticCoeff, leftWord, b, q] using
      defining_relations 1 (.quadratic 1 leftWord)
  have haa : a * a * r = 0 := by
    simpa [defect, quadraticCoeff, rightWord, a, r] using
      defining_relations 1 (.quadratic 0 rightWord)
  have hqcoeff : quadraticCoeff (named 1) 0 leftWord = u - v := by
    change (if (0 : ZMod 3) = 1 then 0 else
      if (0 : ZMod 3) = 1 + 1 then v - u else
      if (1 : ZMod 3) = 0 + 1 then -(v - u) else 1) = u - v
    simp [show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 1 + 1 by decide, neg_sub]
  have hrcoeff : quadraticCoeff (named 1) 1 rightWord = w - v := by
    change (if (1 : ZMod 3) = 0 then 0 else
      if (1 : ZMod 3) = 0 + 1 then w - v else
      if (0 : ZMod 3) = 1 + 1 then -(w - v) else 1) = w - v
    simp
  have haq : a * a * q = (u - v) * q := by
    simpa [defect, hqcoeff, sub_mul, sub_eq_zero, a, q] using defining_relations 1 (.quadratic 0 leftWord)
  have hbr : b * b * r = (w - v) * r := by
    simpa [defect, hrcoeff, sub_mul, sub_eq_zero, b, r] using defining_relations 1 (.quadratic 1 rightWord)
  have hbmid : b * v * q = w * b * q + 1 * q := by
    have h := defining_relations 1 (.mixedRight 1 leftWord)
    change (w * b - b * v + (if (1 : ZMod 3) = 1 then (1 : Presented 1) else 0)) * q = 0 at h
    rw [if_pos rfl, add_mul, sub_mul] at h
    apply sub_eq_zero.mp
    calc
      _ = -(w * b * q - b * v * q + 1 * q) := by abel
      _ = 0 := by rw [h, neg_zero]
  have hamid : a * v * r = u * a * r + (-1) * r := by
    have h := defining_relations 1 (.mixedLeft 0 rightWord)
    change (u * a - a * v - (if (1 : ZMod 3) = 1 then (1 : Presented 1) else 0)) * r = 0 at h
    rw [if_pos rfl, sub_mul, sub_mul] at h
    apply sub_eq_zero.mp
    calc
      _ = -(u * a * r - a * v * r - 1 * r) := by
        rw [neg_mul (1 : Presented 1) r]
        abel
      _ = 0 := by rw [h, neg_zero]
  let x := a * b * a * p
  let y := b * a * b * p
  have hx : x * x = -x := by
    simpa [x] using loop_square a b p q u v w 1 hpa hqap hqb hbb haq hbafar hbmid
  have hy : y * y = y := by
    calc
      y * y = -(b * (-1) * a * b * p) :=
        loop_square b a p r w v u (-1) hpb hrbp hra haa hbr habfar hamid
      _ = y := by
        dsimp [y]
        rw [mul_neg b (1 : Presented 1), mul_one, neg_mul b a, neg_mul (b * a) b,
          neg_mul (b * a * b) p, neg_neg]
  have hcoeff : braidCoeff alternating = 1 := by decide
  have hdiff : x - y - p = 0 := by
    simpa [defect, hcoeff, sub_mul, x, y, a, b, p] using
      defining_relations 1 (.braid alternating)
  have hxy : x = y + p := by
    have h := sub_eq_zero.mp hdiff
    calc x = (x - y) + y := by noncomm_ring
         _ = y + p := by rw [h]; exact add_comm _ _
  have hpy : p * y = y := by
    have hcomm : p * (b * a * b) = (b * a * b) * p := by
      calc
        p * (b * a * b) = (p * b) * a * b := by noncomm_ring
        _ = b * (r * a) * b := by rw [hpb]; noncomm_ring
        _ = b * a * (r * b) := by rw [hra]; noncomm_ring
        _ = (b * a * b) * p := by rw [← hbp]; noncomm_ring
    dsimp [y]
    calc
      p * (b * a * b * p) = (p * (b * a * b)) * p := by noncomm_ring
      _ = b * a * b * p := by rw [hcomm]; rw [mul_assoc, hpp]
  have hyp : y * p = y := by dsimp [y]; rw [mul_assoc, hpp]
  have hlin : 4 * y + 2 * p = 0 := by
    calc
      4 * y + 2 * p = x * x + x - (y * y - y) := by
        rw [hxy]
        calc
          _ = (y * y + y * p + p * y + p * p) + (y + p) - (y * y - y) := by
            rw [hyp, hpy, hpp]
            noncomm_ring
          _ = _ := by noncomm_ring
      _ = 0 := by rw [hx, hy]; simp
  have hfive : (5 : Presented 1) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap Coeff (Presented 1)) (show (5 : Coeff) = 0 by decide)
  have hytwo : y = 2 * p := by
    calc
      y = 5 * y - (4 * y + 2 * p) + 2 * p := by noncomm_ring
      _ = 2 * p := by rw [hfive, hlin]; simp
  have heq : (2 * p) * (2 * p) = 2 * p := by simpa [hytwo] using hy
  have htwo : 2 * p = 0 := by
    calc
      2 * p = (2 * p) * (2 * p) - 2 * p := by
        calc
          2 * p = 4 * (p * p) - 2 * p := by rw [hpp]; noncomm_ring
          _ = _ := by noncomm_ring
      _ = 0 := by rw [heq, sub_self]
  change p = 0
  calc
    p = 3 * (2 * p) - 5 * p := by noncomm_ring
    _ = 0 := by rw [htwo, hfive]; simp

private abbrev Mat := Matrix (Fin 3) (Fin 3) Coeff

private def matrixUnit (i j : Fin 3) : Mat :=
  fun x y => if x = i ∧ y = j then 1 else 0

private def representation : Gen → Mat
  | .idem s =>
    if s = alternating then matrixUnit 0 0
    else if s = leftWord then matrixUnit 1 1 + matrixUnit 2 2
    else 0
  | .dot i => if i = 0 then 0 else if i = 1 then -matrixUnit 1 2 else matrixUnit 1 2
  | .cross i => if i = 0 then matrixUnit 1 0 + matrixUnit 0 2 else matrixUnit 2 1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem representation_relations : ∀ r, defect (-1) representation r = 0 := by
  decide +kernel

private theorem old_nonzero : named (-1) (.idem alternating) ≠ 0 := by
  let f := FreeAlgebra.lift Coeff representation
  have hmap : ∀ ⦃x y⦄, definingRelation (-1) x y → f x = f y := by
    rintro _ _ ⟨r, rfl, rfl⟩
    change f.toRingHom (defect (-1) (FreeAlgebra.ι Coeff) r) = f.toRingHom 0
    rw [map_defect f.toRingHom (-1), map_zero]
    have hg : (f.toRingHom ∘ FreeAlgebra.ι Coeff) = representation := by
      funext g
      exact FreeAlgebra.lift_ι_apply representation g
    rw [hg, representation_relations]
  let lift := RingQuot.liftAlgHom Coeff ⟨f, hmap⟩
  intro h
  have hh := congrArg lift h
  have hmodel : representation (.idem alternating) = 0 := by
    simpa [lift, named, f] using hh
  have hn : representation (.idem alternating) ≠ 0 := by decide
  exact hn hmodel

theorem OMA.solution : type_of% @OMA.S_mo_262455.main :=
  ⟨changed_zero, old_nonzero⟩
