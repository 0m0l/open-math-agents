import OMAStatements.S_mo_302384
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic.Ring

open OMA.S_mo_302384

namespace CoverProof

private instance ringData (R : CommRingData) : CommRing R.El :=
  letI : Add R.El := ⟨R.add⟩
  letI : Mul R.El := ⟨R.mul⟩
  letI : Neg R.El := ⟨R.neg⟩
  letI : Zero R.El := ⟨R.zero⟩
  letI : One R.El := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc
    R.mul_comm R.one_mul R.left_distrib

variable {U : CechCover}

private def transitions (D : DoubleCover U) : CechCocycle U where
  g := D.tTrans
  cocycle i j k := by
    apply D.pi3_inj i j k
    rw [(D.pi3 i j k).map_mul, ← D.pi3_compat12, ← D.pi3_compat23, ← D.pi3_compat13]
    apply D.t_nzd3 i j k
    let S := D.S3 i j k
    rw [S.mul_comm, S.mul_assoc, ← D.s_compatR, ← (D.sRes23 i j k).map_mul,
      ← D.t_glue, ← D.s_compatM, ← (D.sRes12 i j k).map_mul, ← D.t_glue,
      D.s_compatL, D.s_compatR, S.mul_comm, ← (D.sRes13 i j k).map_mul, ← D.t_glue]

private def rootClass (D : DoubleCover U) : CechPic U :=
  Quot.mk _ (transitions D)

private theorem modT (D : DoubleCover U) (i : U.Idx) (s : (D.S i).El) :
    ∃ q, (D.S i).add ((D.tau i).toFun s) ((D.S i).neg s) = (D.S i).mul q (D.t i) := by
  let a := D.evenPart i s
  let b := D.oddPart i s
  let p := (D.pi i).toFun
  refine ⟨-(p b + p b), ?_⟩
  conv_lhs => rw [D.decomp i s, (D.tau i).map_add, (D.tau i).map_mul,
    D.tau_pi, D.tau_pi, D.tau_t]
  change p a + p b * -D.t i + -(p a + p b * D.t i) = -(p b + p b) * D.t i
  ring

private theorem normT (D : DoubleCover U) (i : U.Idx) :
    doubleCoverNorm D i (D.t i) = (U.R i).neg (D.e i) := by
  have h := D.decomp_unique i (D.evenPart i (D.t i)) (D.oddPart i (D.t i))
    (U.R i).zero (U.R i).one (by
      rw [← D.decomp, (D.pi i).map_zero, (D.pi i).map_one, (D.S i).one_mul,
        (D.S i).zero_add])
  unfold doubleCoverNorm
  dsimp only
  rw [h.1, h.2, (U.R i).one_mul, (U.R i).one_mul]
  change (0 : (U.R i).El) * 0 + -D.e i = -D.e i
  ring

private theorem quadratic (R : CommRingData) (d b c : R.El)
    (hd : (1 + 1) * d = 1) :
    let w : R.El × R.El := (b, 1 + 1)
    quadTrace R b w = 0 ∧ quadMul R b c w w = (quadDisc R b c, 0) ∧
    ∀ p : R.El × R.El, quadTrace R b p = 0 → ∃ r : R.El, p = (r * w.1, r * w.2) := by
  refine ⟨?_, Prod.ext ?_ ?_, ?_⟩
  · change b + b + -(b * (1 + 1)) = 0
    ring
  · change b * b + -(c * ((1+1)*(1+1))) = b * b + -(((1+1)+(1+1))*c)
    ring
  · change b*(1+1) + (1+1)*b + -(b*((1+1)*(1+1))) = 0
    ring
  · rintro ⟨x,y⟩ h
    change x + x + -(b * y) = 0 at h
    refine ⟨y*d, Prod.ext ?_ ?_⟩
    · change x = y*d*b
      calc
        x = x * ((1+1)*d) - (x+x + -(b*y))*d := by rw [hd, h]; ring
        _ = _ := by ring
    · change y = y*d*(1+1)
      calc
        y = y * ((1+1)*d) := by rw [hd, mul_one]
        _ = _ := by ring

variable {R A : CommRingData}

private def extRing (e : R.El) : CommRingData where
  El := R.El × R.El
  zero := (0,0)
  one := (1,0)
  add x y := (x.1 + y.1, x.2 + y.2)
  neg x := (-x.1,-x.2)
  mul x y := (x.1*y.1 + e*x.2*y.2, x.1*y.2 + x.2*y.1)
  add_assoc _ _ _ := by apply Prod.ext <;> dsimp only <;> ring
  add_comm _ _ := by apply Prod.ext <;> dsimp only <;> ring
  zero_add _ := by apply Prod.ext <;> dsimp only <;> ring
  add_left_neg _ := by apply Prod.ext <;> dsimp only <;> ring
  mul_assoc _ _ _ := by apply Prod.ext <;> dsimp only <;> ring
  mul_comm _ _ := by apply Prod.ext <;> dsimp only <;> ring
  one_mul _ := by apply Prod.ext <;> dsimp only <;> ring
  left_distrib _ _ _ := by apply Prod.ext <;> dsimp only <;> ring

private def incl (e : R.El) : RingHomData R (extRing e) where
  toFun x := (x,0)
  map_zero := rfl
  map_one := rfl
  map_add x y := by change (x+y, (0 : R.El)) = (x+y, 0+0); simp
  map_mul x y := by
    change (x*y, (0 : R.El)) = (x*y + e*0*0, x*0+0*y)
    simp

private def gen (e : R.El) : (extRing e).El := ((0 : R.El),(1 : R.El))

private theorem genSq (e : R.El) :
    (extRing e).mul (gen e) (gen e) = (incl e).toFun e := by
  change ((0 : R.El)*0 + e*1*1, (0 : R.El)*1+1*0) = (e,0)
  simp

private theorem expand (e a b : R.El) :
    (extRing e).add ((incl e).toFun a)
      ((extRing e).mul ((incl e).toFun b) (gen e)) = (a,b) := by
  change (a+(b*0+e*0*1), 0+(b*1+0*0)) = (a,b)
  simp

private def conjug (e : R.El) : RingHomData (extRing e) (extRing e) where
  toFun x := (x.1, -x.2)
  map_zero := by change ((0 : R.El), -(0 : R.El)) = (0,0); simp
  map_one := by change ((1 : R.El), -(0 : R.El)) = (1,0); simp
  map_add x y := by
    change (x.1+y.1, -(x.2+y.2)) = (x.1+y.1, -x.2 + -y.2)
    exact Prod.ext rfl (by ring)
  map_mul x y := by
    change (x.1*y.1 + e*x.2*y.2, -(x.1*y.2+x.2*y.1)) =
      (x.1*y.1 + e*(-x.2)*(-y.2), x.1*(-y.2)+(-x.2)*y.1)
    apply Prod.ext <;> dsimp only <;> ring

private theorem cancelGen {e : R.El} (he : IsNonZeroDivisor R e) :
    IsNonZeroDivisor (extRing e) (gen e) := by
  intro x y h
  change (0*x.1 + e*1*x.2, 0*x.2+1*x.1) = (0*y.1 + e*1*y.2, 0*y.2+1*y.1) at h
  simp at h
  exact Prod.ext h.2 (he _ _ h.1)

private def liftMap (f : RingHomData R A) (e : R.El) (d g : A.El)
    (h : f.toFun e = g*g*d) : RingHomData (extRing e) (extRing d) where
  toFun x := (f.toFun x.1, f.toFun x.2 * g)
  map_zero := by
    change (f.toFun R.zero, f.toFun R.zero * g) = (0,0)
    rw [f.map_zero]
    change ((0 : A.El), 0 * g) = (0,0)
    simp
  map_one := by
    change (f.toFun R.one, f.toFun R.zero * g) = (1,0)
    rw [f.map_one, f.map_zero]
    change ((1 : A.El), 0 * g) = (1,0)
    simp
  map_add x y := by
    change (f.toFun (R.add x.1 y.1), f.toFun (R.add x.2 y.2) * g) =
      (f.toFun x.1 + f.toFun y.1, f.toFun x.2 * g + f.toFun y.2 * g)
    rw [f.map_add, f.map_add]
    exact Prod.ext rfl (add_mul _ _ _)
  map_mul x y := by
    let F := f.toFun
    change (f.toFun (R.add (R.mul x.1 y.1) (R.mul (R.mul e x.2) y.2)),
      f.toFun (R.add (R.mul x.1 y.2) (R.mul x.2 y.1)) * g) =
      (F x.1 * F y.1 + d * (F x.2*g) * (F y.2*g), F x.1*(F y.2*g)+(F x.2*g)*F y.1)
    simp only [f.map_add, f.map_mul, h]
    change (F x.1*F y.1 + g*g*d*F x.2*F y.2, (F x.1*F y.2+F x.2*F y.1)*g) = _
    apply Prod.ext <;> dsimp only <;> ring

private def plain (f : RingHomData R A) (e : R.El) (d : A.El)
    (h : f.toFun e = d) : RingHomData (extRing e) (extRing d) :=
  { liftMap f e d 1 (by simpa using h) with
    toFun := fun x => (f.toFun x.1, f.toFun x.2)
    map_zero := Prod.ext f.map_zero f.map_zero
    map_one := Prod.ext f.map_one f.map_zero
    map_add := fun _ _ => Prod.ext (f.map_add _ _) (f.map_add _ _)
    map_mul := fun x y => by
      have hh := (liftMap f e d 1 (by simpa using h)).map_mul x y
      dsimp only [liftMap] at hh
      simp only [mul_one] at hh
      exact hh }

private theorem plainGen (f : RingHomData R A) (e : R.El) (d : A.El) (h : f.toFun e = d) :
    (plain f e d h).toFun (gen e) = gen d :=
  Prod.ext f.map_zero f.map_one

private theorem liftIncl (f : RingHomData R A) (e : R.El) (d g : A.El)
    (h : f.toFun e = g*g*d) (x : R.El) :
    (liftMap f e d g h).toFun ((incl e).toFun x) = (incl d).toFun (f.toFun x) := by
  refine Prod.ext rfl ?_
  change f.toFun R.zero * g = 0
  rw [f.map_zero]
  exact zero_mul _

private theorem liftGen (f : RingHomData R A) (e : R.El) (d g : A.El)
    (h : f.toFun e = g*g*d) :
    (liftMap f e d g h).toFun (gen e) =
      (extRing d).mul ((incl d).toFun g) (gen d) := by
  change (f.toFun R.zero, f.toFun R.one * g) = (g*0+d*0*1, g*1+0*0)
  rw [f.map_zero, f.map_one]
  change ((0 : A.El), 1 * g) = _
  simp

private def build (E : CartierDiv U) (C : CechCocycle U)
    (hs : ∀ i j, (E.trans i j).val = (U.R2 i j).mul (C.g i j).val (C.g i j).val)
    (v : ∀ i, (U.R i).El)
    (hv : ∀ i, (U.R i).mul ((U.R i).add (U.R i).one (U.R i).one) (v i) = (U.R i).one) :
    DoubleCover U where
  S i := extRing (E.eq i)
  S2 i j := extRing ((U.resR i j).toFun (E.eq j))
  S3 i j k := extRing ((U.res13 i j k).toFun ((U.resR i k).toFun (E.eq k)))
  pi _ := incl _
  pi2 _ _ := incl _
  pi3 _ _ _ := incl _
  sResL i j := liftMap (U.resL i j) _ _ (C.g i j).val (by
    rw [E.glue, hs]; rfl)
  sResR i j := plain (U.resR i j) _ _ rfl
  sRes12 i j k := liftMap (U.res12 i j k) _ _ ((U.res23 i j k).toFun (C.g j k).val) (by
    rw [U.compatM, E.glue, hs, (U.res23 i j k).map_mul, (U.res23 i j k).map_mul,
      U.compatR]; rfl)
  sRes23 i j k := plain (U.res23 i j k) _ _ (U.compatR i j k _)
  sRes13 i j k := plain (U.res13 i j k) _ _ rfl
  pi_compatL i j x := liftIncl _ _ _ _ _ _
  pi_compatR i j x := Prod.ext rfl (U.resR i j).map_zero
  s_compatL i j k x := by
    refine Prod.ext (U.compatL i j k x.1) ?_
    let T := U.R3 i j k
    change T.mul ((U.res12 i j k).toFun ((U.R2 i j).mul
      ((U.resL i j).toFun x.2) (C.g i j).val)) ((U.res23 i j k).toFun (C.g j k).val) =
      (U.res13 i j k).toFun ((U.R2 i k).mul ((U.resL i k).toFun x.2) (C.g i k).val)
    rw [(U.res12 i j k).map_mul, (U.res13 i j k).map_mul, U.compatL, T.mul_assoc, C.cocycle]
  s_compatM i j k x := by
    refine Prod.ext (U.compatM i j k x.1) ?_
    change (U.R3 i j k).mul ((U.res12 i j k).toFun ((U.resR i j).toFun x.2))
      ((U.res23 i j k).toFun (C.g j k).val) =
      (U.res23 i j k).toFun ((U.R2 j k).mul ((U.resL j k).toFun x.2) (C.g j k).val)
    rw [U.compatM, (U.res23 i j k).map_mul]
  s_compatR i j k x := Prod.ext (U.compatR i j k x.1) (U.compatR i j k x.2)
  inv2 := v
  two_inv2 := hv
  tau _ := conjug _
  tau_involution _ x := Prod.ext rfl (neg_neg x.2)
  tau_pi i a := Prod.ext rfl (neg_zero (G := (U.R i).El))
  t _ := gen _
  tau_t i := Prod.ext (neg_zero (G := (U.R i).El)).symm rfl
  e := E.eq
  t_sq _ := genSq _
  e_nzd := E.eq_nzd
  e_nzd3 := E.eq_nzd3
  t_nzd3 i j k := by
    rw [plainGen, plainGen]
    exact cancelGen (E.eq_nzd3 i j k)
  pi3_inj _ _ _ _ _ h := congrArg Prod.fst h
  pi3_compat12 _ _ _ _ := liftIncl _ _ _ _ _ _
  pi3_compat23 i j k x := Prod.ext rfl (U.res23 i j k).map_zero
  pi3_compat13 i j k x := Prod.ext rfl (U.res13 i j k).map_zero
  pi2_inj _ _ _ _ h := congrArg Prod.fst h
  evenPart _ x := x.1
  oddPart _ x := x.2
  decomp i x := (expand (E.eq i) x.1 x.2).symm
  decomp_unique i a b c d h := by
    rw [expand, expand] at h
    exact Prod.mk.inj h
  tTrans := C.g
  t_glue _ _ := by rw [plainGen]; exact liftGen _ _ _ _ _

private theorem sumSingle (n a : ℕ) (f : ℕ → Fin 3)
    (hf : ∀ k, k < n → k ≠ a → f k = 0) :
    sumFin3 n f = if a < n then f a else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (fun k hk => hf k (by omega))
    change (⟨((sumFin3 n f).val + (f n).val) % 3, by omega⟩ : Fin 3) = _
    apply Fin.ext
    dsimp only
    rw [h]
    by_cases hn : n = a
    · subst a
      rw [if_neg (by omega), if_pos (by omega)]
      simp
    · rw [hf n (by omega) hn]
      have hiff : a < n + 1 ↔ a < n := by omega
      simp only [hiff]
      simp

private def atom (a : ℕ) (b : ℤ) : RawPoly2 where
  coeff m n := if m = a ∧ n = b then 1 else 0
  bound := a + b.natAbs
  zero_outside m n h := by rw [if_neg (by omega)]; rfl

private def mon (a : ℕ) (b : ℤ) : poly2Ring.El := Quot.mk _ (atom a b)

private theorem coeffMon (a m : ℕ) (b n : ℤ) :
    poly2Coeff (mon a b) m n = if m = a ∧ n = b then 1 else 0 := rfl

private theorem polyExt {p q : poly2Ring.El}
    (h : ∀ m n, poly2Coeff p m n = poly2Coeff q m n) : p = q := by
  induction p using Quot.ind with | _ p =>
  induction q using Quot.ind with | _ q =>
  exact Quot.sound (funext fun m => funext (h m))

private theorem shift (a m : ℕ) (b n : ℤ) (p : poly2Ring.El) :
    poly2Coeff (poly2Ring.mul (mon a b) p) m n =
      if a ≤ m then poly2Coeff p (m-a) (n-b) else 0 := by
  induction p using Quot.ind with | _ p =>
  let B := a + b.natAbs
  let k := (b + (B : ℤ)).toNat
  have hk : -(B : ℤ) + (k : ℤ) = b := by omega
  have hlt : k < 2*B+1 := by omega
  change (rawPoly2Mul (atom a b) p).coeff m n =
    if a ≤ m then p.coeff (m-a) (n-b) else 0
  dsimp only [rawPoly2Mul, sumInt3, atom]
  rw [sumSingle _ a]
  · have hm : a < m+1 ↔ a ≤ m := by omega
    simp only [hm]
    rw [sumSingle _ k]
    · rw [if_pos hlt]
      congr 1
      apply Fin.ext
      dsimp only
      rw [hk, if_pos (by trivial)]
      simp
    · intro l _ hl
      apply Fin.ext
      dsimp only
      rw [if_neg (by omega)]
      simp
  · intro i _ hi
    rw [sumSingle _ (2*B+1)]
    · rw [if_neg (by omega)]
    · intro l _ _
      apply Fin.ext
      dsimp only
      rw [if_neg (by omega)]
      simp

private theorem monMul (a c : ℕ) (b d : ℤ) :
    poly2Ring.mul (mon a b) (mon c d) = mon (a+c) (b+d) := by
  apply polyExt
  intro m n
  rw [shift, coeffMon, coeffMon]
  split_ifs <;> first | rfl | omega

private theorem monCancel (a : ℕ) (b : ℤ) : IsNonZeroDivisor poly2Ring (mon a b) := by
  intro x y h
  apply polyExt
  intro m n
  have hh := congrArg (fun p => poly2Coeff p (a+m) (b+n)) h
  simpa only [shift, Nat.le_add_right, if_true, Nat.add_sub_cancel_left,
    add_sub_cancel_left] using hh

private def chartEq : poly2NonnegRing.El :=
  ⟨mon 1 0, by
    intro m n hn
    rw [coeffMon, if_neg (by omega)]
    rfl⟩

private theorem chartCancel : IsNonZeroDivisor poly2NonnegRing chartEq :=
  fun _ _ h => Subtype.ext (monCancel 1 0 _ _ (congrArg Subtype.val h))

private theorem glueCoeff (x : poly2NonnegRing.El) (m : ℕ) (n : ℤ) :
    poly2Coeff (hilb2Glue.toFun x) m n = poly2Coeff x.1 m (2*(m : ℤ)-n) := by
  rcases x with ⟨x,h⟩
  induction x using Quot.ind with | _ p => rfl

private theorem glueEq : hilb2Glue.toFun chartEq = mon 1 2 := by
  apply polyExt
  intro m n
  rw [glueCoeff]
  change poly2Coeff (mon 1 0) m _ = _
  rw [coeffMon, coeffMon]
  split_ifs <;> first | rfl | omega

private theorem monOne : mon 0 0 = poly2Ring.one := by
  apply polyExt
  intro m n
  rw [coeffMon]
  rfl

private def powerUnit (b : ℤ) : RingUnit poly2Ring where
  val := mon 0 b
  inv := mon 0 (-b)
  mul_inv := by rw [monMul, add_neg_cancel]; exact monOne

private def edge : ∀ i j : Fin 2, RingUnit (hilb2Cover.R2 i j)
  | 0, 0 => unitOne poly2NonnegRing
  | 0, 1 => powerUnit (-1)
  | 1, 0 => powerUnit 1
  | 1, 1 => unitOne poly2NonnegRing

private theorem twoCases {P : Fin 2 → Prop} (x : P 0) (y : P 1) :
    ∀ i, P i := by
  rintro ⟨n,h⟩
  change n < 2 at h
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · exact x
  · exact y

private def coc : CechCocycle hilb2Cover where
  g := edge
  cocycle := by
    apply twoCases <;> apply twoCases <;> apply twoCases
    · exact poly2NonnegRing.one_mul _
    · exact poly2Ring.one_mul _
    · exact (powerUnit (-1)).mul_inv
    · change poly2Ring.mul (mon 0 (-1)) (hilb2Glue.toFun poly2NonnegRing.one) = mon 0 (-1)
      rw [hilb2Glue.map_one, poly2Ring.mul_comm, poly2Ring.one_mul]
    · exact mul_one (mon 0 1)
    · change poly2Ring.mul (mon 0 1) (mon 0 (-1)) = hilb2Glue.toFun poly2NonnegRing.one
      rw [hilb2Glue.map_one]
      exact (powerUnit 1).mul_inv
    · change poly2Ring.mul (hilb2Glue.toFun poly2NonnegRing.one) (mon 0 1) = mon 0 1
      rw [hilb2Glue.map_one, poly2Ring.one_mul]
    · exact poly2NonnegRing.one_mul _

private def branch : CartierDiv hilb2Cover where
  eq _ := chartEq
  eq_nzd _ := chartCancel
  eq_nzd3 := by
    have hc : IsNonZeroDivisor poly2Ring (hilb2Glue.toFun chartEq) := by
      rw [glueEq]
      exact monCancel _ _
    apply twoCases <;> apply twoCases <;> apply twoCases <;>
      first | exact chartCancel | exact monCancel 1 0 | exact hc
  trans i j := unitMul _ (edge i j) (edge i j)
  glue := by
    apply twoCases <;> apply twoCases
    · change chartEq = poly2NonnegRing.mul
        (poly2NonnegRing.mul poly2NonnegRing.one poly2NonnegRing.one) chartEq
      rw [poly2NonnegRing.one_mul, poly2NonnegRing.one_mul]
    · change mon 1 0 = poly2Ring.mul (poly2Ring.mul (mon 0 (-1)) (mon 0 (-1)))
        (hilb2Glue.toFun chartEq)
      rw [glueEq, monMul, monMul]
      rfl
    · change hilb2Glue.toFun chartEq = poly2Ring.mul (poly2Ring.mul (mon 0 1) (mon 0 1)) (mon 1 0)
      rw [glueEq, monMul, monMul]
      rfl
    · change chartEq = poly2NonnegRing.mul
        (poly2NonnegRing.mul poly2NonnegRing.one poly2NonnegRing.one) chartEq
      rw [poly2NonnegRing.one_mul, poly2NonnegRing.one_mul]

private theorem mapUnit (f : RingHomData R A) (u : RingUnit R) :
    A.mul (f.toFun u.val) (f.toFun u.inv) = A.one := by
  rw [← f.map_mul, u.mul_inv, f.map_one]

private theorem relSymm {c d : CechCocycle U} (h : CechRel U c d) : CechRel U d c := by
  obtain ⟨u,hu⟩ := h
  refine ⟨fun i => ⟨(u i).inv, (u i).val, by rw [(U.R i).mul_comm, (u i).mul_inv]⟩, ?_⟩
  intro i j
  dsimp only
  let T := U.R2 i j
  rw [hu, ← T.mul_assoc, ← T.mul_assoc, T.mul_comm _ ((U.resL i j).toFun (u i).val),
    mapUnit, T.one_mul, T.mul_assoc, T.mul_comm ((U.resR i j).toFun (u j).inv),
    mapUnit, T.mul_comm, T.one_mul]

private theorem relTrans {c d e : CechCocycle U} (h : CechRel U c d)
    (k : CechRel U d e) : CechRel U c e := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  refine ⟨fun i => unitMul _ (u i) (v i), ?_⟩
  intro i j
  dsimp only [unitMul]
  rw [hu, hv, (U.resL i j).map_mul, (U.resR i j).map_mul]
  simp only [(U.R2 i j).mul_assoc]

private theorem relOfEq (c d : CechCocycle U)
    (h : Quot.mk (CechRel U) c = Quot.mk (CechRel U) d) : CechRel U c d := by
  let f : CechPic U → Prop := Quot.lift (fun x => CechRel U x d)
    (fun _ _ h => propext ⟨relTrans (relSymm h), relTrans h⟩)
  change f (Quot.mk (CechRel U) c)
  rw [h]
  refine show CechRel U d d from ⟨fun i => unitOne _, ?_⟩
  intro i j
  dsimp only [unitOne]
  rw [(U.resL i j).map_one, (U.resR i j).map_one, (U.R2 i j).one_mul,
    (U.R2 i j).mul_comm, (U.R2 i j).one_mul]

private theorem atEdge (c : CechCocycle hilb2Cover)
    (h : Quot.mk (CechRel hilb2Cover) c = picOne hilb2Cover) :
    ∃ x y : RingUnit poly2NonnegRing,
      poly2Ring.mul (c.g (0 : Fin 2) (1 : Fin 2)).val (hilb2Glue.toFun y.val) = x.val.1 := by
  unfold picOne at h
  obtain ⟨u,hu⟩ := relOfEq _ _ h
  let x : RingUnit poly2NonnegRing := u (0 : Fin 2)
  let y : RingUnit poly2NonnegRing := u (1 : Fin 2)
  refine ⟨x,y,?_⟩
  have he := hu (0 : Fin 2) (1 : Fin 2)
  change (c.g (0 : Fin 2) (1 : Fin 2)).val =
    poly2Ring.mul (poly2Ring.mul x.val.1 poly2Ring.one) (hilb2Glue.toFun y.inv) at he
  rw [he, poly2Ring.mul_assoc, poly2Ring.mul_comm (hilb2Glue.toFun y.inv), mapUnit,
    poly2Ring.mul_comm, poly2Ring.one_mul]
  exact mul_one (poly2Incl.toFun x.val)

private theorem vanishing (x y : poly2NonnegRing.El)
    (hx : poly2Coeff x.1 0 0 = 0) :
    poly2Coeff (poly2Ring.mul x.1 y.1) 0 0 = 0 := by
  rcases x with ⟨x,hx'⟩
  rcases y with ⟨y,hy⟩
  induction x using Quot.ind with | _ p =>
  induction y using Quot.ind with | _ q =>
  change p.coeff 0 0 = 0 at hx
  change (rawPoly2Mul p q).coeff 0 0 = 0
  dsimp only [rawPoly2Mul, sumInt3]
  rw [sumSingle _ 0]
  · rw [if_pos (by decide), sumSingle _ (2*p.bound+1)]
    · rw [if_neg (by omega)]
    · intro l _ _
      let b := -(p.bound : ℤ) + (l : ℤ)
      change (⟨((p.coeff 0 b).val * (q.coeff 0 (0-b)).val)%3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0
      apply Fin.ext
      dsimp only
      by_cases h : b ≤ 0
      · have hb : p.coeff 0 b = 0 := by
          rcases h.eq_or_lt with he | hl
          · rw [he, hx]
          · exact hx' 0 b hl
        rw [hb]
        simp
      · have hb : q.coeff 0 (0-b) = 0 := hy 0 _ (by omega)
        rw [hb]
        simp
  · intro l hl hn
    omega

private theorem nontriv (c : CechCocycle hilb2Cover) (b : ℤ) (hb : b < 0)
    (hc : (c.g (0 : Fin 2) (1 : Fin 2)).val = mon 0 b) :
    Quot.mk (CechRel hilb2Cover) c ≠ picOne hilb2Cover := by
  intro h
  obtain ⟨x,y,hxy⟩ := atEdge c h
  have hx : poly2Coeff x.val.1 0 0 = 0 := by
    rw [← hxy, hc, shift, if_pos (by decide), glueCoeff]
    exact y.val.2 _ _ (by omega)
  have hz := vanishing x.val x.inv hx
  change poly2Coeff (poly2Incl.toFun (poly2NonnegRing.mul x.val x.inv)) 0 0 = 0 at hz
  rw [x.mul_inv, poly2Incl.map_one] at hz
  exact (by decide : (1 : Fin 3) ≠ 0) hz

private theorem twoInv :
    poly2NonnegRing.mul (poly2NonnegRing.add poly2NonnegRing.one poly2NonnegRing.one)
      (poly2NonnegRing.neg poly2NonnegRing.one) = poly2NonnegRing.one := by
  have h : poly2NonnegRing.add poly2NonnegRing.one poly2NonnegRing.one =
      poly2NonnegRing.neg poly2NonnegRing.one := by
    apply Subtype.ext
    apply Quot.sound
    funext m n
    dsimp only
    split <;> rfl
  rw [h]
  change (-(1 : poly2NonnegRing.El)) * -1 = 1
  ring

private def blowup : DoubleCover hilb2Cover :=
  build branch coc (fun _ _ => rfl) (fun _ => poly2NonnegRing.neg poly2NonnegRing.one)
    (fun _ => twoInv)

private theorem distinct :
    rootClass blowup ≠ picOne hilb2Cover ∧
    divClass hilb2Cover (branchDiv blowup) ≠ picOne hilb2Cover := by
  constructor
  · exact nontriv coc (-1) (by decide) rfl
  · exact nontriv (cocycleMul _ coc coc) (-2) (by decide) (monMul 0 0 (-1) (-1))

end CoverProof

open CoverProof

theorem OMA.solution : type_of% @OMA.S_mo_302384.main := by
  refine ⟨fun U D => ⟨modT D, normT D, rootClass D, rfl⟩, ?_, ?_⟩
  · exact fun R d b c hd => quadratic R d b c hd
  · exact ⟨blowup, rootClass blowup, rfl, distinct⟩
