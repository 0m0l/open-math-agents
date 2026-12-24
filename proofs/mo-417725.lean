import OMAStatements.S_mo_417725
import Mathlib

open OMA.S_mo_417725
namespace Sol417725
noncomputable section
variable (F : OrderedFieldData)

instance cr : CommRing F.K := by
  letI : Add F.K := ⟨F.add⟩
  letI : Neg F.K := ⟨F.neg⟩
  letI : Mul F.K := ⟨F.mul⟩
  letI : Zero F.K := ⟨F.zero⟩
  letI : One F.K := ⟨F.one⟩
  exact CommRing.ofMinimalAxioms F.add_assoc F.zero_add
    (fun a => (F.add_comm _ _).trans (F.add_neg_cancel a))
    F.mul_assoc F.mul_comm F.one_mul F.left_distrib

instance nt : Nontrivial F.K := ⟨_, _, F.zero_ne_one⟩

instance lo : LinearOrder F.K := by
  classical
  letI : IsStrictTotalOrder F.K F.lt := {
    irrefl := F.lt_irrefl
    trans := F.lt_trans
    trichotomous := by
      intro a b
      have := F.lt_total a b
      tauto }
  exact linearOrderOfSTO F.lt

instance oa : IsOrderedAddMonoid F.K where
  add_le_add_left := by
    intro a b h c
    rcases h.eq_or_lt with e|e
    · rw [e]
    · rw [add_comm a, add_comm b]
      exact le_of_lt (F.add_lt_add_left a b c e)

instance zo : ZeroLEOneClass F.K where
  zero_le_one := by
    by_contra! h
    have t : (0 : F.K) < -1 := neg_pos.mpr h
    have u : (0 : F.K) < -1 * -1 := F.mul_pos _ _ t t
    simp at u
    exact (lt_asymm h u)

instance so : IsStrictOrderedRing F.K := .of_mul_pos F.mul_pos

@[simp] lemma az : F.zero = 0 := rfl
@[simp] lemma ao : F.one = 1 := rfl
@[simp] lemma aa (x y : F.K) : F.add x y = x + y := rfl
@[simp] lemma am (x y : F.K) : F.mul x y = x * y := rfl
@[simp] lemma an (x : F.K) : F.neg x = -x := rfl
@[simp] lemma ac (n : ℕ) : ofNat F n = ↑n := by
  induction n <;> simp [ofNat, *]
@[simp] lemma ai (n : ℤ) : ofInt F n = ↑n := by
  cases n <;> simp [ofInt]
@[simp] lemma ap (a : F.K) (n : ℕ) : pow F a n = a ^ n := by
  induction n <;> simp [pow, pow_succ, *]

lemma outerD (a : F.K) (ha : a ≠ 0) (h : ¬ IsRational F a) :
    IsDiagReplica F a 0 1 0 ∧
    ∀ v, solvAd F a v ≠ mat3Diag F 0 1 0 := by
  constructor
  · intro i j k e
    simp at e ⊢
    by_cases hk : k = 0
    · simpa [hk] using e
    exact (h ⟨-j, k, hk, by simp only [am, ai, Int.cast_neg]; linear_combination e⟩).elim
  · intro v e
    have x : v.c0 = 1 := congrFun (congrFun e 1) 1
    have y : a * v.c0 = 0 := congrFun (congrFun e 2) 2
    simp [x, ha] at y

lemma crit (a : F.K) (ha : a ≠ 0) : ReplicaClosed F a ↔ IsRational F a := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨r,s⟩ := outerD F a ha hn
    obtain ⟨v,e⟩ := h _ _ _ r
    exact s v e
  · rintro ⟨p,q,hq,h⟩ x y z r
    simp only [am,ai] at h
    simp [IsDiagReplica] at r
    have hx : x = 0 := by simpa using r 1 0 0 (by simp)
    have e := r 0 (-p) q (by simp [h])
    simp [← h] at e
    have hz : a * y = z := by
      apply mul_left_cancel₀ (show (q : F.K) ≠ 0 by exact_mod_cast hq)
      linear_combination -e
    refine ⟨⟨y,0,0⟩, ?_⟩
    funext i j
    fin_cases i <;> fin_cases j <;> simp [solvAd, mat3Diag, hx, hz]

def realData : OrderedFieldData where
  K := ℝ
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  mul := (· * ·)
  inv := (·⁻¹)
  lt := (· < ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  zero_ne_one := zero_ne_one
  mul_inv_cancel := fun _ h => mul_inv_cancel₀ h
  lt_irrefl := lt_irrefl
  lt_trans := fun _ _ _ => lt_trans
  lt_total := lt_trichotomy
  add_lt_add_left := fun _ _ c h => add_lt_add_right h c
  mul_pos := fun _ _ => mul_pos

lemma witness : ¬ IsRational realData (Real.sqrt 2) := by
  rintro ⟨p,q,hq,h⟩
  have hn (n : ℕ) : ofNat realData n = (n : ℝ) := by
    induction n with
    | zero => exact (Nat.cast_zero (R := ℝ)).symm
    | succ n ih =>
      rw [ofNat, ih, Nat.cast_succ]
      rfl
  have hi (n : ℤ) : ofInt realData n = (n : ℝ) := by
    cases n with
    | ofNat n => rw [ofInt, hn]; exact (Int.cast_natCast n (R := ℝ)).symm
    | negSucc n => rw [ofInt, hn, Int.cast_negSucc, Nat.cast_succ]; rfl
  rw [hi, hi] at h
  change (q : ℝ) * Real.sqrt 2 = (p : ℝ) at h
  apply irrational_sqrt_two
  refine ⟨(p : ℚ) / q, ?_⟩
  push_cast
  exact (div_eq_iff (by exact_mod_cast hq : (q : ℝ) ≠ 0)).mpr (by rw [mul_comm, h])

lemma dual (x : F.K) (n : ℕ) :
    dualPow F ⟨F.one,x⟩ n = ⟨1,(n : F.K) * x⟩ := by
  induction n with
  | zero => simp [dualPow]
  | succ n ih => rw [dualPow, ih]; simp [dualMul, add_mul, add_comm]

lemma prod (a b u v c d w z : F.K) :
    mat3Mul F (affineMat3 F a b u v) (affineMat3 F c d w z) =
    affineMat3 F (a*c) (b*d) (a*w+u) (b*z+v) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mat3Mul, affineMat3]

lemma ident : affineMat3 F 1 1 0 0 = mat3Id F := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mat3Id, affineMat3]

lemma center (A : Mat3 F.K) (h : det3 F A = F.one)
    (comm : ∀ B, det3 F B = F.one → mat3Mul F A B = mat3Mul F B A) :
    A = mat3Id F := by
  let P : Mat3 F.K := ![![0,1,0], ![0,0,1], ![1,0,0]]
  have e := comm P (by simp [det3, sub, P])
  have d := comm (mat3Diag F (-1) (-1) 1) (by simp [det3, sub, mat3Diag])
  have x := congrFun (congrFun d 0) 2
  have y := congrFun (congrFun d 1) 2
  simp [mat3Mul, mat3Diag] at x y
  have x0 : A 0 2 = 0 := by linarith
  have y0 : A 1 2 = 0 := by linarith
  have a := congrFun (congrFun e 0) 1
  have b := congrFun (congrFun e 1) 2
  have c := congrFun (congrFun e 0) 0
  have f := congrFun (congrFun e 0) 2
  have g := congrFun (congrFun e 1) 0
  have k := congrFun (congrFun e 1) 1
  simp [mat3Mul, P, x0, y0] at a b c f g k
  simp [det3, sub, x0, y0, f, ← a, ← b] at h
  have t : A 0 0 = 1 := by
    apply (Odd.strictMono_pow (show Odd 3 by decide) : StrictMono fun x : F.K => x^3).injective
    linear_combination h
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mat3Id, x0, y0, ← c, f, ← g, ← k, ← b, ← a, t]

end
end Sol417725

open Sol417725

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_417725.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F a ha
    change a ≠ 0 at ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u
      simp [solvBracket, vec3Zero, sub]
    · intro u v w
      simp [solvBracket, vec3Add, vec3Zero, sub]
      <;> constructor <;> ring
    · intros
      simp [solvBracket, vec3Zero, sub]
    · intro v
      constructor
      · intro h
        have x := h ⟨1,0,0⟩
        have y := h ⟨0,1,0⟩
        simp [solvBracket, vec3Zero, sub, ha] at x y
        cases v
        simp_all [vec3Zero]
      · rintro rfl w
        simp [solvBracket, vec3Zero, sub]
    · intro u v h
      have e : u.c0 = v.c0 := congrFun (congrFun h 1) 1
      have f : -u.c1 = -v.c1 := congrFun (congrFun h 1) 0
      have g : -(a*u.c2) = -(a*v.c2) := congrFun (congrFun h 2) 0
      have k := mul_left_cancel₀ ha (neg_injective g)
      cases u
      cases v
      simp_all
    · intro n
      have e : iterAdH F a n ⟨F.zero,F.one,F.zero⟩ = ⟨0,1,0⟩ := by
        induction n with
        | zero => rfl
        | succ n ih => rw [iterAdH, ih]; simp [solvBracket, sub]
      rw [e]
      simp [vec3Zero]
  · intro F a ha
    refine ⟨crit F a ha, ?_⟩
    intro hn
    obtain ⟨r,s⟩ := outerD F a ha hn
    refine ⟨r, ?_, s⟩
    intro u v
    simp [mat3Act, mat3Diag, solvBracket, sub, vec3Add, add_comm]
  · have h : Real.sqrt 2 ≠ 0 := by positivity
    refine ⟨realData, Real.sqrt 2, ?_, h, witness, mt (crit realData _ h).mp witness⟩
    change Real.sqrt 2 * Real.sqrt 2 = (1:ℝ) + 1
    rw [Real.mul_self_sqrt (by norm_num)]
    norm_num
  · intro F p q
    refine ⟨⟨1,1,0,0,(ident F).symm, by simp, by simp, by simp⟩, ?_, ?_, ?_⟩
    · rintro _ _ ⟨a,b,u,v,rfl,ha,hb,h⟩ ⟨c,d,w,z,rfl,hc,hd,k⟩
      simp only [az,ap] at *
      refine ⟨_,_,_,_,prod F _ _ _ _ _ _ _ _, mul_ne_zero ha hc, mul_ne_zero hb hd, ?_⟩
      simp [mul_pow,h,k]
    · rintro _ ⟨a,b,u,v,rfl,ha,hb,h⟩
      have x : a * F.inv a = 1 := F.mul_inv_cancel _ ha
      have y : b * F.inv b = 1 := F.mul_inv_cancel _ hb
      have ix := right_ne_zero_of_mul_eq_one x
      have iy := right_ne_zero_of_mul_eq_one y
      simp only [az,ap] at ha hb h
      refine ⟨affineMat3 F (F.inv a) (F.inv b) (-(F.inv a * u)) (-(F.inv b * v)),
        ⟨_,_,_,_,rfl,ix,iy,?_⟩, ?_, ?_⟩
      · rw [ap,ap]
        apply mul_left_cancel₀ (pow_ne_zero p ha)
        rw [← mul_pow, x, h, ← mul_pow, y, one_pow, one_pow]
      · rw [prod]
        simp [← mul_assoc,x,y,ident]
      · rw [prod]
        simp [mul_comm (F.inv a) a, mul_comm (F.inv b) b,x,y,ident]
    · intro x y
      rw [dual,dual]
      simp
  · intro F
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u
      simp [heisBracket, vec3Zero, sub, mul_comm]
    · intros
      simp [heisBracket, vec3Zero, sub]
    · intro v
      constructor
      · intro h
        have x := h ⟨1,0,0⟩
        have y := h ⟨0,1,0⟩
        simp [heisBracket, vec3Zero, sub] at x y
        exact ⟨y,x⟩
      · rintro ⟨x,y⟩ w
        simp only [az] at x y
        simp [heisBracket, vec3Zero, sub,x,y]
    · intro v
      funext i j
      fin_cases i <;> fin_cases j <;> simp [mat3Mul, heisAd, mat3Zero]
    · intro u v
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat3Mul, heisExpAd, mat3Add, mat3Id, heisAd, vec3Add, add_comm]
    · intro v
      funext i j
      simp [mat3Sub, sub, heisExpAd, mat3Add, add_right_comm]
  · intro F
    refine ⟨center F, ?_, ?_⟩
    · rintro ⟨a,b,c,d⟩ h comm
      have x := comm ⟨1,1,0,1⟩ (by simp [det2, sub])
      have y := comm ⟨1,0,1,1⟩ (by simp [det2, sub])
      simp [mat2Mul] at x y
      obtain ⟨rfl,rfl⟩ : c = 0 ∧ b = 0 := by grind
      have e : a = d := by grind
      subst d
      simp [det2, sub] at h
      have t : a = 1 ∨ a = -1 := by
        apply sq_eq_one_iff.mp
        rw [sq,h]
      simpa [mat2Id,mat2Neg] using t
    · dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [det3, mat3Diag, sub]
      · intro u v
        simp [mat3Act, mat3Diag, sl2VecBracket, sub]
        <;> repeat' first | constructor | ring1
      · intro v
        simp [sl2KillingQuad, mat3Act, mat3Diag, sub]
      · rintro ⟨a,b,c,d⟩ h ⟨x,y,_⟩
        simp [mat2Mul, mat2Neg, sl2Basis1, sl2Basis2] at x y
        simp [det2, sub] at h
        obtain ⟨e,f⟩ := x
        have g : b = c := y.1
        have z : a = 0 := by linarith
        rw [z,g] at h
        nlinarith [sq_nonneg c]
