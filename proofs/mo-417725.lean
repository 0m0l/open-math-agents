import OMAStatements.S_mo_417725
import Mathlib.Tactic
import Mathlib.NumberTheory.Real.Irrational

open OMA.S_mo_417725

theorem W30_mul_zero (F : OrderedFieldData) (a : F.K) : F.mul a F.zero = F.zero := by
  have h1 : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
    rw [← F.left_distrib, F.zero_add]
  generalize F.mul a F.zero = x at h1 ⊢
  calc x = F.add F.zero x := (F.zero_add x).symm
    _ = F.add x F.zero := F.add_comm _ _
    _ = F.add x (F.add x (F.neg x)) := by rw [F.add_neg_cancel]
    _ = F.add (F.add x x) (F.neg x) := (F.add_assoc _ _ _).symm
    _ = F.add x (F.neg x) := by rw [← h1]
    _ = F.zero := F.add_neg_cancel x

noncomputable def W30cr (F : OrderedFieldData) : CommRing F.K :=
  letI : Zero F.K := ⟨F.zero⟩
  letI : Add F.K := ⟨F.add⟩
  letI : Neg F.K := ⟨F.neg⟩
  letI : Mul F.K := ⟨F.mul⟩
  letI : One F.K := ⟨F.one⟩
  { add_assoc := F.add_assoc
    zero_add := F.zero_add
    add_zero := fun a => (F.add_comm a F.zero).trans (F.zero_add a)
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun a => (F.add_comm (F.neg a) a).trans (F.add_neg_cancel a)
    add_comm := F.add_comm
    mul_assoc := F.mul_assoc
    one_mul := F.one_mul
    mul_one := fun a => (F.mul_comm a F.one).trans (F.one_mul a)
    left_distrib := F.left_distrib
    right_distrib := fun a b c => by
      show F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
      rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
    zero_mul := fun a => by
      show F.mul F.zero a = F.zero
      rw [F.mul_comm]; exact W30_mul_zero F a
    mul_zero := W30_mul_zero F
    mul_comm := F.mul_comm }

theorem W30_isField (F : OrderedFieldData) : @IsField F.K (W30cr F).toSemiring := by
  letI := W30cr F
  exact { exists_pair_ne := ⟨F.zero, F.one, F.zero_ne_one⟩
          mul_comm := F.mul_comm
          mul_inv_cancel := fun {a} ha => ⟨F.inv a, F.mul_inv_cancel a ha⟩ }

noncomputable def W30fld (F : OrderedFieldData) : Field F.K :=
  @IsField.toField F.K (W30cr F).toRing (W30_isField F)

-- order facts, stated with the structure field operations
theorem W30_zero_lt_one (F : OrderedFieldData) : F.lt F.zero F.one := by
  rcases F.lt_total F.zero F.one with h | h | h
  · exact h
  · exact absurd h F.zero_ne_one
  · exfalso
    have h1 := F.add_lt_add_left _ _ (F.neg F.one) h
    rw [F.add_comm (F.neg F.one) F.one, F.add_neg_cancel, F.add_comm, F.zero_add] at h1
    have h2 := F.mul_pos _ _ h1 h1
    have e : F.mul (F.neg F.one) (F.neg F.one) = F.one := by
      letI := W30fld F
      show (-1 : F.K) * -1 = 1
      ring
    rw [e] at h2
    exact F.lt_irrefl _ (F.lt_trans _ _ _ h h2)

theorem W30_pos_add (F : OrderedFieldData) (a b : F.K) (ha : F.lt F.zero a) (hb : F.lt F.zero b) :
    F.lt F.zero (F.add a b) := by
  have h := F.add_lt_add_left _ _ a hb
  rw [F.add_comm a F.zero, F.zero_add] at h
  exact F.lt_trans _ _ _ ha h

theorem W30_neg_pos (F : OrderedFieldData) (a : F.K) (ha : F.lt a F.zero) :
    F.lt F.zero (F.neg a) := by
  have h := F.add_lt_add_left _ _ (F.neg a) ha
  rw [F.add_comm (F.neg a) a, F.add_neg_cancel, F.add_comm, F.zero_add] at h
  exact h

theorem W30_sq_pos (F : OrderedFieldData) (a : F.K) (ha : a ≠ F.zero) :
    F.lt F.zero (F.mul a a) := by
  rcases F.lt_total F.zero a with h | h | h
  · exact F.mul_pos _ _ h h
  · exact absurd h.symm ha
  · have h1 := W30_neg_pos F a h
    have h2 := F.mul_pos _ _ h1 h1
    have e : F.mul (F.neg a) (F.neg a) = F.mul a a := by
      letI := W30fld F
      show (-a) * -a = a * a
      ring
    rwa [e] at h2

theorem W30_ofNat_pos (F : OrderedFieldData) (n : ℕ) : F.lt F.zero (ofNat F (n + 1)) := by
  induction n with
  | zero =>
    show F.lt F.zero (F.add F.zero F.one)
    rw [F.zero_add]; exact W30_zero_lt_one F
  | succ n ih =>
    show F.lt F.zero (F.add (ofNat F (n + 1)) F.one)
    exact W30_pos_add F _ _ ih (W30_zero_lt_one F)

theorem W30_ofNat_eq (F : OrderedFieldData) (n : ℕ) :
    letI := W30fld F; ofNat F n = (n : F.K) := by
  letI := W30fld F
  induction n with
  | zero => rw [Nat.cast_zero]; rfl
  | succ n ih =>
    rw [Nat.cast_succ, ← ih]; rfl

theorem W30_ofInt_eq (F : OrderedFieldData) (z : ℤ) :
    letI := W30fld F; ofInt F z = (z : F.K) := by
  letI := W30fld F
  cases z with
  | ofNat n =>
    show ofNat F n = _
    rw [W30_ofNat_eq, Int.ofNat_eq_natCast, Int.cast_natCast]
  | negSucc n =>
    show F.neg (ofNat F (n + 1)) = _
    rw [W30_ofNat_eq, Int.cast_negSucc]; rfl

theorem W30_charZero (F : OrderedFieldData) : @CharZero F.K (W30fld F).toAddMonoidWithOne := by
  letI := W30fld F
  apply charZero_of_inj_zero
  intro n hn
  cases n with
  | zero => rfl
  | succ n =>
    exfalso
    have h := W30_ofNat_pos F n
    rw [W30_ofNat_eq, hn] at h
    exact F.lt_irrefl _ h

theorem W30_pow_eq (F : OrderedFieldData) (a : F.K) (n : ℕ) :
    letI := W30fld F; pow F a n = a ^ n := by
  letI := W30fld F
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ, ← ih]; rfl

theorem W30_sq_add_ne (F : OrderedFieldData) (x : F.K) (n : ℕ) :
    letI := W30fld F; x * x + ((n : F.K) + 1) ≠ 0 := by
  letI := W30fld F
  intro h
  have hp := W30_ofNat_pos F n
  rw [W30_ofNat_eq] at hp
  push_cast at hp
  by_cases hx : x = 0
  · rw [hx, mul_zero, zero_add] at h
    rw [h] at hp
    exact F.lt_irrefl _ hp
  · have hs := W30_sq_pos F x hx
    have := W30_pos_add F _ _ hs hp
    change F.lt 0 (x * x + ((n : F.K) + 1)) at this
    rw [h] at this
    exact F.lt_irrefl _ this

theorem W30_v3 {K : Type} {a b c a' b' c' : K} (h1 : a = a') (h2 : b = b') (h3 : c = c') :
    Vec3.mk a b c = Vec3.mk a' b' c' := by
  subst h1 h2 h3; rfl

theorem W30_part1 (F : OrderedFieldData) (α : F.K) (hα : α ≠ F.zero) :
      (∀ u, solvBracket F α u u = vec3Zero F) ∧
      (∀ u v w,
        vec3Add F (vec3Add F (solvBracket F α u (solvBracket F α v w))
                             (solvBracket F α v (solvBracket F α w u)))
                  (solvBracket F α w (solvBracket F α u v)) = vec3Zero F) ∧
      (∀ u1 v1 u2 v2, solvBracket F α (solvBracket F α u1 v1) (solvBracket F α u2 v2) = vec3Zero F) ∧
      (∀ v, (∀ w, solvBracket F α v w = vec3Zero F) ↔ v = vec3Zero F) ∧
      (∀ u v, solvAd F α u = solvAd F α v → u = v) ∧
      (∀ n : Nat, iterAdH F α n ⟨F.zero, F.one, F.zero⟩ ≠ vec3Zero F) := by
  letI := W30fld F
  have hadd : ∀ a b : F.K, F.add a b = a + b := fun _ _ => rfl
  have hmul : ∀ a b : F.K, F.mul a b = a * b := fun _ _ => rfl
  have hneg : ∀ a : F.K, F.neg a = -a := fun _ => rfl
  have hzero : F.zero = (0 : F.K) := rfl
  have hone : F.one = (1 : F.K) := rfl
  have hsub : ∀ a b : F.K, sub F a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have hα' : α ≠ 0 := hα
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    simp only [solvBracket, vec3Zero, hadd, hmul, hneg, hzero, hone, hsub]
    exact W30_v3 rfl (by ring) (by ring)
  · intro u v w
    simp only [solvBracket, vec3Zero, vec3Add, hadd, hmul, hneg, hzero, hone, hsub]
    exact W30_v3 (by ring) (by ring) (by ring)
  · intro u1 v1 u2 v2
    simp only [solvBracket, vec3Zero, hadd, hmul, hneg, hzero, hone, hsub]
    exact W30_v3 rfl (by ring) (by ring)
  · intro v
    constructor
    · intro h
      have h1 := h ⟨F.zero, F.one, F.zero⟩
      have h2 := h ⟨F.one, F.zero, F.zero⟩
      simp only [solvBracket, vec3Zero, hadd, hmul, hneg, hzero, hone, hsub] at h1 h2
      obtain ⟨-, e1, -⟩ := Vec3.mk.inj h1
      obtain ⟨-, e2, e3⟩ := Vec3.mk.inj h2
      have hv0 : v.c0 = 0 := by linear_combination e1
      have hv1 : v.c1 = 0 := by linear_combination -e2
      have hv2 : v.c2 = 0 := by
        have : α * v.c2 = 0 := by linear_combination -e3
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hα'
        · exact h
      cases v
      simp only at hv0 hv1 hv2
      subst hv0 hv1 hv2
      rfl
    · rintro rfl w
      simp only [solvBracket, vec3Zero, hadd, hmul, hneg, hzero, hone, hsub]
      exact W30_v3 rfl (by ring) (by ring)
  · intro u v h
    have e11 : u.c0 = v.c0 := congrFun (congrFun h 1) 1
    have e10 : F.neg u.c1 = F.neg v.c1 := congrFun (congrFun h 1) 0
    have e20 : F.neg (F.mul α u.c2) = F.neg (F.mul α v.c2) := congrFun (congrFun h 2) 0
    simp only [hneg, hmul, neg_inj] at e10 e20
    have e20' := mul_left_cancel₀ hα' e20
    cases u; cases v
    simp only at e11 e10 e20'
    subst e11 e10 e20'
    rfl
  · have key : ∀ n, iterAdH F α n ⟨F.zero, F.one, F.zero⟩ = ⟨F.zero, F.one, F.zero⟩ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        show solvBracket F α ⟨F.one, F.zero, F.zero⟩ (iterAdH F α n ⟨F.zero, F.one, F.zero⟩) = _
        rw [ih]
        simp only [solvBracket, hadd, hmul, hneg, hzero, hone, hsub]
        exact W30_v3 rfl (by ring) (by ring)
    intro n h
    rw [key] at h
    exact F.zero_ne_one (Vec3.mk.inj h).2.1.symm

theorem W30_part2 (F : OrderedFieldData) (α : F.K) (hα : α ≠ F.zero) :
      (ReplicaClosed F α ↔ IsRational F α) ∧
      (¬ IsRational F α →
        let D := mat3Diag F F.zero F.one F.zero
        IsDiagReplica F α F.zero F.one F.zero ∧
        IsSolvDerivation F α D ∧
        (∀ v : Vec3 F.K, solvAd F α v ≠ D)) := by
  letI := W30fld F
  haveI := W30_charZero F
  have hadd : ∀ a b : F.K, F.add a b = a + b := fun _ _ => rfl
  have hmul : ∀ a b : F.K, F.mul a b = a * b := fun _ _ => rfl
  have hneg : ∀ a : F.K, F.neg a = -a := fun _ => rfl
  have hzero : F.zero = (0 : F.K) := rfl
  have hone : F.one = (1 : F.K) := rfl
  have hsub : ∀ a b : F.K, sub F a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have hint : ∀ z : ℤ, ofInt F z = (z : F.K) := W30_ofInt_eq F
  have hα' : α ≠ 0 := hα
  -- not in the image
  have notim : ∀ v : Vec3 F.K, solvAd F α v ≠ mat3Diag F F.zero F.one F.zero := by
    intro v h
    have e11 : v.c0 = F.one := congrFun (congrFun h 1) 1
    have e22 : F.mul α v.c0 = F.zero := congrFun (congrFun h 2) 2
    rw [e11, hmul, hone, hzero, mul_one] at e22
    exact hα' e22
  have rep010 : ¬ IsRational F α → IsDiagReplica F α F.zero F.one F.zero := by
    intro hnr c0 c1 c2 h
    simp only [hadd, hmul, hzero, hone, hint] at h ⊢
    by_cases hc2 : c2 = 0
    · subst hc2
      simp only [Int.cast_zero] at h ⊢
      linear_combination h
    · exfalso
      apply hnr
      refine ⟨-c1, c2, hc2, ?_⟩
      simp only [hmul, hint, Int.cast_neg]
      linear_combination h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hcl
    by_contra hnr
    obtain ⟨v, hv⟩ := hcl _ _ _ (rep010 hnr)
    exact notim v hv
  · rintro ⟨p, q, hq, hpq⟩ d0 d1 d2 hrep
    simp only [hmul, hint] at hpq
    have hq' : (q : F.K) ≠ 0 := Int.cast_ne_zero.2 hq
    have h1 := hrep 1 0 0 (by simp only [hadd, hmul, hzero, hone, hint]; push_cast; ring)
    have h2 := hrep 0 (-p) q (by
      simp only [hadd, hmul, hzero, hone, hint]
      push_cast
      linear_combination hpq)
    simp only [hadd, hmul, hzero, hone, hint] at h1 h2
    push_cast at h1 h2
    have hd0 : d0 = 0 := by linear_combination h1
    have hd2 : d2 = α * d1 := by
      have : (q : F.K) * (d2 - α * d1) = 0 := by linear_combination h2 - d1 * hpq
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hq'
      · linear_combination h
    refine ⟨⟨d1, F.zero, F.zero⟩, ?_⟩
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [solvAd, mat3Diag, hd0, hd2, hadd, hmul, hneg, hzero, hone]
  · intro hnr
    refine ⟨rep010 hnr, ?_, notim⟩
    intro u v
    simp only [mat3Act, solvBracket, vec3Add, mat3Diag]
    simp only [hadd, hmul, hneg, hzero, hone, hsub]
    simp
    ring

noncomputable def W30R : OrderedFieldData where
  K := ℝ
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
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
  mul_inv_cancel := fun _ ha => mul_inv_cancel₀ ha
  lt_irrefl := lt_irrefl
  lt_trans := fun _ _ _ => lt_trans
  lt_total := lt_trichotomy
  add_lt_add_left := fun _ _ c h => (add_lt_add_iff_left c).2 h
  mul_pos := fun _ _ => mul_pos

theorem W30_R_ofNat (n : ℕ) : ofNat W30R n = (n : ℝ) := by
  induction n with
  | zero => show (0:ℝ) = _; simp
  | succ n ih =>
    show W30R.add (ofNat W30R n) W30R.one = ((n + 1 : ℕ) : ℝ)
    rw [ih]
    show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ)
    push_cast; ring

theorem W30_R_ofInt (z : ℤ) : ofInt W30R z = (z : ℝ) := by
  cases z with
  | ofNat n =>
    show ofNat W30R n = _
    rw [W30_R_ofNat, Int.ofNat_eq_coe, Int.cast_natCast]
  | negSucc n =>
    show W30R.neg (ofNat W30R (n+1)) = _
    rw [W30_R_ofNat]
    show -((n + 1 : ℕ) : ℝ) = _
    rw [Int.cast_negSucc]

theorem W30_part3 : ∃ (F : OrderedFieldData) (α : F.K),
      F.mul α α = F.add F.one F.one ∧
      α ≠ F.zero ∧
      ¬ IsRational F α ∧
      ¬ ReplicaClosed F α := by
  have hirr : ¬ IsRational W30R (Real.sqrt 2) := by
    rintro ⟨p, q, hq, h⟩
    change W30R.mul (ofInt W30R q) (Real.sqrt 2) = ofInt W30R p at h
    rw [W30_R_ofInt, W30_R_ofInt] at h
    change (q : ℝ) * Real.sqrt 2 = (p : ℝ) at h
    have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
    have := (irrational_iff_ne_rational _).1 irrational_sqrt_two p q hq
    apply this
    rw [eq_div_iff hq', mul_comm]
    exact h
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨W30R, Real.sqrt 2, ?_, hne, hirr, ?_⟩
  · show Real.sqrt 2 * Real.sqrt 2 = 1 + 1
    rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  · intro hcl
    exact hirr ((W30_part2 W30R (Real.sqrt 2) hne).1.1 hcl)

theorem W30_part4 (F : OrderedFieldData) (p q : Nat) :
      InGpq F p q (mat3Id F) ∧
      (∀ A B, InGpq F p q A → InGpq F p q B → InGpq F p q (mat3Mul F A B)) ∧
      (∀ A, InGpq F p q A → ∃ B, InGpq F p q B ∧ mat3Mul F A B = mat3Id F ∧ mat3Mul F B A = mat3Id F) ∧
      (∀ a' b' : F.K,
        dualPow F ⟨F.one, a'⟩ p = dualPow F ⟨F.one, b'⟩ q ↔
        F.mul (ofNat F p) a' = F.mul (ofNat F q) b') := by
  letI := W30fld F
  have hadd : ∀ a b : F.K, F.add a b = a + b := fun _ _ => rfl
  have hmul : ∀ a b : F.K, F.mul a b = a * b := fun _ _ => rfl
  have hzero : F.zero = (0 : F.K) := rfl
  have hone : F.one = (1 : F.K) := rfl
  have hpow : ∀ (a : F.K) n, pow F a n = a ^ n := W30_pow_eq F
  have hnat : ∀ n, ofNat F n = (n : F.K) := W30_ofNat_eq F
  have hmat : ∀ a b u v a' b' u' v' : F.K,
      mat3Mul F (affineMat3 F a b u v) (affineMat3 F a' b' u' v') =
        affineMat3 F (a * a') (b * b') (a * u' + u) (b * v' + v) := by
    intro a b u v a' b' u' v'
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mat3Mul, affineMat3, hadd, hmul, hzero, hone] <;> ring
  have hid : mat3Id F = affineMat3 F 1 1 0 0 := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mat3Id, affineMat3, hzero, hone]
  have hdual : ∀ (a : F.K) (n : ℕ), dualPow F ⟨F.one, a⟩ n = ⟨F.one, (n : F.K) * a⟩ := by
    intro a n
    induction n with
    | zero => simp [dualPow, hzero]
    | succ n ih =>
      show dualMul F (dualPow F ⟨F.one, a⟩ n) ⟨F.one, a⟩ = _
      rw [ih]
      simp only [dualMul, hadd, hmul, hone]
      push_cast
      congr 1 <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨1, 1, 0, 0, hid, one_ne_zero, one_ne_zero, ?_⟩
    rw [hpow, hpow, one_pow, one_pow]
  · rintro A B ⟨a, b, u, v, rfl, ha, hb, hab⟩ ⟨a', b', u', v', rfl, ha', hb', hab'⟩
    refine ⟨a * a', b * b', a * u' + u, b * v' + v, hmat .., mul_ne_zero ha ha',
      mul_ne_zero hb hb', ?_⟩
    rw [hpow, hpow] at hab hab' ⊢
    rw [mul_pow, mul_pow, hab, hab']
  · rintro A ⟨a, b, u, v, rfl, ha, hb, hab⟩
    have ha0 : a ≠ 0 := ha
    have hb0 : b ≠ 0 := hb
    refine ⟨affineMat3 F a⁻¹ b⁻¹ (-(a⁻¹ * u)) (-(b⁻¹ * v)),
      ⟨a⁻¹, b⁻¹, _, _, rfl, inv_ne_zero ha0, inv_ne_zero hb0, ?_⟩, ?_, ?_⟩
    · rw [hpow, hpow] at hab ⊢
      rw [inv_pow, inv_pow, hab]
    · rw [hmat, hid]
      congr 1
      · exact mul_inv_cancel₀ ha0
      · exact mul_inv_cancel₀ hb0
      · field_simp; ring
      · field_simp; ring
    · rw [hmat, hid]
      congr 1
      · exact inv_mul_cancel₀ ha0
      · exact inv_mul_cancel₀ hb0
      · field_simp; ring
      · field_simp; ring
  · intro a' b'
    rw [hdual, hdual, hmul, hmul, hnat, hnat]
    constructor
    · intro h
      exact (Dual.mk.inj h).2
    · intro h
      rw [h]

theorem W30_part5 (F : OrderedFieldData) :
      (∀ u, heisBracket F u u = vec3Zero F) ∧
      (∀ u v w, heisBracket F u (heisBracket F v w) = vec3Zero F) ∧
      (∀ v, (∀ w, heisBracket F v w = vec3Zero F) ↔ v.c0 = F.zero ∧ v.c1 = F.zero) ∧
      (∀ v, mat3Mul F (heisAd F v) (heisAd F v) = mat3Zero F) ∧
      (∀ u v, mat3Mul F (heisExpAd F u) (heisExpAd F v) = heisExpAd F (vec3Add F u v)) ∧
      (∀ v, mat3Sub F (heisExpAd F v) (mat3Id F) = heisAd F v) := by
  letI := W30fld F
  have hadd : ∀ a b : F.K, F.add a b = a + b := fun _ _ => rfl
  have hmul : ∀ a b : F.K, F.mul a b = a * b := fun _ _ => rfl
  have hneg : ∀ a : F.K, F.neg a = -a := fun _ => rfl
  have hzero : F.zero = (0 : F.K) := rfl
  have hone : F.one = (1 : F.K) := rfl
  have hsub : ∀ a b : F.K, sub F a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    simp only [heisBracket, vec3Zero, hmul, hzero, hsub]
    exact W30_v3 rfl rfl (by ring)
  · intro u v w
    simp only [heisBracket, vec3Zero, hmul, hzero, hsub]
    exact W30_v3 rfl rfl (by ring)
  · intro v
    constructor
    · intro h
      have h1 := h ⟨F.zero, F.one, F.zero⟩
      have h2 := h ⟨F.one, F.zero, F.zero⟩
      simp only [heisBracket, vec3Zero, hmul, hzero, hone, hsub] at h1 h2
      have e1 := (Vec3.mk.inj h1).2.2
      have e2 := (Vec3.mk.inj h2).2.2
      constructor
      · show v.c0 = 0
        linear_combination e1
      · show v.c1 = 0
        linear_combination -e2
    · rintro ⟨h0, h1⟩ w
      simp only [heisBracket, vec3Zero, hmul, hsub, h0, h1, hzero]
      exact W30_v3 rfl rfl (by ring)
  · intro v
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mat3Mul, heisAd, mat3Zero, hadd, hmul, hzero]
  · intro u v
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat3Mul, heisExpAd, heisAd, mat3Add, mat3Id, vec3Add, hadd, hmul, hneg, hzero, hone] <;>
      ring
  · intro v
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat3Sub, heisExpAd, heisAd, mat3Add, mat3Id, hadd, hneg, hzero, hone, hsub]

theorem W30_part6 (F : OrderedFieldData) :
      (∀ A : Mat3 F.K, det3 F A = F.one →
        (∀ B : Mat3 F.K, det3 F B = F.one → mat3Mul F A B = mat3Mul F B A) →
        A = mat3Id F) ∧
      (∀ M : Mat2 F.K, det2 F M = F.one →
        (∀ N : Mat2 F.K, det2 F N = F.one → mat2Mul F M N = mat2Mul F N M) →
        M = mat2Id F ∨ M = mat2Neg F (mat2Id F)) ∧
      (let T := mat3Diag F (F.neg F.one) F.one (F.neg F.one)
       det3 F T = F.one ∧
       (∀ u v, mat3Act F T (sl2VecBracket F u v) =
               sl2VecBracket F (mat3Act F T u) (mat3Act F T v)) ∧
       (∀ v, sl2KillingQuad F (mat3Act F T v) = sl2KillingQuad F v) ∧
       (∀ M : Mat2 F.K, det2 F M = F.one →
         ¬ (mat2Mul F M (sl2Basis1 F) = mat2Mul F (mat2Neg F (sl2Basis1 F)) M ∧
            mat2Mul F M (sl2Basis2 F) = mat2Mul F (sl2Basis2 F) M ∧
            mat2Mul F M (sl2Basis3 F) = mat2Mul F (mat2Neg F (sl2Basis3 F)) M))) := by
  letI := W30fld F
  haveI := W30_charZero F
  have hadd : ∀ a b : F.K, F.add a b = a + b := fun _ _ => rfl
  have hmul : ∀ a b : F.K, F.mul a b = a * b := fun _ _ => rfl
  have hneg : ∀ a : F.K, F.neg a = -a := fun _ => rfl
  have hzero : F.zero = (0 : F.K) := rfl
  have hone : F.one = (1 : F.K) := rfl
  have hsub : ∀ a b : F.K, sub F a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  refine ⟨?_, ?_, ?_⟩
  · intro A hdet hcomm
    let B1 : Mat3 F.K := ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]]
    let B2 : Mat3 F.K := ![![1, 0, 0], ![0, 1, 1], ![0, 0, 1]]
    let B3 : Mat3 F.K := ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]]
    have d1 : det3 F B1 = F.one := by
      simp [B1, det3, hsub, hmul, hadd, hone, hzero]
    have d2 : det3 F B2 = F.one := by
      simp [B2, det3, hsub, hmul, hadd, hone, hzero]
    have d3 : det3 F B3 = F.one := by
      simp [B3, det3, hsub, hmul, hadd, hone, hzero]
    have c1 := hcomm B1 d1
    have c2 := hcomm B2 d2
    have c3 := hcomm B3 d3
    have e101 := congrFun (congrFun c1 0) 1
    have e111 := congrFun (congrFun c1 1) 1
    have e121 := congrFun (congrFun c1 2) 1
    have e102 := congrFun (congrFun c1 0) 2
    have e202 := congrFun (congrFun c2 0) 2
    have e212 := congrFun (congrFun c2 1) 2
    have e222 := congrFun (congrFun c2 2) 2
    have e300 := congrFun (congrFun c3 0) 0
    simp [B1, B2, B3, mat3Mul, hadd, hmul] at e101 e111 e121 e102 e202 e212 e222 e300
    have h11 : A 1 1 = A 0 0 := by linear_combination -e101
    have h22 : A 2 2 = A 0 0 := by linear_combination -e212 - e101
    have hc : A 0 0 ^ 3 = 1 := by
      have := hdet
      simp only [det3, hsub, hmul, hadd, hone] at this
      rw [e111, e121, e102, e202, e222, e300, h11, h22] at this
      linear_combination this
    have hc1 : A 0 0 = 1 := by
      have hne := W30_sq_add_ne F (2 * A 0 0 + 1) 2
      have hfac : (A 0 0 - 1) * (A 0 0 ^ 2 + A 0 0 + 1) = 0 := by linear_combination hc
      rcases mul_eq_zero.1 hfac with h | h
      · linear_combination h
      · exfalso; apply hne; push_cast; linear_combination 4 * h
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat3Id, hone, hzero, hc1, h11, h22, e111, e121, e102, e202, e222, e300]
  · intro M hdet hcomm
    have c1 := hcomm ⟨F.one, F.one, F.zero, F.one⟩ (by simp [det2, hsub, hmul, hone, hzero])
    have c2 := hcomm ⟨F.one, F.zero, F.one, F.one⟩ (by simp [det2, hsub, hmul, hone, hzero])
    obtain ⟨a, b, c, d⟩ := M
    simp [mat2Mul, hadd, hmul, hone, hzero] at c1 c2
    simp [det2, hsub, hmul, hone] at hdet
    obtain ⟨hc, hab, -⟩ := c1
    obtain ⟨hb, -, -⟩ := c2
    have hd : d = a := by linear_combination -hab
    have ha2 : (a - 1) * (a + 1) = 0 := by linear_combination hdet - a * hd + b * hc
    rcases mul_eq_zero.1 ha2 with h | h
    · left
      have ha1 : a = 1 := by linear_combination h
      rw [hd, ha1, hb, hc]; rfl
    · right
      have ha1 : a = -1 := by linear_combination h
      rw [hd, ha1, hb, hc]
      simp [mat2Neg, mat2Id, hneg, hone, hzero]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [det3, mat3Diag, hsub, hmul, hadd, hneg, hone, hzero]
    · intro u v
      simp [mat3Act, sl2VecBracket, mat3Diag, hsub, hmul, hadd, hneg, hone, hzero]
      constructor <;> ring
    · intro v
      simp [sl2KillingQuad, mat3Act, mat3Diag, hsub, hmul, hadd, hneg, hone, hzero]
    · rintro ⟨a, b, c, d⟩ hdet ⟨h1, h2, h3⟩
      simp [mat2Mul, sl2Basis1, sl2Basis2, sl2Basis3, mat2Neg, hadd, hmul, hneg, hone, hzero] at h1 h2 h3
      simp [det2, hsub, hmul, hone] at hdet
      have ha : a = 0 := by
        have h2a : (2:F.K) * a = 0 := by linear_combination h1.1
        exact (mul_eq_zero.1 h2a).resolve_left two_ne_zero
      have hd : d = 0 := by
        have h2d : (2:F.K) * d = 0 := by linear_combination -h1.2
        exact (mul_eq_zero.1 h2d).resolve_left two_ne_zero
      have hne := W30_sq_add_ne F b 0
      apply hne
      push_cast
      linear_combination -hdet + d * ha + b * h2.1

theorem OMA.solution : type_of% @OMA.S_mo_417725.main := by
  refine ⟨fun F α hα => W30_part1 F α hα, fun F α hα => W30_part2 F α hα, W30_part3,
    fun F p q => W30_part4 F p q, W30_part5, W30_part6⟩
